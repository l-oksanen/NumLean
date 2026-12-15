/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.Internal.AxpySelfImpl
public import NumLean.Kernel.Ops.Internal.ScatterImpl
public import NumLean.Kernel.Ops.Internal.UpdateImpl

/-!
# Updates in place through layouts: `update`, `axpy`, `mul`, `copySlice`, `axpySelf`, `scal`, `scatterOp`

Every operation here is one launch of a store kernel of `Lib/Update/Layout.lean` over the normalised axes of the
shape (`Axes.normOf`: axes of extent 1 dropped, chained axes merged), in place in the destination.

* `update op c xs xmap ys ymap hymap`: `ys[ymap t] := op.eval c ys[ymap t] xs[xmap t]` through two layouts of any
  shape: one launch of `updN op`. Its instances:
  * `axpy a xs xmap ys ymap hymap` (`tensorAxpy`): `y := a x + y`;
  * `mul xs xmap ys ymap hy` (`tensorMul`): `y := y * x`;
  * `copySlice src srcMap dst dstMap hdst` (`TensorType.copySlice`): `dst := src`.
* `axpySelf a data srcMap dstMap hd h` (`tensorAxpySelf`): `data[dst t] := a * data[src t] + data[dst t]`, fused,
  for two disjoint layouts into the one tensor `data`: one launch of `axpySelfN`, nothing gathered.
* `scal a xs xmap hx` (`tensorScal`): `xs[xmap t] := a * xs[xmap t]`: one launch of `scalN`; `scalAll a y`: every
  entry of a tensor, one launch of `scalS`.
* `scatterOp op c P C cmap hc`: `C[cmap t] := op.eval c C[cmap t] P[t]` for a row-major operand `P` over the
  shape: one launch of `updN op r true`. Its instances put the result of a product into its destination:
  `scatterSet` (`C[cmap t] := P[t]`), `scatterXpby` (`C[cmap t] := β * C[cmap t] + P[t]`, fused), and `scatterOpt`
  (the first for `none`, the second for `some β`); `scatterOptValue` is the value a destination gets.

Each definition is the plain launch: its grid and its integers are functions of the layouts (`Layout.grid2`,
`Layout.ints2`, `Layout.grid1`, `Layout.ints0`, `Run/Layout.lean`). In compiled code `update`, `scal` and `axpySelf`
(and so `axpy`, `mul`, `copySlice`) are replaced by bodies that normalise the axes once, and that launch on the operands
themselves for a shape of one axis (`Internal.updateImpl`, `Internal.scalImpl`, `Ops/Internal/UpdateImpl.lean`;
`Internal.axpySelfImpl`, `Ops/Internal/AxpySelfImpl.lean`; `Internal.scatterImpl`, `Ops/Internal/ScatterImpl.lean`).

The theorems are in `Ops/UpdateLemmas.lean`, proved in `Ops/Internal/Update.lean`: every entry of each result in
every model, and over `ℝ` the equalities with the methods of the classes. Proof obligations kept here: the
`@[csimp]` equations `Lemmas.update_eq_updateImpl`, `Lemmas.scal_eq_scalImpl`, `Lemmas.axpySelf_eq_axpySelfImpl` and
`Lemmas.scatterOp_eq_scatterImpl`.

Compiled counterpart: `Host.Ops.update`, `axpy`, `mul`, `scal`, `scalAll`, `scatterOp`, `scatterSet`,
`scatterXpby`, `scatterOpt` (`Host/Ops.lean`; `Host.Ops.Lemmas.update_eq`, `axpy_eq`, …, `Host/OpsLemmas.lean`),
`Host.Ops.axpySelf` (`Host/Ops/AxpySelf.lean`; `Host.Ops.Lemmas.axpySelf_eq`) and `Host.Ops.copySlice`
(`Host/Ops/Copy.lean`; `Host.Ops.Lemmas.copySlice_eq`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ## `update`: one launch of `updN` through two layouts -/

/-- **`ys[ymap t] := op.eval c ys[ymap t] xs[xmap t]` through two layouts of any shape**, in place: one launch of
`updN op` over the normalised axes of the shape. -/
@[jit_unfold]
def update {n m : Nat} (op : Update.Op) (c : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (updN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := updN.built op _)
    (c, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap)
    .here (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- The compiled code of `update` is `Internal.updateImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.update_eq_updateImpl : @update = @Internal.updateImpl := by
  funext q shape R Rs _ Rt _ _ _ _ n m op c xs xmap ys ymap hymap
  exact (Internal.updateImpl_eq op c xs xmap ys ymap hymap).symm

/-- **`y := a x + y` through two layouts of any shape**, in place: what NumLean's `tensorAxpy` takes. One launch
of `updN .axpy` over the normalised axes of the shape (`update`). -/
@[jit_unfold]
def axpy {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : R^[m] :=
  update .axpy a xs xmap ys ymap hymap

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: what NumLean's `tensorMul` takes. One launch of `updN .mul` over the
normalised axes of the shape for both layouts (`update`), the operand read through its layout. -/
@[jit_unfold]
def mul {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  update .mul 0 xs xmap ys ymap hy

/-- **`dst[dstMap t] := src[srcMap t]` through two layouts of any shape**, in place: what NumLean's
`TensorType.copySlice` takes. One launch of `updN .set` over the normalised axes of the shape. -/
@[jit_unfold]
def copySlice {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m))
    (hdst : dstMap.Injective) : R^[m] :=
  update .set 0 src srcMap dst dstMap hdst

/-! ## `axpySelf`: an update of a tensor from itself -/

/-- **`data[dst t] := a * data[src t] + data[dst t]` through two disjoint layouts of any shape**, in place: what
NumLean's `tensorAxpySelf` takes. One launch over the normalised axes of the shape; nothing is gathered. -/
@[jit_unfold]
def axpySelf {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  (axpySelfN (Layout.grid2 srcMap dstMap).dims.length).runInPlace (K := axpySelfN.built _)
    (a, Env.ints (Layout.ints2 srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (Layout.grid2 srcMap dstMap) .here
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints2_y_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Layout.Lemmas.posN_ints2_disj srcMap dstMap h))

/-- The compiled code of `axpySelf` is `Internal.axpySelfImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.axpySelf_eq_axpySelfImpl : @axpySelf = @Internal.axpySelfImpl := by
  funext q shape R Rs _ Rt _ _ _ _ n a data srcMap dstMap hd h
  exact (Internal.axpySelfImpl_eq a data srcMap dstMap hd h).symm

/-! ## `scal` and `scalAll`: an update of one tensor -/

/-- **`xs[xmap t] := a * xs[xmap t]`**: what NumLean's `tensorScal` takes. One launch of `scalN`, the kernel with
the one buffer `xs`, over the normalised axes of the layout. -/
@[jit_unfold]
def scal {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  (scalN (Layout.grid1 xmap).dims.length).runInPlace (K := scalN.built _) (a, Env.ints (Layout.ints0 xmap) _)
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- The compiled code of `scal` is `Internal.scalImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.scal_eq_scalImpl : @scal = @Internal.scalImpl := by
  funext q shape R Rs _ Rt _ _ _ _ n a xs xmap hx
  exact (Internal.scalImpl_eq a xs xmap hx).symm

/-- `y := a * y`, every entry of a tensor, in place: one launch of `scalS`. The products by chunks scale their
fresh result with it (`gemvNewByChunks`). -/
@[jit_unfold]
def scalAll {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [KernelOps R] {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlace (K := scalS.built) (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-! ## Updates from a row-major operand: `scatterOp`

The result of a product is a fresh row-major tensor over the shape of its destination. These operations put it
into the destination through its layout. -/

/-- **An update of the entries of a destination layout from a row-major operand**, in place: one launch of
`updN op r true` over the normalised axes of `cmap`, the operand read at the work item. -/
@[jit_unfold]
def scatterOp {cn : Nat} (op : Update.Op) (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  (updN op (Layout.grid1 cmap).dims.length true).runInPlace (K := updN.built op _ true)
    (c, Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- The compiled code of `scatterOp` is `Internal.scatterImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.scatterOp_eq_scatterImpl : @scatterOp = @Internal.scatterImpl := by
  funext q shape R Rs _ Rt _ _ _ _ cn op c P C cmap hc
  exact (Internal.scatterImpl_eq op c P C cmap hc).symm

/-- `C[cmap t] := P[t]`: the destination is not read. -/
@[jit_unfold]
def scatterSet {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    R^[cn] :=
  scatterOp .set 0 P C cmap hc

/-- `C[cmap t] := β * C[cmap t] + P[t]`, fused, in place. -/
@[jit_unfold]
def scatterXpby {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  scatterOp .xpby beta P C cmap hc

/-- **A row-major tensor into a destination layout**, overwriting (`none`) or added to `β` times the destination
(`some β`). -/
@[jit_unfold]
def scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none => scatterSet P C cmap hc
  | some β => scatterXpby β P C cmap hc

/-- The value a destination of `scatterOpt beta` gets from the operand entry `p` and its old entry `c`: `p` for
`none`, the fused `β * c + p` for `some β`. -/
def scatterOptValue (beta : Option R) (p c : R) : R :=
  match beta with
  | none => p
  | some β => ROps.fma β c p

end NumLean.KernelLang.Ops
