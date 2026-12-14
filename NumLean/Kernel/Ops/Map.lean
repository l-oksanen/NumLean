/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.MapLemmas
public import NumLean.Kernel.Lib.MapLayoutLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.Cached

/-!
# Element-wise maps by the kernel of their tree: `map`, `zip`, `mapAll`, `zipAll`

**Through layouts of any rank** (the arguments of `TensorKernelOps.tensorMap` and `tensorZip`):

* `map k params xs xmap hx`: **`xs[xmap t] := k(xs[xmap t])`**, the other entries unchanged: one launch in place of
  `MapExpr.mapN k` (`Lib/MapLayout.lean`) over the normalised axes of the layout (`Layout.grid1`, `Layout.ints0`:
  a contiguous layout of any rank is one axis);
* `zip k params xs xmap hx ys ymap`: **`xs[xmap t] := k(xs[xmap t], ys[ymap t])`**: one launch in place of
  `MapExpr.mapN k` over the normalised axes of the two layouts (`Layout.grid2`, `Layout.ints2`, `Run/Layout.lean`).

Both hand the backend the kernel object of `MapExpr.mapFamCached k` (a table of the kernels of up to four axes),
and are inlined: at a call site where the tree is a constant, the table is a closed term, built once, so a backend
that keeps what it knows about a kernel by the object (a device: its printed text) does it once per call site.

Every entry is `k.eval` of the entries in every model, so **the map (zip) of `f` when the tree computes `f`**:
exactly `Vector.tensorMap f` (`Vector.tensorZip f`), the laws of `LawfulTensorKernelOps`
(`Ops.Lemmas.toVector_map`, `toVector_zip`, `Ops/MapLemmas.lean`): the arithmetic of an entry is the same
expression.

**Tensors read whole** (the launches of `MapExpr.elemKernel`):

`mapAll k params xs`: the entries of `xs` replaced by the tree `k` (`MapExpr K 1 nparam`) at them, **one launch in
place** of `k.elemKernel` (`Lib/Map.lean`): the work item `g` reads `xs[g]` and stores the tree at it into the same
entry. `zipAll k params xs ys`: the same for a tree of two inputs, `xs[g]` and `ys[g]` (the second operand read, the
first one updated), as `TensorKernelOps.tensorZip`.

The theorems are in `Ops/MapLemmas.lean`, proved in `Ops/Internal/Map.lean`: every entry is `k.eval` of the entries,
so **`f` of them when `IsMap₁ k params f`** (`IsMap₂`): the result `TensorKernelOps` promises, in every model
(`Ops.Lemmas.toVector_mapAll`, `toVector_zipAll`).

Proof obligation kept here: `Lemmas.zip_posX_inj` (the launch of `zip` is independent: an injective destination
layout).

Compiled counterpart: `Host.mapRunFn₁`, `Host.mapRunFn₂` for `map`, `zip` and `Host.mapAll`, `Host.zipAll` for
`mapAll`, `zipAll` (`Host/Ops/Map.lean`), joined by `Host.Lemmas.toVector_mapRunFn₁`, `toVector_mapRunFn₂` (the
law that `Ops.Lemmas.toVector_map`, `toVector_zip` state) and `Host.Lemmas.mapAll_eq`, `zipAll_eq`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-- An injective destination layout sends different work items to different positions: the hypothesis of the
independence of the launch of `zip` (the destination is the first layout of `Layout.ints2`). -/
theorem Lemmas.zip_posX_inj {q : Rank} {shape : Shape q} {n m : Nat} (xmap : Layout shape h(n))
    (ymap : Layout shape h(m)) (hxmap : xmap.Injective) :
    ∀ i i' : Nat, i < (Layout.grid2 xmap ymap).n → i' < (Layout.grid2 xmap ymap).n →
      Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length 0 (Layout.grid2 xmap ymap) i
        = Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length 0 (Layout.grid2 xmap ymap) i' →
      i = i' := by
  intro i i' hi hi' he
  rw [Layout.Lemmas.posN_ints2_x xmap ymap i hi, Layout.Lemmas.posN_ints2_x xmap ymap i' hi'] at he
  have key : xmap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩)
      = xmap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg (fun t : FinHTuple shape => (IndexType.toFin t).val) (hxmap key)
  simpa using this

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

variable {q : Rank} {shape : Shape q}

/-- **`xs[xmap t] := k(xs[xmap t])` through a layout of any rank**, the other entries unchanged: one launch in place
of `MapExpr.mapN k` over the normalised axes of the layout. -/
@[inline, jit_unfold] def map {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  -- the integers of the layout, computed once (`Layout.ints0` normalises the axes at every parameter it is read at)
  let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
  let g := Layout.grid1 xmap
  (k.mapN g.dims.length).runInPlace (k.layoutParams _ (fun j => l.getD j 0) params)
    (AnyBuf.ofTensor xs, ()) g .here
    (MapExpr.Lemmas.mapN_independent k _ _ params _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (MapExpr.Lemmas.mapN_inPlace k _ _ params _ _ n)
    (K := MapExpr.mapFamCached k g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

/-- **`xs[xmap t] := k(xs[xmap t], ys[ymap t])` through two layouts of any rank**, the other entries of `xs`
unchanged: one launch in place of `MapExpr.mapN k` over the normalised axes of the two layouts. -/
@[inline, jit_unfold] def zip {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m)) : R^[n] :=
  -- the integers of the two layouts, computed once (`Layout.ints2` normalises the axes at every parameter)
  let ax := Layout.axes2 xmap ymap
  let l := (Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)
  let g := Layout.grid2 xmap ymap
  (k.mapN g.dims.length).runInPlace (k.layoutParams _ (fun j => l.getD j 0) params)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) g .here
    (MapExpr.Lemmas.mapN_independent k _ _ params _ _ n (Lemmas.zip_posX_inj xmap ymap hx))
    (MapExpr.Lemmas.mapN_inPlace k _ _ params _ _ n)
    (K := MapExpr.mapFamCached k g.dims.length) (LazyCached.Lemmas.get_table _ _ _)

/-- **`xs[g] := k(xs[g])` for every entry**, one launch in place of the kernel of the tree `k`. -/
@[jit_unfold]
def mapAll {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n]) : R^[n] :=
  k.elemKernel.runInPlace (k.kernelParams params) (AnyBuf.ofTensor xs, ()) .here
    (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

/-- **`xs[g] := k(xs[g], ys[g])` for every entry**, one launch in place of the kernel of the tree `k`. -/
@[jit_unfold]
def zipAll {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs ys : R^[n]) : R^[n] :=
  k.elemKernel.runInPlace (k.kernelParams params) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) .here
    (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

end NumLean.KernelLang.Ops
