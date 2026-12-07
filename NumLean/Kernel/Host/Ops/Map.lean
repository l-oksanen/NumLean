/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.Code
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Ops.Map
public import NumLean.Interface.TensorKernel

/-!
# Element-wise maps by the compiled kernel of their tree: `Host.mapRunFn₁`, `mapRunFn₂`, `mapAll`, `zipAll`

The compiled counterparts of `Ops.map`, `Ops.zip`, `Ops.mapAll`, `Ops.zipAll` (`Kernel/Ops/Map.lean`).

**Through layouts of any rank, with the Lean function as the fallback** (what `Tensor.map`, `Tensor.zipWith` run at
`Float32`, `Float64`; `Host/MapCode.lean`):

* `Host.mapRunFn₁ t F floor f params hk xs xmap hx`: the map of `f` through the layout `xmap`. Below `floor` entries,
  or when the family `F` (the compiled members of `MapExpr.mapFam t`, from the registry `Host.HasFamilyCode`) has
  no member for the number of normalised axes of `xmap`, **the instance of `TensorKernelOps`** runs `f` (NumLean's
  loop); otherwise **the compiled member**, one launch in place of `MapExpr.mapN t` (`Ops.map`);
* `Host.mapRunFn₂`: the same for a zip (`Ops.zip`, the normalised axes of the two layouts).

Both branches are `Vector.tensorMap f` (`Vector.tensorZip f`) **exactly** (`Host.Lemmas.toVector_mapRunFn₁`,
`toVector_mapRunFn₂`, `Host/Ops/MapLemmas.lean`): the compiled entry is the tree at the entry, the same expression as
`f` (`IsMap₁`), and the C of the kernel calls the same C functions as the Lean scalar operations (compiled with
`-ffp-contract=off`). So the choice changes no bit (NaN payloads aside, as for every `Float` operation), only the
time.

**Tensors read whole**:

`Host.mapAll t params c xs`, `Host.zipAll t params c xs ys`: `Ops.mapAll`, `Ops.zipAll` (`Ops/Map.lean`) with the compiled
code `c` of the kernel of the tree `t` (`MapExpr.elemKernel t`). A tree is data of the call, so its compiled code
exists only where the tree is a constant that `@[kernel_extern]` compiled:

```
def t : MapExpr Float64 1 0 := .add (.mul (.var 0) (.lit 2.5)) (.lit 1.0)
@[kernel_extern] def tK : ElemKernel .real := t.elemKernel
… Host.mapAll t ![] tK.host64 xs …
```

Then the result is `xs.toVector.map f` for any `f` the tree computes (`Host.Lemmas.toVector_mapAll`,
`Host/Ops/MapLemmas.lean`): the law of `TensorKernelOps.tensorMap` on a tensor read whole. On the host this is
several times faster than NumLean's loop for arithmetic maps, and as fast for maps bound by `exp`
(`docs/performance/host.md`). The instance `TensorKernelOps` cannot run it by itself: its methods
receive the tree as a value, for which no compiled code exists.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **`xs[g] := t(xs[g])` for every entry**, by the compiled code `c` of the kernel of the tree `t`, in place. -/
@[inline] def mapAll {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs : R^[n]) : R^[n] :=
  c.runInPlace (t.kernelParams params) (AnyBuf.ofTensor xs, ()) [n] .here
    (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

/-- **`xs[g] := t(xs[g], ys[g])` for every entry**, by the compiled code `c` of the kernel of the tree `t`, in place
in `xs`. -/
@[inline] def zipAll {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) : R^[n] :=
  c.runInPlace (t.kernelParams params) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [n] .here
    (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

/-! ### Through layouts of any rank -/

variable {q : Rank} {shape : Shape q}

/-- **The map of `f` through a layout**: the compiled member of `F` for the normalised axes of the layout from
`floor` entries on, on the team `team numel` (`Host.teamPer`), NumLean's loop (the instance of `TensorKernelOps`)
otherwise. -/
@[inline] def mapRunFn₁ [TensorKernelOps Rs R] {nparam : Nat} (t : MapExpr R 1 nparam)
    (F : Family (MapExpr.mapFam t) R) (floor : Nat) (f : R → R) (params : Fin nparam → R) (hk : IsMap₁ t params f)
    {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (team : Nat → Nat := fun _ => 1) :
    R^[n] :=
  if shape.numel < floor then TensorKernelOps.tensorMap f t params hk xs xmap hx
  else
    let l := Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0
    match F (Layout.grid1 xmap).dims.length with
    | some c =>
      (t.mapN (Layout.grid1 xmap).dims.length).runInPlaceHost c (t.layoutParams _ (fun j => l.getD j 0) params)
        (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
        (MapExpr.Lemmas.mapN_independent t _ _ params _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
        (MapExpr.Lemmas.mapN_inPlace t _ _ params _ _ n) (team shape.numel)
    | none => TensorKernelOps.tensorMap f t params hk xs xmap hx

/-- **The zip of `f` through two layouts**: the compiled member of `F` for the normalised axes of the two layouts
from `floor` entries on, NumLean's loop (the instance of `TensorKernelOps`) otherwise. -/
@[inline] def mapRunFn₂ [TensorKernelOps Rs R] {nparam : Nat} (t : MapExpr R 2 nparam)
    (F : Family (MapExpr.mapFam t) R) (floor : Nat) (f : R → R → R) (params : Fin nparam → R)
    (hk : IsMap₂ t params f) {m n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (ys : R^[m]) (ymap : Layout shape h(m)) (team : Nat → Nat := fun _ => 1) : R^[n] :=
  if shape.numel < floor then TensorKernelOps.tensorZip f t params hk xs xmap hx ys ymap
  else
    let ax := Layout.axes2 xmap ymap
    let l := (Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)
    match F (Layout.grid2 xmap ymap).dims.length with
    | some c =>
      (t.mapN (Layout.grid2 xmap ymap).dims.length).runInPlaceHost c
        (t.layoutParams _ (fun j => l.getD j 0) params)
        (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) (Layout.grid2 xmap ymap) .here
        (MapExpr.Lemmas.mapN_independent t _ _ params _ _ n (Ops.Lemmas.zip_posX_inj xmap ymap hx))
        (MapExpr.Lemmas.mapN_inPlace t _ _ params _ _ n) (team shape.numel)
    | none => TensorKernelOps.tensorZip f t params hk xs xmap hx ys ymap

end NumLean.KernelLang.Host
