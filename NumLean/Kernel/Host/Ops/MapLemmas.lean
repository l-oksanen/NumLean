/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.CodeLemmas
public import NumLean.Kernel.Host.Ops.Map
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Ops.MapLemmas

/-!
# Element-wise maps by the compiled kernel of their tree: the theorems

* `Host.Lemmas.mapAll_eq`, `zipAll_eq`: the compiled maps are `Ops.mapAll`, `Ops.zipAll`, through any instance of
  `KernelOps R`;
* `Host.Lemmas.toVector_mapAll`, `toVector_zipAll`: **the map (zip) of `f`** when the tree computes `f`;
* `Host.Lemmas.toVector_mapRunFn₁`, `toVector_mapRunFn₂`: **the runs through layouts are exactly
  `Vector.tensorMap f`, `Vector.tensorZip f`**, compiled or not, under `LawfulTensorKernelOps`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The compiled map is `Ops.mapAll`. -/
theorem Lemmas.mapAll_eq [KernelOps R] {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs : R^[n]) : mapAll t params c xs = Ops.mapAll t params xs :=
  Code.Lemmas.runInPlace_eq_runInPlace _ _ _ _ _ _ _

/-- The compiled zip is `Ops.zipAll`. -/
theorem Lemmas.zipAll_eq [KernelOps R] {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) : zipAll t params c xs ys = Ops.zipAll t params xs ys :=
  Code.Lemmas.runInPlace_eq_runInPlace _ _ _ _ _ _ _

/-- **The compiled map is the map of `f`** when the tree computes `f`. -/
theorem Lemmas.toVector_mapAll {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ t params f) (c : Code t.elemKernel.toKernel R) (xs : R^[n]) :
    (mapAll t params c xs).toVector = xs.toVector.map f := by
  let _ : KernelOps R := instKernelOpsDefault
  rw [Lemmas.mapAll_eq, Ops.Lemmas.toVector_mapAll t params f hk]

/-- **The compiled zip is the zip of `f`** when the tree computes `f`. -/
theorem Lemmas.toVector_zipAll {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ t params f) (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) :
    (zipAll t params c xs ys).toVector = Vector.zipWith f xs.toVector ys.toVector := by
  let _ : KernelOps R := instKernelOpsDefault
  rw [Lemmas.zipAll_eq, Ops.Lemmas.toVector_zipAll t params f hk]

variable {q : Rank} {shape : Shape q}

/-- **The map through a layout is `Vector.tensorMap f`**, compiled or not. -/
theorem Lemmas.toVector_mapRunFn₁ [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R] {nparam : Nat}
    (t : MapExpr R 1 nparam) (F : Family (MapExpr.mapFam t) R) (floor : Nat) (f : R → R)
    (params : Fin nparam → R) (hk : IsMap₁ t params f) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) {team : Nat → Nat} :
    (mapRunFn₁ t F floor f params hk xs xmap hx team).toVector = Vector.tensorMap f xs.toVector xmap hx := by
  unfold mapRunFn₁
  split
  · exact LawfulTensorKernelOps.toVector_tensorMap f t params hk xs xmap hx
  · split
    · next c _ =>
      let _ : KernelOps R := instKernelOpsDefault
      exact (congrArg Tensor.toVector (StoreKernel.Lemmas.runInPlaceHost_eq (t.mapN _) c _ _ _ _ _ _)).trans
        (Ops.Lemmas.toVector_map t params f hk xs xmap hx)
    · exact LawfulTensorKernelOps.toVector_tensorMap f t params hk xs xmap hx

/-- **The zip through two layouts is `Vector.tensorZip f`**, compiled or not. -/
theorem Lemmas.toVector_mapRunFn₂ [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R] {nparam : Nat}
    (t : MapExpr R 2 nparam) (F : Family (MapExpr.mapFam t) R) (floor : Nat) (f : R → R → R)
    (params : Fin nparam → R) (hk : IsMap₂ t params f) {m n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m)) {team : Nat → Nat} :
    (mapRunFn₂ t F floor f params hk xs xmap hx ys ymap team).toVector
      = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap := by
  unfold mapRunFn₂
  split
  · exact LawfulTensorKernelOps.toVector_tensorZip f t params hk xs xmap hx ys ymap
  · split
    · next c _ =>
      let _ : KernelOps R := instKernelOpsDefault
      exact (congrArg Tensor.toVector (StoreKernel.Lemmas.runInPlaceHost_eq (t.mapN _) c _ _ _ _ _ _)).trans
        (Ops.Lemmas.toVector_zip t params f hk xs xmap hx ys ymap)
    · exact LawfulTensorKernelOps.toVector_tensorZip f t params hk xs xmap hx ys ymap

end NumLean.KernelLang.Host
