module

public import NumLean.Kernel.Host.FamilyLemmas
public import NumLean.Kernel.Host.Map
public import NumLean.Kernel.Ops.MapLemmas

/-!
# Element-wise maps by the compiled kernel of their tree: the theorems

* `Host.Lemmas.mapK_eq`, `zipK_eq`: the compiled maps are `Ops.mapK`, `Ops.zipK`, through any instance of
  `KernelOps R`;
* `Host.Lemmas.toVector_mapK`, `toVector_zipK`: **the map (zip) of `f`** when the tree computes `f`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The compiled map is `Ops.mapK`. -/
theorem Lemmas.mapK_eq [KernelOps R] {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs : R^[n]) : mapK t params c xs = Ops.mapK t params xs :=
  Code.Lemmas.runInPlace_eq_runInPlace _ _ _ _ _ _ _

/-- The compiled zip is `Ops.zipK`. -/
theorem Lemmas.zipK_eq [KernelOps R] {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) : zipK t params c xs ys = Ops.zipK t params xs ys :=
  Code.Lemmas.runInPlace_eq_runInPlace _ _ _ _ _ _ _

/-- **The compiled map is the map of `f`** when the tree computes `f`. -/
theorem Lemmas.toVector_mapK {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ t params f) (c : Code t.elemKernel.toKernel R) (xs : R^[n]) :
    (mapK t params c xs).toVector = xs.toVector.map f := by
  let _ : KernelOps R := instKernelOpsDefault
  rw [Lemmas.mapK_eq, Ops.Lemmas.toVector_mapK t params f hk]

/-- **The compiled zip is the zip of `f`** when the tree computes `f`. -/
theorem Lemmas.toVector_zipK {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ t params f) (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) :
    (zipK t params c xs ys).toVector = Vector.zipWith f xs.toVector ys.toVector := by
  let _ : KernelOps R := instKernelOpsDefault
  rw [Lemmas.zipK_eq, Ops.Lemmas.toVector_zipK t params f hk]

end NumLean.KernelLang.Host
