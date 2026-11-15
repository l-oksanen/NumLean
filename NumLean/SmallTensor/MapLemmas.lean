module

public import NumLean.SmallTensor.Map
public import NumLean.SmallTensor.DetLemmas
public import NumLean.SmallTensor.CrossLemmas
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Internal.Scalars.Rat

/-!
# `SmallTensor.map` and the exact operations

Under a ring homomorphism `f : R →+* S`, `det`, `perm`, `dot` and `cross` commute with `map f`
(`map_det`, `map_perm`, `map_dot`, `map_cross`, with `matrixEquiv_map` and `vecEquiv_map`), and so,
written once, they commute with `toReal` at `ℚ` through `Rat.castHom ℝ` (`toReal_det`,
`toReal_perm`, `toReal_dot`, `toReal_cross`): the exact result at `ℚ` is the specification at `ℝ` of
the exact input. It serves `Map.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}


/-! ### Ring homomorphisms -/

section RingHom

variable [CommRing R] [CommRing S] (f : R →+* S)

theorem matrixEquiv_map {m n : Nat} (A : SmallTensor R h(m, n)) :
    matrixEquiv (A.map f) = (matrixEquiv A).map f := by
  ext i j
  simp

theorem vecEquiv_map {n : Nat} (x : SmallTensor R h(n)) :
    vecEquiv (x.map f) = f ∘ vecEquiv x := by
  funext i
  simp

variable {n : Nat}

/-- A ring homomorphism commutes with `det`. -/
theorem map_det (A : SmallTensor R h(n, n)) : f A.det = (A.map f).det := by
  rw [det_eq_det, det_eq_det, RingHom.map_det, matrixEquiv_map]
  rfl

/-- A ring homomorphism commutes with `perm`. -/
theorem map_perm (A : SmallTensor R h(n, n)) : f A.perm = (A.map f).perm := by
  rw [perm_eq_permanent, perm_eq_permanent, RingHom.map_permanent, matrixEquiv_map]
  rfl

/-- A ring homomorphism commutes with `dot`. -/
theorem map_dot (x y : SmallTensor R h(n)) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp [dot_eq_sum, map_sum]

/-- A ring homomorphism commutes with `cross`. -/
theorem map_cross (A : SmallTensor R h(n, n + 1)) : (cross A).map f = cross (A.map f) := by
  apply vecEquiv.injective
  funext j
  simp only [vecEquiv_apply]
  rw [getElem_map_nat _ _ _ j.isLt, getElem_cross _ _ j.isLt, getElem_cross _ _ j.isLt,
    cofactorFn_eq, cofactorFn_eq, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext i k
  simp
  exact (getElem_map_nat₂ f A _ _ i.isLt (j.succAbove k).isLt).symm

end RingHom

/-! ### At `ℚ` -/

section Rat

variable {n : Nat}

theorem toReal_det (A : SmallTensor ℚ h(n, n)) : toReal A.det = A.toReal.det :=
  map_det (Rat.castHom ℝ) A

theorem toReal_perm (A : SmallTensor ℚ h(n, n)) : toReal A.perm = A.toReal.perm :=
  map_perm (Rat.castHom ℝ) A

theorem toReal_dot (x y : SmallTensor ℚ h(n)) : toReal (x.dot y) = x.toReal.dot y.toReal :=
  map_dot (Rat.castHom ℝ) x y

theorem toReal_cross (A : SmallTensor ℚ h(n, n + 1)) : (cross A).toReal = cross A.toReal :=
  map_cross (Rat.castHom ℝ) A

end Rat

end SmallTensor

end NumLean
