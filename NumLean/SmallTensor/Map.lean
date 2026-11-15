module

public import NumLean.SmallTensor.Det
public import NumLean.SmallTensor.Perm
public import NumLean.SmallTensor.Cross
public import NumLean.SmallTensor.Internal.Scalars.Rat
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Internal.Scalars.Real
public import NumLean.Scalar.ToReal

/-!
# Componentwise maps of `SmallTensor`, and the bridge to `ℝ`

`x.map f` applies `f : R → S` to every component, between two families
(`[SmallTensorOps R Rs] [SmallTensorOps S Ss]`). `x.toReal` is the map by `ToReal.toReal`, the image in
`SmallTensor ℝ s` (the specification model, `Real.lean`); `Convert.lean` converts only between tensors
of the same scalar, so nothing there applies.

Under a ring homomorphism `f : R →+* S`, `det`, `perm`, `dot` and `cross` commute with `map f`
(`map_det`, `map_perm`, `map_dot`, `map_cross`), and so, written once, they commute with `toReal`
at `ℚ` through `Rat.castHom ℝ` (`toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`): the
exact result at `ℚ` is the specification at `ℝ` of the exact input.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}

/-- Applies `f` to every component. -/
@[inline] protected def map (f : R → S) (x : SmallTensor R s) : SmallTensor S s :=
  ofFn fun i => f x[i]

@[simp] theorem getElem_map (f : R → S) (x : SmallTensor R s) (i : FinHTuple s) :
    (x.map f)[i] = f x[i] := SmallTensorOps.get_ofFn _ _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_map_nat (f : R → S) (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    (x.map f)[i] = f x[i] := getElem_map f x _

@[simp] theorem getElem_map_nat₂ (f : R → S) (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (x.map f)[i, j] = f (x[i, j]) := getElem_map f x _

end Nat

/-- The image of `x` in `SmallTensor ℝ s`, componentwise. `protected`, so that `toReal` inside this
namespace stays the scalar map. -/
protected noncomputable def toReal [ToReal R] (x : SmallTensor R s) : SmallTensor ℝ s :=
  x.map ToReal.toReal

section ToRealLaws

variable [ToReal R]

@[simp] theorem getElem_toReal (x : SmallTensor R s) (i : FinHTuple s) :
    x.toReal[i] = toReal x[i] := getElem_map _ x _

section Nat

variable {m n : Nat}

@[simp] theorem getElem_toReal_nat (x : SmallTensor R h(n)) (i : ℕ) (hi : i < n) :
    x.toReal[i] = toReal x[i] := getElem_toReal x _

@[simp] theorem getElem_toReal_nat₂ (x : SmallTensor R h(m, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.toReal[i, j] = toReal (x[i, j]) := getElem_toReal x _

end Nat

end ToRealLaws

theorem toReal_real (x : SmallTensor ℝ s) : x.toReal = x := by
  ext i
  simp [ToReal.toReal]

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
