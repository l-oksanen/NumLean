module

public import NumLean
public import Mathlib.Basic.Real.Basic
public meta import NumLean

@[expose] public section

/-!
Checks of the packed family (`NumLean/SmallTensor/Internal/Packed.lean`,
`NumLean/SmallTensor/Internal/Scalars/Rat.lean`) and of `ToReal ℚ`: `det` at `ℚ` of
the Hilbert matrices with exact values, agreement with Mathlib's `Matrix.det`, `toReal_rat`, and the
generic recipe `SmallTensor.packedOps` at `Buffer Float64`.
-/

namespace NumLean.Tests.SmallTensorExact

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor

/-- The Hilbert matrix `1 / (i + j + 1)`. -/
def hilbert {n : Nat} : SmallTensor ℚ h(n, n) := ⊞ i j => 1 / (i.val + j.val + 1 : ℚ)

#guard (hilbert : SmallTensor ℚ h(3, 3)).det == 1 / 2160
#guard (hilbert : SmallTensor ℚ h(5, 5)).det == 1 / 266716800000

example (A : SmallTensor ℚ h(3, 3)) : A.det = (matrixEquiv A).det := det_eq_det A

example (q : ℚ) : toReal q = (q : ℝ) := toReal_rat q

/-- The recipe is generic: the same definition at `Float64` with `Buffer` storage. -/
def detFloat : Float64 :=
  letI := SmallTensor.packedOps (Buffer Float64)
  (⊞ i j => (if i.val == j.val then 2 else 1 : Float64) : SmallTensor Float64 h(2, 2)).det

#guard detFloat == 3

/-! ### The bridge to `ℝ` (`NumLean/SmallTensor/MapLemmas.lean`) -/

section Bridge

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  [CommRing R] [CommRing S] (f : R →+* S) {n : Nat}

example (A : SmallTensor R h(n, n)) : f A.det = (A.map f).det := map_det f A
example (A : SmallTensor R h(n, n)) : f A.perm = (A.map f).perm := map_perm f A
example (x y : SmallTensor R h(n)) : f (x.dot y) = (x.map f).dot (y.map f) := map_dot f x y
example (A : SmallTensor R h(n, n + 1)) : (cross A).map f = cross (A.map f) := map_cross f A

end Bridge

example (A : SmallTensor ℚ h(n, n)) : toReal A.det = A.toReal.det := toReal_det A
example (A : SmallTensor ℚ h(n, n)) : toReal A.perm = A.toReal.perm := toReal_perm A
example (x y : SmallTensor ℚ h(n)) : toReal (x.dot y) = x.toReal.dot y.toReal := toReal_dot x y
example (A : SmallTensor ℚ h(n, n + 1)) : (cross A).toReal = cross A.toReal := toReal_cross A

example (x : SmallTensor ℝ h(3)) : x.toReal = x := toReal_real x

example (x : SmallTensor Float64 h(3)) (i : FinHTuple h(3)) : x.toReal[i] = toReal x[i] :=
  getElem_toReal x i

example (x : SmallTensor Float64 h(3)) (i : ℕ) (hi : i < 3) : x.toReal[i] = toReal x[i] := by simp

example (x y : SmallTensor Float64 h(3)) (i : ℕ) (hi : i < 3) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : (x.min y).toReal[i] = min (toReal x[i]) (toReal y[i]) := by
  rw [getElem_toReal_nat _ _ hi]
  exact toReal_getElem_min x y _ hx hy

-- the image of an exact `ℚ` tensor has the casts as components
example (A : SmallTensor ℚ h(2, 2)) : A.toReal[1, 0] = ((A[1, 0] : ℚ) : ℝ) := by simp

/-! ### `IEEEBinary.toRat` -/

section ToRat

open IEEEBinary

#guard toRat (Float.ofBits 0x3FE0000000000000) == 1 / 2
#guard toRat (Float.ofBits 0xBFF4000000000000) == -5 / 4
#guard toRat (Float.ofBits 1) == (2 : ℚ) ^ (-1074 : ℤ)
#guard toRat (Float.ofBits 0x7FEFFFFFFFFFFFFF) == ((2 : ℚ) ^ 53 - 1) * (2 : ℚ) ^ 971
#guard toRat (Float.ofBits 0x7FF0000000000000) == 0
#guard toRat (Float.ofBits 0x7FF8000000000000) == 0
#guard toRat (Float.ofBits 0x8000000000000000) == 0
#guard toRat (Float32.ofBits 0x3FC00000) == 3 / 2

example (x : Float64) : ((toRat x : ℚ) : ℝ) = toReal x := cast_toRat x
example (x : Float32) : ((toRat x : ℚ) : ℝ) = toReal x := cast_toRat x

end ToRat

end NumLean.Tests.SmallTensorExact
