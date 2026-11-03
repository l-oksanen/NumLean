module

public import NumLean
public import Mathlib.Basic.Real.Basic
public meta import NumLean

@[expose] public section

/-!
Checks of the packed family (`NumLean/Data/STensor/Exact.lean`) and of `ToReal ℚ`: `det` at `ℚ` of
the Hilbert matrices with exact values, agreement with Mathlib's `Matrix.det`, `toReal_rat`, and the
generic recipe `STensor.packedOps` at `Buffer Float64`.
-/

namespace NumLean.Tests.STensorExact

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor

/-- The Hilbert matrix `1 / (i + j + 1)`. -/
def hilbert {n : Nat} : STensor ℚ h(n, n) := ⊞ i j => 1 / (i.val + j.val + 1 : ℚ)

#guard (hilbert : STensor ℚ h(3, 3)).det == 1 / 2160
#guard (hilbert : STensor ℚ h(5, 5)).det == 1 / 266716800000

example (A : STensor ℚ h(3, 3)) : A.det = (matrixEquiv A).det := det_eq_det A

example (q : ℚ) : toReal q = (q : ℝ) := toReal_rat q

/-- The recipe is generic: the same definition at `Float64` with `Buffer` storage. -/
def detFloat : Float64 :=
  letI := STensor.packedOps (Buffer Float64)
  (⊞ i j => (if i.val == j.val then 2 else 1 : Float64) : STensor Float64 h(2, 2)).det

#guard detFloat == 3

end NumLean.Tests.STensorExact
