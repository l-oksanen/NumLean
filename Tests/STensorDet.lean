module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of `STensor.det` (`NumLean/Data/STensor/Det.lean`): generic code elaborates for every `n`
with only `[STensorOps R Rs]` and the scalar classes `det` uses, `det_eq_det` applies at a generic
`CommRing`, at `ℝ` and at a local family of `ℚ` with concrete values, values at `Float` at the
unrolled sizes `h(1, 1)` to `h(4, 4)` and at the fallback `h(5, 5)`, and the compiled code at
`Float`: straight-line scalar code, with operation counts no worse than the hand-written closed
forms `det2Closed`/`det3Closed` (PR #11's `det2`/`det3`). The wrappers take their matrix borrowed
(`@&`), as in `STensorLinAlg.lean`.
-/

namespace NumLean.Tests.STensorDet

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Generic code and laws -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {n : Nat}

example [Add R] [Sub R] [Mul R] [Zero R] [One R] (A : STensor R h(n, n)) : R := A.det

example [CommRing R] (A : STensor R h(n, n)) : A.det = A.toMatrix.det := det_eq_det A

example [CommRing R] (a : Fin n → Fin n → R) : detFn n a = (Matrix.of a).det := detFn_eq_det a

example (A : STensor ℝ h(3, 3)) : A.det = A.toMatrix.det := det_eq_det A

end Generic

/-- The function model of `ℚ`, for computable checks. -/
local instance : STensorOps ℚ (fun s => FinHTuple s → ℚ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

example (A : STensor ℚ h(2, 2)) : A.det = A.toMatrix.det := det_eq_det A

example (A : STensor ℚ h(2, 2)) :
    A.det = A.get (ix2 0 0) * A.get (ix2 1 1) - A.get (ix2 0 1) * A.get (ix2 1 0) := by
  rw [det_eq_det, Matrix.det_fin_two]
  simp

-- concrete values at `ℚ`, against Mathlib's `Matrix.det`
#guard
  let A : STensor ℚ h(5, 5) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  A.det == 215747 && A.det == A.toMatrix.det

#guard
  let A : STensor ℚ h(3, 3) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  A.det == 1230 && A.det == A.toMatrix.det

/-! ### Compiled code at `Float` -/

@[noinline] def det11 (A : @& STensor Float h(1, 1)) : Float := A.det
@[noinline] def det22 (A : @& STensor Float h(2, 2)) : Float := A.det
@[noinline] def det33 (A : @& STensor Float h(3, 3)) : Float := A.det
@[noinline] def det44 (A : @& STensor Float h(4, 4)) : Float := A.det
@[noinline] def det55 (A : @& STensor Float h(5, 5)) : Float := A.det

/-- PR #11's hand-written `det2`, the comparison for `det22`. -/
@[noinline] def det2Closed (A : @& STensor Float h(2, 2)) : Float :=
  A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0]

/-- PR #11's hand-written `det3`, the comparison for `det33`. -/
@[noinline] def det3Closed (A : @& STensor Float h(3, 3)) : Float :=
  A[0, 0] * (A[1, 1] * A[2, 2] - A[1, 2] * A[2, 1]) -
    A[0, 1] * (A[1, 0] * A[2, 2] - A[1, 2] * A[2, 0]) +
    A[0, 2] * (A[1, 0] * A[2, 1] - A[1, 1] * A[2, 0])

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

/-- `(Float.mul, Float.add + Float.sub)` in the IR of the family of `decl`. -/
meta def opCounts (decl : Lean.Name) : Lean.CoreM (Nat × Nat) := do
  return (← countIn decl "Float.mul", (← countIn decl "Float.add") + (← countIn decl "Float.sub"))

run_meta do
  for d in [``det11, ``det22, ``det33, ``det44, ``det2Closed, ``det3Closed] do
    assertIRLacks d ["ctor_", "_lam_", "app ", "pap ", "case", "Nat.", "HTuple"] (family := true)
      (boxed := false)
  -- `(declaration, its closed form, Float.mul, Float.add + Float.sub)`
  for (d, closed, muls, addSubs) in [(``det22, ``det2Closed, 2, 1), (``det33, ``det3Closed, 9, 5)]
  do
    let (m, a) ← opCounts d
    let (mc, ac) ← opCounts closed
    unless (mc, ac) == (muls, addSubs) do
      throwError "{closed}: {mc} `Float.mul` and {ac} `Float.add`/`Float.sub`, expected \
        {muls} and {addSubs}"
    unless m ≤ mc && a ≤ ac do
      throwError "{d}: {m} `Float.mul` and {a} `Float.add`/`Float.sub`, more than {closed} \
        ({mc} and {ac}):\n{← irOfFamily d (boxed := false)}"
  unless (← opCounts ``det22) == (2, 1) && (← countIn ``det22 "Float.sub") == 1 do
    throwError "det22: not 2 `Float.mul` and 1 `Float.sub`:\n{← irOfFamily ``det22 (boxed := false)}"
  unless (← opCounts ``det33) == (9, 5) do
    throwError "det33: not 9 `Float.mul` and 5 `Float.add`/`Float.sub`:\n\
      {← irOfFamily ``det33 (boxed := false)}"

/-! ### Values at `Float` -/

-- unrolled sizes
#guard
  let A : STensor Float h(1, 1) := ⊞ _ _ => 3.0
  A.det == 3.0 && det11 A == 3.0

#guard
  let A : STensor Float h(2, 2) := ⊞ i j => i.val.toFloat * 2.0 + j.val.toFloat + 1.0
  A.det == -2.0 && det22 A == -2.0 && det2Closed A == -2.0

#guard
  let A : STensor Float h(3, 3) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0).toFloat
  let I : STensor Float h(3, 3) := ⊞ i j => if i.val == j.val then 1.0 else 0.0
  A.det == 1230.0 && det33 A == 1230.0 && det3Closed A == 1230.0 && det33 I == 1.0

-- the tridiagonal matrix `2, -1` has determinant `n + 1`
#guard
  let A : STensor Float h(4, 4) := ⊞ i j =>
    if i.val == j.val then 2.0 else if i.val + 1 == j.val || j.val + 1 == i.val then -1.0 else 0.0
  A.det == 5.0 && det44 A == 5.0

#guard
  let A : STensor Float h(4, 4) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0).toFloat
  det44 A == 17409.0

-- the fallback, `h(5, 5)`
#guard
  let A : STensor Float h(5, 5) := ⊞ i j =>
    if i.val == j.val then 2.0 else if i.val + 1 == j.val || j.val + 1 == i.val then -1.0 else 0.0
  A.det == 6.0 && det55 A == 6.0

#guard
  let A : STensor Float h(5, 5) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0).toFloat
  det55 A == 215747.0

end NumLean.Tests.STensorDet
