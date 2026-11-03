module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of `STensor.cross` and `STensor.cross₃` (`NumLean/Data/STensor/Cross.lean`): generic code
elaborates, the component law and `vecEquiv_cross₃` hold at a generic `CommRing`, exact values at
`ℚ` (the determinant with `w` as the last row), and the compiled code at `Float`: straight-line
scalar code at `h(1, 2)` to `h(3, 4)`. The binary form is 6 multiplications, 3 subtractions and one
constructor, with no `Float.neg`; there is no IR claim at the fallback `h(4, 5)`.
-/

namespace NumLean.Tests.STensorCross

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR
open scoped Matrix

/-! ### Generic code and laws -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {n : Nat}

example [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R] (A : STensor R h(n, n + 1)) :
    STensor R h(n + 1) := A.cross

example [CommRing R] (n : Nat) (a : Fin n → Fin (n + 1) → R) (j : Fin (n + 1)) :
    cofactorFn n a j = (-1) ^ (n + j.val) * ((Matrix.of a).submatrix id j.succAbove).det :=
  cofactorFn_eq n a j

example [CommRing R] (u v : STensor R h(3)) :
    vecEquiv (cross₃ u v) = vecEquiv u ⨯₃ vecEquiv v := vecEquiv_cross₃ u v

example (u v : STensor ℝ h(3)) : vecEquiv (cross₃ u v) = vecEquiv u ⨯₃ vecEquiv v :=
  vecEquiv_cross₃ u v

example [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R] (u v : STensor R h(3)) :
    cross₃ u v = cross (⊞ i j => if i.val = 0 then u[j.val] else v[j.val] : STensor R h(2, 3)) :=
  cross₃_eq_cross u v

example [CommRing R] (A : STensor R h(n, n + 1)) (w : STensor R h(n + 1)) :
    (cross A).dot w = (snocRow A w).det := dot_cross A w

example [CommRing R] (A : STensor R h(n, n + 1)) (i : Fin n) : (cross A).dot (row A i) = 0 :=
  dot_cross_row A i

example (A : STensor ℝ h(3, 4)) (w : STensor ℝ h(4)) :
    (cross A).dot w = (matrixEquiv (snocRow A w)).det := by
  rw [dot_cross, det_real]

example (A : STensor ℝ h(3, 4)) (i : Fin 3) : (cross A).dot (row A i) = 0 := dot_cross_row A i

end Generic

/-! ### Values at `ℚ` -/

#guard
  let u : STensor ℚ h(3) := ⊞ i => if i.val = 0 then 1 else 0
  let v : STensor ℚ h(3) := ⊞ i => if i.val = 1 then 1 else 0
  let c := cross₃ u v
  c[0] == 0 && c[1] == 0 && c[2] == 1

#guard
  let u : STensor ℚ h(3) := ⊞ i => (i.val + 1 : ℚ)
  let v : STensor ℚ h(3) := ⊞ i => (i.val * i.val + 2 : ℚ)
  let c := cross₃ u v
  c[0] == 3 && c[1] == 0 && c[2] == -1 &&
    vecEquiv c == vecEquiv u ⨯₃ vecEquiv v

/-- `dot (cross A) w` is the determinant of `A` with `w` as the last row, and `cross A` is
orthogonal to every row of `A`. -/
def crossChecks {n : Nat} (A : STensor ℚ h(n, n + 1)) (w : STensor ℚ h(n + 1)) : Bool :=
  (A.cross.dot w == (snocRow A w).det) &&
    (List.finRange n).all fun i => A.cross.dot (row A i) == 0

#guard crossChecks (⊞ i j => (i.val + 2 * j.val + 1) / 3 : STensor ℚ h(1, 2))
  (⊞ j => (j.val + 3) / 7)
#guard crossChecks (⊞ i j => (i.val * j.val + 2 * j.val + 1) / 5 : STensor ℚ h(2, 3))
  (⊞ j => (j.val * j.val + 3) / 4)
#guard crossChecks
  (⊞ i j => (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0)
    / 6 : STensor ℚ h(3, 4)) (⊞ j => (j.val + 5) / 9)
#guard crossChecks
  (⊞ i j => (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0)
    / 11 : STensor ℚ h(4, 5)) (⊞ j => (j.val * j.val + 5) / 13)

/-! ### Compiled code at `Float` -/

@[noinline] def cross12 (A : @& STensor Float h(1, 2)) : STensor Float h(2) := A.cross
@[noinline] def cross23 (A : @& STensor Float h(2, 3)) : STensor Float h(3) := A.cross
@[noinline] def cross34 (A : @& STensor Float h(3, 4)) : STensor Float h(4) := A.cross
@[noinline] def crossBinary (u v : @& STensor Float h(3)) : STensor Float h(3) := cross₃ u v

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

/-- `(Float.mul, Float.add, Float.sub, Float.neg, ctor_)` in the IR of the family of `decl`. -/
meta def counts (decl : Lean.Name) : Lean.CoreM (Nat × Nat × Nat × Nat × Nat) := do
  return (← countIn decl "Float.mul", ← countIn decl "Float.add", ← countIn decl "Float.sub",
    ← countIn decl "Float.neg", ← countIn decl "ctor_")

run_meta do
  for d in [``cross12, ``cross23, ``cross34, ``crossBinary] do
    assertIRLacks d ["_lam_", "app ", "pap ", "case", "Nat.", "HTuple", "box"] (family := true)
      (boxed := false)
  for (d, expected) in [(``crossBinary, (6, 0, 3, 0, 1)), (``cross23, (6, 0, 3, 0, 1)),
      (``cross34, (24, 4, 12, 0, 1))] do
    let c ← counts d
    unless c == expected do
      throwError "{d}: (mul, add, sub, neg, ctor_) = {c}, expected {expected}:\n\
        {← irOfFamily d (boxed := false)}"
  let c ← counts ``cross12
  unless c.2.2.2.1 == 1 && c.2.2.2.2 == 1 do
    throwError "cross12: not one `Float.neg` and one `ctor_`:\n\
      {← irOfFamily ``cross12 (boxed := false)}"

/-! ### Values at `Float` -/

#guard
  let u : STensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let v : STensor Float h(3) := ⊞ i => (i.val * i.val).toFloat + 2.0
  let c := crossBinary u v
  c[0] == 3.0 && c[1] == 0.0 && c[2] == -1.0

#guard
  let A : STensor Float h(2, 3) := ⊞ i j => i.val.toFloat * 3.0 + j.val.toFloat + 1.0
  let c := cross23 A
  let u : STensor Float h(3) := ⊞ j => A[0, j.val]
  let v : STensor Float h(3) := ⊞ j => A[1, j.val]
  let d := crossBinary u v
  c[0] == d[0] && c[1] == d[1] && c[2] == d[2]

end NumLean.Tests.STensorCross
