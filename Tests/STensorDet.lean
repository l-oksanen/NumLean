module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of `STensor.det` and `STensor.inv` (`NumLean/Data/STensor/Det.lean`): generic code
elaborates for every `n` with only `[STensorOps R Rs]` and the scalar classes `det` uses,
`det_eq_det` applies at a generic `CommRing`, at `ℝ` and at a local family of `ℚ` with concrete
values, values at `Float` at the unrolled sizes `h(1, 1)` to `h(4, 4)` and at the fallback
`h(5, 5)`, and the compiled code at `Float`: straight-line scalar code, with operation counts no
worse than the hand-written closed forms `det2Closed`/`det3Closed`/`inv2Closed`/`inv3Closed`
(hand-written `det2`/`det3`/`inv2`/`inv3`); `inv` has the same checks, with `A.matMul A.inv` close to
the identity. The wrappers take their matrix borrowed (`@&`), as in `STensorLinAlg.lean`.
-/

namespace NumLean.Tests.STensorDet

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Generic code and laws -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {n : Nat}

example [Add R] [Sub R] [Mul R] [Zero R] [One R] (A : STensor R h(n, n)) : R := A.det

example [CommRing R] (A : STensor R h(n, n)) : A.det = (matrixEquiv A).det := det_eq_det A

example [CommRing R] (a : Fin n → Fin n → R) : detFn n a = (Matrix.of a).det := detFn_eq_det a

example (A : STensor ℝ h(3, 3)) : A.det = (matrixEquiv A).det := det_eq_det A

example [Field R] (A : STensor R h(n, n)) : matrixEquiv A.inv = (matrixEquiv A)⁻¹ := matrixEquiv_inv A

example [Field R] (A : STensor R h(n, n)) (h : A.det ≠ 0) : matrixEquiv (A.matMul A.inv) = 1 :=
  matrixEquiv_matMul_inv A h

example (A : STensor ℝ h(3, 3)) (h : A.det ≠ 0) : matrixEquiv (A.inv.matMul A) = 1 :=
  matrixEquiv_inv_matMul A h

end Generic

/-- The function model of `ℚ`, for computable checks. -/
local instance : STensorOps ℚ (fun s => FinHTuple s → ℚ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

example (A : STensor ℚ h(2, 2)) : A.det = (matrixEquiv A).det := det_eq_det A

example (A : STensor ℚ h(2, 2)) :
    A.det = A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0] := by
  rw [det_eq_det, Matrix.det_fin_two]
  simp

-- concrete values at `ℚ`, against Mathlib's `Matrix.det`
#guard
  let A : STensor ℚ h(5, 5) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  A.det == 215747 && A.det == (matrixEquiv A).det

#guard
  let A : STensor ℚ h(3, 3) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  A.det == 1230 && A.det == (matrixEquiv A).det

example (A : STensor ℚ h(3, 3)) : matrixEquiv A.inv = (matrixEquiv A)⁻¹ := matrixEquiv_inv A

example (A : STensor ℚ h(2, 2)) (h : A.det ≠ 0) : matrixEquiv (A.inv.matMul A) = 1 :=
  matrixEquiv_inv_matMul A h

/-- `C` is the identity, entry by entry. -/
def isIdQ {n : Nat} (C : STensor ℚ h(n, n)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => C[i, j] == if i = j then 1 else 0

#guard
  let A : STensor ℚ h(2, 2) := ⊞ i j => (i.val * 2 + j.val + 1 : ℚ)
  A.inv[0, 0] == -2 && A.inv[0, 1] == 1 && A.inv[1, 0] == 3 / 2 && A.inv[1, 1] == -1 / 2 &&
    isIdQ (A.matMul A.inv) && isIdQ (A.inv.matMul A)

#guard
  let A : STensor ℚ h(3, 3) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  isIdQ (A.matMul A.inv) && isIdQ (A.inv.matMul A)

#guard
  let A : STensor ℚ h(5, 5) := ⊞ i j =>
    (i.val * i.val + 3 * j.val + i.val * j.val * j.val + if i.val == j.val then 7 else 0 : ℚ)
  isIdQ (A.matMul A.inv) && isIdQ (A.inv.matMul A)

-- a singular matrix: `inv` is `0`, like `A⁻¹`
#guard
  let A : STensor ℚ h(2, 2) := ⊞ i j => (i.val + j.val : ℚ)
  let B : STensor ℚ h(2, 2) := ⊞ i j => (if i.val == 0 then 1 else 2 : ℚ) * (j.val + 1 : ℚ)
  A.det == -1 && B.det == 0 && B.inv[0, 0] == 0 && B.inv[1, 1] == 0 && B.inv[0, 1] == 0

/-! ### Compiled code at `Float` -/

@[noinline] def det11 (A : @& STensor Float h(1, 1)) : Float := A.det
@[noinline] def det22 (A : @& STensor Float h(2, 2)) : Float := A.det
@[noinline] def det33 (A : @& STensor Float h(3, 3)) : Float := A.det
@[noinline] def det44 (A : @& STensor Float h(4, 4)) : Float := A.det
@[noinline] def det55 (A : @& STensor Float h(5, 5)) : Float := A.det

/-- A hand-written `det2`, the comparison for `det22`. -/
@[noinline] def det2Closed (A : @& STensor Float h(2, 2)) : Float :=
  A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0]

/-- A hand-written `det3`, the comparison for `det33`. -/
@[noinline] def det3Closed (A : @& STensor Float h(3, 3)) : Float :=
  A[0, 0] * (A[1, 1] * A[2, 2] - A[1, 2] * A[2, 1]) -
    A[0, 1] * (A[1, 0] * A[2, 2] - A[1, 2] * A[2, 0]) +
    A[0, 2] * (A[1, 0] * A[2, 1] - A[1, 1] * A[2, 0])

@[noinline] def inv11 (A : @& STensor Float h(1, 1)) : STensor Float h(1, 1) := A.inv
@[noinline] def inv22 (A : @& STensor Float h(2, 2)) : STensor Float h(2, 2) := A.inv
@[noinline] def inv33 (A : @& STensor Float h(3, 3)) : STensor Float h(3, 3) := A.inv
@[noinline] def inv44 (A : @& STensor Float h(4, 4)) : STensor Float h(4, 4) := A.inv
@[noinline] def inv55 (A : @& STensor Float h(5, 5)) : STensor Float h(5, 5) := A.inv

/-- A hand-written `inv2`, the comparison for `inv22`. -/
@[noinline] def inv2Closed (A : @& STensor Float h(2, 2)) : STensor Float h(2, 2) :=
  let r := 1 / (A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0])
  let c00 := A[1, 1]
  let c01 := -A[0, 1]
  let c10 := -A[1, 0]
  let c11 := A[0, 0]
  ⊞ i j => match i.val, j.val with
    | 0, 0 => c00 * r
    | 0, _ => c01 * r
    | 1, 0 => c10 * r
    | _, _ => c11 * r

/-- A hand-written `inv3`, the comparison for `inv33`. -/
@[noinline] def inv3Closed (A : @& STensor Float h(3, 3)) : STensor Float h(3, 3) :=
  let r := 1 / (A[0, 0] * (A[1, 1] * A[2, 2] - A[1, 2] * A[2, 1]) -
    A[0, 1] * (A[1, 0] * A[2, 2] - A[1, 2] * A[2, 0]) +
    A[0, 2] * (A[1, 0] * A[2, 1] - A[1, 1] * A[2, 0]))
  let c00 := A[1, 1] * A[2, 2] - A[1, 2] * A[2, 1]
  let c01 := A[0, 2] * A[2, 1] - A[0, 1] * A[2, 2]
  let c02 := A[0, 1] * A[1, 2] - A[0, 2] * A[1, 1]
  let c10 := A[1, 2] * A[2, 0] - A[1, 0] * A[2, 2]
  let c11 := A[0, 0] * A[2, 2] - A[0, 2] * A[2, 0]
  let c12 := A[0, 2] * A[1, 0] - A[0, 0] * A[1, 2]
  let c20 := A[1, 0] * A[2, 1] - A[1, 1] * A[2, 0]
  let c21 := A[0, 1] * A[2, 0] - A[0, 0] * A[2, 1]
  let c22 := A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0]
  ⊞ i j => match i.val, j.val with
    | 0, 0 => c00 * r
    | 0, 1 => c01 * r
    | 0, _ => c02 * r
    | 1, 0 => c10 * r
    | 1, 1 => c11 * r
    | 1, _ => c12 * r
    | _, 0 => c20 * r
    | _, 1 => c21 * r
    | _, _ => c22 * r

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

/-- `(Float.div, Float.mul + Float.add + Float.sub + Float.neg + Float.div)` in the IR of the family
of `decl`. -/
meta def invCounts (decl : Lean.Name) : Lean.CoreM (Nat × Nat) := do
  let mut total := 0
  for op in ["Float.mul", "Float.add", "Float.sub", "Float.neg", "Float.div"] do
    total := total + (← countIn decl op)
  return (← countIn decl "Float.div", total)

run_meta do
  for d in [``inv11, ``inv22, ``inv33, ``inv44] do
    assertIRLacks d ["_lam_", "app ", "pap ", "case", "Nat.", "HTuple"] (family := true)
      (boxed := false)
  -- `h(1, 1)` is unboxed: no constructor, `1 / A₀₀`
  unless (← countIn ``inv11 "ctor_") == 0 && (← invCounts ``inv11) == (1, 1) do
    throwError "inv11: not one `Float.div` and nothing else:
{← irOfFamily ``inv11 (boxed := false)}"
  for d in [``inv22, ``inv33, ``inv44, ``inv2Closed, ``inv3Closed] do
    unless (← countIn d "ctor_") == 1 do
      throwError "{d}: not exactly one `ctor_`:
{← irOfFamily d (boxed := false)}"
  -- `(declaration, its closed form, total of the declaration, total of the closed form)`
  for (d, closed, total, totalClosed) in [(``inv22, ``inv2Closed, 9, 10),
      (``inv33, ``inv3Closed, 43, 43)] do
    let (dv, t) ← invCounts d
    let (dvc, tc) ← invCounts closed
    unless dvc == 1 && tc == totalClosed do
      throwError "{closed}: {dvc} `Float.div` and {tc} operations, expected 1 and {totalClosed}"
    unless dv == 1 && t == total && t ≤ tc do
      throwError "{d}: {dv} `Float.div` and {t} operations, expected 1 and {total} \
        (≤ {tc} of {closed}):\n{← irOfFamily d (boxed := false)}"
  -- the breakdown: one `Float.neg` (`-r`), and at `h(3, 3)` 30 `Float.mul`,
  -- 11 `Float.add`/`Float.sub`
  unless (← countIn ``inv22 "Float.neg") == 1 && (← countIn ``inv33 "Float.neg") == 1 &&
      (← countIn ``inv33 "Float.mul") == 30 && (← opCounts ``inv33).2 == 11 do
    throwError "inv33: unexpected breakdown:\n{← irOfFamily ``inv33 (boxed := false)}"

/-! ### Values at `Float` -/

/-- `C` is the identity up to `1e-12` in every entry. -/
def closeToId {n : Nat} (C : STensor Float h(n, n)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (C[i, j] - if i = j then 1.0 else 0.0).abs < 1e-12

/-- The test matrix of size `n`: diagonally dominant, not symmetric. -/
def testMatrix (n : Nat) : STensor Float h(n, n) :=
  ⊞ i j => (i.val * i.val + 3 * j.val + i.val * j.val * j.val).toFloat / 10.0 +
    if i.val == j.val then 7.0 else 0.0

#guard (inv11 (testMatrix 1))[0, 0] == 1.0 / 7.0 &&
  closeToId ((testMatrix 1).matMul (inv11 (testMatrix 1)))
#guard closeToId ((testMatrix 2).matMul (inv22 (testMatrix 2))) &&
  closeToId ((inv22 (testMatrix 2)).matMul (testMatrix 2))
#guard closeToId ((testMatrix 3).matMul (inv33 (testMatrix 3))) &&
  closeToId ((inv33 (testMatrix 3)).matMul (testMatrix 3))
#guard closeToId ((testMatrix 4).matMul (inv44 (testMatrix 4))) &&
  closeToId ((inv44 (testMatrix 4)).matMul (testMatrix 4))
#guard closeToId ((testMatrix 5).matMul (inv55 (testMatrix 5))) &&
  closeToId ((inv55 (testMatrix 5)).matMul (testMatrix 5))
#guard closeToId ((testMatrix 5).matMul (testMatrix 5).inv)

-- exact values, and the same as the closed forms
#guard
  let A : STensor Float h(2, 2) := ⊞ i j => i.val.toFloat * 2.0 + j.val.toFloat + 1.0
  let B := inv22 A
  let C := inv2Closed A
  B[0, 0] == -2.0 && B[0, 1] == 1.0 && B[1, 0] == 1.5 && B[1, 1] == -0.5 &&
    (List.finRange 2).all fun i => (List.finRange 2).all fun j => B[i, j] == C[i, j]

#guard
  let A := testMatrix 3
  let B := inv33 A
  let C := inv3Closed A
  (List.finRange 3).all fun i => (List.finRange 3).all fun j => B[i, j] == C[i, j]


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
