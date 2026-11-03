module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of `STensor.perm` (`NumLean/Data/STensor/Perm.lean`): generic code elaborates with only
`Add`, `Mul`, `Zero`, `One`; the laws at a generic `CommRing`, at `ℝ` and at `ℚ` with exact values
against Mathlib's `Matrix.permanent`; and the compiled code at `Float`: straight-line scalar code
at `h(1, 1)` to `h(4, 4)`, with the operation counts of the Laplace expansion of `det` with every
sign `+`, and no `Float.sub`.
-/

namespace NumLean.Tests.STensorPerm

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Generic code and laws -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {n : Nat}

example [Add R] [Mul R] [Zero R] [One R] (A : STensor R h(n, n)) : R := A.perm

example [CommRing R] (A : STensor R h(n, n)) : A.perm = (matrixEquiv A).permanent :=
  perm_eq_permanent A

example [CommRing R] (A : STensor R h(n, n)) :
    A.perm = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A[(i : ℕ), (σ i : ℕ)] := perm_eq_sum_prod A

example [CommRing R] (a : Fin n → Fin n → R) : permFn n a = (Matrix.of a).permanent :=
  permFn_eq_permanent a

example [Add R] [Mul R] [Zero R] [One R] (a : Fin (n + 2) → Fin (n + 2) → R) :
    permFn (n + 2) a = unrolledSum fun j : Fin (n + 2) =>
      a 0 j * permFn (n + 1) (fun i k => a i.succ (j.succAbove k)) := permFn_add_two a

end Generic

example (A : STensor ℝ h(3, 3)) : A.perm = (matrixEquiv A).permanent := perm_real A

/-! ### Values at `ℚ` -/

/-- The Hilbert matrix `1 / (i + j + 1)`. -/
def hilbert {n : Nat} : STensor ℚ h(n, n) := ⊞ i j => 1 / (i.val + j.val + 1 : ℚ)

#guard (hilbert : STensor ℚ h(1, 1)).perm == 1
#guard (hilbert : STensor ℚ h(2, 2)).perm == 7 / 12
#guard (hilbert : STensor ℚ h(3, 3)).perm == 647 / 2160
#guard (hilbert : STensor ℚ h(3, 3)).perm == (matrixEquiv (hilbert : STensor ℚ h(3, 3))).permanent
#guard (hilbert : STensor ℚ h(5, 5)).perm == (matrixEquiv (hilbert : STensor ℚ h(5, 5))).permanent
#guard (hilbert : STensor ℚ h(5, 5)).perm == permFn 5 fun i j => 1 / (i.val + j.val + 1 : ℚ)

/-! ### Compiled code at `Float` -/

@[noinline] def perm11 (A : @& STensor Float h(1, 1)) : Float := A.perm
@[noinline] def perm22 (A : @& STensor Float h(2, 2)) : Float := A.perm
@[noinline] def perm33 (A : @& STensor Float h(3, 3)) : Float := A.perm
@[noinline] def perm44 (A : @& STensor Float h(4, 4)) : Float := A.perm
@[noinline] def perm55 (A : @& STensor Float h(5, 5)) : Float := A.perm

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

run_meta do
  for d in [``perm11, ``perm22, ``perm33, ``perm44] do
    assertIRLacks d ["ctor_", "_lam_", "app ", "pap ", "case", "Nat.", "HTuple"] (family := true)
      (boxed := false)
  -- `(declaration, Float.mul, Float.add)`, no `Float.sub`
  for (d, muls, adds) in [(``perm22, 2, 1), (``perm33, 9, 5), (``perm44, 28, 17)] do
    let m ← countIn d "Float.mul"
    let a ← countIn d "Float.add"
    let s ← countIn d "Float.sub"
    unless m == muls && a == adds && s == 0 do
      throwError "{d}: {m} `Float.mul`, {a} `Float.add` and {s} `Float.sub`, expected {muls}, \
        {adds} and 0:\n{← irOfFamily d (boxed := false)}"

/-! ### Values at `Float` -/

#guard
  let A : STensor Float h(1, 1) := ⊞ _ _ => 3.0
  A.perm == 3.0 && perm11 A == 3.0

#guard
  let A : STensor Float h(2, 2) := ⊞ i j => i.val.toFloat * 2.0 + j.val.toFloat + 1.0
  A.perm == 1.0 * 4.0 + 2.0 * 3.0 && perm22 A == 10.0

#guard
  let A : STensor Float h(3, 3) := ⊞ i j => i.val.toFloat * 3.0 + j.val.toFloat + 1.0
  perm33 A == 1.0 * (5.0 * 9.0 + 6.0 * 8.0) + 2.0 * (4.0 * 9.0 + 6.0 * 7.0) +
    3.0 * (4.0 * 8.0 + 5.0 * 7.0)

-- the all-ones matrix has permanent `n!`
#guard
  let A : STensor Float h(4, 4) := ⊞ _ _ => 1.0
  perm44 A == 24.0

#guard
  let A : STensor Float h(5, 5) := ⊞ _ _ => 1.0
  perm55 A == 120.0 && A.perm == 120.0

end NumLean.Tests.STensorPerm
