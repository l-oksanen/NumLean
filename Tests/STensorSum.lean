module

public import NumLean
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

namespace NumLean.Tests.STensorSum

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! `STensor.unrolledSum` and `STensor.unrolledAltSum` (`NumLean/Data/STensor/Sum.lean`): values at
`Float` for `n = 0, 1, 3, 16, 20` (the unrolled and the looped cases), the laws at `ℝ` and `ℤ`,
and the compiled code of dot-product-like sums at `h(2)` and `h(3)`: exactly `n - 1` additions (resp.
the alternating subtractions and additions), `n` multiplications, no closure, loop or `Nat`
arithmetic. -/

/-! ### Values at `Float` -/

/-- The terms `1, 2, …, n`. -/
def term (n : Nat) (i : Fin n) : Float := i.val.toFloat + 1.0

#guard unrolledSum (term 0) == 0.0
#guard unrolledSum (term 1) == 1.0
#guard unrolledSum (term 3) == 6.0
#guard unrolledSum (term 16) == 136.0
#guard unrolledSum (term 17) == 153.0
#guard unrolledSum (term 20) == 210.0

#guard unrolledAltSum (term 0) == 0.0
#guard unrolledAltSum (term 1) == 1.0
#guard unrolledAltSum (term 2) == -1.0
#guard unrolledAltSum (term 3) == 2.0   -- 1 - 2 + 3
#guard unrolledAltSum (term 16) == -8.0
#guard unrolledAltSum (term 17) == 9.0
#guard unrolledAltSum (term 20) == -10.0

-- the evaluation order is left-associated: `(1e16 + 1) + 1 = 1e16`, `1e16 + (1 + 1) ≠ 1e16`
#guard unrolledSum (fun i : Fin 3 => if i.val == 0 then 1e16 else 1.0) == 1e16
#guard unrolledAltSum (fun i : Fin 3 => if i.val == 0 then 1e16 else 1.0) == 1e16 - 1.0 + 1.0
#guard unrolledSum (fun i : Fin 20 => if i.val == 0 then 1e16 else 1.0) == 1e16

-- the function can be a component read
#guard
  let x : STensor Float h(5) := ⊞ i => i.val.toFloat
  unrolledSum (fun i : Fin 5 => x[ix1 i] * x[ix1 i]) == 30.0

/-! ### Laws -/

example (f : Fin 3 → ℤ) : unrolledSum f = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

example (f : Fin 3 → ℤ) : unrolledAltSum f = f 0 - f 1 + f 2 := by
  simp [Fin.sum_univ_succ]; ring

example (n : Nat) (f : Fin n → ℝ) : unrolledSum f = ∑ i, f i := unrolledSum_eq_sum f

example (n : Nat) (f : Fin n → ℝ) : unrolledAltSum f = ∑ i : Fin n, (-1) ^ (i : ℕ) * f i :=
  unrolledAltSum_eq_sum f

example (x y : Fin 25 → ℤ) : unrolledSum (fun i => x i * y i) = ∑ i, x i * y i := by simp

example (n : Nat) (f : Fin n → ℤ) :
    unrolledAltSum f = ∑ i : Fin n, (-1) ^ (i : ℕ) * f i := by simp

/-! ### Compiled code at `Float` -/

@[noinline] def dot2 (x y : STensor Float h(2)) : Float :=
  unrolledSum fun (i : Fin 2) => x[i] * y[i]
@[noinline] def dot3 (x y : STensor Float h(3)) : Float :=
  unrolledSum fun (i : Fin 3) => x[i] * y[i]
@[noinline] def alt2 (x : STensor Float h(2)) : Float := unrolledAltSum fun (i : Fin 2) => x[i]
@[noinline] def alt3 (x : STensor Float h(3)) : Float := unrolledAltSum fun (i : Fin 3) => x[i]
@[noinline] def altDot2 (x y : STensor Float h(2)) : Float :=
  unrolledAltSum fun (i : Fin 2) => x[i] * y[i]
@[noinline] def altDot3 (x y : STensor Float h(3)) : Float :=
  unrolledAltSum fun (i : Fin 3) => x[i] * y[i]

/-- The number of occurrences of `needle` in the IR of the family of `decl`. -/
meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

run_meta do
  -- `(declaration, additions, subtractions, multiplications)`
  for (d, adds, subs, muls) in [(``dot2, 1, 0, 2), (``dot3, 2, 0, 3), (``alt2, 0, 1, 0),
      (``alt3, 1, 1, 0), (``altDot2, 0, 1, 2), (``altDot3, 1, 1, 3)] do
    for (op, n) in [("Float.add", adds), ("Float.sub", subs), ("Float.mul", muls)] do
      let c ← countIn d op
      unless c == n do
        throwError "{d}: {c} occurrences of `{op}`, expected {n}:\n\
          {← irOfFamily d (boxed := false)}"
    assertIRLacks d ["_lam_", "app ", "pap ", "Fin.foldl", "Nat.", "case"] (family := true)
      (boxed := false)

-- the values
#guard
  let x : STensor Float h(3) := ⊞ i => i.val.toFloat + 1.0
  let y : STensor Float h(3) := ⊞ i => 2.0 * (i.val.toFloat + 1.0)
  dot3 x y == 28.0 && altDot3 x y == 12.0 && alt3 x == 2.0 &&
    alt2 (⊞ i => i.val.toFloat + 1.0) == -1.0

end NumLean.Tests.STensorSum
