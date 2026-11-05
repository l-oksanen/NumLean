module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

@[expose] public section

namespace NumLean.Tests.STensorNotation

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.CodegenCheck

/-! The `⊞` builder at an expected `STensor R s` (`NumLean/Data/STensor/Notation.lean`): what it
builds, that the `Tensor` builder is unchanged, how it prints, and its compiled code. -/

/-! ### `⊞` at an expected `STensor` -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

/-- One binder over `FinHTuple s` at a generic shape. -/
example (f : FinHTuple s → R) : STensor R s := ⊞ i => f i

example (f : FinHTuple s → R) (i : FinHTuple s) : (⊞ i => f i : STensor R s)[i] = f i := by simp

/-- `acc + ⊞ k => f k`: the builder waits for `binop%` to give it the type of `acc`. -/
example [Add R] (acc : STensor R s) (f : FinHTuple s → R) : STensor R s := acc + ⊞ k => f k

example [Add R] (acc : STensor R s) (f : FinHTuple s → R) (i : FinHTuple s) :
    (acc + ⊞ k => f k)[i] = acc[i] + f i := by simp

/-- `Fin` binders at `h(n)` and `h(m, n)`, one binder over `FinHTuple` at `h(m, n)`. -/
example {n : Nat} (f : Fin n → R) (i : Fin n) : (⊞ i => f i : STensor R h(n))[i] = f i := by simp

example {m n : Nat} (A : STensor R h(m, n)) (i : Fin m) (j : Fin n) :
    (⊞ i j => A[i, j] : STensor R h(m, n))[i, j] = A[i, j] := by simp

example {m n : Nat} (A : STensor R h(m, n)) (ij : FinHTuple h(m, n)) :
    (⊞ ij => A[ij] : STensor R h(m, n))[ij] = A[ij] := by simp

/-- A body that does not depend on the binders is `const`. -/
example (c : R) : (⊞ _ => c : STensor R s) = STensor.const c := rfl

end Generic

/-! ### At `Float` -/

def f3 (i : Fin 3) : Float := (i.val * i.val).toFloat

def v3 : STensor Float h(3) := ⊞ i => f3 i
def A33 : STensor Float h(3, 3) := ⊞ i j => (10 * i.val + j.val).toFloat
def B33 : STensor Float h(3, 3) := ⊞ i j => A33[i, j]
def acc3 : STensor Float h(3) := v3 + ⊞ k => (k.val + 1).toFloat
def acc3G : STensor Float h(3) := v3 + ⊞ (k : FinHTuple h(3)) => v3[k]
def c22 : STensor Float h(2, 2) := ⊞ _ _ => 7.0
def P55 : STensor Float h(5, 5) := ⊞ i j => (10 * i.val + j.val).toFloat

example : STensor Float h(3) := v3
example : STensor Float h(3, 3) := B33

#guard v3[0] == 0.0 && v3[1] == 1.0 && v3[2] == 4.0
#guard (List.finRange 3).all fun i => (List.finRange 3).all fun j =>
  B33[i, j] == (10 * i.val + j.val).toFloat
#guard acc3[0] == 1.0 && acc3[1] == 3.0 && acc3[2] == 7.0
#guard acc3G[2] == 8.0
#guard c22[1, 0] == 7.0
#guard P55[4, 3] == 43.0

/-! ### `⊞` still builds a `Tensor` elsewhere -/

/-- info: ⊞ i => (↑i).toFloat : Float^[3] -/
#guard_msgs in
#check ⊞ (i : Fin 3) => (i.val.toFloat : Float)

/-- info: ⊞ i => (↑i).toFloat : Float^[3] -/
#guard_msgs in
#check (⊞ i => (i.val.toFloat : Float) : Float^[3])

/-- info: ⊞ i j => (↑i).toFloat + (↑j).toFloat : Float^[2, 3] -/
#guard_msgs in
#check (⊞ i j => (i.val.toFloat + j.val.toFloat : Float) : Float^[2, 3])

example (acc : Float^[3]) : Float^[3] := acc + ⊞ k => (k.val.toFloat : Float)

/-! ### Printing -/

/-- info: ⊞ i => f3 i : STensor Float (h(3)) -/
#guard_msgs in
#check (⊞ i => f3 i : STensor Float h(3))

/-- info: ⊞ i j => (10 * ↑i + ↑j).toFloat : STensor Float (h(3, 3)) -/
#guard_msgs in
#check (⊞ i j => (10 * i.val + j.val).toFloat : STensor Float h(3, 3))

/-- info: ⊞ ij => B33.get ij : STensor Float (h(3, 3)) -/
#guard_msgs in
#check (⊞ ij => B33.get ij : STensor Float h(3, 3))

/-! ### Compiled code -/

/-- `⊞ i j => a * x[i, j]` at `h(3, 3)`: one constructor, no closure. -/
def scaleNot33 (a : Float) (x : STensor Float h(3, 3)) : STensor Float h(3, 3) :=
  ⊞ i j => a * x[i, j]

/-- `acc + ⊞ k => a * x[k]` at `h(3)`: straight-line. -/
def axpyNot3 (acc x : STensor Float h(3)) (a : Float) : STensor Float h(3) :=
  acc + ⊞ k => a * x[k]

open Lean in
run_meta do
  let count (s needle : String) := (s.splitOn needle).length - 1
  let ir ← irOfFamily ``scaleNot33 (boxed := false)
  unless count ir "ctor_" == 1 && count ir "Float.mul" == 9 do
    throwError "scaleNot33: not one constructor of 9 products:\n{ir}"
  assertIRLacks ``scaleNot33 ["_lam_", "app ", "pap ", "HTuple.", "Nat."] (family := true)
    (boxed := false)
  -- straight-line: the 3 products and 3 sums inline, at most one constructor (the result, built
  -- in place of `acc` when it is not shared), no closure, no call into `HTuple`, no `Nat`
  -- arithmetic
  let ir ← irOfFamily ``axpyNot3 (boxed := false)
  unless count ir "ctor_" ≤ 1 && count ir "Float.mul" == 3 && count ir "Float.add" == 3 do
    throwError "axpyNot3: not straight-line:\n{ir}"
  assertIRLacks ``axpyNot3 ["_lam_", "app ", "pap ", "HTuple.", "Nat."]
    (family := true) (boxed := false)

end NumLean.Tests.STensorNotation
