module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import NumLean
public meta import Tests.STensorIR

@[expose] public section

/-!
Checks of the elementwise `STensor.min`, `max` and `abs` (`NumLean/Data/STensor/Elementwise.lean`):
the component laws and the float facts at `Float64`, `Float32` and `ℝ`, values including a NaN
input (NaN-propagating, whichever operand is NaN), and the compiled code at `Float64`:
straight-line scalar code.
-/

namespace NumLean.Tests.STensorElementwise

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Laws -/

section Laws

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [ROps R]

example (x y : STensor R h(3)) (i : ℕ) (hi : i < 3) : (x.min y)[i] = ROps.min x[i] y[i] := by simp
example (x y : STensor R h(2, 2)) (i j : ℕ) (hi : i < 2) (hj : j < 2) :
    (x.max y)[i, j] = ROps.max (x[i, j]) (y[i, j]) := by simp [hi, hj]
example (x : STensor R h(2, 2)) (i j : ℕ) (hi : i < 2) (hj : j < 2) :
    x.abs[i, j] = ROps.abs (x[i, j]) := by simp [hi, hj]

end Laws

section Rounding

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [ROps R] [ToReal R]
  [LawfulRoundingROps R] {r : Rank} {s : Shape r}

example (x y : STensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i]) (hy : ROps.IsFinite y[i]) :
    toReal (x.min y)[i] = min (toReal x[i]) (toReal y[i]) ∧ ROps.IsFinite (x.min y)[i] :=
  ⟨toReal_getElem_min x y i hx hy, isFinite_getElem_min x y i hx hy⟩

example (x y : STensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i]) (hy : ROps.IsFinite y[i]) :
    toReal (x.max y)[i] = max (toReal x[i]) (toReal y[i]) ∧ ROps.IsFinite (x.max y)[i] :=
  ⟨toReal_getElem_max x y i hx hy, isFinite_getElem_max x y i hx hy⟩

example (x : STensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i]) :
    toReal x.abs[i] = |toReal x[i]| ∧ (ROps.IsFinite x.abs[i] ↔ ROps.IsFinite x[i]) :=
  ⟨toReal_getElem_abs x i hx, isFinite_getElem_abs x i⟩

end Rounding

-- the instances exist at the three scalar types
example (x y : STensor Float64 h(3)) (i : FinHTuple h(3)) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : ROps.IsFinite (x.min y)[i] := isFinite_getElem_min x y i hx hy
example (x y : STensor Float32 h(3)) (i : FinHTuple h(3)) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : toReal (x.max y)[i] = max (toReal x[i]) (toReal y[i]) :=
  toReal_getElem_max x y i hx hy
example (x y : STensor ℝ h(3)) (i : FinHTuple h(3)) :
    toReal (x.min y)[i] = min (toReal x[i]) (toReal y[i]) :=
  toReal_getElem_min x y i (LawfulROps.isFinite _) (LawfulROps.isFinite _)

/-! ### Values at `Float64` -/

#guard
  let x : STensor Float64 h(3) := ⊞ i => i.val.toFloat
  let y : STensor Float64 h(3) := ⊞ _ => 1.0
  (x.min y)[0] == 0.0 && (x.min y)[2] == 1.0 && (x.max y)[0] == 1.0 && (x.max y)[2] == 2.0

#guard
  let x : STensor Float64 h(2, 2) := ⊞ i j => i.val.toFloat - j.val.toFloat
  x.abs[0, 1] == 1.0 && x.abs[1, 0] == 1.0 && x.abs[1, 1] == 0.0

-- NaN propagates, whichever operand is NaN
#guard
  let x : STensor Float64 h(2) := ⊞ i => if i.val == 0 then 0.0 / 0.0 else 1.0
  let y : STensor Float64 h(2) := ⊞ _ => 2.0
  (x.min y)[0].isNaN && (y.min x)[0].isNaN && (x.max y)[0].isNaN && (y.max x)[0].isNaN &&
    (x.min y)[1] == 1.0 && (x.max y)[1] == 2.0

#guard
  let x : STensor Float64 h(1) := ⊞ _ => 0.0 / 0.0
  x.abs[0].isNaN

/-! ### Compiled code at `Float64` -/

@[noinline] def min3 (x y : @& STensor Float64 h(3)) : STensor Float64 h(3) := x.min y
@[noinline] def max3 (x y : @& STensor Float64 h(3)) : STensor Float64 h(3) := x.max y
@[noinline] def abs22 (x : @& STensor Float64 h(2, 2)) : STensor Float64 h(2, 2) := x.abs

meta def countIn (decl : Lean.Name) (needle : String) : Lean.CoreM Nat := do
  return ((← irOfFamily decl (boxed := false)).splitOn needle).length - 1

run_meta do
  for d in [``min3, ``max3, ``abs22] do
    assertIRLacks d ["_lam_", "app ", "pap ", "Nat.", "HTuple", "box"] (family := true)
      (boxed := false)
  for d in [``min3, ``max3] do
    let n ← countIn d "Float.isNaN"
    let l ← countIn d "Float.decLt"
    unless n == 3 && l == 3 do
      throwError "{d}: {n} `Float.isNaN` and {l} `Float.decLt`, expected 3 and 3:\n\
        {← irOfFamily d (boxed := false)}"
  let a ← countIn ``abs22 "Float.abs"
  let c ← countIn ``abs22 "ctor_"
  unless a == 4 && c == 1 do
    throwError "abs22: {a} `Float.abs` and {c} `ctor_`, expected 4 and 1"
  assertIRLacks ``abs22 ["case"] (family := true) (boxed := false)

end NumLean.Tests.STensorElementwise
