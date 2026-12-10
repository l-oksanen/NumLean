/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean.Scalar.Model
public meta import NumLean.Interface.MapExpr.Basic
public meta import NumLean.Interface.MapExpr.BasicLemmas
public meta import NumLean.Scalar.Float32

@[expose] public section

namespace NumLean.Tests.MapExpr

open NumLean

/-! A printer of trees as C expressions, to read the trees that `compile_map` finds (the library has no C printer
of trees: the kernels of the trees are printed by `Kernel/Codegen/`). -/

structure TestCNames (K : Type) where
  /-- Print a literal constant. -/
  lit : K → String
  /-- The C function for `ROps.abs`. -/
  abs : String
  /-- The C function for `ROps.sqrt`. -/
  sqrt : String
  /-- The C function for `ROps.exp`. -/
  exp : String
  /-- The C function for `ROps.log`. -/
  log : String
  /-- The C function for `ROps.sin`. -/
  sin : String
  /-- The C function for `ROps.cos`. -/
  cos : String
  /-- The C function for `ROps.min`. -/
  min : String
  /-- The C function for `ROps.max`. -/
  max : String

/-- The tree `k` as a fully parenthesised C expression: input element `i` is `v{i}`, parameter `i`
is `p{i}`, and literals and function names come from `names`. -/
def toCExpr {K : Type} {nvar nparam : Nat} (k : MapExpr K nvar nparam)
    (names : TestCNames K) : String :=
  match k with
  | .var i => s!"v{i}"
  | .param i => s!"p{i}"
  | .lit c => names.lit c
  | .add a b => s!"({toCExpr a names} + {toCExpr b names})"
  | .sub a b => s!"({toCExpr a names} - {toCExpr b names})"
  | .mul a b => s!"({toCExpr a names} * {toCExpr b names})"
  | .div a b => s!"({toCExpr a names} / {toCExpr b names})"
  | .neg a => s!"(-{toCExpr a names})"
  | .abs a => s!"{names.abs}({toCExpr a names})"
  | .sqrt a => s!"{names.sqrt}({toCExpr a names})"
  | .exp a => s!"{names.exp}({toCExpr a names})"
  | .log a => s!"{names.log}({toCExpr a names})"
  | .sin a => s!"{names.sin}({toCExpr a names})"
  | .cos a => s!"{names.cos}({toCExpr a names})"
  | .min a b => s!"{names.min}({toCExpr a names}, {toCExpr b names})"
  | .max a b => s!"{names.max}({toCExpr a names}, {toCExpr b names})"
  | .npow n a => s!"pow({toCExpr a names}, {n})"

/-- The C99 `double` names for `toCExpr`, with exact hexadecimal literals. -/
def cFloat64 : TestCNames Float64 where
  lit := Float64.toCHexLiteral
  abs := "fabs"
  sqrt := "sqrt"
  exp := "exp"
  log := "log"
  sin := "sin"
  cos := "cos"
  min := "fmin"
  max := "fmax"

/-- The C99 `float` names for `toCExpr`, with exact hexadecimal literals (suffix `f`). -/
def cFloat32 : TestCNames Float32 where
  lit := Float32.toCHexLiteral
  abs := "fabsf"
  sqrt := "sqrtf"
  exp := "expf"
  log := "logf"
  sin := "sinf"
  cos := "cosf"
  min := "fminf"
  max := "fmaxf"


/-- The hand-built tree for `2 * sin v + exp v`. -/
def sinExpTree : MapExpr Float64 1 0 :=
  .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))

#guard sinExpTree.eval ![0.5] ![] == 2 * ROps.sin (0.5 : Float64) + ROps.exp (0.5 : Float64)

example (m : ℝ) :
    IsMap₁ (.add (.var 0) (.param 0) : MapExpr ℝ 1 1) ![m] (fun v : ℝ => v + m) := by
  rw [MapExpr.Lemmas.isMap₁_iff]
  intro v
  simp

example (c : ℝ) :
    IsMap₂ (.max (.var 0) (.mul (.var 1) (.param 0)) : MapExpr ℝ 2 1) ![c]
      (fun a b : ℝ => ROps.max a (b * c)) := by
  rw [MapExpr.Lemmas.isMap₂_iff]
  intro a b
  simp

/-! ### Hexadecimal floating constants -/

#guard Float64.toCHexLiteral 2 == "0x1p+1"
#guard Float64.toCHexLiteral 0.5 == "0x1p-1"
#guard Float64.toCHexLiteral 0.1 == "0x1.999999999999ap-4"
#guard Float64.toCHexLiteral (-2.5) == "(-0x1.4p+1)"
#guard Float64.toCHexLiteral 0 == "0x0p+0"
#guard Float64.toCHexLiteral (-0.0) == "(-0x0p+0)"
#guard Float64.toCHexLiteral (Float.ofBits 1) == "0x0.0000000000001p-1022"
#guard Float64.toCHexLiteral (Float.ofBits 0x7FEFFFFFFFFFFFFF) == "0x1.fffffffffffffp+1023"
#guard Float64.toCHexLiteral (1.0 / 0.0) == "INFINITY"
#guard Float64.toCHexLiteral (-1.0 / 0.0) == "(-INFINITY)"
#guard Float64.toCHexLiteral (0.0 / 0.0) == "NAN"

#guard Float32.toCHexLiteral 0.1 == "0x1.99999ap-4f"
#guard Float32.toCHexLiteral 2.5 == "0x1.4p+1f"
#guard Float32.toCHexLiteral (Float32.ofBits 1) == "0x0.000002p-126f"
#guard Float32.toCHexLiteral 0 == "0x0p+0f"

/-! ### Printed trees -/

#guard toCExpr sinExpTree cFloat64 == "((0x1p+1 * sin(v0)) + exp(v0))"

#guard toCExpr (MapExpr.max (.var 0) (.mul (.var 1) (.param 0)) : MapExpr Float32 2 1) cFloat32 == "fmaxf(v0, (v1 * p0))"

/-- A tree using every constructor. -/
def allTree : MapExpr Float64 2 1 :=
  .min (.max (.add (.var 0) (.param 0)) (.sub (.var 1) (.lit 0.5)))
    (.abs (.sqrt (.exp (.log (.sin (.cos (.neg (.div (.mul (.var 0) (.var 1)) (.lit 2)))))))))

#guard toCExpr allTree cFloat64 ==
  "fmin(fmax((v0 + p0), (v1 - 0x1p-1)), fabs(sqrt(exp(log(sin(cos((-((v0 * v1) / 0x1p+1)))))))))"

/-! ### The `compile_map` ruleset -/

open NumLean.Tactic.ApplyRuleSets

example : IsMap₁ (.add (.sin (.var 0)) (.exp (.var 0)) : MapExpr Float64 1 0) ![]
    (fun v : Float64 => ROps.sin v + ROps.exp v) := by
  apply_rulesets [compile_map]

example : IsMap₂ (.max (.var 0) (.abs (.var 1)) : MapExpr Float32 2 0) ![]
    (fun a b : Float32 => ROps.max a (ROps.abs b)) := by
  apply_rulesets [compile_map]

/-- The tree that `compile_map` finds for a closed unary function `f` (no captured scalars). -/
def compiledClosed₁ {K : Type} [ROps K] (f : K → K) {k : MapExpr K 1 0}
    (_h : IsMap₁ k ![] f := by compile_map) : MapExpr K 1 0 := k

/-- The tree that `compile_map` finds for a closed binary function `f`. -/
def compiledClosed₂ {K : Type} [ROps K] (f : K → K → K) {k : MapExpr K 2 0}
    (_h : IsMap₂ k ![] f := by compile_map) : MapExpr K 2 0 := k

example : compiledClosed₁ (fun v : Float64 => ROps.sin v + ROps.exp v) =
    .add (.sin (.var 0)) (.exp (.var 0)) := rfl

/-- At `ℝ`, Mathlib's `a - b := a + -b` and `a / b := a * b⁻¹` must not turn `sub` and `div`
into `add` and `mul`. -/
example : compiledClosed₁ (fun v : ℝ => ROps.exp (v - v) / v) =
    .div (.exp (.sub (.var 0) (.var 0))) (.var 0) := rfl

example : compiledClosed₁ (fun v : Float64 => -(ROps.abs v * ROps.sqrt v)) =
    .neg (.mul (.abs (.var 0)) (.sqrt (.var 0))) := rfl

example : compiledClosed₁ (fun v : Float32 => ROps.log (ROps.cos v) - ROps.sin v) =
    .sub (.log (.cos (.var 0))) (.sin (.var 0)) := rfl

example : compiledClosed₂ (fun a b : Float64 => ROps.min a b / (a + b)) =
    .div (.min (.var 0) (.var 1)) (.add (.var 0) (.var 1)) := rfl

example : compiledClosed₂ (fun a b : ℝ => ROps.max a (ROps.abs b) * (a - b)) =
    .mul (.max (.var 0) (.abs (.var 1))) (.sub (.var 0) (.var 1)) := rfl

/-! ### The `compile_map` tactic: literals and errors -/

#guard toCExpr (compiledClosed₁ fun v : Float64 => 2 * ROps.sin v + ROps.exp v) cFloat64 == "((0x1p+1 * sin(v0)) + exp(v0))"

-- `OfNat`, decimal, negative and zero literals at `Float32`; `-3` is one literal.
#guard toCExpr (compiledClosed₁ fun v : Float32 => 0.5 * v * v - 1.25 * v + (-3) / (v + 2.75) + 0) cFloat32 ==
  "(((((0x1p-1f * v0) * v0) - (0x1.4p+0f * v0)) + ((-0x1.8p+1f) / (v0 + 0x1.6p+1f))) + 0x0p+0f)"

example : compiledClosed₁ (fun v : Float64 => -2.5 * v) = .mul (.lit (-2.5)) (.var 0) := rfl

example : compiledClosed₁ (fun v : ℝ => 2 * v + 2.5) = .add (.mul (.lit 2) (.var 0)) (.lit 2.5) :=
  rfl

example : compiledClosed₂ (fun a b : ℝ => ROps.max a (-2.5 * b) - 0) =
    .sub (.max (.var 0) (.mul (.lit (-2.5)) (.var 1))) (.lit 0) := rfl

/-- The unsupported `if` makes `compile_map` fail (and it does not close the goal by `h`). -/
example (k : MapExpr Float64 1 0)
    (h : IsMap₁ k ![] fun v : Float64 => if v < 0 then -v else v) :
    IsMap₁ k ![] fun v : Float64 => if v < 0 then -v else v := by
  fail_if_success compile_map
  exact h

/- The error names the `if` subterm, with the input `v` shown as `vars 0` (the form `IsMap₁`
gives it). -/
/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: compile_map: unsupported term
  if vars 0 < 0 then -vars 0 else vars 0
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max` and `x ^ n` (a literal `n : Nat`).
-/
#guard_msgs in
example := compiledClosed₁ fun v : Float64 => 2 * (if v < 0 then -v else v)

/-- `compile_map` proves `IsMap₁` for a given tree. -/
theorem sinExpTree_isMap₁ :
    IsMap₁ (.add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0)) : MapExpr Float64 1 0) ![]
      (fun v : Float64 => 2 * ROps.sin v + ROps.exp v) := by
  compile_map

/-- A tree found by the default argument of `compiledClosed₁`. -/
def litTree : MapExpr Float32 1 0 :=
  compiledClosed₁ fun v : Float32 => 0.5 * v * v - 1.25 * v + (-3) / (v + 2.75) + 0

/-- info: 'NumLean.Tests.MapExpr.sinExpTree_isMap₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sinExpTree_isMap₁

/-- info: 'NumLean.Tests.MapExpr.litTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms litTree

/-! ### Parameters (captured scalars) -/

/-- The tree and the parameters that `compile_map` finds for a unary function `f`. -/
def compiled₁ {K : Type} [ROps K] (f : K → K) {nparam : Nat} {k : MapExpr K 1 nparam}
    {params : Fin nparam → K} (_h : IsMap₁ k params f := by compile_map) :
    MapExpr K 1 nparam × (Fin nparam → K) := (k, params)

/-- The tree and the parameters that `compile_map` finds for a binary function `f`. -/
def compiled₂ {K : Type} [ROps K] (f : K → K → K) {nparam : Nat} {k : MapExpr K 2 nparam}
    {params : Fin nparam → K} (_h : IsMap₂ k params f := by compile_map) :
    MapExpr K 2 nparam × (Fin nparam → K) := (k, params)

/-- A captured shift. -/
def shift : Float64 := 0.25

/-- A captured scale. -/
def scale : Float64 := 3

/-- `fun v => ROps.exp (v - shift) / scale`: two parameters, in the order `shift, scale`. -/
def expShiftScale := compiled₁ fun v : Float64 => ROps.exp (v - shift) / scale

#guard toCExpr expShiftScale.1 cFloat64 == "(exp((v0 - p0)) / p1)"

example : expShiftScale.2 = ![shift, scale] := rfl

#guard expShiftScale.1.eval ![1] expShiftScale.2 == ROps.exp (1 - shift) / scale

/-- The same with `m` and `s` bound by an outer `fun`. -/
example (m s : Float64) :
    (compiled₁ fun v : Float64 => ROps.exp (v - m) / s) =
      (.div (.exp (.sub (.var 0) (.param 0))) (.param 1), ![m, s]) := rfl

/-- At `ℝ`. -/
example (m s : ℝ) :
    (compiled₁ fun v : ℝ => ROps.exp (v - m) / s).1 =
      .div (.exp (.sub (.var 0) (.param 0))) (.param 1) := rfl

example (m s : ℝ) : (compiled₁ fun v : ℝ => ROps.exp (v - m) / s).2 = ![m, s] := rfl

/-- A binary function with one parameter. -/
def maxScaled := compiled₂ fun a b : Float64 => ROps.max a (b * scale)

#guard toCExpr maxScaled.1 cFloat64 == "fmax(v0, (v1 * p0))"

example : maxScaled.2 = ![scale] := rfl

example (c : Float32) :
    (compiled₂ fun a b : Float32 => ROps.max a (b * c)) =
      (.max (.var 0) (.mul (.var 1) (.param 0)), ![c]) := rfl

/-- A maximal closed subterm is one parameter: `2 * c`, not `lit 2` times `c`. -/
example (c : Float64) :
    (compiled₁ fun v : Float64 => v * (2 * c)) = (.mul (.var 0) (.param 0), ![2 * c]) := rfl

example (m : Float64) :
    (compiled₁ fun v : Float64 => v + ROps.exp m) = (.add (.var 0) (.param 0), ![ROps.exp m]) :=
  rfl

/-- A repeated capture is one parameter. -/
example (m : ℝ) :
    (compiled₁ fun v : ℝ => m * v + m) = (.add (.mul (.param 0) (.var 0)) (.param 0), ![m]) :=
  rfl

/-- Literals stay literals next to parameters. -/
example (m : Float32) :
    (compiled₁ fun v : Float32 => -2.5 * (v - m) + 1) =
      (.add (.mul (.lit (-2.5)) (.sub (.var 0) (.param 0))) (.lit 1), ![m]) := rfl

/-- A closed function gives `![]`. -/
example : (compiled₁ fun v : Float64 => ROps.sin v).2 = ![] := rfl

-- A captured scalar missing from explicitly given parameters is an error.
/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: compile_map: unsupported term
  scale
It does not depend on the inputs and is not among the parameters
  ![]
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max` and `x ^ n` (a literal `n : Nat`).
-/
#guard_msgs in
example := compiledClosed₁ fun v : Float64 => v * scale

/-! ### Captures bound inside the term

The tactic runs after the elaborator has closed the binders of the body, so a capture bound inside the term
must not fail with `unsupported term vars 0` (`fun`) or `unsupported term t` (`let`). -/

/-- A scalar bound by a `fun` inside the body is one parameter. -/
def lamTree : Float64 → MapExpr Float64 1 1 × (Fin 1 → Float64) :=
  fun c => compiled₁ fun v : Float64 => v / c

#guard toCExpr (lamTree 2).1 cFloat64 == "(v0 / p0)"

example (c : Float64) : lamTree c = (.div (.var 0) (.param 0), ![c]) := rfl

/-- A `let`-bound scalar is one parameter: the search sees `s` (tree `div (var 0) (param 0)`), the
elaborated parameter vector is its value `![t + t]` (see the docstring of `compile_map`). -/
def letTree (t : Float64) : MapExpr Float64 1 1 × (Fin 1 → Float64) :=
  let s := t + t
  compiled₁ fun v : Float64 => v / s

#guard toCExpr (letTree 2).1 cFloat64 == "(v0 / p0)"

example (t : Float64) : letTree t = (.div (.var 0) (.param 0), ![t + t]) := rfl

/-- A `have`-bound scalar is one parameter, kept as the variable `![s]`. -/
def haveTree (t : Float64) : MapExpr Float64 1 1 × (Fin 1 → Float64) :=
  have s := t + t
  compiled₁ fun v : Float64 => ROps.exp (v - s)

#guard toCExpr (haveTree 2).1 cFloat64 == "exp((v0 - p0))"

/-- A direct `IsMap₁` goal under a `fun` binder, with the tree and the parameters inferred. -/
example : ∀ c : ℝ, ∃ k : MapExpr ℝ 1 1, ∃ params, IsMap₁ k params fun v => c * v + 1 :=
  fun _ => ⟨_, _, by compile_map⟩

/-- info: 'NumLean.Tests.MapExpr.lamTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lamTree

/-- info: 'NumLean.Tests.MapExpr.letTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms letTree

/-- `compile_map` proves `IsMap₁` with a given tree and given parameters. -/
theorem expShiftScale_isMap₁ :
    IsMap₁ (.div (.exp (.sub (.var 0) (.param 0))) (.param 1) : MapExpr Float64 1 2)
      ![shift, scale] (fun v : Float64 => ROps.exp (v - shift) / scale) := by
  compile_map

/-- info: 'NumLean.Tests.MapExpr.expShiftScale_isMap₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expShiftScale_isMap₁

/-- info: 'NumLean.Tests.MapExpr.expShiftScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expShiftScale

/-- info: 'NumLean.Tests.MapExpr.maxScaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maxScaled

end NumLean.Tests.MapExpr
