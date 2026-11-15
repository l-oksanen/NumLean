module

public import NumLean
public meta import NumLean.Scalar.Internal.Float64.RealModel
public meta import NumLean.Kernel.ComplexExpr
public meta import NumLean.Kernel.ComplexExprLemmas
public meta import NumLean.Scalar.Internal.Complex64.Algebra
public meta import NumLean.Scalar.Internal.Complex64.CNames
public meta import NumLean.Scalar.Internal.Complex32.CNames
public meta import NumLean.Kernel.ComplexCExpr

@[expose] public section

/-!
The two-sorted complex kernel expression `ComplexKernelExpr`/`RealKernelExpr`: `eval` of hand-built
trees at `Complex64` (`#guard`) and `IsComplexKernel₁`/`IsRealKernel₁` goals at `ℂ`.
-/

namespace NumLean.Tests.ComplexKernelExpr

open NumLean

/-- `|z|` as a tree. -/
def cabsTree : RealKernelExpr Float64 Complex64 1 0 0 := .cabs (.var 0)

#guard cabsTree.eval ![⟨3, 4⟩] ![] ![] == 5

/-- `re z * re z + im z * im z` as a tree. -/
def normSqTree : RealKernelExpr Float64 Complex64 1 0 0 :=
  .add (.mul (.re (.var 0)) (.re (.var 0))) (.mul (.im (.var 0)) (.im (.var 0)))

#guard normSqTree.eval ![⟨3, 4⟩] ![] ![] == 25
#guard normSqTree.eval ![⟨-1.5, 2⟩] ![] ![] == 6.25

/-- `z * c + conj z` with one complex parameter `c`. -/
def mulConjTree : ComplexKernelExpr Float64 Complex64 1 0 1 :=
  .add (.mul (.var 0) (.param 0)) (.conj (.var 0))

#guard mulConjTree.eval ![⟨1, 2⟩] ![] ![⟨3, -1⟩] == (⟨1, 2⟩ * ⟨3, -1⟩ + star ⟨1, 2⟩ : Complex64)
-- (1 + 2i)(3 - i) = 5 + 5i, plus (1 - 2i) = 6 + 3i
#guard mulConjTree.eval ![⟨1, 2⟩] ![] ![⟨3, -1⟩] == (⟨6, 3⟩ : Complex64)

/-- `make (re z * s) (im z)` with one real parameter `s` and one complex parameter (unused, so
that both parameter vectors are exercised: the real part is scaled by `s`, the imaginary part by
the real part of `c`). -/
def makeTree : ComplexKernelExpr Float64 Complex64 1 1 1 :=
  .make (.mul (.re (.var 0)) (.param 0)) (.mul (.im (.var 0)) (.re (.param 0)))

#guard makeTree.eval ![⟨3, 4⟩] ![2] ![⟨0.5, 7⟩] == (⟨6, 2⟩ : Complex64)

example (c : ℂ) :
    IsComplexKernel₁ (.add (.mul (.var 0) (.param 0)) (.conj (.var 0)) :
      ComplexKernelExpr ℝ ℂ 1 0 1) ![] ![c] (fun z : ℂ => z * c + star z) := by
  rw [isComplexKernel₁_iff]
  intro v
  simp

example (s : ℝ) :
    IsRealKernel₁ (.mul (.cabs (.var 0)) (.param 0) : RealKernelExpr ℝ ℂ 1 1 0) ![s] ![]
      (fun z : ℂ => RCOps.cabs z * s) := by
  rw [isRealKernel₁_iff]
  intro v
  simp

/-! ### C printer -/

#guard cabsTree.toCExpr ComplexKernelCNames.cComplex64 == "cabs(v0)"
#guard normSqTree.toCExpr ComplexKernelCNames.cComplex64 ==
  "((creal(v0) * creal(v0)) + (cimag(v0) * cimag(v0)))"
#guard mulConjTree.toCExpr ComplexKernelCNames.cComplex64 == "((v0 * q0) + conj(v0))"
#guard makeTree.toCExpr ComplexKernelCNames.cComplex64 ==
  "CMPLX((creal(v0) * p0), (cimag(v0) * creal(q0)))"

/-- A complex literal and a real literal. -/
def litTree : ComplexKernelExpr Float64 Complex64 1 0 0 :=
  .mul (.lit ⟨2, 0⟩) (.make (.lit 1) (.neg (.im (.var 0))))

#guard litTree.toCExpr ComplexKernelCNames.cComplex64 ==
  "(CMPLX(0x1p+1, 0x0p+0) * CMPLX(0x1p+0, (-cimag(v0))))"

/-- A `Complex32` tree. -/
def tree32 : ComplexKernelExpr Float32 Complex32 1 0 0 :=
  .add (.conj (.var 0)) (.make (.cabs (.var 0)) (.lit 1))

#guard tree32.toCExpr ComplexKernelCNames.cComplex32 ==
  "(conjf(v0) + CMPLXF(cabsf(v0), 0x1p+0f))"
#guard (ComplexKernelExpr.lit ⟨0.5, 2⟩ : ComplexKernelExpr Float32 Complex32 0 0 0).toCExpr
    ComplexKernelCNames.cComplex32 == "CMPLXF(0x1p-1f, 0x1p+1f)"

/-! ### The `compile_kernel` ruleset -/

/-- The complex tree that `compile_kernel` finds for a closed unary function `f` (no captured
scalars). -/
def compiledClosedC₁ {R K : Type} [ROps R] [RCOps R K] (f : K → K)
    {k : ComplexKernelExpr R K 1 0 0} (_hk : IsComplexKernel₁ k ![] ![] f := by compile_kernel) :
    ComplexKernelExpr R K 1 0 0 := k

/-- The complex tree that `compile_kernel` finds for a closed binary function `f`. -/
def compiledClosedC₂ {R K : Type} [ROps R] [RCOps R K] (f : K → K → K)
    {k : ComplexKernelExpr R K 2 0 0} (_hk : IsComplexKernel₂ k ![] ![] f := by compile_kernel) :
    ComplexKernelExpr R K 2 0 0 := k

/-- The real tree that `compile_kernel` finds for a closed real-valued function `f`. -/
def compiledClosedR₁ {R K : Type} [ROps R] [RCOps R K] (f : K → R)
    {k : RealKernelExpr R K 1 0 0} (_hk : IsRealKernel₁ k ![] ![] f := by compile_kernel) :
    RealKernelExpr R K 1 0 0 := k

example : compiledClosedR₁ (fun z : Complex64 => RCOps.cabs z) = .cabs (.var 0) := rfl

#guard (compiledClosedR₁ fun z : Complex64 => RCOps.cabs z).toCExpr
    ComplexKernelCNames.cComplex64 == "cabs(v0)"

example :
    compiledClosedR₁ (fun z : Complex64 => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z) =
    .add (.mul (.re (.var 0)) (.re (.var 0))) (.mul (.im (.var 0)) (.im (.var 0))) := rfl

#guard (compiledClosedR₁ fun z : Complex64 =>
    RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z).toCExpr ComplexKernelCNames.cComplex64 ==
  "((creal(v0) * creal(v0)) + (cimag(v0) * cimag(v0)))"

example : compiledClosedC₁ (fun z : Complex64 => z * z + star z) =
    .add (.mul (.var 0) (.var 0)) (.conj (.var 0)) := rfl

example : compiledClosedC₂ (fun z w : Complex64 => z * star w) = .mul (.var 0) (.conj (.var 1)) :=
  rfl

#guard (compiledClosedC₂ fun z w : Complex64 => z * star w).toCExpr
    ComplexKernelCNames.cComplex64 == "(v0 * conj(v1))"

-- `2` is a complex literal (`CMPLX(2, 0)` in C)
example : compiledClosedC₁ (fun z : Complex64 => 2 * z) = .mul (.lit 2) (.var 0) := rfl

#guard (compiledClosedC₁ fun z : Complex64 => 2 * z).toCExpr ComplexKernelCNames.cComplex64 ==
  "(CMPLX(0x1p+1, 0x0p+0) * v0)"

-- `0.5` is a real literal
example : compiledClosedC₁ (fun z : Complex64 => RCOps.make (RCOps.re z) 0.5) =
    .make (.re (.var 0)) (.lit 0.5) := rfl

#guard (compiledClosedC₁ fun z : Complex64 => RCOps.make (RCOps.re z) 0.5).toCExpr
    ComplexKernelCNames.cComplex64 == "CMPLX(creal(v0), 0x1p-1)"

example : compiledClosedR₁ (fun z : Complex64 => ROps.sqrt (RCOps.re z)) =
    .sqrt (.re (.var 0)) := rfl

/-- Every complex constructor but `param`, and every real one but `param`, through the rules. -/
example : compiledClosedC₂ (fun z w : Complex64 =>
      -(z - w) / (RCOps.make (ROps.max (ROps.min (RCOps.re z) (RCOps.im w)) (-1.5))
        (ROps.abs (ROps.exp (ROps.log (ROps.sin (ROps.cos (RCOps.cabs z - 0.25) / 3)))))) +
        star w * 1) =
    .add (.div (.neg (.sub (.var 0) (.var 1)))
        (.make (.max (.min (.re (.var 0)) (.im (.var 1))) (.lit (-1.5)))
          (.abs (.exp (.log (.sin (.div (.cos (.sub (.cabs (.var 0)) (.lit 0.25))) (.lit 3))))))))
      (.mul (.conj (.var 1)) (.lit 1)) := rfl

/-- `compile_kernel` proves `IsRealKernel₁` for a given tree (written out: the rules match at
reducible transparency, so they do not unfold a named tree like `cabsTree`). -/
theorem cabsTree_isRealKernel₁ :
    IsRealKernel₁ (.cabs (.var 0) : RealKernelExpr Float64 Complex64 1 0 0) ![] ![]
      (fun z : Complex64 => RCOps.cabs z) := by
  compile_kernel

/-- `compile_kernel` proves `IsComplexKernel₂` for a given tree. -/
theorem mulConj_isComplexKernel₂ :
    IsComplexKernel₂ (.mul (.var 0) (.conj (.var 1)) : ComplexKernelExpr Float64 Complex64 2 0 0)
      ![] ![] (fun z w : Complex64 => z * star w) := by
  compile_kernel

/-- At `ℂ` (Mathlib's `-` and `star` must not be unfolded). -/
example : compiledClosedC₁ (fun z : ℂ => z * star z - 2 * RCOps.make (RCOps.cabs z) 0.5) =
    .sub (.mul (.var 0) (.conj (.var 0))) (.mul (.lit 2) (.make (.cabs (.var 0)) (.lit 0.5))) :=
  rfl

/-! ### Errors -/

/- `RCOps.cexp` is not supported in kernels. -/
/--
error: could not synthesize default value for parameter '_hk' using tactics
---
error: compile_kernel: unsupported complex term
  RCOps.cexp (vars 0)
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`.
-/
#guard_msgs in
example := compiledClosedC₁ fun z : Complex64 => z + RCOps.cexp z

/- The projection `Complex64.re` is not `RCOps.re`. -/
/--
error: could not synthesize default value for parameter '_hk' using tactics
---
error: compile_kernel: unsupported real term
  (vars 0).re
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`.
-/
#guard_msgs in
example := compiledClosedR₁ fun z : Complex64 => z.re

/-- A tree found by the default argument of `compiledClosedC₁`. -/
def compiledMakeTree : ComplexKernelExpr Float64 Complex64 1 0 0 :=
  compiledClosedC₁ fun z : Complex64 => RCOps.make (RCOps.re z) 0.5

/-- info: 'NumLean.Tests.ComplexKernelExpr.cabsTree_isRealKernel₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cabsTree_isRealKernel₁

/-- info: 'NumLean.Tests.ComplexKernelExpr.compiledMakeTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compiledMakeTree

/-! ### Parameters (captured scalars) -/

/-- The complex tree and the parameters that `compile_kernel` finds for a unary function `f`. -/
def compiledC₁ {R K : Type} [ROps R] [RCOps R K] (f : K → K) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (_hk : IsComplexKernel₁ k rparams cparams f := by compile_kernel) :
    ComplexKernelExpr R K 1 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K) :=
  (k, rparams, cparams)

/-- The complex tree and the parameters that `compile_kernel` finds for a binary function `f`. -/
def compiledC₂ {R K : Type} [ROps R] [RCOps R K] (f : K → K → K) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 2 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (_hk : IsComplexKernel₂ k rparams cparams f := by compile_kernel) :
    ComplexKernelExpr R K 2 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K) :=
  (k, rparams, cparams)

/-- The real tree and the parameters that `compile_kernel` finds for a real-valued function `f`. -/
def compiledR₁ {R K : Type} [ROps R] [RCOps R K] (f : K → R) {nrparam ncparam : Nat}
    {k : RealKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (_hk : IsRealKernel₁ k rparams cparams f := by compile_kernel) :
    RealKernelExpr R K 1 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K) :=
  (k, rparams, cparams)

/-- A captured complex scalar. -/
def c₀ : Complex64 := ⟨3, -1⟩

/-- A captured real scalar. -/
def s₀ : Float64 := 2

/-- A second captured real scalar. -/
def t₀ : Float64 := 0.5

/-- `z * c + star z`: one complex parameter. -/
def mulConjCompiled := compiledC₁ fun z : Complex64 => z * c₀ + star z

example : mulConjCompiled = (.add (.mul (.var 0) (.param 0)) (.conj (.var 0)), ![], ![c₀]) := rfl

#guard mulConjCompiled.1.toCExpr ComplexKernelCNames.cComplex64 == "((v0 * q0) + conj(v0))"
#guard mulConjCompiled.1.eval ![⟨1, 2⟩] mulConjCompiled.2.1 mulConjCompiled.2.2 ==
  (⟨6, 3⟩ : Complex64)

/-- The same with `c` a variable of the example. -/
example (c : Complex64) :
    (compiledC₁ fun z : Complex64 => z * c + star z) =
      (.add (.mul (.var 0) (.param 0)) (.conj (.var 0)), ![], ![c]) := rfl

/-- `make (re z * s) (im z)`: one real parameter. -/
example (s : Float64) :
    (compiledC₁ fun z : Complex64 => RCOps.make (RCOps.re z * s) (RCOps.im z)) =
      (.make (.mul (.re (.var 0)) (.param 0)) (.im (.var 0)), ![s], ![]) := rfl

#guard (compiledC₁ fun z : Complex64 => RCOps.make (RCOps.re z * s₀) (RCOps.im z)).1.toCExpr
    ComplexKernelCNames.cComplex64 == "CMPLX((creal(v0) * p0), cimag(v0))"

/-- Both kinds at once, each vector in order of first occurrence: `t, s` real, `c, d` complex. -/
example (c d : Complex64) (s t : Float64) :
    (compiledC₂ fun z w : Complex64 =>
        z * c + RCOps.make (t * RCOps.re w) s - w * d + RCOps.make s (RCOps.im z * t) * c) =
      (.add (.sub (.add (.mul (.var 0) (.param 0))
            (.make (.mul (.param 0) (.re (.var 1))) (.param 1)))
          (.mul (.var 1) (.param 1)))
        (.mul (.make (.param 1) (.mul (.im (.var 0)) (.param 0))) (.param 0)), ![t, s], ![c, d]) :=
  rfl

#guard (compiledC₂ fun z w : Complex64 =>
    z * c₀ + RCOps.make (t₀ * RCOps.re w) s₀).1.toCExpr ComplexKernelCNames.cComplex64 ==
  "((v0 * q0) + CMPLX((p0 * creal(v1)), p1))"

/-- A shared parameter used twice is one parameter. -/
example (s : Float64) :
    (compiledR₁ fun z : Complex64 => RCOps.re z * s + RCOps.im z * s) =
      (.add (.mul (.re (.var 0)) (.param 0)) (.mul (.im (.var 0)) (.param 0)), ![s], ![]) := rfl

/-- The closed compound `RCOps.cabs c` is one real parameter (the walk stops at it, so `c` is not
a complex parameter). -/
example (c : Complex64) :
    (compiledR₁ fun z : Complex64 => RCOps.cabs z / RCOps.cabs c) =
      (.div (.cabs (.var 0)) (.param 0), ![RCOps.cabs c], ![]) := rfl

/-- The closed `RCOps.make s t` is one complex parameter. -/
example (s t : Float64) :
    (compiledC₁ fun z : Complex64 => z * RCOps.make s t) =
      (.mul (.var 0) (.param 0), ![], ![RCOps.make s t]) := rfl

#guard (compiledC₁ fun z : Complex64 => z * RCOps.make s₀ t₀).1.toCExpr
    ComplexKernelCNames.cComplex64 == "(v0 * q0)"

/-- Literals are not parameters. -/
example (c : Complex64) :
    (compiledC₁ fun z : Complex64 => 2 * z * c + RCOps.make (-1) (0.5 * RCOps.im z)) =
      (.add (.mul (.mul (.lit 2) (.var 0)) (.param 0))
        (.make (.lit (-1)) (.mul (.lit 0.5) (.im (.var 0)))), ![], ![c]) := rfl

/-- A closed compound of literals is one parameter, like any other closed term. -/
example :
    (compiledC₁ fun z : Complex64 => z * RCOps.make 0.5 (-1)) =
      (.mul (.var 0) (.param 0), ![], ![RCOps.make 0.5 (-1)]) := rfl

/-- At `ℂ`. -/
example (c : ℂ) (s : ℝ) :
    (compiledC₁ fun z : ℂ => z * c - RCOps.make s (RCOps.re z)) =
      (.sub (.mul (.var 0) (.param 0)) (.make (.param 0) (.re (.var 0))), ![s], ![c]) := rfl

/- A count fixed to another number is an error. -/
/--
error: could not synthesize default value for parameter '_hk' using tactics
---
error: compile_kernel: the term captures 1 complex scalars
  c₀
but the number of complex parameters is 2
-/
#guard_msgs in
example := compiledC₁ (ncparam := 2) fun z : Complex64 => z * c₀ + star z

/--
error: could not synthesize default value for parameter '_hk' using tactics
---
error: compile_kernel: the term captures 2 real scalars
  s₀, t₀
but the number of real parameters is 1
-/
#guard_msgs in
example := compiledC₁ (nrparam := 1) fun z : Complex64 => RCOps.make (RCOps.re z * s₀) t₀

/-- A tree with parameters found by the default argument of `compiledC₂`. -/
def compiledParamTree :=
  compiledC₂ fun z w : Complex64 => z * c₀ + RCOps.make (t₀ * RCOps.re w) s₀

/-- info: 'NumLean.Tests.ComplexKernelExpr.compiledParamTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compiledParamTree

/-! ### Captures bound inside the term

`compile_kernel` runs after the elaborator has closed the binders of the body (`fun`, `do` loops,
`have`, `let`); it works there on fresh metavariables for the two counts, the tree and the two
vectors (`evalCompileKernel`). -/

/-- The value of a compiled unary complex kernel `r` at `v`. -/
def evalC₁ {R K : Type} [ROps R] [RCOps R K] {nrparam ncparam : Nat}
    (r : ComplexKernelExpr R K 1 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K))
    (v : K) : K :=
  r.1.eval ![v] r.2.1 r.2.2

/-- A complex scalar bound by a `fun` inside the body is one complex parameter. -/
def lamC : Complex64 →
    ComplexKernelExpr Float64 Complex64 1 0 1 × (Fin 0 → Float64) × (Fin 1 → Complex64) :=
  fun c => compiledC₁ fun z : Complex64 => z * c

example (c : Complex64) : lamC c = (.mul (.var 0) (.param 0), ![], ![c]) := rfl

#guard (lamC ⟨3, -1⟩).1.toCExpr ComplexKernelCNames.cComplex64 == "(v0 * q0)"

/-- Under a `fun` with the counts free too: a complex and a real scalar of the `fun`. -/
def lamString : Complex64 → Float64 → String :=
  fun c s => (compiledC₁ fun z : Complex64 => z * c + RCOps.make s (RCOps.im z)).1.toCExpr
    ComplexKernelCNames.cComplex64

#guard lamString ⟨3, -1⟩ 2 == "((v0 * q0) + CMPLX(p0, cimag(v0)))"

/-- The real sort under a `fun`. -/
def lamR : Float64 →
    RealKernelExpr Float64 Complex64 1 1 0 × (Fin 1 → Float64) × (Fin 0 → Complex64) :=
  fun s => compiledR₁ fun z : Complex64 => RCOps.cabs z * s

example (s : Float64) : lamR s = (.mul (.cabs (.var 0)) (.param 0), ![s], ![]) := rfl

/-- A binary kernel under a `fun`. -/
example :
    (fun c : Complex64 => compiledC₂ fun z w : Complex64 => z * star w + c) =
      fun c => (.add (.mul (.var 0) (.conj (.var 1))) (.param 0), ![], ![c]) := rfl

/-- In the body of a `do` loop. -/
def mulConjInLoop (c z : Complex64) : Complex64 := Id.run do
  let mut y := z
  for _ in [0:3] do
    y := evalC₁ (compiledC₁ fun v : Complex64 => v * c + star v) y
  return y

#guard mulConjInLoop ⟨1, 2⟩ ⟨0.5, -1⟩ ==
  (let f := fun v : Complex64 => v * ⟨1, 2⟩ + star v
   f (f (f ⟨0.5, -1⟩)))

/-- `have`-bound scalars of each sort are parameters, kept as the variables (`![s]`, `![c]`). -/
def haveTree (w : Complex64) :
    ComplexKernelExpr Float64 Complex64 1 1 1 × (Fin 1 → Float64) × (Fin 1 → Complex64) :=
  have c := w * w
  have s := RCOps.cabs w
  compiledC₁ fun z : Complex64 => z * c + RCOps.make s (RCOps.im z)

#guard (haveTree ⟨3, 4⟩).1.toCExpr ComplexKernelCNames.cComplex64 ==
  "((v0 * q0) + CMPLX(p0, cimag(v0)))"

example (w : Complex64) :
    haveTree w = (.add (.mul (.var 0) (.param 0)) (.make (.param 0) (.im (.var 0))),
      ![RCOps.cabs w], ![w * w]) := rfl

#guard evalC₁ (haveTree ⟨3, 4⟩) ⟨1, 1⟩ == (⟨1, 1⟩ * (⟨3, 4⟩ * ⟨3, 4⟩) + ⟨5, 1⟩ : Complex64)

/-- `let`-bound scalars of each sort are parameters: the search sees `s` and `c` (tree
`add (mul (var 0) (param 0)) (make (param 0) (im (var 0)))`), but, as for real kernels (see the
docstring of `compile_kernel`), the elaborated vectors hold their values, `![t + t]` and
`![w * w]`. -/
def letTree (t : Float64) (w : Complex64) :
    ComplexKernelExpr Float64 Complex64 1 1 1 × (Fin 1 → Float64) × (Fin 1 → Complex64) :=
  let s := t + t
  let c := w * w
  compiledC₁ fun z : Complex64 => z * c + RCOps.make s (RCOps.im z)

#guard (letTree 2 ⟨3, 4⟩).1.toCExpr ComplexKernelCNames.cComplex64 ==
  "((v0 * q0) + CMPLX(p0, cimag(v0)))"

example (t : Float64) (w : Complex64) :
    letTree t w = (.add (.mul (.var 0) (.param 0)) (.make (.param 0) (.im (.var 0))),
      ![t + t], ![w * w]) := rfl

/-- Under an applied `fun`. -/
def appliedFun (t : Float64) (w : Complex64) : Complex64 → Complex64 :=
  evalC₁ ((fun s c => compiledC₁ fun z : Complex64 =>
    RCOps.make (RCOps.re z * s) (RCOps.im z) * c) (t + t) (w * w))

#guard appliedFun 0.75 ⟨1, -2⟩ ⟨3, 4⟩ ==
  (RCOps.make (RCOps.re (⟨3, 4⟩ : Complex64) * (0.75 + 0.75)) 4 * (⟨1, -2⟩ * ⟨1, -2⟩) : Complex64)

/-- A direct `IsComplexKernel₁` goal under a `fun` binder at `ℂ`, tree and parameters inferred. -/
example : ∀ c : ℂ, ∀ s : ℝ, ∃ k : ComplexKernelExpr ℝ ℂ 1 1 1, ∃ rparams cparams,
    IsComplexKernel₁ k rparams cparams fun z => c * z + RCOps.make s (RCOps.re z) :=
  fun _ _ => ⟨_, _, _, by compile_kernel⟩

/-- A direct `IsRealKernel₁` goal under a `fun` binder at `ℂ`. -/
example : ∀ c : ℂ, ∃ k : RealKernelExpr ℝ ℂ 1 0 1, ∃ rparams cparams,
    IsRealKernel₁ k rparams cparams fun z => RCOps.re (z * c) :=
  fun _ => ⟨_, _, _, by compile_kernel⟩

/-- info: 'NumLean.Tests.ComplexKernelExpr.lamC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lamC

/-- info: 'NumLean.Tests.ComplexKernelExpr.letTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms letTree

end NumLean.Tests.ComplexKernelExpr
