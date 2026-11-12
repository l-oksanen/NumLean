module

public import NumLean
public meta import NumLean.Data.Scalars.Float64.RealModel
public meta import NumLean.Interfaces.Kernel.ComplexExpr
public meta import NumLean.Data.Scalars.Complex64.Algebra
public meta import NumLean.Data.Scalars.Complex64.Kernel
public meta import NumLean.Data.Scalars.Complex32.Kernel
public meta import NumLean.Interfaces.Kernel.ComplexCExpr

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

end NumLean.Tests.ComplexKernelExpr
