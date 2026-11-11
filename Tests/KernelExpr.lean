module

public import NumLean
public meta import NumLean.Data.Scalars.Float64.RealModel
public meta import NumLean.Interfaces.Kernel.Expr
public meta import NumLean.Interfaces.Kernel.CExpr
public import NumLean.Interfaces.Kernel.Compile
public meta import NumLean.Data.Scalars.Float64.Kernel
public meta import NumLean.Data.Scalars.Float32.Kernel

@[expose] public section

namespace NumLean.Tests.KernelExpr

open NumLean

/-- The hand-built tree for `2 * sin v + exp v`. -/
def sinExpTree : KernelExpr Float64 1 0 :=
  .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))

#guard sinExpTree.eval ![0.5] ![] == 2 * ROps.sin (0.5 : Float64) + ROps.exp (0.5 : Float64)

example (m : ℝ) :
    IsKernel₁ (.add (.var 0) (.param 0) : KernelExpr ℝ 1 1) ![m] (fun v : ℝ => v + m) := by
  rw [isKernel₁_iff]
  intro v
  simp

example (c : ℝ) :
    IsKernel₂ (.max (.var 0) (.mul (.var 1) (.param 0)) : KernelExpr ℝ 2 1) ![c]
      (fun a b : ℝ => ROps.max a (b * c)) := by
  rw [isKernel₂_iff]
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

#guard sinExpTree.toCExpr KernelCNames.cFloat64 == "((0x1p+1 * sin(v0)) + exp(v0))"

#guard (KernelExpr.max (.var 0) (.mul (.var 1) (.param 0)) : KernelExpr Float32 2 1).toCExpr
    KernelCNames.cFloat32 == "fmaxf(v0, (v1 * p0))"

/-- A tree using every constructor. -/
def allTree : KernelExpr Float64 2 1 :=
  .min (.max (.add (.var 0) (.param 0)) (.sub (.var 1) (.lit 0.5)))
    (.abs (.sqrt (.exp (.log (.sin (.cos (.neg (.div (.mul (.var 0) (.var 1)) (.lit 2)))))))))

#guard allTree.toCExpr KernelCNames.cFloat64 ==
  "fmin(fmax((v0 + p0), (v1 - 0x1p-1)), fabs(sqrt(exp(log(sin(cos((-((v0 * v1) / 0x1p+1)))))))))"

/-! ### The `compile_kernel` ruleset -/

open NumLean.Tactic.ApplyRuleSets

example : IsKernel₁ (.add (.sin (.var 0)) (.exp (.var 0)) : KernelExpr Float64 1 0) ![]
    (fun v : Float64 => ROps.sin v + ROps.exp v) := by
  apply_rulesets [compile_kernel]

example : IsKernel₂ (.max (.var 0) (.abs (.var 1)) : KernelExpr Float32 2 0) ![]
    (fun a b : Float32 => ROps.max a (ROps.abs b)) := by
  apply_rulesets [compile_kernel]

/-- The tree the `compile_kernel` ruleset finds for a closed unary function `f` (no literals, no
captured scalars). -/
def compiledClosed₁ {K : Type} [ROps K] (f : K → K) {k : KernelExpr K 1 0}
    (_h : IsKernel₁ k ![] f := by apply_rulesets [compile_kernel]) : KernelExpr K 1 0 := k

/-- The tree the `compile_kernel` ruleset finds for a closed binary function `f`. -/
def compiledClosed₂ {K : Type} [ROps K] (f : K → K → K) {k : KernelExpr K 2 0}
    (_h : IsKernel₂ k ![] f := by apply_rulesets [compile_kernel]) : KernelExpr K 2 0 := k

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

end NumLean.Tests.KernelExpr
