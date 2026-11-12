module

public import NumLean.Interfaces.Kernel
public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Data.Scalars.Complex64.Algebra

/-!
# `compile_kernel` with only `NumLean.Interfaces.Kernel` imported

`NumLean.Interfaces.Kernel` meta-imports the rule procedures of `compile_kernel`, so a module that
imports only it (not `NumLean`) can use the tactic as a default argument, for real and complex
kernels. The other imports are plain imports of the `ROps ℝ`, `ROps Float64` and
`RCOps Float64 Complex64` instances.
-/

@[expose] public section

namespace NumLean.Tests.KernelCompileImport

open NumLean

/-- The tree that `compile_kernel` finds for a closed unary function `f`. -/
def compiled₁ {K : Type} [ROps K] (f : K → K) {k : KernelExpr K 1 0}
    (_h : IsKernel₁ k ![] f := by compile_kernel) : KernelExpr K 1 0 := k

example : compiled₁ (fun v : ℝ => -2.5 * ROps.exp v + 1) =
    .add (.mul (.lit (-2.5)) (.exp (.var 0))) (.lit 1) := rfl

example : compiled₁ (fun v : Float64 => ROps.sin v * 0.5) = .mul (.sin (.var 0)) (.lit 0.5) := rfl

/-- The complex tree and parameters that `compile_kernel` finds for a unary function `f`. -/
def compiledC₁ {R K : Type} [ROps R] [RCOps R K] (f : K → K) {nrparam ncparam : Nat}
    {k : ComplexKernelExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (_hk : IsComplexKernel₁ k rparams cparams f := by compile_kernel) :
    ComplexKernelExpr R K 1 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K) :=
  (k, rparams, cparams)

example (c : Complex64) :
    (compiledC₁ fun z : Complex64 => z * c + RCOps.make (RCOps.cabs z) 0.5) =
      (.add (.mul (.var 0) (.param 0)) (.make (.cabs (.var 0)) (.lit 0.5)), ![], ![c]) := rfl

end NumLean.Tests.KernelCompileImport
