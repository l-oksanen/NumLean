/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.MapExpr
public import NumLean.Scalar.Real
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Complex64

/-!
# `compile_map` with only `NumLean.Interface.MapExpr` imported

`NumLean.Interface.MapExpr` meta-imports the rule procedures of `compile_map`, so a module that
imports only it (not `NumLean`) can use the tactic as a default argument, for real and complex
kernels. The other imports are plain imports of the `ROps ℝ`, `ROps Float64` and
`RCOps Float64 Complex64` instances.
-/

@[expose] public section

namespace NumLean.Tests.MapCompileImport

open NumLean

/-- The tree that `compile_map` finds for a closed unary function `f`. -/
def compiled₁ {K : Type} [ROps K] (f : K → K) {k : MapExpr K 1 0}
    (_h : IsMap₁ k ![] f := by compile_map) : MapExpr K 1 0 := k

example : compiled₁ (fun v : ℝ => -2.5 * ROps.exp v + 1) =
    .add (.mul (.lit (-2.5)) (.exp (.var 0))) (.lit 1) := rfl

example : compiled₁ (fun v : Float64 => ROps.sin v * 0.5) = .mul (.sin (.var 0)) (.lit 0.5) := rfl

/-- The complex tree and parameters that `compile_map` finds for a unary function `f`. -/
def compiledC₁ {R K : Type} [ROps R] [RCOps R K] (f : K → K) {nrparam ncparam : Nat}
    {k : ComplexMapExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K} (_hk : IsComplexMap₁ k rparams cparams f := by compile_map) :
    ComplexMapExpr R K 1 nrparam ncparam × (Fin nrparam → R) × (Fin ncparam → K) :=
  (k, rparams, cparams)

example (c : Complex64) :
    (compiledC₁ fun z : Complex64 => z * c + RCOps.make (RCOps.cabs z) 0.5) =
      (.add (.mul (.var 0) (.param 0)) (.make (.cabs (.var 0)) (.lit 0.5)), ![], ![c]) := rfl

end NumLean.Tests.MapCompileImport
