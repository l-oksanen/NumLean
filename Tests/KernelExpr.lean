module

public import NumLean
public meta import NumLean.Data.Scalars.Float64.RealModel
public meta import NumLean.Interfaces.Kernel.Expr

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

end NumLean.Tests.KernelExpr
