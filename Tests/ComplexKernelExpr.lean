module

public import NumLean
public meta import NumLean.Data.Scalars.Float64.RealModel
public meta import NumLean.Interfaces.Kernel.ComplexExpr
public meta import NumLean.Data.Scalars.Complex64.Algebra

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

end NumLean.Tests.ComplexKernelExpr
