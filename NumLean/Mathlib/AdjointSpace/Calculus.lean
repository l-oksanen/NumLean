/-
Copyright (c) 2025 Tomas Skrivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomas Skrivan
-/
module

public import NumLean.Mathlib.AdjointSpace.Basic
/-!

# Generalization of calculus results to `AdjointSpace`
-/

@[expose] public section

namespace NumLean
variable {𝕜 : Type*} {E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F] [AdjointSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Inner 𝕜 G] [AdjointSpace 𝕜 G]

local notation "⟪" x ", " y "⟫" => inner ℝ x y
open scoped NumLean.AdjointSpace
open NumLean.AdjointSpace

namespace AdjointSpace

/-- Derivative of the inner product for the instance `AdjointSpace`. -/
noncomputable def fderivInnerCLM [Inner ℝ E] [AdjointSpace ℝ E] (p : E × E) : E × E →L[ℝ] ℝ :=
  AdjointSpace.isBoundedBilinearMap_inner.deriv p

protected lemma hasFDerivAt_inner {f g : E → F}
    {f' g' : E →L[ℝ] F} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun t => ⟪f t, g t⟫) ((fderivInnerCLM (f x, g x)).comp <| f'.prod g') x := by
  exact AdjointSpace.isBoundedBilinearMap_inner (E := F)
    |>.hasFDerivAt (f x, g x) |>.comp x (hf.prodMk hg)

protected lemma fderiv_inner_apply
    {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (y : E) :
    fderiv ℝ (fun t => ⟪f t, g t⟫) x y = ⟪f x, fderiv ℝ g x y⟫ + ⟪fderiv ℝ f x y, g x⟫ := by
  rw [(AdjointSpace.hasFDerivAt_inner hf.hasFDerivAt hg.hasFDerivAt).fderiv]
  rfl

protected lemma deriv_inner_apply
    {f g : ℝ → F} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun t => ⟪f t, g t⟫) x = ⟪f x, deriv g x⟫ + ⟪deriv f x, g x⟫ :=
  AdjointSpace.fderiv_inner_apply hf hg 1

@[fun_prop]
protected lemma differentiableAt_inner {f g : E → F} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun x => ⟪f x, g x⟫) x := by
  apply HasFDerivAt.differentiableAt
  exact AdjointSpace.hasFDerivAt_inner hf.hasFDerivAt hg.hasFDerivAt

end AdjointSpace

end NumLean
