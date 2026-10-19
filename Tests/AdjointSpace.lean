module

public import NumLean
public import Tests.InstanceSearchBoundary

@[expose] public section

/-!
Tests for the `AdjointSpace` Prop mixin (Phase 2).
-/

namespace NumLean.Tests.AdjointSpaceTests

#synth AdjointSpace ℝ ℝ
#synth AdjointSpace ℂ ℂ

/-! ## Tensor link: `AdjointSpace` from the tensor's `InnerProductSpace` -/

#synth AdjointSpace ℝ (ℝ^[3])
#synth AdjointSpace ℂ (ℂ^[3])

example : (AdjointSpace.toCore (𝕜 := ℝ) (E := ℝ^[3])).toInner = (inferInstance : Inner ℝ (ℝ^[3])) := by
  with_reducible_and_instances rfl

/-! ## `AdjointSpace` does not give back the data -/

section NoDataFromProp

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E]
  [AdjointSpace 𝕜 E]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance InnerProductSpace.Core 𝕜 E

end NoDataFromProp

end NumLean.Tests.AdjointSpaceTests
