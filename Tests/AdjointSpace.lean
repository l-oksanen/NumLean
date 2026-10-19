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

/-! ## Inner-product lemmas on a type whose `AdjointSpace` comes from its `InnerProductSpace` -/

example (x y z : ℂ^[3]) : inner ℂ (x + y) z = inner ℂ x z + inner ℂ y z :=
  inner_add_left' x y z

example (x y : ℂ^[3]) : (starRingEnd ℂ) (inner ℂ y x) = inner ℂ x y := inner_conj_symm' x y

example (x y : ℂ^[3]) : (starRingEnd ℂ) (inner ℂ y x) = inner ℂ x y := by simp

example (x y : ℝ^[3]) : inner ℝ y x = inner ℝ x y := real_inner_comm' x y

example : IsBoundedBilinearMap ℝ fun p : ℝ^[3] × ℝ^[3] => inner ℝ p.1 p.2 :=
  isBoundedBilinearMap_inner' (E := ℝ^[3])

example (f g : ℝ → ℝ^[3]) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 fun t => inner ℝ (f t) (g t) := by fun_prop

/-! ## `AdjointSpace` does not give back the data -/

section NoDataFromProp

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Inner 𝕜 E]
  [AdjointSpace 𝕜 E]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance InnerProductSpace.Core 𝕜 E

end NoDataFromProp

end NumLean.Tests.AdjointSpaceTests
