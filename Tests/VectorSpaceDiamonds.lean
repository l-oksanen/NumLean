module

public import NumLean
public import Tests.InstanceSearchBoundary

@[expose] public section

/-!
Diamond tests for the vector-space operations (Phase 1).
-/

namespace NumLean.Tests.VectorSpaceDiamonds

/-! ## `RNorm` is not derived from Mathlib's `Norm` -/

section NoNormBridge

variable {A B : Type} [Norm A] [Norm B]

set_option synthInstance.maxHeartbeats 2000

#assert_no_instance RNorm A ℝ
#assert_no_instance RNorm (A × B) ℝ

end NoNormBridge

/-! ## The scalar and array norms still resolve -/

#synth RNorm ℝ ℝ
#synth RNorm ℂ ℝ
#synth RNorm (ℝ^[3]) ℝ
#synth RNorm (ℂ^[3]) ℝ

example (x : ℝ) : (RNorm.ofNorm ℝ).rnorm x = ‖x‖ := rfl

end NumLean.Tests.VectorSpaceDiamonds
