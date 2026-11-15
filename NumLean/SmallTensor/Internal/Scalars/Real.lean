module

public import NumLean.SmallTensor.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Small tensors of `ℝ`

The model of `SmallTensor ℝ s` is the function `FinHTuple s → ℝ`: every law is definitional. This is
the specification type; the computable representations are those of `Float64` and `Float32`. It
holds the `SmallTensorOps ℝ` instance listed in `Basic.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor

noncomputable instance : SmallTensorOps ℝ (fun s => FinHTuple s → ℝ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

end NumLean
