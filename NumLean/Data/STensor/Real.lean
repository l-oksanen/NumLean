module

public import NumLean.Data.STensor.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Small tensors of `ℝ`

The model of `STensor ℝ s` is the function `FinHTuple s → ℝ`: every law is definitional. This is
the specification type; the computable representations are those of `Float64` and `Float32`.
-/

@[expose] public section

namespace NumLean

open Tensor

noncomputable instance : STensorOps ℝ (fun s => FinHTuple s → ℝ) where
  get x i := x i
  ofFn f := f
  const c := fun _ => c

namespace STensor

variable {r : Rank} {s : Shape r}

theorem get_real (x : STensor ℝ s) (i : FinHTuple s) : x.get i = (x : FinHTuple s → ℝ) i := rfl

theorem ofFn_real (f : FinHTuple s → ℝ) :
    (STensor.ofFn f : STensor ℝ s) = (f : STensor ℝ s) := rfl

theorem const_real (c : ℝ) : (STensor.const c : STensor ℝ s) = (fun _ => c : STensor ℝ s) := rfl

end STensor

end NumLean
