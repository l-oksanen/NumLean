/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public meta import NumLean.Scalar.Model

@[expose] public section

open NumLean

/-- The squared 2-norm, written once for every scalar `R`. -/
def sumSq {R Rs : Type} [RealModelOps R Rs] [TensorKernelOps Rs R] {n : Nat} (x : R^[n]) : R :=
  x.mapSum fun v => v * v

-- Run at `Float64`: `#guard` prints nothing when it holds.
#guard sumSq (Tensor.ofFn fun i : Fin 3 => (i.val.toFloat + 1 : Float64)) == 14.0

-- At `ℝ` the same function is the usual sum of squares.
example {n : Nat} (x : ℝ^[n]) : sumSq x = ∑ i : Fin n, x[i] ^ 2 := by
  simp [sumSq, Tensor.Lemmas.mapSum_eq_foldl_fin, Fin.foldl_add_eq_sum, pow_two]
