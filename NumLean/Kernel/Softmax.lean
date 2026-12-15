/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Map
public import NumLean.Kernel.Map.Compile
public meta import NumLean.Kernel.Map.Compile
public import NumLean.Kernel.Host.Jit.Precompile
public meta import NumLean.Kernel.Host.Jit.Precompile

/-!
# The maximum, the minimum, `logsumexp` and `softmax`, on the element-wise maps

* `Tensor.maxEntry x`, `Tensor.minEntry x`: the maximum and the minimum of the entries of a nonempty vector, one `mapMax`
  each. `-ROps.max (-a) (-b)` is bit for bit `ROps.min a b` at the floats (signed zeros and `NaN` included);
* `Tensor.sumExpSub x m`, `logSumExp x`, `softmax x`: shifted by the maximum, so that no exponential overflows. The versions
  without the shift are in `Tensor/Operations.lean`.

The theorems are in `Kernel/SoftmaxLemmas.lean`, the bounds of the rounding errors in `Rounding/TensorLemmas.lean` and
`Rounding/Algorithms.lean`.
-/

@[expose] public section

namespace NumLean.Tensor

open NumLean.KernelLang

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The maximum of the entries of a nonempty vector: `x.mapMax fun v => v`, `NaN`-propagating like `ROps.max`, the fold from
the first entry (`maxEntry_eq_foldl`). -/
@[inline, jit_precompile Float32, Float64] def maxEntry {n : ℕ} (x : R^[n + 1]) : R :=
  x.mapMax fun v => v

/-- The minimum of the entries of a nonempty vector: the negated maximum of the negated entries. At floats it is bit for bit
the fold of `ROps.min` (see `minEntry_eq_foldl` for the exact model and `minEntry_eq_neg_foldl` for the fold of the
definition). -/
@[inline, jit_precompile Float32, Float64] def minEntry {n : ℕ} (x : R^[n + 1]) : R :=
  -(x.mapMax fun v => -v)

/-- The sum of the shifted exponentials `exp (xᵢ - m)`: one `mapSum`, a left-to-right loop from `0`
(`sumExpSub_eq_foldl`). -/
@[inline, jit_precompile Float32, Float64] def sumExpSub {n : ℕ} (x : R^[n + 1]) (m : R) : R :=
  x.mapSum fun v => ROps.exp (v - m)

/-- Max-shifted `logsumexp`: `m + log (Σ exp (xᵢ - m))` with `m = max xᵢ`. -/
def logSumExp {n : ℕ} (x : R^[n + 1]) : R :=
  let m := x.maxEntry
  m + ROps.log (sumExpSub x m)

/-- Max-shifted `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. Two passes after the
maximum: `s` is `sumExpSub x m` (one `mapSum`, nothing stored), and the result is one `map`
`exp (xᵢ - m) / s` (in place into `x` when `x` is not shared). So `exp` is computed twice per entry,
but `x` is read twice and written once, with no intermediate tensor. The two `exp (xᵢ - m)` are the same
rounded value, so the result is the one of storing the exponentials first, bit for bit. The
captured scalars are bound by `have`, so that they are kernel parameters. The value is that of
`getElem_softmax`. -/
@[jit_precompile Float32, Float64] def softmax {n : ℕ} (x : R^[n + 1]) : R^[n + 1] :=
  have m := x.maxEntry
  have s := x.sumExpSub m
  x.map fun v => ROps.exp (v - m) / s

end NumLean.Tensor
