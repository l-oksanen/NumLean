/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.Internal.LayoutInjective
public import NumLean.Index.Internal.LayoutRange

/-!
# Lemmas on bounded affine maps and layouts

The lemmas on `Tensor.Layout.id` (`injective_id`, `mem_rangeNat_id`, `rangeNatInv_id`). It serves
`Tensor.Layout` in `NumLean/Index/Layout.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor

theorem Layout.Lemmas.injective_id {p : Rank} (shape : Shape p) : (Layout.id shape).Injective :=
  FinHTupleMap.Lemmas.injective_id shape

open NumLean.Tensor.Layout.Lemmas

@[simp]
theorem Layout.Lemmas.mem_rangeNat_id {n idx : Nat} (h : idx < n) : idx ∈ (Layout.id h(n)).rangeNat :=
  ⟨⟨h(idx), by simpa using h⟩, by simp⟩

@[simp]
theorem Layout.Lemmas.rangeNatInv_id {n idx : Nat} (h : idx ∈ (Layout.id h(n)).rangeNat) :
    (((Layout.id h(n)).rangeNatInv idx h).val : Nat) = idx := by
  simpa using (NumLean.FinHTupleMap.Lemmas.eval_rangeNatInv (Layout.id h(n))) idx h

end Tensor

end NumLean
