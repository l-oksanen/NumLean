/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Gather.Kernels
public import NumLean.Interface.ArrayTypeLemmas

/-!
# What `Tensor.Internal.gatherKernel` computes

A result of `gatherKernel` is the `ofFnBlocks` of the formula of the gather, with the block of `k` read from the
store of the table: block `k` is the source block `s[k]` (`gatherKernel_eq_some`). The proof is at the level of the storage: the two storages agree element by element
(`ArrayType.ext`); the element `k * width + j` of each is component `j` of its block `k`
(`ArrayType.get_ofFnBlocks`), and the `USize` position of the block base `s[k] * width` and of the component is
exact by the size test of the kernel (`hfit`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger

variable {Ks : Type} {K : Type} [ArrayType Ks K] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- A result of `gatherKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_gatherKernel_eq_some (s : Store ι) (hs : IndexInteger.size s = m) (hm : m < USize.size)
    (width : Nat) (src : Ks) (hsrc : ArrayType.size src = n * width)
    (hb : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), toNat (IndexInteger.uget s k hk) < n)
    {d : Ks} (hd : gatherKernel s hs hm width src hsrc hb = some d) :
    width < USize.size ∧ n * width < USize.size ∧ n < USize.size := by
  unfold gatherKernel at hd
  split at hd
  · assumption
  · cases hd

/-- **The law of `gatherKernel`.** A result is the `m` blocks of `width` scalars whose block `k` is the source
block at the entry `k` of the store `s`. -/
theorem gatherKernel_eq_some (s : Store ι) (hs : IndexInteger.size s = m) (hm : m < USize.size)
    (width : Nat) (src : Ks) (hsrc : ArrayType.size src = n * width)
    (hb : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), toNat (IndexInteger.uget s k hk) < n)
    {d : Ks} (hd : gatherKernel s hs hm width src hsrc hb = some d) :
    d = ArrayType.ofFnBlocks m width
      (fun k : Fin m => (⟨toNat (IndexInteger.uget s k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge hm k.2)),
        hb _ _⟩ : Fin n))
      (fun b j => ArrayType.get src (b.1 * width + j.1) (by
        rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right b.2 j.2)) := by
  have hfit := fit_of_gatherKernel_eq_some s hs hm width src hsrc hb hd
  unfold gatherKernel at hd
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hd
  obtain rfl := Option.some.inj hd
  refine ArrayType.ext (by rw [ArrayType.size_ofFnBlocks, ArrayType.size_ofFnBlocks]) fun i hi => ?_
  have hi' : i < m * width := by rwa [ArrayType.size_ofFnBlocks] at hi
  obtain ⟨k, c, rfl⟩ : ∃ k : Fin m, ∃ c : Fin width, i = k.1 * width + c.1 :=
    ⟨⟨i / width, Nat.div_lt_of_lt_mul_comm hi'⟩,
      ⟨i % width, Nat.mod_lt_of_lt_mul hi'⟩, (Nat.div_add_mod' i width).symm⟩
  rw [ArrayType.get_ofFnBlocks, ArrayType.get_ofFnBlocks]
  -- the exact `USize` position of the block base and of the component
  have hk := toNat_toUSize_lt_size s m k.1 hs.ge hm k.2
  have he := hb _ hk
  have e1 : (toUSize (IndexInteger.uget s k.1.toUSize hk)).toNat = toNat (IndexInteger.uget s k.1.toUSize hk) :=
    toNat_toUSize _ (by have := hfit.2.2; omega)
  have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
  have hxn : (toNat (IndexInteger.uget s k.1.toUSize hk) + 1) * width ≤ n * width := Nat.mul_le_mul_right width he
  rw [Nat.succ_mul] at hxn
  have e2 : (toUSize (IndexInteger.uget s k.1.toUSize hk) * width.toUSize).toNat =
      toNat (IndexInteger.uget s k.1.toUSize hk) * width := by
    rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; have := hfit.2.1; omega), e1, hw]
  have hj' : c.1.toUSize.toNat = c.1 := USize.toNat_toUSize_of_lt _ (Nat.lt_trans c.2 hfit.1)
  have epos : (toUSize (IndexInteger.uget s k.1.toUSize hk) * width.toUSize + c.1.toUSize).toNat =
      toNat (IndexInteger.uget s k.1.toUSize hk) * width + c.1 := by
    rw [USize.toNat_add_of_lt_size (by rw [e2, hj']; have := hfit.2.1; omega), e2, hj']
  dsimp only
  rw [ArrayType.uget_eq]
  exact ArrayType.get_congr _ epos _ _

end Tensor.Internal

end NumLean
