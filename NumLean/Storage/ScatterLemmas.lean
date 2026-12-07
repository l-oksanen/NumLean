/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Scatter

/-!
# The laws of `ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks`

What the scatter of blocks (`Storage/Scatter.lean`) computes, from the order of its loop. A position
`p * width + c` of the destination (`c < width`) is changed only by the blocks `k` that the table sends to the
block `p`, and the result is the `Fin.foldl`, over the table in order, of the conditional updates:

* `get_scatterBlocks`: the element is the last `src[k * width + c]` with `map[k] = p` (a write), started at
  `dst[p * width + c]`;
* `get_scatterAddBlocks`: the element is the fold of `a * src[k * width + c] + acc` over the entries `k` with
  `map[k] = p`, started at `dst[p * width + c]`: the accumulator on the right of the sum. Both hold with
  repeated positions in the table;
* `get_scatterBlocks_of_injective`, `get_scatterBlocks_of_forall_ne`: for a table without repeated positions,
  block `map[k]` of the result is block `k` of `src`, and a block that the table never hits keeps `dst`;
* `size_scatterBlocks`, `size_scatterAddBlocks`: the size of `dst` is kept.

They are the specification of every scatter kernel. They follow from the laws of the loops, in
`Storage/Internal/Scatter.lean`.
-/

@[expose] public section

namespace NumLean

universe u v

namespace ArrayType

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

section Laws

variable {ι : Type} [IndexInteger ι] (src : Ks) (m width : Nat) (map : IndexInteger.Store ι)
  (hmap_size : IndexInteger.size map = m) (hsrc : ArrayType.size src = m * width) (dst : Ks)
  (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map),
    IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
  (hfit : ScatterFit m width (ArrayType.size dst))

/-- The scatter keeps the size of the destination. -/
theorem size_scatterBlocks :
    ArrayType.size (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) = ArrayType.size dst :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w) 0 dst rfl).2

/-- The scatter-add keeps the size of the destination. -/
theorem size_scatterAddBlocks [Mul K] [Add K] (a : K) :
    ArrayType.size (scatterAddBlocks a src m width map hmap_size hsrc dst hmap hfit) =
      ArrayType.size dst :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w) 0 dst rfl).2

/-- **The law of `scatterBlocks`.** Element `p * width + c` (`c < width`) of the result is the fold, over the
table in order, of the writes of `src[k * width + c]` for the entries `k` with `map[k] = p`, started at the
element of `dst`: the last block written to the position `p` wins. It holds with repeated positions in the
table. -/
theorem get_scatterBlocks (p c : Nat) (hc : c < width) (hpc : p * width + c < ArrayType.size dst) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit).symm) =
      Fin.foldl m (fun acc k =>
          if IndexInteger.toNat (IndexInteger.uget map k.1.toUSize
              (IndexInteger.toNat_toUSize_lt_size map m k.1 hmap_size.ge hfit.2.2.2 k.2)) = p then
            ArrayType.get src (k.1 * width + c)
              (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc)
          else acc)
        (ArrayType.get dst (p * width + c) hpc) := by
  have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
  refine (Internal.get_blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1
    hfit.2.2.1 hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w)
    (fun k c' _ => ArrayType.get src (k.1 * width + c')
      (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c'.2))
    ?_ dst rfl p c hc hpc).trans ?_
  · intro k src' dst' hsrcK hsrc' hv hdst out hout j hj
    rw [Internal.get_writeBlock _ _ _ _ _ _ _ _ _ _ _ j hj]
    by_cases h : dst'.toNat ≤ j ∧ j < dst'.toNat + width
    · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
      exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
    · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
  · rfl

/-- **The law of `scatterAddBlocks`.** Element `p * width + c` (`c < width`) of the result is the fold, over the
table in order, of `a * src[k * width + c] + acc` for the entries `k` with `map[k] = p`, started at the
element of `dst`: the accumulator on the right of the sum. It holds with repeated positions in the table. -/
theorem get_scatterAddBlocks [Mul K] [Add K] (a : K) (p c : Nat) (hc : c < width)
    (hpc : p * width + c < ArrayType.size dst) :
    ArrayType.get (scatterAddBlocks a src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterAddBlocks src m width map hmap_size hsrc dst hmap hfit a).symm) =
      Fin.foldl m (fun acc k =>
          if IndexInteger.toNat (IndexInteger.uget map k.1.toUSize
              (IndexInteger.toNat_toUSize_lt_size map m k.1 hmap_size.ge hfit.2.2.2 k.2)) = p then
            a * ArrayType.get src (k.1 * width + c)
              (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 hc) + acc
          else acc)
        (ArrayType.get dst (p * width + c) hpc) := by
  have hw : width.toUSize.toNat = width := USize.toNat_toUSize_of_lt width hfit.1
  refine (Internal.get_blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1
    hfit.2.2.1 hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w)
    (fun k c' acc => a * ArrayType.get src (k.1 * width + c')
      (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 c'.2) + acc)
    ?_ dst rfl p c hc hpc).trans ?_
  · intro k src' dst' hsrcK hsrc' hv hdst out hout j hj
    rw [Internal.get_addBlock _ _ _ _ _ _ _ _ _ _ _ _ j hj]
    by_cases h : dst'.toNat ≤ j ∧ j < dst'.toNat + width
    · rw [dite_eq_left (by rw [hw]; exact h), dite_eq_left h]
      congr 2
      exact ArrayType.get_congr _ (by rw [hsrcK]) _ _
    · rw [dite_eq_right (by rw [hw]; exact h), dite_eq_right h]
  · rfl

/-- **A table without repeated positions.** If no two entries of the table are equal, block `map[k]` of
`scatterBlocks` is block `k` of `src`: element `map[k] * width + c` is `src[k * width + c]`. -/
theorem get_scatterBlocks_of_injective
    (hdist : ∀ (k k' : USize) (hk : k.toNat < IndexInteger.size map) (hk' : k'.toNat < IndexInteger.size map),
      IndexInteger.toNat (IndexInteger.uget map k hk) = IndexInteger.toNat (IndexInteger.uget map k' hk') →
        k = k')
    (k : USize) (hk : k.toNat < IndexInteger.size map) (c : Nat) (hc : c < width) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit)
        (IndexInteger.toNat (IndexInteger.uget map k hk) * width + c)
        (by have := hmap k hk; have := (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit);
            omega) =
      ArrayType.get src (k.toNat * width + c)
        (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right (hmap_size ▸ hk) hc) := by
  have hn := hfit.2.2.2
  have hlt : IndexInteger.toNat (IndexInteger.uget map k hk) * width + c < ArrayType.size dst := by
    have := hmap k hk; omega
  rw [get_scatterBlocks src m width map hmap_size hsrc dst hmap hfit _ c hc hlt]
  refine (Fin.foldl_write_of_eq _ (fun j : Fin m => ArrayType.get src (j.1 * width + c)
    (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 hc)) _ _ ⟨k.toNat, hmap_size ▸ hk⟩ ?_ ?_).trans rfl
  · intro a b hab
    have hab' := hdist _ _ _ _ hab
    exact Fin.ext (by
      rw [← USize.toNat_toUSize_of_lt a.1 (Nat.lt_trans a.2 hn),
        ← USize.toNat_toUSize_of_lt b.1 (Nat.lt_trans b.2 hn), hab'])
  · exact congrArg IndexInteger.toNat (IndexInteger.uget_congr map (USize.ofNat_toNat (x := k)) _ hk)

/-- **A block that the table never hits** keeps the element of `dst`. -/
theorem get_scatterBlocks_of_forall_ne (p c : Nat) (hc : c < width) (hpc : p * width + c < ArrayType.size dst)
    (hne : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) ≠ p) :
    ArrayType.get (scatterBlocks src m width map hmap_size hsrc dst hmap hfit) (p * width + c)
        (hpc.trans_eq (size_scatterBlocks src m width map hmap_size hsrc dst hmap hfit).symm) =
      ArrayType.get dst (p * width + c) hpc := by
  rw [get_scatterBlocks src m width map hmap_size hsrc dst hmap hfit p c hc hpc]
  exact Fin.foldl_write_of_forall_ne _ (fun j : Fin m => ArrayType.get src (j.1 * width + c)
    (by rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 hc)) _ _ fun k => hne _ _

end Laws


end ArrayType

end NumLean
