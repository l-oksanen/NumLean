/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.BufferBuild

/-!
# `Buffer.replicate` in bulk

The run-time machinery of `Buffer.replicate` (`NumLean/Storage/Buffer/Build.lean`) for a buffer of many elements:

* `Buffer.zeroEncoded x`: whether `x` is encoded as `n` zero bytes (`ByteRepr.write` of `x` into zero bytes leaves
  them zero). Then `m` copies of `x` are `m * n` zero bytes, one `memset` (`Bytes.zeros`): `0` of `Float32` and
  `Float64` is encoded so, and every fresh output of a kernel starts from it;
* `Buffer.replicateBlocks m x`: otherwise, a block of `replicateBlock` copies written one by one (into a
  zeroed block), then appended
  whole (one `memcpy` each, in place: the result has the capacity of `m` elements from the start) until `m`
  elements are written;
* `Buffer.replicateBulk m x`: the choice of the two.

Nothing here is trusted: `Bytes.zeros` and the appends are the existing primitives. The theorems:
`size_replicateBulk`, `get_replicateBulk` (every element is `x`), proved from `ByteRepr.read_congr_offset` (a
read depends only on its bytes) and `read_write`.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Bytes

theorem data_zeros : ∀ k : Nat, (zeros k).data = Array.replicate k 0
  | 0 => rfl
  | k + 1 => by rw [zeros, ByteArray.data_push, data_zeros k, Array.replicate_succ]

theorem getElem?_zeros (k : Nat) {j : Nat} (h : j < k) : (zeros k)[j]? = some 0 := by
  rw [getElem?_pos _ _ (by simp; omega)]
  simp [ByteArray.getElem_eq_getElem_data, data_zeros]

end Bytes

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Whether the bytes `j < k` of `bs` are zero. -/
def allZeroBelow (bs : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => bs[k]? == some 0 && allZeroBelow bs k

theorem Lemmas.allZeroBelow_spec (bs : ByteArray) :
    ∀ (k : Nat), allZeroBelow bs k = true → ∀ j, j < k → bs[j]? = some 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [allZeroBelow, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hjk : j = k
    · subst hjk; exact h.1
    · exact allZeroBelow_spec bs k h.2 j (by omega)

/-- The encoding of `x`: `ByteRepr.write` of `x` into `n` zero bytes. -/
def encoding (x : K) : ByteArray :=
  write (Bytes.zeros n) 0 x (by simp)

/-- **Whether `x` is encoded as `n` zero bytes.** -/
def zeroEncoded (x : K) : Bool :=
  allZeroBelow (encoding x) n

/-- The number of copies of `x` written one by one by `replicateBlocks`; the rest is appended in blocks of
this many. -/
def replicateBlock : Nat := 256

/-- `acc` followed by blocks of `blk`, as many as fit in `m` elements, then the first elements of `blk` up to
`m` elements in all. -/
def replicateBlocks.go (blk : Buffer K) (m : Nat) (acc : Buffer K) : Nat → Buffer K
  | 0 => acc.append (blk.extract 0 (m - acc.size))
  | fuel + 1 =>
    if acc.size + blk.size ≤ m then go blk m (acc.append blk) fuel
    else acc.append (blk.extract 0 (m - acc.size))

/-- The block of `replicateBlocks`: `replicateBlock` copies of `x`, one write each, into zeroed memory. -/
def replicateBlockOf (x : K) : Buffer K :=
  ofFnInPlaceGen (m := replicateBlock) (ofByteArray (Bytes.zeros (replicateBlock * n)) : Buffer (Uninitialized n))
    (fun _ _ => x) (fun _ => x) (by simp [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)])

/-- **`m` copies of `x` by blocks**: `replicateBlock` copies written one by one, then appended whole. -/
@[inline] def replicateBlocks (m : Nat) (x : K) : Buffer K :=
  replicateBlocks.go (replicateBlockOf x) m (emptyWithCapacity m) (m / replicateBlock + 1)

/-- **`m` copies of `x` in bulk**: `m * n` zero bytes when `x` is encoded as zeros (one `memset`), blocks
otherwise. -/
@[inline] def replicateBulk (m : Nat) (x : K) : Buffer K :=
  if zeroEncoded x then ofByteArray (Bytes.zeros (m * n)) else replicateBlocks m x

/-! ### Laws -/

theorem Lemmas.get_zeros_of_zeroEncoded (x : K) (hx : zeroEncoded x = true) (m i : Nat)
    (h : i < (ofByteArray (Bytes.zeros (m * n)) : Buffer K).size) :
    (ofByteArray (Bytes.zeros (m * n)) : Buffer K).get i h = x := by
  rw [get_ofByteArray]
  have hz := allZeroBelow_spec _ _ hx
  have e : read (encoding x) 0 (by simp [encoding, size_write]) = x := read_write
  rw [← e]
  apply read_congr_offset
  intro j hj
  have hs : i * n + j < m * n := by
    have := Nat.mul_add_le_of_lt_div h
    simp only [Bytes.size_zeros] at this
    omega
  rw [Bytes.getElem?_zeros _ hs, Nat.zero_add, hz j hj]

theorem Lemmas.size_replicateBlockOf (x : K) :
    (replicateBlockOf x).size = replicateBlock := by
  simp [replicateBlockOf]

theorem Lemmas.get_replicateBlockOf (x : K) (i : Nat)
    (h : i < (replicateBlockOf x).size) :
    (replicateBlockOf x).get i h = x :=
  get_ofFnInPlaceGen (g := fun _ => x) _ _ (fun _ _ => rfl) _ _ _

theorem Lemmas.go_spec (x : K) (blk : Buffer K) (hb : ∀ i h, blk.get i h = x) (hbs : 0 < blk.size)
    (m : Nat) : ∀ (fuel : Nat) (acc : Buffer K), (∀ i h, acc.get i h = x) → acc.size ≤ m →
      m - acc.size < (fuel + 1) * blk.size →
      (replicateBlocks.go blk m acc fuel).size = m ∧
        ∀ i h, (replicateBlocks.go blk m acc fuel).get i h = x
  | 0, acc, ha, hs, hf => by
    have hm : m - acc.size ≤ blk.size := by omega
    refine ⟨by simp only [replicateBlocks.go, size_append, size_extract]; omega, fun i h => ?_⟩
    simp only [replicateBlocks.go] at h ⊢
    by_cases hi : i < acc.size
    · rw [get_append_left _ _ hi]; exact ha _ _
    · rw [get_append_right _ _ (by omega), get_extract]; exact hb _ _
  | fuel + 1, acc, ha, hs, hf => by
    simp only [replicateBlocks.go]
    split
    · next hle =>
      apply go_spec x blk hb hbs m fuel
      · intro i h
        by_cases hi : i < acc.size
        · rw [get_append_left _ _ hi]; exact ha _ _
        · rw [get_append_right _ _ (by omega)]; exact hb _ _
      · simp only [size_append]; omega
      · simp only [size_append]
        have : (fuel + 1 + 1) * blk.size = (fuel + 1) * blk.size + blk.size := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    · next hgt =>
      refine ⟨by simp only [size_append, size_extract]; omega, fun i h => ?_⟩
      by_cases hi : i < acc.size
      · rw [get_append_left _ _ hi]; exact ha _ _
      · rw [get_append_right _ _ (by omega), get_extract]; exact hb _ _

theorem Lemmas.replicateBlocks_spec (m : Nat) (x : K) :
    (replicateBlocks m x).size = m ∧ ∀ i h, (replicateBlocks m x).get i h = x := by
  have hbs : (replicateBlockOf x).size = replicateBlock := size_replicateBlockOf x
  unfold replicateBlocks
  apply go_spec x _ (get_replicateBlockOf x) (by rw [hbs]; decide) m
  · intro i h; simp at h
  · simp
  · simp only [size_emptyWithCapacity, Nat.sub_zero, hbs]
    have h1 := Nat.lt_div_mul_add (a := m) (b := replicateBlock) (by decide)
    have h2 : (m / replicateBlock + 1) * replicateBlock = m / replicateBlock * replicateBlock + replicateBlock :=
      Nat.add_one_mul _ _
    have h3 : (m / replicateBlock + 1 + 1) * replicateBlock = (m / replicateBlock + 1) * replicateBlock + replicateBlock :=
      Nat.add_one_mul _ _
    omega

@[simp] theorem Lemmas.size_replicateBulk (m : Nat) (x : K) : (replicateBulk m x).size = m := by
  unfold replicateBulk
  split
  · simp [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]
  · exact (replicateBlocks_spec m x).1

theorem Lemmas.get_replicateBulk (m : Nat) (x : K) (i : Nat) (h : i < (replicateBulk m x).size) :
    (replicateBulk m x).get i h = x := by
  unfold replicateBulk at h ⊢
  split
  · next hz => exact get_zeros_of_zeroEncoded x hz m i _
  · exact (replicateBlocks_spec m x).2 _ _

end Buffer

end NumLean
