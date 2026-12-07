/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.BufferBuild

/-!
# The block-wise construction of a `Buffer`

The loops, invariants and run-time machinery of `Buffer.ofFnBlocksInPlace` and `Buffer.ofFnBlocks` of
`NumLean/Storage/Buffer/Build.lean`: `Buffer.ofFnBlocks.inner` and `Buffer.ofFnBlocks.loop` with their
`size_*` and `read_*` invariants, `Buffer.ofFnBlocksBytes` with `size_ofFnBlocksBytes`,
`get_ofFnBlocksBytes` and `ofFnBlocksBytes_congr`, `Buffer.ofFnBlocksInPlaceCore` and the `unsafe`
`Buffer.ofFnBlocksInPlaceImpl`. A loop evaluates the block value `f i` once per block and the
component extraction `g` once per element.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-! ### Block-wise construction -/

/-- Writes `g x j` at the elements `base + j` for `j, j + 1, …, w - 1` of `bs`. -/
@[specialize] def ofFnBlocks.inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) : ByteArray :=
  if hj : j < wu then
    have hj' : j.toNat < w := hwu ▸ USize.lt_iff_toNat_lt.mp hj
    have he : (base + j).toNat = base.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    inner g x wu hwu base hbu (j + 1)
      (uwriteElem bs (base + j) (g x ⟨j.toNat, hj'⟩)
        (by
          rw [he]
          exact Nat.le_trans (Nat.mul_add_le_mul_of_lt n (Nat.add_lt_add_left hj' _)) hs))
      (by rw [size_uwriteElem]; exact hs)
  else
    bs
termination_by w - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  omega

omit [NeZero n] in
theorem Lemmas.size_ofFnBlocks_inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) :
    (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size = bs.size := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' he ih => rw [ih, size_uwriteElem]
  | case2 => rfl

omit [NeZero n] in
/-- `ofFnBlocks.inner` does not change the elements below `base`. -/
theorem Lemmas.read_ofFnBlocks_inner_of_lt {α : Type} {w : Nat} (g : α → Fin w → K) (x : α)
    (wu : USize) (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size)
    (j : USize) (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) {e : Nat}
    (he : e < base.toNat) (h : e * n + n ≤ (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size)
    (h' : e * n + n ≤ bs.size) :
    (read (ofFnBlocks.inner g x wu hwu base hbu j bs hs) (e * n) h : K) = read bs (e * n) h' := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' hbj ih =>
    rw [ih h (by simpa using h')]
    simp only [uwriteElem_eq]
    exact read_write_of_disjoint (W := K) _ _ (Or.inl (Nat.mul_add_le_mul_of_lt n (by omega)))
  | case2 => rfl

omit [NeZero n] in
/-- After `ofFnBlocks.inner` from `j`, element `base + b` (`b < w`) is `g x b` if it was for
`b < j`. -/
theorem Lemmas.read_ofFnBlocks_inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) {b : Nat} (hb : b < w)
    (hbs : ∀ (_ : b < j.toNat) (h' : (base.toNat + b) * n + n ≤ bs.size),
      (read bs ((base.toNat + b) * n) h' : K) = g x ⟨b, hb⟩)
    (h : (base.toNat + b) * n + n ≤ (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size) :
    (read (ofFnBlocks.inner g x wu hwu base hbu j bs hs) ((base.toNat + b) * n) h : K) =
      g x ⟨b, hb⟩ := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' hbj ih =>
    apply ih
    intro hb' h'
    rw [USize.toNat_add_one_of_lt hj] at hb'
    simp only [uwriteElem_eq]
    by_cases hbj' : b = j.toNat
    · subst hbj'
      rw [ByteRepr.read_eq_of_offset_eq (off' := (base + j).toNat * n) (by rw [hbj]) _
        (by simpa [hbj] using h'), read_write]
    · rw [read_write_of_disjoint (W := K) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n (by omega))]
      exact hbs (by omega) (by simpa using h')
  | case2 j bs hs hj =>
    have : ¬ j.toNat < w := fun h => hj (USize.lt_iff_toNat_lt.mpr (hwu ▸ h))
    exact hbs (by omega) h

/-- Writes the blocks `i, i + 1, …` below `m` (`g (f i) j` at element `i * w + j`) of `bs`, where
`k = i * w` is the first element of block `i` and `mu = m * w` the number of elements. The block
value `f i` is evaluated once per block, before the inner loop. -/
@[specialize] def ofFnBlocks.loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) : ByteArray :=
  if hlt : k < mu then
    have hkm : k.toNat < m * w := hmu ▸ USize.lt_iff_toNat_lt.mp hlt
    have hi : i.toNat < m := Nat.lt_of_mul_lt_mul_right (hk ▸ hkm)
    have hkw : k.toNat + w ≤ m * w := hk ▸ Nat.mul_add_le_mul_of_lt w hi
    have hmu' : m * w < USize.size := hmu ▸ mu.toNat_lt_size
    let x := f ⟨i.toNat, hi⟩
    loop f g mu hmu wu hwu (i + 1) (k + wu) (by
        have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
        have hi1 : i < mu := USize.lt_iff_toNat_lt.mpr (by
          rw [hmu]; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) (hk ▸ hkm))
        rw [USize.toNat_add_of_lt_size (by omega), USize.toNat_add_one_of_lt hi1, hwu, Nat.succ_mul, hk])
      (ofFnBlocks.inner g x wu hwu k (by omega) 0 bs
        (Nat.le_trans (Nat.mul_le_mul_right _ hkw) hs))
      (by rw [size_ofFnBlocks_inner]; exact hs)
  else
    bs
termination_by m * w - k.toNat
decreasing_by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
  rw [USize.toNat_add_of_lt_size (by omega), hwu]
  omega

omit [NeZero n] in
theorem Lemmas.size_ofFnBlocks_loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) :
    (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs).size = bs.size := by
  fun_induction ofFnBlocks.loop with
  | case1 i k hk bs hs hlt hkm hi hkw hmu' x ih => rw [ih, size_ofFnBlocks_inner]
  | case2 => rfl

omit [NeZero n] in
/-- After `ofFnBlocks.loop` from block `i`, element `a * w + b` is `g (f a) b` if it was for
`a < i`. -/
theorem Lemmas.read_ofFnBlocks_loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) {a b : Nat}
    (ha : a < m) (hb : b < w)
    (hbs : ∀ (_ : a < i.toNat) (h' : (a * w + b) * n + n ≤ bs.size),
      (read bs ((a * w + b) * n) h' : K) = g (f ⟨a, ha⟩) ⟨b, hb⟩)
    (h : (a * w + b) * n + n ≤ (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs).size) :
    (read (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs) ((a * w + b) * n) h : K) =
      g (f ⟨a, ha⟩) ⟨b, hb⟩ := by
  fun_induction ofFnBlocks.loop with
  | case1 i k hk bs hs hlt hkm hi hkw hmu' x ih =>
    have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
    have hi1 : i < mu := USize.lt_iff_toNat_lt.mpr (by
      rw [hmu]; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) (hk ▸ hkm))
    apply ih
    intro ha' h'
    rw [USize.toNat_add_one_of_lt hi1] at ha'
    by_cases hai : a = i.toNat
    · subst hai
      have hoff : (i.toNat * w + b) * n = (k.toNat + b) * n := by rw [hk]
      rw [ByteRepr.read_eq_of_offset_eq hoff _ (by rw [← hoff]; simpa using h')]
      exact read_ofFnBlocks_inner g (f ⟨i.toNat, hi⟩) wu hwu k _ 0 bs _ hb
        (fun h => absurd h (by simp)) _
    · have hlt' : a * w + b < k.toNat := by
        rw [hk]
        exact Nat.mul_add_lt_mul_of_lt_of_lt_right (by omega) hb
      rw [read_ofFnBlocks_inner_of_lt _ _ _ _ _ _ _ _ _ hlt' _
        (by simpa [size_ofFnBlocks_inner] using h')]
      exact hbs (by omega) _
  | case2 i k hk bs hs hlt =>
    have hkm : ¬ k.toNat < m * w := fun h => hlt (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    have : m ≤ i.toNat := by
      rw [hk] at hkm
      exact Nat.le_of_mul_le_mul_right (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
    exact hbs (by omega) h

/-- The blocks written over `bs` when `bs` holds exactly `m * w` elements. The spec fallback is
for sizes that no allocation can hold. -/
@[inline] def ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) : Buffer K :=
  if hs : bs.size / n = m * w then
    if hm : m * w < USize.size ∧ w < USize.size then
      ofByteArray (ofFnBlocks.loop f g (USize.ofNatLT (m * w) hm.1) USize.toNat_ofNatLT
        (USize.ofNatLT w hm.2) USize.toNat_ofNatLT 0 0 (by simp) bs
        (hs ▸ Nat.div_mul_le_self _ _))
    else
      ofArray (Array.ofFn (ArrayType.flatten f g))
  else
    ofArray #[]

theorem Lemmas.size_ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) (hs : bs.size / n = m * w) : (ofFnBlocksBytes f g bs).size = m * w := by
  rw [ofFnBlocksBytes, dite_eq_left hs]
  split
  · simp [size_ofFnBlocks_loop, hs]
  · simp

/-- Element `e = i * w + j` of `ofFnBlocksBytes` is `g (f i) j`. -/
theorem Lemmas.get_ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) (hs : bs.size / n = m * w) (e : Nat) (he : e < m * w) :
    ∀ h : e < (ofFnBlocksBytes f g bs).size,
      (ofFnBlocksBytes f g bs).get e h = ArrayType.flatten f g ⟨e, he⟩ := by
  by_cases hm : m * w < USize.size ∧ w < USize.size
  · rw [ofFnBlocksBytes, dite_eq_left hs, dite_eq_left hm]
    intro h
    rw [get_ofByteArray]
    have ha := Nat.div_lt_of_lt_mul_comm he
    have hb := Nat.mod_lt_of_lt_mul he
    have hoff : e * n = (e / w * w + e % w) * n := by rw [Nat.div_add_mod']
    rw [ByteRepr.read_eq_of_offset_eq hoff _ (by rw [← hoff]; exact Nat.mul_add_le_of_lt_div h)]
    exact read_ofFnBlocks_loop f g _ _ _ _ 0 0 _ bs _ ha hb (fun h => absurd h (by simp)) _
  · rw [ofFnBlocksBytes, dite_eq_left hs, dite_eq_right hm]
    intro h
    rw [get_ofArray]
    simp

/-- The result of `ofFnBlocksBytes` depends only on the number of elements of `bs`. -/
theorem Lemmas.ofFnBlocksBytes_congr {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    {a b : ByteArray} (hab : a.size / n = b.size / n) :
    ofFnBlocksBytes f g a = ofFnBlocksBytes f g b := by
  by_cases ha : a.size / n = m * w
  · have hb : b.size / n = m * w := hab ▸ ha
    refine ext_get ((size_ofFnBlocksBytes f g a ha).trans (size_ofFnBlocksBytes f g b hb).symm)
      fun e hea heb => ?_
    have he : e < m * w := size_ofFnBlocksBytes f g a ha ▸ hea
    rw [get_ofFnBlocksBytes f g a ha e he, get_ofFnBlocksBytes f g b hb e he]
  · rw [ofFnBlocksBytes, ofFnBlocksBytes, dite_eq_right ha,
      dite_eq_right fun hb => ha (hab.trans hb)]

/-- `ofFnBlocksInPlace` without the run-time choice of memory. -/
@[inline] def ofFnBlocksInPlaceCore (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) : Buffer K :=
  Quot.lift (ofFnBlocksBytes f g) (fun _ _ h => ofFnBlocksBytes_congr f g h.1) xs

/-- Reuses the memory of `xs` when it is exclusive, else starts from a fresh uninitialised
allocation of the same size, and runs the loop directly: at run time `m * w < USize.size` and `xs`
holds `m * w` elements, so `ofFnBlocksBytes` would take this branch. When `m * w = 0` the loop does
not start, so `w.toUSize` is only used when `w ≤ m * w`. -/
@[inline] unsafe def ofFnBlocksInPlaceImpl (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (_h : xs.size = m * w) : Buffer K :=
  ofByteArray (ofFnBlocks.loop f g (m * w).toUSize lcProof w.toUSize lcProof 0 0 lcProof
    (Bytes.unshareUninit (unsafeToByteArray xs)) lcProof)

end Buffer

end NumLean
