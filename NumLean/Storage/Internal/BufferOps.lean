/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas

/-!
# Byte helpers of the `Buffer` operations

The bodies of the updates and size-changing operations of `NumLean/Storage/Buffer/Ops.lean` work on
the representing bytes, and each is lifted over the quotient `Buffer.Rel`. This file has the parts
they use, with their laws: `Buffer.Lemmas.rel_write` (writing the same element at the same index respects
`Rel`), the run-time body `Buffer.setBangImpl` of `Buffer.set!`, and the byte operations
`Buffer.trimBytes`, `Buffer.pushBytes`, `Buffer.pushAtBytes` (with the body `Buffer.pushAtBody` of
`Buffer.pushAt` and the helpers `Buffer.growCold`, `Buffer.endCold` of its cold branch),
`Buffer.popBytes`, `Buffer.appendBytes`, `Buffer.extractBytes` and `Buffer.copyRangeBytes` with their
`size_*` and `read_*` lemmas and the facts that they respect `Rel` (`Buffer.Lemmas.rel_copyRangeBytes_src`,
`Buffer.Lemmas.rel_copyRangeBytes_dst`).
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

omit [NeZero n] in
/-- Writing the same element at the same index respects `Rel`. -/
theorem Lemmas.rel_write {a b : ByteArray} (hab : Rel K a b) (i : Nat) (x : K)
    (ha : i * n + n ≤ a.size) (hb : i * n + n ≤ b.size) :
    Rel K (write a (i * n) x ha) (write b (i * n) x hb) := by
  refine ⟨by simpa using hab.1, fun k hka hkb => ?_⟩
  have hka' : k < a.size / n := by simpa using hka
  have hkb' : k < b.size / n := by simpa using hkb
  by_cases hki : k = i
  · subst hki
    rw [read_write, read_write]
  · have hd := Nat.mul_add_le_or_mul_add_le_of_ne n hki
    rw [read_write_of_disjoint (W := K) _ _ hd, read_write_of_disjoint (W := K) _ _ hd]
    exact hab.2 k hka' hkb'

/-- `set!` at run time: one scalar bounds test (`Bytes.ltSizeDiv`) and the unchecked write, in place
when the buffer is exclusive (`uwriteElem` copies a shared array first); out of bounds the buffer
itself is returned, with no panic. Not inlined by Lean but specialised to `K`, like `getBangImpl`.
Sound because `Bytes.ltSizeDiv` has just checked `i < bs.size / nUSize`, which is `i < bs.size / n`
(`ByteRepr.nUSize_eq`; a byte array has fewer than `USize.size` bytes): the `lcProof` bound of
`uwriteElem` holds and the index is a scalar below the byte size, as `Bytes.unboxIndex` needs. The
byte array is the representation of `xs`, and the result is again the representation of a buffer
(`ofByteArray`). -/
@[noinline, specialize] unsafe def setBangImpl (xs : Buffer K) (i : Nat) (x : K) : Buffer K :=
  let bs := unsafeToByteArray xs
  if Bytes.ltSizeDiv bs i (nUSize (X := K)) then
    ofByteArray (uwriteElem bs (Bytes.unboxIndex i) x lcProof)
  else xs

/-! ### Size-changing operations

The representing bytes may have trailing bytes after the last whole element, so `push` and
`append` first cut them off (`trimBytes`, in place for an exclusive array). -/

/-- The bytes of the whole elements of `bs`, i.e. its first `bs.size / n * n` bytes. -/
@[inline] def trimBytes (n : Nat) (bs : ByteArray) : ByteArray :=
  Bytes.shrink bs (bs.size / n * n) (Nat.div_mul_le_self _ _)

@[simp] theorem Lemmas.size_trimBytes (n : Nat) (bs : ByteArray) :
    (trimBytes n bs).size = bs.size / n * n :=
  Bytes.size_shrink ..

omit [NeZero n] in
theorem Lemmas.read_trimBytes (bs : ByteArray) {i : Nat} (hi : i < bs.size / n)
    (h : i * n + n ≤ (trimBytes n bs).size) :
    (read (trimBytes n bs) (i * n) h : K) = read bs (i * n) (Nat.mul_add_le_of_lt_div hi) :=
  read_congr fun _ _ hj =>
    Bytes.getElem?_shrink _ _ _ (Nat.lt_of_lt_of_le hj (Nat.mul_add_le_mul_of_lt n hi))

/-- `bs` cut to its whole elements, followed by `x`. -/
@[inline] def pushBytes (bs : ByteArray) (x : K) : ByteArray :=
  -- the offset is computed from `bs`, so that the trimmed array stays exclusive for `pushZeros`
  write (Bytes.pushZeros (trimBytes n bs) n) (bs.size / n * n) x (by simp)

omit [NeZero n] in
@[simp] theorem Lemmas.size_pushBytes (bs : ByteArray) (x : K) :
    (pushBytes bs x).size = bs.size / n * n + n := by
  simp [pushBytes]

theorem Lemmas.size_pushBytes_div (bs : ByteArray) (x : K) :
    (pushBytes bs x).size / n = bs.size / n + 1 := by
  rw [size_pushBytes, ← Nat.succ_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem Lemmas.read_pushBytes_lt (bs : ByteArray) (x : K) {i : Nat} (hi : i < bs.size / n)
    (h : i * n + n ≤ (pushBytes bs x).size) :
    (read (pushBytes bs x) (i * n) h : K) = read bs (i * n) (Nat.mul_add_le_of_lt_div hi) := by
  have hle := Nat.mul_add_le_mul_of_lt n hi
  have hd : i * n + n ≤ (trimBytes n bs).size := by simpa using hle
  refine (read_write_of_disjoint (W := K) (bs := Bytes.pushZeros (trimBytes n bs) n)
    (off := bs.size / n * n) (by simp) (by rw [Bytes.size_pushZeros]; omega)
    (Or.inl hle)).trans ?_
  refine (read_congr (bs' := trimBytes n bs) (h' := hd) fun j _ hj =>
    Bytes.getElem?_pushZeros_of_lt _ _ (by omega)).trans ?_
  exact read_trimBytes bs hi hd

omit [NeZero n] in
theorem Lemmas.read_pushBytes_eq (bs : ByteArray) (x : K) {i : Nat} (hi : i = bs.size / n)
    (h : i * n + n ≤ (pushBytes bs x).size) :
    (read (pushBytes bs x) (i * n) h : K) = x := by
  refine (ByteRepr.read_eq_of_offset_eq (off' := bs.size / n * n) (by rw [hi]) h (by simp)).trans ?_
  exact read_write

/-- `bs` followed by `n` zero bytes, with `x` written at the byte offset `o` (a `USize`): the bytes of
`Buffer.pushAt`. Trailing bytes of `bs` (after its last whole element) are not cut, so no `Nat`
arithmetic forms a size: at `o = bs.size / n * n` the write of `x` covers them, and as many zero bytes
are left after it as trailing bytes, which `Rel` does not see. In place when `bs` is exclusive and has
the capacity (`Bytes.pushZeros`). -/
@[inline] def pushAtBytes (bs : ByteArray) (o : USize) (x : K) (ho : o.toNat ≤ bs.size) : ByteArray :=
  uwrite (Bytes.pushZeros bs n) o x (by rw [Bytes.size_pushZeros]; omega)

/-- At the offset of the first byte after the last whole element, `pushAtBytes` is `pushBytes`. -/
theorem Lemmas.rel_pushAtBytes (bs : ByteArray) (o : USize) (x : K) (ho : o.toNat = bs.size / n * n) :
    Rel K (pushAtBytes bs o x (ho ▸ Nat.div_mul_le_self _ _)) (pushBytes bs x) := by
  have hsz : (pushAtBytes bs o x (ho ▸ Nat.div_mul_le_self _ _)).size = bs.size + n := by
    simp [pushAtBytes, uwrite_eq]
  have hd : (bs.size + n) / n = bs.size / n + 1 := Nat.add_div_right _ (Nat.pos_of_neZero n)
  have hdm := Nat.div_mul_le_self bs.size n
  refine ⟨by rw [hsz, size_pushBytes_div, hd], fun i ha _ => ?_⟩
  rw [hsz, hd] at ha
  by_cases hi : i < bs.size / n
  · rw [read_pushBytes_lt _ _ hi]
    have hle := Nat.mul_add_le_mul_of_lt n hi
    simp only [pushAtBytes, uwrite_eq]
    refine (read_write_of_disjoint (W := K) (h' := by rw [Bytes.size_pushZeros]; omega) _
      (Or.inl (by omega))).trans ?_
    exact read_congr fun j _ hj => Bytes.getElem?_pushZeros_of_lt _ _ (by omega)
  · rw [read_pushBytes_eq _ _ (by omega)]
    simp only [pushAtBytes, uwrite_eq]
    refine (ByteRepr.read_eq_of_offset_eq (off' := o.toNat) (by rw [ho]; congr 1; omega) _
      (by simp; omega)).trans ?_
    exact read_write

omit [ByteRepr K n] [NeZero n] in
/-- The bytes of the whole elements of `bs` followed by `n` zero bytes, the room of a pushed element:
`pushBytes` without the write of the element. The cold branch of `Buffer.pushAt` (a product `k * n` that wraps
in `USize`, which no buffer reaches at run time). It takes the element size `n`, not an instance, and is not
inlined, so that this dead branch adds no `Nat` operation, no instance object and no boxed element to the code
of the caller: the element is written there, through the instance (`write`), at the offset `endCold n bs`. -/
@[noinline] def growCold (n : Nat) (bs : ByteArray) : ByteArray :=
  Bytes.pushZeros (trimBytes n bs) n

omit [ByteRepr K n] [NeZero n] in
/-- `bs.size / n * n`, the offset of the first byte after the last whole element of `bs`: the offset of the
write in the cold branch of `Buffer.pushAt`. Not inlined, as `growCold`. -/
@[noinline] def endCold (n : Nat) (bs : @& ByteArray) : Nat := bs.size / n * n

omit [ByteRepr K n] [NeZero n] in
/-- The element written at `endCold n bs` fits in `growCold n bs`. -/
theorem Lemmas.endCold_add_le_size_growCold (n : Nat) (bs : ByteArray) :
    endCold n bs + n ≤ (growCold n bs).size := by
  simp [endCold, growCold]

/-- The body of `Buffer.pushAt` on the bytes `bs` of a buffer of `k` elements: `pushAtBytes` at the
`USize` offset `k * n`, when `n` fits a `USize` and the product does not wrap, and otherwise `pushBytes`,
written as the out-of-line `growCold` and `endCold` and the write of `x` at the `Nat` offset.
At a literal `n` the test of `n` folds away and the overflow test is a shift and a comparison; in code
specialised over a `ByteRepr` instance, where `n` is a run-time argument, the test of `n` is computed
(`USize.ofNat`, `USize.toNat` and a `Nat` comparison, no `Nat` product or quotient). -/
@[inline] def pushAtBody (bs : ByteArray) (k : USize) (x : K) (h : k.toNat = bs.size / n) :
    Buffer K :=
  if n.toUSize.toNat = n ∧ k * n.toUSize / n.toUSize = k then
    ofByteArray (pushAtBytes bs (k * n.toUSize) x (by
      have h1 := USize.toNat_mul_toUSize_le k n
      have h2 := Nat.div_mul_le_self bs.size n
      rw [← h] at h2
      omega))
  else
    let o := endCold n bs
    ofByteArray (write (growCold n bs) o x (endCold_add_le_size_growCold n bs))

/-- `pushAtBody` is `push` on the bytes. -/
theorem Lemmas.pushAtBody_eq (bs : ByteArray) (k : USize) (x : K) (h : k.toNat = bs.size / n) :
    pushAtBody bs k x h = ofByteArray (pushBytes bs x) := by
  unfold pushAtBody
  split
  · rename_i ho
    exact Quot.sound (rel_pushAtBytes bs _ x (by
      rw [USize.toNat_mul_toUSize_of_div_eq ho.1 ho.2, h]))
  · rfl

/-- The first `bs.size / n - 1` elements of `bs`. -/
@[inline] def popBytes (n : Nat) (bs : ByteArray) : ByteArray :=
  Bytes.shrink bs ((bs.size / n - 1) * n)
    (Nat.le_trans (Nat.mul_le_mul_right n (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _))

theorem Lemmas.size_popBytes_div (bs : ByteArray) : (popBytes n bs).size / n = bs.size / n - 1 := by
  simp only [popBytes, Bytes.size_shrink]
  rw [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem Lemmas.read_popBytes (bs : ByteArray) {i : Nat} (hi : i < bs.size / n - 1)
    (h : i * n + n ≤ (popBytes n bs).size) :
    (read (popBytes n bs) (i * n) h : K) = read bs (i * n) (Nat.mul_add_le_of_lt_div (by omega)) :=
  read_congr fun _ _ hj =>
    Bytes.getElem?_shrink _ _ _ (Nat.lt_of_lt_of_le hj (Nat.mul_add_le_mul_of_lt n hi))

/-- The whole elements of `a` followed by the whole elements of `b`. -/
@[inline] def appendBytes (n : Nat) (a b : ByteArray) : ByteArray :=
  trimBytes n a ++ trimBytes n b

theorem Lemmas.size_appendBytes_div (a b : ByteArray) :
    (appendBytes n a b).size / n = a.size / n + b.size / n := by
  simp only [appendBytes, ByteArray.size_append, size_trimBytes]
  rw [← Nat.add_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem Lemmas.read_appendBytes_left (a b : ByteArray) {i : Nat} (hi : i < a.size / n)
    (h : i * n + n ≤ (appendBytes n a b).size) :
    (read (appendBytes n a b) (i * n) h : K) = read a (i * n) (Nat.mul_add_le_of_lt_div hi) := by
  have hd : i * n + n ≤ (trimBytes n a).size := by simpa using Nat.mul_add_le_mul_of_lt n hi
  refine (read_congr (bs' := trimBytes n a) (h' := hd) fun j _ hj =>
    ByteArray.getElem?_append_left _ _ (by omega)).trans ?_
  exact read_trimBytes a hi hd

omit [NeZero n] in
theorem Lemmas.read_appendBytes_right (a b : ByteArray) {i : Nat} (hi₁ : a.size / n ≤ i)
    (hi₂ : i - a.size / n < b.size / n) (h : i * n + n ≤ (appendBytes n a b).size) :
    (read (appendBytes n a b) (i * n) h : K) =
      read b ((i - a.size / n) * n) (Nat.mul_add_le_of_lt_div hi₂) := by
  have hd : (i - a.size / n) * n + n ≤ (trimBytes n b).size := by
    simpa using Nat.mul_add_le_mul_of_lt n hi₂
  have hoff : i * n = (trimBytes n a).size + (i - a.size / n) * n := by
    rw [size_trimBytes, ← Nat.add_mul, Nat.add_sub_cancel' hi₁]
  refine (read_congr_offset (bs' := trimBytes n b) (h' := hd) fun j _ => ?_).trans ?_
  · rw [hoff, Nat.add_assoc]
    exact ByteArray.getElem?_append_right _ _ _
  · exact read_trimBytes b hi₂ hd

/-- The elements `start ≤ i < stop` of `bs` (those below `bs.size / n`), as one byte copy
(`ByteArray.extract`), with no decoding of the elements. -/
@[inline] def extractBytes (n : Nat) (bs : ByteArray) (start stop : Nat) : ByteArray :=
  bs.extract (start * n) (min stop (bs.size / n) * n)

theorem Lemmas.size_extractBytes_div (bs : ByteArray) (start stop : Nat) :
    (extractBytes n bs start stop).size / n = min stop (bs.size / n) - start := by
  have h1 : min stop (bs.size / n) * n ≤ bs.size :=
    Nat.le_trans (Nat.mul_le_mul_right n (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  simp only [extractBytes, ByteArray.size_extract, Nat.min_eq_left h1]
  rw [← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem Lemmas.read_extractBytes (bs : ByteArray) (start stop : Nat) {i : Nat}
    (hi : i < min stop (bs.size / n) - start)
    (h : i * n + n ≤ (extractBytes n bs start stop).size) :
    (read (extractBytes n bs start stop) (i * n) h : K) =
      read bs ((start + i) * n) (Nat.mul_add_le_of_lt_div (by omega)) := by
  refine read_congr_offset fun j hj => ?_
  have hlt : i * n + j < (extractBytes n bs start stop).size := by omega
  have hlt' : (start + i) * n + j < bs.size := by
    have : (start + i) * n + n ≤ bs.size := Nat.mul_add_le_of_lt_div (by omega)
    omega
  rw [getElem?_pos (extractBytes n bs start stop) _ hlt, getElem?_pos bs _ hlt']
  simp only [extractBytes, Option.some.injEq]
  rw [ByteArray.getElem_extract]
  congr 1
  rw [Nat.add_mul, Nat.add_assoc]

/-! ### Range copy -/

/-- `dst` with the `len` elements at `dstOff` replaced by the `len` elements of `src` at `srcOff`:
the byte copy of `len * n` bytes from `srcOff * n` to `dstOff * n`
(`Bytes.copyRangeBlocks`). -/
@[inline] def copyRangeBytes (n : Nat) (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    ByteArray :=
  Bytes.copyRangeBlocks n src srcOff dst dstOff len (Nat.add_mul_le_of_le_div n hsrc)
    (Nat.add_mul_le_of_le_div n hdst)

omit [NeZero n] in
theorem Lemmas.copyRangeBytes_eq (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    copyRangeBytes n src srcOff dst dstOff len hsrc hdst =
      Bytes.copyRange src (srcOff * n) dst (dstOff * n) (len * n)
        (Nat.add_mul_le_of_le_div n hsrc) (Nat.add_mul_le_of_le_div n hdst) :=
  rfl

omit [NeZero n] in
@[simp] theorem Lemmas.size_copyRangeBytes (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    (copyRangeBytes n src srcOff dst dstOff len hsrc hdst).size = dst.size := by
  rw [copyRangeBytes_eq]; exact Bytes.size_copyRange ..

omit [NeZero n] in
/-- An element in the copied range is the corresponding element of `src`. -/
theorem Lemmas.read_copyRangeBytes_of_mem (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n)
    {i : Nat} (hi₁ : dstOff ≤ i) (hi₂ : i < dstOff + len)
    (h : i * n + n ≤ (copyRangeBytes n src srcOff dst dstOff len hsrc hdst).size) :
    (read (copyRangeBytes n src srcOff dst dstOff len hsrc hdst) (i * n) h : K) =
      read src ((i - dstOff + srcOff) * n)
        (Nat.mul_add_le_of_lt_div (show i - dstOff + srcOff < src.size / n by omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi₁
  have hk : k < len := by omega
  refine read_congr_offset fun j hj => ?_
  have hkj : k * n + j < len * n := Nat.mul_add_lt_mul_of_lt_of_lt_right hk hj
  have e₁ : (dstOff + k) * n + j = dstOff * n + (k * n + j) := by rw [Nat.add_mul, Nat.add_assoc]
  have e₂ : (dstOff + k - dstOff + srcOff) * n + j = srcOff * n + (k * n + j) := by
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_comm (k * n), Nat.add_assoc]
  rw [e₁, e₂, copyRangeBytes_eq]
  exact Bytes.getElem?_copyRange_add _ _ _ _ _ _ _ hkj

omit [NeZero n] in
/-- An element outside the copied range is the element of `dst`. -/
theorem Lemmas.read_copyRangeBytes_of_not_mem (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n)
    {i : Nat} (hi : i < dstOff ∨ dstOff + len ≤ i) (hid : i < dst.size / n)
    (h : i * n + n ≤ (copyRangeBytes n src srcOff dst dstOff len hsrc hdst).size) :
    (read (copyRangeBytes n src srcOff dst dstOff len hsrc hdst) (i * n) h : K) =
      read dst (i * n) (Nat.mul_add_le_of_lt_div hid) := by
  refine read_congr fun j hj₁ hj₂ => ?_
  rw [copyRangeBytes_eq]
  refine Bytes.getElem?_copyRange_of_disjoint _ _ _ _ _ _ _ ?_
  rcases hi with hi | hi
  · have := Nat.mul_add_le_mul_of_lt n hi
    omega
  · have := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul] at this
    omega

omit [NeZero n] in
/-- The copy from two related sources into the same bytes gives related bytes. -/
theorem Lemmas.rel_copyRangeBytes_src {s s' : ByteArray} (hs : Rel K s s') (srcOff : Nat)
    (dst : ByteArray) (dstOff len : Nat) (hsrc : srcOff + len ≤ s.size / n)
    (hsrc' : srcOff + len ≤ s'.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    Rel K (copyRangeBytes n s srcOff dst dstOff len hsrc hdst)
      (copyRangeBytes n s' srcOff dst dstOff len hsrc' hdst) := by
  refine ⟨by simp, fun i hi hi' => ?_⟩
  have hid : i < dst.size / n := by simpa using hi
  by_cases hm : dstOff ≤ i ∧ i < dstOff + len
  · rw [read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2,
      read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2]
    exact hs.2 _ (by omega) (by omega)
  · rw [read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) hid,
      read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) hid]

omit [NeZero n] in
/-- The copy from the same source into related bytes gives related bytes. -/
theorem Lemmas.rel_copyRangeBytes_dst (src : ByteArray) (srcOff : Nat) {d d' : ByteArray}
    (hd : Rel K d d') (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n)
    (hdst : dstOff + len ≤ d.size / n) (hdst' : dstOff + len ≤ d'.size / n) :
    Rel K (copyRangeBytes n src srcOff d dstOff len hsrc hdst)
      (copyRangeBytes n src srcOff d' dstOff len hsrc hdst') := by
  refine ⟨by simpa using hd.1, fun i hi hi' => ?_⟩
  have hid : i < d.size / n := by simpa using hi
  have hid' : i < d'.size / n := by simpa using hi'
  by_cases hm : dstOff ≤ i ∧ i < dstOff + len
  · rw [read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2,
      read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2]
  · rw [read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) hid,
      read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) hid']
    exact hd.2 i hid hid'

end Buffer

end NumLean
