module

public import NumLean.Data.Buffer.Basic

/-!
# `Buffer K`: updates and size-changing operations

`set`, `uset` and `swap` write through `ByteRepr.write`/`ByteRepr.uwriteElem`. At run time the write is
in place when the buffer is exclusive and copies the bytes otherwise. Respect of `Buffer.Rel`
follows from `size_write`, `read_write`, the frame law and `read_congr` of the class.

`push`, `pop` and `append` change the size, through the native helpers
`Bytes.shrink` and `Bytes.pushZeros` (`replicate` is in `NumLean.Data.Buffer.InPlace`): `push` is amortised `O(1)` and `pop` is in
place on an exclusive buffer. `append` concatenates bytes, which relies on `read_congr_offset`
(a read does not depend on the offset of its bytes).

`copyRange` replaces `len` elements of a destination by `len` elements of a source: one `memcpy`
(`Bytes.copyRange`), in place when the destination is exclusive. It is lifted over both quotients
with the bound proofs (`liftSize`); the relation is respected because an element read depends only
on its `n` bytes (`read_congr`, `read_congr_offset`).
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

omit [NeZero n] in
/-- Writing the same element at the same index respects `Rel`. -/
theorem rel_write {a b : ByteArray} (hab : Rel K a b) (i : Nat) (x : K)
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

/-- Induction on the representing byte array. -/
protected theorem ind {motive : Buffer K → Prop} (h : ∀ bs, motive (ofByteArray bs))
    (xs : Buffer K) : motive xs :=
  Quot.ind h xs

/-- Replace element `i` by `x`. -/
@[inline] def set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) : Buffer K :=
  liftIdx (ι := Nat × K) Prod.fst
    (fun bs p h => ofByteArray (writeElem bs p.1 p.2 (Nat.mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (rel_write hab p.1 p.2 _ _)) xs (i, x) h

/-- `set!` at run time: one scalar bounds test (`Bytes.ltSizeDiv`) and the unchecked write, in place
when the buffer is exclusive (`uwriteElem` copies a shared array first); out of bounds the buffer
itself is returned, with no panic. Not inlined by Lean but specialised to `K`, like `getBangImpl`.
Sound because `Bytes.ltSizeDiv` has just checked `i < bs.size / n`: the `lcProof` bound of
`uwriteElem` holds and the index is a scalar below the byte size, as `Bytes.unboxIndex` needs. The
byte array is the representation of `xs`, and the result is again the representation of a buffer
(`ofByteArray`). -/
@[noinline, specialize] unsafe def setBangImpl (xs : Buffer K) (i : Nat) (x : K) : Buffer K :=
  let bs := unsafeToByteArray xs
  if Bytes.ltSizeDiv bs i (nUSize (X := K)) then
    ofByteArray (uwriteElem bs (Bytes.unboxIndex i) x lcProof)
  else xs

/-- Replace element `i` by `x`, or return `xs` when `i` is out of bounds. The counterpart of
`Buffer.get!` and of core's `FloatArray.set!`: no panic message, and in place when `xs` is
exclusive. -/
@[implemented_by setBangImpl] def set! (xs : Buffer K) (i : Nat) (x : K) : Buffer K :=
  if h : i < xs.size then xs.set i x h else xs

/-- Replace element `i` by `x`, with a `USize` index. -/
@[inline] def uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) : Buffer K :=
  liftIdx (ι := USize × K) (fun p => p.1.toNat)
    (fun bs p h => ofByteArray (uwriteElem bs p.1 p.2 (Nat.mul_add_le_of_lt_div h)))
    (fun _ _ hab p _ _ => Quot.sound (by
      simp only [uwriteElem_eq]
      exact rel_write hab p.1.toNat p.2 _ _)) xs (i, x) h

theorem set_ofByteArray (bs : ByteArray) (i : Nat) (x : K)
    (h : i < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).set i x h =
      ofByteArray (write bs (i * n) x (Nat.mul_add_le_of_lt_div h)) :=
  rfl

theorem uset_ofByteArray (bs : ByteArray) (i : USize) (x : K)
    (h : i.toNat < (ofByteArray bs : Buffer K).size) :
    (ofByteArray bs : Buffer K).uset i x h =
      ofByteArray (uwriteElem bs i x (Nat.mul_add_le_of_lt_div h)) :=
  rfl

/-- Exchange elements `i` and `j`: both are read, then both are written. -/
@[inline] def swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) : Buffer K :=
  let a := xs.get i hi
  let b := xs.get j hj
  (xs.set i b hi).set j a (by
    have : (xs.set i b hi).size = xs.size := by
      induction xs using Buffer.ind with | _ bs => ?_
      simp [set_ofByteArray]
    rw [this]; exact hj)

/-! ### Laws -/

@[simp] theorem size_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by
  induction xs using Buffer.ind with | _ bs => ?_
  simp [set_ofByteArray]

theorem set!_eq_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    xs.set! i x = xs.set i x h := by
  simp [set!, h]

theorem set!_of_le (xs : Buffer K) (i : Nat) (x : K) (h : xs.size ≤ i) : xs.set! i x = xs := by
  simp [set!, Nat.not_lt.mpr h]

@[simp] theorem size_set! (xs : Buffer K) (i : Nat) (x : K) : (xs.set! i x).size = xs.size := by
  by_cases h : i < xs.size
  · rw [set!_eq_set _ _ _ h]; simp
  · rw [set!_of_le _ _ _ (Nat.not_lt.mp h)]

@[simp] theorem size_uset (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    (xs.uset i x h).size = xs.size := by
  induction xs using Buffer.ind with | _ bs => ?_
  simp [uset_ofByteArray]

theorem uset_eq_set (xs : Buffer K) (i : USize) (x : K) (h : i.toNat < xs.size) :
    xs.uset i x h = xs.set i.toNat x h := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact congrArg ofByteArray uwriteElem_eq

@[simp] theorem get_set_eq (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size)
    (h' : i < (xs.set i x h).size) : (xs.set i x h).get i h' = x := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_write

theorem get_set_ne (xs : Buffer K) (i j : Nat) (x : K) (h : i < xs.size) (hij : j ≠ i)
    (hj : j < (xs.set i x h).size) :
    (xs.set i x h).get j hj = xs.get j (by simpa using hj) := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_write_of_disjoint (W := K) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n hij)

theorem toArray_set (xs : Buffer K) (i : Nat) (x : K) (h : i < xs.size) :
    (xs.set i x h).toArray = xs.toArray.set i x (by simpa using h) := by
  apply Array.ext
  · simp
  · intro j hj₁ hj₂
    simp only [getElem_toArray, Array.getElem_set]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [get_set_ne _ _ _ _ _ (Ne.symm hij)]

theorem toArray_set! (xs : Buffer K) (i : Nat) (x : K) :
    (xs.set! i x).toArray = xs.toArray.setIfInBounds i x := by
  by_cases h : i < xs.size
  · rw [set!_eq_set _ _ _ h, toArray_set, Array.setIfInBounds, dite_eq_left (by simpa using h)]
  · rw [set!_of_le _ _ _ (Nat.not_lt.mp h), Array.setIfInBounds, dite_eq_right (by simpa using h)]

@[simp] theorem size_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).size = xs.size := by
  simp [swap]

theorem toArray_swap (xs : Buffer K) (i j : Nat) (hi : i < xs.size) (hj : j < xs.size) :
    (xs.swap i j hi hj).toArray =
      xs.toArray.swap i j (by simpa using hi) (by simpa using hj) := by
  simp only [swap, toArray_set, Array.swap, get_eq_getElem_toArray]

/-! ### Size-changing operations

The representing bytes may have trailing bytes after the last whole element, so `push` and
`append` first cut them off (`trimBytes`, in place for an exclusive array). -/

/-- The bytes of the whole elements of `bs`, i.e. its first `bs.size / n * n` bytes. -/
@[inline] def trimBytes (n : Nat) (bs : ByteArray) : ByteArray :=
  Bytes.shrink bs (bs.size / n * n) (Nat.div_mul_le_self _ _)

@[simp] theorem size_trimBytes (n : Nat) (bs : ByteArray) :
    (trimBytes n bs).size = bs.size / n * n :=
  Bytes.size_shrink ..

omit [NeZero n] in
theorem read_trimBytes (bs : ByteArray) {i : Nat} (hi : i < bs.size / n)
    (h : i * n + n ≤ (trimBytes n bs).size) :
    (read (trimBytes n bs) (i * n) h : K) = read bs (i * n) (Nat.mul_add_le_of_lt_div hi) :=
  read_congr fun _ _ hj =>
    Bytes.getElem?_shrink _ _ _ (Nat.lt_of_lt_of_le hj (Nat.mul_add_le_mul_of_lt n hi))

/-- `bs` cut to its whole elements, followed by `x`. -/
@[inline] def pushBytes (bs : ByteArray) (x : K) : ByteArray :=
  -- the offset is computed from `bs`, so that the trimmed array stays exclusive for `pushZeros`
  write (Bytes.pushZeros (trimBytes n bs) n) (bs.size / n * n) x (by simp)

omit [NeZero n] in
@[simp] theorem size_pushBytes (bs : ByteArray) (x : K) :
    (pushBytes bs x).size = bs.size / n * n + n := by
  simp [pushBytes]

theorem size_pushBytes_div (bs : ByteArray) (x : K) :
    (pushBytes bs x).size / n = bs.size / n + 1 := by
  rw [size_pushBytes, ← Nat.succ_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem read_pushBytes_lt (bs : ByteArray) (x : K) {i : Nat} (hi : i < bs.size / n)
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
theorem read_pushBytes_eq (bs : ByteArray) (x : K) {i : Nat} (hi : i = bs.size / n)
    (h : i * n + n ≤ (pushBytes bs x).size) :
    (read (pushBytes bs x) (i * n) h : K) = x := by
  refine (ByteRepr.read_eq_of_offset_eq (off' := bs.size / n * n) (by rw [hi]) h (by simp)).trans ?_
  exact read_write

/-- Append `x`. Amortised `O(1)`: the bytes grow in place when the buffer is exclusive. -/
@[inline] def push (xs : Buffer K) (x : K) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (pushBytes bs x)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_pushBytes_div, size_pushBytes_div, hs], fun i ha hb => ?_⟩
    have := size_pushBytes_div a x
    have := size_pushBytes_div b x
    by_cases hi : i < a.size / n
    · rw [read_pushBytes_lt _ _ hi, read_pushBytes_lt _ _ (hab.1 ▸ hi)]
      exact hab.2 i hi (hab.1 ▸ hi)
    · rw [read_pushBytes_eq _ _ (by omega), read_pushBytes_eq _ _ (by omega)])) xs

theorem push_ofByteArray (bs : ByteArray) (x : K) :
    (ofByteArray bs : Buffer K).push x = ofByteArray (pushBytes bs x) :=
  rfl

/-- Room for at least `m` elements, the elements unchanged. In place when the buffer is exclusive
and has the capacity, otherwise one allocation and a `memcpy`. -/
@[inline] def reserve (xs : Buffer K) (m : Nat) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (Bytes.reserve bs (m * n)))
    (fun _ _ hab => Quot.sound hab) xs

@[simp] theorem reserve_eq (xs : Buffer K) (m : Nat) : xs.reserve m = xs := by
  induction xs using Buffer.ind with | _ bs => ?_
  rfl

/-- The first `bs.size / n - 1` elements of `bs`. -/
@[inline] def popBytes (n : Nat) (bs : ByteArray) : ByteArray :=
  Bytes.shrink bs ((bs.size / n - 1) * n)
    (Nat.le_trans (Nat.mul_le_mul_right n (Nat.sub_le _ _)) (Nat.div_mul_le_self _ _))

theorem size_popBytes_div (bs : ByteArray) : (popBytes n bs).size / n = bs.size / n - 1 := by
  simp only [popBytes, Bytes.size_shrink]
  rw [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem read_popBytes (bs : ByteArray) {i : Nat} (hi : i < bs.size / n - 1)
    (h : i * n + n ≤ (popBytes n bs).size) :
    (read (popBytes n bs) (i * n) h : K) = read bs (i * n) (Nat.mul_add_le_of_lt_div (by omega)) :=
  read_congr fun _ _ hj =>
    Bytes.getElem?_shrink _ _ _ (Nat.lt_of_lt_of_le hj (Nat.mul_add_le_mul_of_lt n hi))

/-- Remove the last element (nothing if empty). In place when the buffer is exclusive. -/
@[inline] def pop (xs : Buffer K) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (popBytes n bs)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_popBytes_div, size_popBytes_div, hs], fun i ha hb => ?_⟩
    have := size_popBytes_div (n := n) a
    have := size_popBytes_div (n := n) b
    rw [read_popBytes _ (by omega), read_popBytes _ (by omega)]
    exact hab.2 i (by omega) (by omega))) xs

theorem pop_ofByteArray (bs : ByteArray) :
    (ofByteArray bs : Buffer K).pop = ofByteArray (popBytes n bs) :=
  rfl

/-- The whole elements of `a` followed by the whole elements of `b`. -/
@[inline] def appendBytes (n : Nat) (a b : ByteArray) : ByteArray :=
  trimBytes n a ++ trimBytes n b

theorem size_appendBytes_div (a b : ByteArray) :
    (appendBytes n a b).size / n = a.size / n + b.size / n := by
  simp only [appendBytes, ByteArray.size_append, size_trimBytes]
  rw [← Nat.add_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem read_appendBytes_left (a b : ByteArray) {i : Nat} (hi : i < a.size / n)
    (h : i * n + n ≤ (appendBytes n a b).size) :
    (read (appendBytes n a b) (i * n) h : K) = read a (i * n) (Nat.mul_add_le_of_lt_div hi) := by
  have hd : i * n + n ≤ (trimBytes n a).size := by simpa using Nat.mul_add_le_mul_of_lt n hi
  refine (read_congr (bs' := trimBytes n a) (h' := hd) fun j _ hj =>
    ByteArray.getElem?_append_left _ _ (by omega)).trans ?_
  exact read_trimBytes a hi hd

omit [NeZero n] in
theorem read_appendBytes_right (a b : ByteArray) {i : Nat} (hi₁ : a.size / n ≤ i)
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

/-- The elements of `xs` followed by the elements of `ys`. -/
@[inline] def append (xs ys : Buffer K) : Buffer K :=
  Quot.lift (fun a => Quot.lift (fun b => ofByteArray (appendBytes n a b))
    (fun b b' hb => Quot.sound (by
      have hs := hb.1
      refine ⟨by rw [size_appendBytes_div, size_appendBytes_div, hs], fun i hi hi' => ?_⟩
      have := size_appendBytes_div (n := n) a b
      have := size_appendBytes_div (n := n) a b'
      by_cases h₁ : i < a.size / n
      · rw [read_appendBytes_left _ _ h₁, read_appendBytes_left _ _ h₁]
      · rw [read_appendBytes_right _ _ (by omega) (by omega),
          read_appendBytes_right _ _ (by omega) (by omega)]
        exact hb.2 _ (by omega) (by omega))) ys)
    (fun a a' ha => by
      induction ys using Buffer.ind with | _ b => ?_
      exact Quot.sound (by
        have hs := ha.1
        refine ⟨by rw [size_appendBytes_div, size_appendBytes_div, hs], fun i hi hi' => ?_⟩
        have := size_appendBytes_div (n := n) a b
        have := size_appendBytes_div (n := n) a' b
        by_cases h₁ : i < a.size / n
        · rw [read_appendBytes_left _ _ h₁, read_appendBytes_left _ _ (ha.1 ▸ h₁)]
          exact ha.2 i h₁ (ha.1 ▸ h₁)
        · rw [read_appendBytes_right _ _ (by omega) (by omega),
            read_appendBytes_right _ _ (by omega) (by omega)]
          simp only [hs])) xs

theorem append_ofByteArray (a b : ByteArray) :
    (ofByteArray a : Buffer K).append (ofByteArray b) = ofByteArray (appendBytes n a b) :=
  rfl

/-- The elements `start ≤ i < stop` of `bs` (those below `bs.size / n`), as one byte copy
(`ByteArray.extract`), with no decoding of the elements. -/
@[inline] def extractBytes (n : Nat) (bs : ByteArray) (start stop : Nat) : ByteArray :=
  bs.extract (start * n) (min stop (bs.size / n) * n)

theorem size_extractBytes_div (bs : ByteArray) (start stop : Nat) :
    (extractBytes n bs start stop).size / n = min stop (bs.size / n) - start := by
  have h1 : min stop (bs.size / n) * n ≤ bs.size :=
    Nat.le_trans (Nat.mul_le_mul_right n (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
  simp only [extractBytes, ByteArray.size_extract, Nat.min_eq_left h1]
  rw [← Nat.sub_mul, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

omit [NeZero n] in
theorem read_extractBytes (bs : ByteArray) (start stop : Nat) {i : Nat}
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

/-- The elements `start ≤ i < stop` of `xs` (those below `xs.size`): one byte copy. -/
@[inline] def extract (xs : Buffer K) (start stop : Nat) : Buffer K :=
  Quot.lift (fun bs => ofByteArray (extractBytes n bs start stop)) (fun a b hab => Quot.sound (by
    have hs := hab.1
    refine ⟨by rw [size_extractBytes_div, size_extractBytes_div, hs], fun i ha hb => ?_⟩
    have := size_extractBytes_div (n := n) a start stop
    have := size_extractBytes_div (n := n) b start stop
    rw [read_extractBytes a start stop (by omega), read_extractBytes b start stop (by omega)]
    exact hab.2 (start + i) (by omega) (by omega))) xs

theorem extract_ofByteArray (bs : ByteArray) (start stop : Nat) :
    (ofByteArray bs : Buffer K).extract start stop = ofByteArray (extractBytes n bs start stop) :=
  rfl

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
theorem copyRangeBytes_eq (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    copyRangeBytes n src srcOff dst dstOff len hsrc hdst =
      Bytes.copyRange src (srcOff * n) dst (dstOff * n) (len * n)
        (Nat.add_mul_le_of_le_div n hsrc) (Nat.add_mul_le_of_le_div n hdst) :=
  rfl

omit [NeZero n] in
@[simp] theorem size_copyRangeBytes (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n) :
    (copyRangeBytes n src srcOff dst dstOff len hsrc hdst).size = dst.size := by
  rw [copyRangeBytes_eq]; exact Bytes.size_copyRange ..

omit [NeZero n] in
/-- An element in the copied range is the corresponding element of `src`. -/
theorem read_copyRangeBytes_of_mem (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size / n) (hdst : dstOff + len ≤ dst.size / n)
    {i : Nat} (hi₁ : dstOff ≤ i) (hi₂ : i < dstOff + len)
    (h : i * n + n ≤ (copyRangeBytes n src srcOff dst dstOff len hsrc hdst).size) :
    (read (copyRangeBytes n src srcOff dst dstOff len hsrc hdst) (i * n) h : K) =
      read src ((i - dstOff + srcOff) * n)
        (Nat.mul_add_le_of_lt_div (show i - dstOff + srcOff < src.size / n by omega)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi₁
  have hk : k < len := by omega
  refine read_congr_offset fun j hj => ?_
  have hkj : k * n + j < len * n :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk)
  have e₁ : (dstOff + k) * n + j = dstOff * n + (k * n + j) := by rw [Nat.add_mul, Nat.add_assoc]
  have e₂ : (dstOff + k - dstOff + srcOff) * n + j = srcOff * n + (k * n + j) := by
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_comm (k * n), Nat.add_assoc]
  rw [e₁, e₂, copyRangeBytes_eq]
  exact Bytes.getElem?_copyRange_add _ _ _ _ _ _ _ hkj

omit [NeZero n] in
/-- An element outside the copied range is the element of `dst`. -/
theorem read_copyRangeBytes_of_not_mem (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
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
theorem rel_copyRangeBytes_src {s s' : ByteArray} (hs : Rel K s s') (srcOff : Nat)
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
theorem rel_copyRangeBytes_dst (src : ByteArray) (srcOff : Nat) {d d' : ByteArray}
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

/-- `dst` with the `len` elements at `dstOff` replaced by the `len` elements of `src` at `srcOff`
(`get_copyRange`, `toArray_copyRange`). At run time one `memcpy` of `len * n` bytes, in place when
`dst` is exclusive; a shared `dst` is copied first. -/
@[inline] def copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) : Buffer K :=
  liftSize (fun s => dstOff + len ≤ s)
    (fun d hd => liftSize (fun s => srcOff + len ≤ s)
      (fun s hs => ofByteArray (copyRangeBytes n s srcOff d dstOff len hs hd))
      (fun _ _ hs _ _ => Quot.sound (rel_copyRangeBytes_src hs ..)) src hsrc)
    (fun _ _ hd _ _ => by
      induction src using Buffer.ind with | _ s => ?_
      exact Quot.sound (rel_copyRangeBytes_dst s srcOff hd ..)) dst hdst

theorem copyRange_ofByteArray (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ (ofByteArray src : Buffer K).size)
    (hdst : dstOff + len ≤ (ofByteArray dst : Buffer K).size) :
    (ofByteArray src : Buffer K).copyRange srcOff (ofByteArray dst) dstOff len hsrc hdst =
      ofByteArray (copyRangeBytes n src srcOff dst dstOff len hsrc hdst) :=
  rfl

/-! ### Laws of the size-changing operations -/

@[simp] theorem size_push (xs : Buffer K) (x : K) : (xs.push x).size = xs.size + 1 := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact size_pushBytes_div bs x

theorem get_push_lt (xs : Buffer K) (x : K) {i : Nat} (hi : i < xs.size)
    (h : i < (xs.push x).size) : (xs.push x).get i h = xs.get i hi := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_pushBytes_lt bs x hi _

@[simp] theorem get_push_eq (xs : Buffer K) (x : K) (h : xs.size < (xs.push x).size) :
    (xs.push x).get xs.size h = x := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_pushBytes_eq bs x rfl _

theorem toArray_push (xs : Buffer K) (x : K) : (xs.push x).toArray = xs.toArray.push x := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_push, size_toArray]
    split
    · exact get_push_lt _ _ _ _
    · have : i = xs.size := by simp at h₁; omega
      subst this; simp

theorem toArray_reserve (xs : Buffer K) (m : Nat) : (xs.reserve m).toArray = xs.toArray := by
  rw [reserve_eq]

@[simp] theorem size_pop (xs : Buffer K) : xs.pop.size = xs.size - 1 := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact size_popBytes_div bs

theorem get_pop (xs : Buffer K) {i : Nat} (h : i < xs.pop.size) :
    xs.pop.get i h = xs.get i (by simp at h; omega) := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_popBytes bs (by simpa using h) _

theorem toArray_pop (xs : Buffer K) : xs.pop.toArray = xs.toArray.pop := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_pop]
    exact get_pop _ _

@[simp] theorem size_extract (xs : Buffer K) (start stop : Nat) :
    (xs.extract start stop).size = min stop xs.size - start := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact size_extractBytes_div bs start stop

theorem get_extract (xs : Buffer K) (start stop : Nat) {i : Nat}
    (h : i < (xs.extract start stop).size) :
    (xs.extract start stop).get i h = xs.get (start + i) (by simp at h; omega) := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_extractBytes bs start stop (by simpa using h) _

theorem toArray_extract (xs : Buffer K) (start stop : Nat) :
    (xs.extract start stop).toArray = xs.toArray.extract start stop := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_extract]
    exact get_extract _ _ _ _

@[simp] theorem size_append (xs ys : Buffer K) : (xs.append ys).size = xs.size + ys.size := by
  induction xs using Buffer.ind with | _ a => ?_
  induction ys using Buffer.ind with | _ b => ?_
  exact size_appendBytes_div a b

theorem get_append_left (xs ys : Buffer K) {i : Nat} (hi : i < xs.size)
    (h : i < (xs.append ys).size) : (xs.append ys).get i h = xs.get i hi := by
  induction xs using Buffer.ind with | _ a => ?_
  induction ys using Buffer.ind with | _ b => ?_
  exact read_appendBytes_left a b hi _

theorem get_append_right (xs ys : Buffer K) {i : Nat} (hi : xs.size ≤ i)
    (h : i < (xs.append ys).size) :
    (xs.append ys).get i h = ys.get (i - xs.size) (by simp at h; omega) := by
  induction xs using Buffer.ind with | _ a => ?_
  induction ys using Buffer.ind with | _ b => ?_
  have := size_appendBytes_div (n := n) a b
  exact read_appendBytes_right a b hi
    (by simp only [append_ofByteArray, size_ofByteArray] at h hi ⊢; omega) _

theorem toArray_append (xs ys : Buffer K) :
    (xs.append ys).toArray = xs.toArray ++ ys.toArray := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, Array.getElem_append, size_toArray]
    split
    · exact get_append_left _ _ _ _
    · exact get_append_right _ _ (by omega) _

@[simp] theorem size_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).size = dst.size := by
  induction src using Buffer.ind with | _ s => ?_
  induction dst using Buffer.ind with | _ d => ?_
  exact congrArg (· / n) (size_copyRangeBytes s srcOff d dstOff len hsrc hdst)

/-- Element `i` of the copy: element `i - dstOff + srcOff` of `src` in the copied range, element `i`
of `dst` elsewhere. -/
theorem get_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) (i : Nat)
    (h : i < (src.copyRange srcOff dst dstOff len hsrc hdst).size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).get i h =
      if hi : dstOff ≤ i ∧ i < dstOff + len then src.get (i - dstOff + srcOff) (by omega)
      else dst.get i (by simpa using h) := by
  induction src using Buffer.ind with | _ s => ?_
  induction dst using Buffer.ind with | _ d => ?_
  split
  · next hm => exact read_copyRangeBytes_of_mem _ _ _ _ _ _ _ hm.1 hm.2 _
  · next hm =>
    exact read_copyRangeBytes_of_not_mem _ _ _ _ _ _ _ (by omega) (by simpa using h) _

theorem toArray_copyRange (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    (src.copyRange srcOff dst dstOff len hsrc hdst).toArray =
      dst.toArray.extract 0 dstOff ++ src.toArray.extract srcOff (srcOff + len) ++
        dst.toArray.extract (dstOff + len) dst.size := by
  apply Array.ext
  · simp; omega
  · intro i h₁ h₂
    simp only [getElem_toArray, get_copyRange, Array.getElem_append, Array.getElem_extract,
      Array.size_extract, Array.size_append, size_toArray]
    have e₁ : min dstOff dst.size = dstOff := Nat.min_eq_left (by omega)
    have e₂ : min (srcOff + len) src.size = srcOff + len := Nat.min_eq_left hsrc
    simp only [e₁, e₂, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left]
    split <;> split <;> (try split) <;> first | omega | (congr 1 <;> omega)

end Buffer

end NumLean
