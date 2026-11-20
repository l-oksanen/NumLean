module

public import NumLean.Storage.IndexArrayLemmas

/-!
# `IndexArray`: raw access for foreign code

The 32-bit and 64-bit storages are packed arrays of `UInt32` and `UInt64`. Foreign code (the C kernels
of SuiteSparse and BLAS-like libraries) reads such a buffer directly, so `toBuffer UInt32` and `toBuffer UInt64`
hand out the stored `Buffer` without a copy when the storage has that width, and build one otherwise.
`ofBuffer` wraps a buffer of either width without a copy. Both are written once over `IndexWord`
(`Storage/Internal/IndexArray/Storage.lean`); `toBuffer64Wrapping` is the one operation of a single width.

The widths stay out of the public signatures (`NumLean/Storage/IndexArray.lean`); this file is the place
that names them. No kernel runs behind `implemented_by`: the operations dispatch with the safe
`Internal.withStorage`. `unsafeStorage` is the view for foreign code and tests.

The theorems are in `IndexArray.Lemmas`: `getElem_ofBuffer`, `size_toBuffer`, `get_toBuffer`,
`ofBuffer_toBuffer`, `toBuffer_ofBuffer`, `toNat_get_toBuffer64Wrapping`, `ofBuffer_toBuffer64Wrapping`,
`getNat!_eq_getElem`. `Internal.uentry_eq_getElem` is here too.
-/

@[expose] public section

namespace NumLean

namespace IndexArray

/-- The representative of `x` that is stored: its `Storage`, without a copy. Like
`Buffer.unsafeToByteArray` it is the reinterpreting view, for foreign code, for tests that observe the
width. No kernel runs behind it: the operations dispatch with the safe `Internal.withStorage`. Two arrays that
are equal need not have the same storage, so it is never used to define a logical value. -/
unsafe def unsafeStorage {n : Nat} (x : IndexArray n) : Storage n := unsafeCast x

namespace Storage

variable {n : Nat}

/-- Two storages that hold the same entries have the same words of `W`: the entries are the words
(`IndexWord.get_ofStorage`). -/
theorem ofStorage_congr {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    {a b : Storage n} (h : Equiv a b) :
    IndexWord.ofStorage (W := W) a = IndexWord.ofStorage b :=
  Buffer.Lemmas.ext_get ((IndexWord.size_ofStorage a).trans (IndexWord.size_ofStorage b).symm) fun i hx hy => by
    have hi : i < n := by simpa [IndexWord.size_ofStorage] using hx
    have e1 := IndexWord.get_ofStorage (W := W) a ⟨i, hi⟩
    have e2 := IndexWord.get_ofStorage (W := W) b ⟨i, hi⟩
    exact e1.trans ((congrArg IndexWord.ofNat (h ⟨i, hi⟩)).trans e2.symm)

end Storage

variable {n : Nat} {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

/-- Wrap a buffer of words without a copy. The entry `i` is `IndexWord.toNat (b.get i _)`, the word as a
number (`UInt32.toNat` or `UInt64.toNat`). -/
@[inline] def ofBuffer (b : Buffer W) (h : b.size = n) : IndexArray n :=
  Quot.mk _ (IndexWord.toStorage b h)

set_option linter.unusedVariables false in
/-- The entries as a buffer of words of `W` (`UInt32`, `UInt64`), without a copy when the storage has
words of `W`. With the bound `x.Bounded (IndexWord.bound W)` the bytes are those of an array of SuiteSparse's
`int32_t` (`W := UInt32`, entries below `2 ^ 31`) or `int64_t` (`W := UInt64`, entries below `2 ^ 63`). -/
@[inline] def toBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] (x : IndexArray n)
    (h : x.Bounded (IndexWord.bound W)) : Buffer W :=
  Quot.lift (fun a : Storage n => IndexWord.ofStorage a) (fun _ _ h => Storage.ofStorage_congr h) x

/-- The entries as a buffer of 64-bit words (their `toUInt64`), without a copy when the storage has 64-bit
words: `toBuffer UInt64` without the bound. A word is the entry where the entry is below `2 ^ 64`
(`Lemmas.toNat_get_toBuffer64Wrapping`), so a kernel that knows its entries are below `USize.size` reads them
through it. -/
@[inline] def toBuffer64Wrapping (x : IndexArray n) : Buffer UInt64 :=
  Quot.lift (fun a : Storage n => IndexWord.ofStorage a) (fun _ _ h => Storage.ofStorage_congr h) x

/-- The machine-word read `Internal.uentry x i` (a word read and its `USize` conversion, for an entry that is
used as a position) is `x[i]` truncated to a `USize`, for every entry. -/
theorem Internal.uentry_eq_getElem {n : Nat} (x : IndexArray n) (i : USize) (hi : i.toNat < n) :
    Internal.uentry x i hi = x[i.toNat].toUSize :=
  Internal.uentry_eq x i hi

namespace Lemmas

@[simp] theorem toNat_uint32 (x : UInt32) : IndexWord.toNat x = x.toNat := rfl

@[simp] theorem toNat_uint64 (x : UInt64) : IndexWord.toNat x = x.toNat := rfl

@[simp] theorem getElem_ofBuffer (b : Buffer W) (h : b.size = n) (i : Fin n) :
    (ofBuffer b h)[i] = IndexWord.toNat (b.get i (h ▸ i.2)) :=
  IndexWord.get_toStorage b h i

@[simp] theorem size_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) :
    (x.toBuffer W h).size = n := by
  induction x using Quot.ind with | _ a => exact IndexWord.size_ofStorage a

theorem get_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) (i : Fin n) :
    IndexWord.toNat ((x.toBuffer W h).get i (by simp)) = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  have hi : a.get i < IndexWord.bound W := h i
  change IndexWord.toNat ((IndexWord.ofStorage a : Buffer W).get i _) = a.get i
  rw [IndexWord.get_ofStorage a i]
  exact IndexWord.toNat_ofNat _ hi

@[simp] theorem size_toBuffer64Wrapping (x : IndexArray n) : x.toBuffer64Wrapping.size = n := by
  induction x using Quot.ind with | _ a => exact IndexWord.size_ofStorage a

/-- A word of `toBuffer64Wrapping` is the entry, where the entry is below `2 ^ 64`. -/
theorem toNat_get_toBuffer64Wrapping (x : IndexArray n) (i : Fin n) (h : x[i] < 2 ^ 64) :
    (x.toBuffer64Wrapping.get i (by simp)).toNat = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  change ((IndexWord.ofStorage a : Buffer UInt64).get i _).toNat = a.get i
  rw [IndexWord.get_ofStorage a i]
  have : a.get i < 18446744073709551616 := h
  simp [IndexWord.ofNat, Nat.toUInt64, this]

/-- Wrapping the words of `toBuffer64Wrapping` gives the array back, where the entries are below `2 ^ 64`. -/
theorem ofBuffer_toBuffer64Wrapping (x : IndexArray n) (h : x.Bounded (2 ^ 64)) :
    ofBuffer x.toBuffer64Wrapping (size_toBuffer64Wrapping x) = x :=
  ext fun i => by simp [toNat_get_toBuffer64Wrapping x i (h i)]

theorem ofBuffer_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) :
    ofBuffer (x.toBuffer W h) (size_toBuffer x h) = x :=
  ext fun i => by rw [getElem_ofBuffer, get_toBuffer x h i]

theorem toBuffer_ofBuffer (b : Buffer W) (hb : b.size = n)
    (h : (ofBuffer b hb).Bounded (IndexWord.bound W)) : (ofBuffer b hb).toBuffer W h = b :=
  IndexWord.ofStorage_toStorage b hb

theorem getNat!_eq_getElem (b : Buffer UInt64) (h : b.size = n) (i : Fin n) :
    b.getNat! i = (ofBuffer b h)[i] := by
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (h ▸ i.2)]
  rfl

end Lemmas

end IndexArray

end NumLean
