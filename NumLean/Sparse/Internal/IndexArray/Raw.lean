module

public import NumLean.Sparse.IndexArrayLemmas
public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor

/-!
# `IndexArray`: raw access for foreign code

The 32-bit and 64-bit storages are packed arrays of `UInt32` and `UInt64`. Foreign code (the C kernels
of SuiteSparse and BLAS-like libraries) reads such a buffer directly, so `toBuffer32` and `toBuffer64`
hand out the stored `Buffer` without a copy when the storage has that width, and build one otherwise.
`ofBuffer32` and `ofBuffer64` wrap a buffer without a copy.

The widths stay out of the public signatures (`NumLean/Sparse/IndexArray.lean`); this file is the place
that names them. No kernel runs behind `implemented_by`: the operations dispatch with the safe
`Internal.withStorage`. `unsafeStorage` is the view for foreign code and tests.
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

/-- The entries as 32-bit words (their `toUInt32`): the stored buffer of a 32-bit storage, a new one
otherwise. -/
@[inline] def toBuffer32 (a : Storage n) : Buffer UInt32 :=
  match a with
  | .u32 data _ => data
  | _ => Buffer.ofFn n fun i => (a.get i).toUInt32

/-- The entries as 64-bit words (their `toUInt64`): the stored buffer of a 64-bit storage, a widened
copy of a 32-bit one, a new buffer otherwise. -/
@[inline] def toBuffer64 (a : Storage n) : Buffer UInt64 :=
  match a with
  | .u64 data _ => data
  | .u32 data _ => data.map UInt32.toUInt64
  | .nat _ _ => Buffer.ofFn n fun i => (a.get i).toUInt64

theorem size_toBuffer32 (a : Storage n) : a.toBuffer32.size = n := by
  cases a with
  | u32 data h => simpa [toBuffer32] using h
  | u64 _ _ => simp [toBuffer32]
  | nat _ _ => simp [toBuffer32]

theorem size_toBuffer64 (a : Storage n) : a.toBuffer64.size = n := by
  cases a with
  | u32 data h => simpa [toBuffer64] using h
  | u64 data h => simpa [toBuffer64] using h
  | nat _ _ => simp [toBuffer64]

theorem get_toBuffer32 (a : Storage n) (i : Nat) (hi : i < a.toBuffer32.size) :
    a.toBuffer32.get i hi = (a.get ⟨i, by simpa [size_toBuffer32] using hi⟩).toUInt32 := by
  cases a with
  | u32 data h => simp [toBuffer32, get, Nat.toUInt32]
  | u64 _ _ => simp [toBuffer32, Buffer.get_ofFn]
  | nat _ _ => simp [toBuffer32, Buffer.get_ofFn]

theorem get_toBuffer64 (a : Storage n) (i : Nat) (hi : i < a.toBuffer64.size) :
    a.toBuffer64.get i hi = (a.get ⟨i, by simpa [size_toBuffer64] using hi⟩).toUInt64 := by
  cases a with
  | u32 data h => simp [toBuffer64, get, Nat.toUInt64]
  | u64 data h => simp [toBuffer64, get, Nat.toUInt64]
  | nat _ _ => simp [toBuffer64, Buffer.get_ofFn]

theorem toBuffer32_congr {a b : Storage n} (h : Equiv a b) : a.toBuffer32 = b.toBuffer32 :=
  Buffer.ext_get ((size_toBuffer32 a).trans (size_toBuffer32 b).symm) fun i hx hy => by
    rw [get_toBuffer32, get_toBuffer32, h]

theorem toBuffer64_congr {a b : Storage n} (h : Equiv a b) : a.toBuffer64 = b.toBuffer64 :=
  Buffer.ext_get ((size_toBuffer64 a).trans (size_toBuffer64 b).symm) fun i hx hy => by
    rw [get_toBuffer64, get_toBuffer64, h]

end Storage

variable {n : Nat}

/-- Wrap a buffer of 32-bit words without a copy. The entry `i` is `(b.get i _).toNat`. -/
@[inline] def ofBuffer32 (b : Buffer UInt32) (h : b.size = n) : IndexArray n :=
  Quot.mk _ (.u32 b h)

/-- Wrap a buffer of 64-bit words without a copy. The entry `i` is `(b.get i _).toNat`. -/
@[inline] def ofBuffer64 (b : Buffer UInt64) (h : b.size = n) : IndexArray n :=
  Quot.mk _ (.u64 b h)

set_option linter.unusedVariables false in
/-- The entries as a buffer of 32-bit words, without a copy when the storage has 32-bit words. With the
bound `x.Bounded (2 ^ 31)` the bytes are those of an array of SuiteSparse's `int32_t`: each word is
the entry, below `2 ^ 31`. -/
@[inline] def toBuffer32 (x : IndexArray n) (h : x.Bounded (2 ^ 31)) : Buffer UInt32 :=
  Quot.lift (fun a : Storage n => a.toBuffer32) (fun _ _ h => Storage.toBuffer32_congr h) x

set_option linter.unusedVariables false in
/-- The entries as a buffer of 64-bit words, without a copy when the storage has 64-bit words. With the
bound `x.Bounded (2 ^ 63)` the bytes are those of an array of SuiteSparse's `int64_t`: each word is
the entry, below `2 ^ 63`. -/
@[inline] def toBuffer64 (x : IndexArray n) (h : x.Bounded (2 ^ 63)) : Buffer UInt64 :=
  Quot.lift (fun a : Storage n => a.toBuffer64) (fun _ _ h => Storage.toBuffer64_congr h) x

/-- The entries as a buffer of 64-bit words (their `toUInt64`), without a copy when the storage has 64-bit
words: `toBuffer64` without the bound. A word is the entry where the entry is below `2 ^ 64`
(`toNat_get_toBuffer64Wrapping`), so a kernel that knows its entries are below `USize.size` reads them
through it. -/
@[inline] def toBuffer64Wrapping (x : IndexArray n) : Buffer UInt64 :=
  Quot.lift (fun a : Storage n => a.toBuffer64) (fun _ _ h => Storage.toBuffer64_congr h) x

@[simp] theorem getElem_ofBuffer32 (b : Buffer UInt32) (h : b.size = n) (i : Fin n) :
    (ofBuffer32 b h)[i] = (b.get i (h ▸ i.2)).toNat :=
  rfl

@[simp] theorem getElem_ofBuffer64 (b : Buffer UInt64) (h : b.size = n) (i : Fin n) :
    (ofBuffer64 b h)[i] = (b.get i (h ▸ i.2)).toNat :=
  rfl

@[simp] theorem size_toBuffer32 (x : IndexArray n) (h : x.Bounded (2 ^ 31)) :
    (x.toBuffer32 h).size = n := by
  induction x using Quot.ind with | _ a => exact Storage.size_toBuffer32 a

@[simp] theorem size_toBuffer64 (x : IndexArray n) (h : x.Bounded (2 ^ 63)) :
    (x.toBuffer64 h).size = n := by
  induction x using Quot.ind with | _ a => exact Storage.size_toBuffer64 a

theorem get_toBuffer32 (x : IndexArray n) (h : x.Bounded (2 ^ 31)) (i : Fin n) :
    ((x.toBuffer32 h).get i (by simp)).toNat = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  have hi : a.get i < 2 ^ 31 := h i
  change (a.toBuffer32.get i _).toNat = a.get i
  have e := Storage.get_toBuffer32 a i (by simp [Storage.size_toBuffer32])
  refine (congrArg UInt32.toNat e).trans ?_
  have : a.get i < 4294967296 := by omega
  simp [Nat.toUInt32, this]

theorem get_toBuffer64 (x : IndexArray n) (h : x.Bounded (2 ^ 63)) (i : Fin n) :
    ((x.toBuffer64 h).get i (by simp)).toNat = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  have hi : a.get i < 2 ^ 63 := h i
  change (a.toBuffer64.get i _).toNat = a.get i
  have e := Storage.get_toBuffer64 a i (by simp [Storage.size_toBuffer64])
  refine (congrArg UInt64.toNat e).trans ?_
  have : a.get i < 18446744073709551616 := by omega
  simp [Nat.toUInt64, this]

@[simp] theorem size_toBuffer64Wrapping (x : IndexArray n) : x.toBuffer64Wrapping.size = n := by
  induction x using Quot.ind with | _ a => exact Storage.size_toBuffer64 a

/-- A word of `toBuffer64Wrapping` is the entry, where the entry is below `2 ^ 64`. -/
theorem toNat_get_toBuffer64Wrapping (x : IndexArray n) (i : Fin n) (h : x[i] < 2 ^ 64) :
    (x.toBuffer64Wrapping.get i (by simp)).toNat = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  change (a.toBuffer64.get i _).toNat = a.get i
  have e := Storage.get_toBuffer64 a i (by simp [Storage.size_toBuffer64])
  refine (congrArg UInt64.toNat e).trans ?_
  have : a.get i < 18446744073709551616 := h
  simp [Nat.toUInt64, this]

/-- Wrapping the words of `toBuffer64Wrapping` gives the array back, where the entries are below `2 ^ 64`. -/
theorem ofBuffer64_toBuffer64Wrapping (x : IndexArray n) (h : x.Bounded (2 ^ 64)) :
    ofBuffer64 x.toBuffer64Wrapping (size_toBuffer64Wrapping x) = x :=
  ext fun i => by simp [toNat_get_toBuffer64Wrapping x i (h i)]

theorem ofBuffer32_toBuffer32 (x : IndexArray n) (h : x.Bounded (2 ^ 31)) :
    ofBuffer32 (x.toBuffer32 h) (size_toBuffer32 x h) = x :=
  ext fun i => by simp [get_toBuffer32 x h i]

theorem ofBuffer64_toBuffer64 (x : IndexArray n) (h : x.Bounded (2 ^ 63)) :
    ofBuffer64 (x.toBuffer64 h) (size_toBuffer64 x h) = x :=
  ext fun i => by simp [get_toBuffer64 x h i]

theorem toBuffer32_ofBuffer32 (b : Buffer UInt32) (hb : b.size = n)
    (h : (ofBuffer32 b hb).Bounded (2 ^ 31)) : (ofBuffer32 b hb).toBuffer32 h = b :=
  rfl

theorem toBuffer64_ofBuffer64 (b : Buffer UInt64) (hb : b.size = n)
    (h : (ofBuffer64 b hb).Bounded (2 ^ 63)) : (ofBuffer64 b hb).toBuffer64 h = b :=
  rfl

theorem getNat!_eq_getElem (b : Buffer UInt64) (h : b.size = n) (i : Fin n) :
    b.getNat! i = (ofBuffer64 b h)[i] := by
  rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ (h ▸ i.2)]
  rfl

/-- `OffsetsValid` of a wrapped 64-bit buffer is NumLean's `Tensor.OffsetsValid` of the buffer. -/
theorem offsetsValid_ofBuffer64_iff (b : Buffer UInt64) (h : b.size = n) (nValues : Nat) :
    (ofBuffer64 b h).OffsetsValid nValues ↔ Tensor.OffsetsValid nValues b := by
  subst h
  have e (i : Nat) (hi : i < b.size) : b.getNat! i = (ofBuffer64 b rfl)[i] := getNat!_eq_getElem b rfl ⟨i, hi⟩
  constructor
  · intro v
    refine ⟨v.size_pos, ?_, fun i => ?_, fun i => ?_⟩
    · rw [e 0 v.size_pos]; exact v.getElem_zero
    · rw [e i (by omega), e (i + 1) (by omega)]
      exact v.getElem_le_getElem_succ i (by omega)
    · rw [e i i.2]; exact v.getElem_le i
  · intro v
    refine ⟨v.size_pos, ?_, fun i hi => ?_, fun i => ?_⟩
    · have := v.getNat!_zero
      rwa [e 0 v.size_pos] at this
    · have := v.getNat!_le_getNat! ⟨i, by omega⟩
      rwa [e i (by omega), e (i + 1) (by omega)] at this
    · have := v.getNat!_le i
      rwa [e i i.2] at this

end IndexArray

end NumLean
