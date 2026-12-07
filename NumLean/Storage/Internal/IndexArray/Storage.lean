/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Mathlib.Data.Nat.All

/-!
# `IndexArray.Storage`: the three representations of an array of indices

An array of `n` natural numbers is stored in 32-bit words, in 64-bit words or as `Nat`s. This file is
the representation; `NumLean/Storage/IndexArray.lean` is the quotient of it by equal entries, which is
the type that statements and kernels use.

## The quotient

`IndexArray n` is the quotient of the storages by equal entries, as `Buffer` is the quotient of the
byte arrays. The storage is invisible in the logic: two arrays with the same entries are equal
(`IndexArray.Lemmas.ext`, no proof obligation) whatever their storage, equality is decided by a loop over
the entries, and no operation has to normalize its result. A normal form ("the smallest storage that
fits") was rejected: `set` of the last large entry would need an `O(n)` scan to know that a smaller
storage fits again, and every kernel output would be scanned for a statement that needs nothing of the
kind. Statements speak `Nat` entries (`x[i]`); no signature mentions the width of the words.
`ofFn bound f h` picks the storage from the bound on the entries: 32-bit words if `bound ≤ 2 ^ 31`,
64-bit words if `bound ≤ 2 ^ 63`, `Nat`s otherwise (below these thresholds signed and unsigned words
agree); `ofArray` takes the bound from one pass over its entries. The 32-bit and 64-bit layouts are the
`int32_t` and `int64_t` of SuiteSparse, so the buffers go to foreign code unchanged.

## `set`, `push`, `append`, `extract` and the storage

`set` writes in place when the array is exclusive. A value that does not fit the words of the storage
re-packs the array to wider words first; `set` never re-packs down, and the width after a sequence of
updates is a performance fact that no theorem mentions. `push` adds one entry at the end and re-packs the
same way (in place and amortised `O(1)` when exclusive). `append` concatenates two arrays: equal storages
take one copy, and for different widths the result has the wider storage, the narrower operand widened
first. `extract` copies the words of a segment without re-packing. The four are lifted through the quotient
from `Storage.set`, `Storage.push`, `Storage.append` and `Storage.extract`.

## Reading an entry

`x[i]` is the value of entry `i`, a `Nat`: one match on the storage, a word read at the position `i`, and
its conversion `UInt32.toNat`/`UInt64.toNat`. An entry that is used as a position or a bound in another
array is read by `Internal.uentry x i hi` instead (`Storage/Internal/IndexArray/WithStorage.lean`), at a
`USize` position and to a `USize`: the word converted by `UInt32.toUSize`/`UInt64.toUSize`, with no `Nat`
formed. It is `x[i]` truncated, for every entry (`IndexArray.Internal.uentry_eq_getElem`, in
`Storage/Internal/IndexArray/Raw.lean`). Kernels read their store directly (`IndexInteger.uget` and
`toUSize`).
-/

@[expose] public section

namespace NumLean

namespace IndexArray

/-- The representation of an `IndexArray n`: `n` entries in packed 32-bit words, in packed 64-bit
words, or as an array of `Nat`. -/
inductive Storage (n : Nat) : Type where
  | u32 (data : Buffer UInt32) (size_eq : data.size = n)
  | u64 (data : Buffer UInt64) (size_eq : data.size = n)
  | nat (data : Array Nat) (size_eq : data.size = n)

namespace Storage

-- The width thresholds `2 ^ 31`, `2 ^ 63` stay powers in goals: with `Nat.reducePow` simp turns them into
-- numerals in the goal but not in the hypotheses `v < 2 ^ 63` passed to it.
attribute [-simp] Nat.reducePow

variable {n : Nat}

/-- Entry `i` as a `Nat`. -/
@[inline] def get (a : Storage n) (i : Fin n) : Nat :=
  match a with
  | .u32 data h => (data.get i (h ▸ i.2)).toNat
  | .u64 data h => (data.get i (h ▸ i.2)).toNat
  | .nat data h => data[i.1]'(h ▸ i.2)

/-- Entry `i` as a `USize` (truncated, `(a.get i).toUSize`, `ugetUSize_eq`), read at the `USize` position `i`:
at the 32-bit and 64-bit storages the word read at that position (`ureadUInt32`, `ureadUInt64`) converted by
`UInt32.toUSize`, `UInt64.toUSize`, so no `Nat` is formed; at the `Nat` storage the `Nat` truncated. This is the
read of an entry that is used as a position or a bound in another array; `get` is the read of its value. -/
@[inline] def ugetUSize (a : Storage n) (i : USize) (hi : i.toNat < n) : USize :=
  match a with
  | .u32 data h => (data.uget i (h ▸ hi)).toUSize
  | .u64 data h => (data.uget i (h ▸ hi)).toUSize
  | .nat data h => (data.uget i (h ▸ hi)).toUSize

/-- The `USize` read of an entry is the truncation of its value, for every entry (no bound). -/
theorem ugetUSize_eq (a : Storage n) (i : USize) (hi : i.toNat < n) :
    a.ugetUSize i hi = (a.get ⟨i.toNat, hi⟩).toUSize := by
  cases a with
  | u32 data h => exact USize.toNat_inj.mp (by simp [ugetUSize, get, Nat.toUSize_eq])
  | u64 data h => exact USize.toNat_inj.mp (by simp [ugetUSize, get, Nat.toUSize_eq])
  | nat data h => rfl

/-- Two storages hold the same entries. -/
def Equiv (a b : Storage n) : Prop := ∀ i, a.get i = b.get i

end Storage

/-- A packed width of an `IndexArray` storage: 32-bit or 64-bit words (`UInt32`, `UInt64`). `bound` is the
threshold below which a value is stored in the words (`2 ^ 31`, `2 ^ 63`, so that the signed and the unsigned
reading agree), `toStorage` the constructor of the storage, `ofNat` and `toNat` the conversion of a value,
exact below `bound`. The operations whose only difference between the two widths is this data are written once
over the class (`setWord`, `pushWord`). -/
class IndexWord (W : Type) {nW : outParam Nat} [ByteRepr W nW] [NeZero nW] where
  /-- The values below `bound` are stored in the words. -/
  bound : Nat
  /-- The storage that holds the words `data`. -/
  toStorage {n : Nat} (data : Buffer W) (size_eq : data.size = n) : Storage n
  /-- The word of a value; truncating. -/
  ofNat : Nat → W
  /-- The value of a word. -/
  toNat : W → Nat
  /-- `ofNat` is exact below `bound`. -/
  toNat_ofNat (v : Nat) (h : v < bound) : toNat (ofNat v) = v
  /-- The entries of `toStorage data` are the values of the words. -/
  get_toStorage {n : Nat} (data : Buffer W) (size_eq : data.size = n) (i : Fin n) :
    (toStorage data size_eq).get i = toNat (data.get i.1 (size_eq ▸ i.2))
  /-- The entries of a storage as words (their `ofNat`): the stored buffer when the storage has this width
  (no copy), a converted buffer otherwise. -/
  ofStorage {n : Nat} (a : Storage n) : Buffer W
  /-- `ofStorage` of the storage that holds `data` is `data`, the same buffer. -/
  ofStorage_toStorage {n : Nat} (data : Buffer W) (size_eq : data.size = n) :
    ofStorage (toStorage data size_eq) = data
  /-- `ofStorage` has `n` words. -/
  size_ofStorage {n : Nat} (a : Storage n) : (ofStorage a).size = n
  /-- A word of `ofStorage a` is the `ofNat` of the entry. -/
  get_ofStorage {n : Nat} (a : Storage n) (i : Fin n) :
    (ofStorage a).get i.1 (by rw [size_ofStorage]; exact i.2) = ofNat (a.get i)

@[inline] instance : IndexWord UInt32 where
  bound := 2 ^ 31
  toStorage data size_eq := .u32 data size_eq
  ofNat v := v.toUInt32
  toNat x := x.toNat
  toNat_ofNat v h := by
    have : v < 4294967296 := by omega  -- `UInt32.size`, as simp shows it
    simp [Nat.toUInt32, this]
  get_toStorage _ _ _ := rfl
  ofStorage a :=
    match a with
    | .u32 data _ => data
    | _ => Buffer.ofFn _ fun i => (a.get i).toUInt32
  ofStorage_toStorage _ _ := rfl
  size_ofStorage a := by
    cases a with
    | u32 data h => simpa using h
    | u64 _ _ => simp
    | nat _ _ => simp
  get_ofStorage a i := by
    cases a with
    | u32 data h => simp [Storage.get, Nat.toUInt32]
    | u64 _ _ => simp [Buffer.Lemmas.get_ofFn]
    | nat _ _ => simp [Buffer.Lemmas.get_ofFn]

@[inline] instance : IndexWord UInt64 where
  bound := 2 ^ 63
  toStorage data size_eq := .u64 data size_eq
  ofNat v := v.toUInt64
  toNat x := x.toNat
  toNat_ofNat v h := by
    have : v < 18446744073709551616 := by omega  -- `UInt64.size`, as simp shows it
    simp [Nat.toUInt64, this]
  get_toStorage _ _ _ := rfl
  ofStorage a :=
    match a with
    | .u64 data _ => data
    | .u32 data _ => data.map UInt32.toUInt64
    | .nat _ _ => Buffer.ofFn _ fun i => (a.get i).toUInt64
  ofStorage_toStorage _ _ := rfl
  size_ofStorage a := by
    cases a with
    | u32 data h => simpa using h
    | u64 data h => simpa using h
    | nat _ _ => simp
  get_ofStorage a i := by
    cases a with
    | u32 data h => simp [Storage.get, Nat.toUInt64]
    | u64 data h => simp [Storage.get, Nat.toUInt64]
    | nat _ _ => simp [Buffer.Lemmas.get_ofFn]

namespace Storage

variable {n : Nat}

/-- Two storages that hold the same entries have the same words of `W`: the entries are the words
(`IndexWord.get_ofStorage`). It makes `IndexArray.toBuffer` well defined on the quotient. -/
theorem ofStorage_congr {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]
    {a b : Storage n} (h : Equiv a b) :
    IndexWord.ofStorage (W := W) a = IndexWord.ofStorage b :=
  Buffer.Lemmas.ext_get ((IndexWord.size_ofStorage a).trans (IndexWord.size_ofStorage b).symm) fun i hx hy => by
    have hi : i < n := by simpa [IndexWord.size_ofStorage] using hx
    have e1 := IndexWord.get_ofStorage (W := W) a ⟨i, hi⟩
    have e2 := IndexWord.get_ofStorage (W := W) b ⟨i, hi⟩
    exact e1.trans ((congrArg IndexWord.ofNat (h ⟨i, hi⟩)).trans e2.symm)

set_option linter.unusedVariables false in
/-- The storage of the entries `f i`, all below `bound`: 32-bit words if `bound ≤ 2 ^ 31`, 64-bit
words if `bound ≤ 2 ^ 63`, `Nat`s otherwise. The hypothesis `h` is only used by `get_ofFn`. -/
@[inline] def ofFn (n bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) : Storage n :=
  if _ : bound ≤ 2 ^ 31 then .u32 (Buffer.ofFn n fun i => (f i).toUInt32) (Buffer.Lemmas.size_ofFn ..)
  else if _ : bound ≤ 2 ^ 63 then .u64 (Buffer.ofFn n fun i => (f i).toUInt64) (Buffer.Lemmas.size_ofFn ..)
  else .nat (Array.ofFn f) (Array.size_ofFn)

theorem get_ofFn (n bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) (i : Fin n) :
    (ofFn n bound f h).get i = f i := by
  unfold ofFn
  have hi := h i
  split_ifs with h32 h64
  · have : f i < 4294967296 := by omega  -- `UInt32.size`, as simp shows it
    simp [get, Buffer.Lemmas.get_ofFn, Nat.toUInt32, this]
  · have : f i < 18446744073709551616 := by omega  -- `UInt64.size`, as simp shows it
    simp [get, Buffer.Lemmas.get_ofFn, Nat.toUInt64, this]
  · simp [get]

/-- The width of the words: 32, 64, or 0 for the unbounded `Nat` storage. -/
def width (a : Storage n) : Nat :=
  match a with
  | .u32 .. => 32
  | .u64 .. => 64
  | .nat .. => 0

/-- `Nat` entries of 32-bit words. -/
@[inline] def natsOfU32 (data : Buffer UInt32) : Array Nat := data.toArray.map UInt32.toNat

/-- `Nat` entries of 64-bit words. -/
@[inline] def natsOfU64 (data : Buffer UInt64) : Array Nat := data.toArray.map UInt64.toNat

/-- Set entry `i` of a `Nat` storage. -/
@[inline] def setNat (data : Array Nat) (size_eq : data.size = n) (i : Fin n) (v : Nat) :
    Storage n :=
  .nat (data.set i.1 v (size_eq ▸ i.2)) (by simp [size_eq])

section Word

variable {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

/-- Set entry `i` of a storage of words of `W`: in place if `v < IndexWord.bound`, otherwise the storage
`wider ()`, which holds the entries of the storage with `v` written. `wider` is a thunk of the caller
(inlined, no closure at run time). -/
@[inline] def setWord (data : Buffer W) (size_eq : data.size = n) (i : Fin n) (v : Nat)
    (wider : Unit → Storage n) : Storage n :=
  if v < IndexWord.bound W then
    IndexWord.toStorage (data.set i.1 (IndexWord.ofNat v) (size_eq ▸ i.2)) (by simp [size_eq])
  else wider ()

/-- `setWord` has the entries of the storage with `v` written at `i`, given that `wider ()` has them for the
values that do not fit. -/
theorem get_setWord (data : Buffer W) (size_eq : data.size = n) (i j : Fin n) (v : Nat)
    (wider : Unit → Storage n)
    (hw : (wider ()).get j = if j = i then v else (IndexWord.toStorage data size_eq).get j) :
    (setWord data size_eq i v wider).get j =
      if j = i then v else (IndexWord.toStorage data size_eq).get j := by
  unfold setWord
  by_cases hv : v < IndexWord.bound W
  · simp only [hv, ↓reduceIte]
    by_cases hji : j = i
    · subst hji
      simp [IndexWord.get_toStorage, IndexWord.toNat_ofNat _ hv]
    · simp [IndexWord.get_toStorage, hji, Buffer.Lemmas.get_set_ne _ _ _ _ _ (Fin.val_ne_of_ne hji)]
  · simp only [hv, ↓reduceIte]
    exact hw

/-- Append `v` to a storage of words of `W`: in place if `v < IndexWord.bound`, otherwise the storage
`wider ()`, which holds the entries of the storage followed by `v`. -/
@[inline] def pushWord (data : Buffer W) (size_eq : data.size = n) (v : Nat)
    (wider : Unit → Storage (n + 1)) : Storage (n + 1) :=
  if v < IndexWord.bound W then
    IndexWord.toStorage (data.push (IndexWord.ofNat v)) (by simp [size_eq])
  else wider ()

/-- `pushWord` has the entries of the storage followed by `v`, given that `wider ()` has them for the
values that do not fit. -/
theorem get_pushWord (data : Buffer W) (size_eq : data.size = n) (v : Nat)
    (wider : Unit → Storage (n + 1)) (i : Fin (n + 1))
    (hw : (wider ()).get i =
      if hi : i.1 < n then (IndexWord.toStorage data size_eq).get ⟨i.1, hi⟩ else v) :
    (pushWord data size_eq v wider).get i =
      if hi : i.1 < n then (IndexWord.toStorage data size_eq).get ⟨i.1, hi⟩ else v := by
  unfold pushWord
  by_cases hv : v < IndexWord.bound W
  · simp only [hv, ↓reduceIte]
    rw [IndexWord.get_toStorage]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte]
      rw [IndexWord.get_toStorage]
      exact congrArg IndexWord.toNat (Buffer.Lemmas.get_push_lt _ _ (size_eq ▸ hi) _)
    · simp only [hi, ↓reduceDIte]
      have : i.1 = data.size := by have := i.2; omega
      simp only [this]
      rw [Buffer.Lemmas.get_push_eq]
      exact IndexWord.toNat_ofNat _ hv
  · simp only [hv, ↓reduceIte]
    exact hw

end Word

/-- Replace entry `i` by `v`. A value that does not fit the words of the storage re-packs the array to
64-bit words or to `Nat`s first; the storage never re-packs down. -/
@[inline] def set (a : Storage n) (i : Fin n) (v : Nat) : Storage n :=
  match a with
  | .u32 data h =>
    setWord data h i v fun _ =>
      setWord (data.map UInt32.toUInt64) (by simp [h]) i v fun _ =>
        setNat (natsOfU32 data) (by simp [natsOfU32, h]) i v
  | .u64 data h =>
    setWord data h i v fun _ => setNat (natsOfU64 data) (by simp [natsOfU64, h]) i v
  | .nat data h => setNat data h i v

theorem get_setNat (data : Array Nat) (h : data.size = n) (i j : Fin n) (v : Nat) :
    (setNat data h i v).get j = if j = i then v else (Storage.nat data h).get j := by
  by_cases hji : j = i
  · subst hji; simp [setNat, get]
  · simp [setNat, get, Array.getElem_set, hji, Ne.symm (Fin.val_ne_of_ne hji)]

theorem get_nat_natsOfU64 (data : Buffer UInt64) (h : data.size = n) (h' : (natsOfU64 data).size = n)
    (j : Fin n) : (Storage.nat (natsOfU64 data) h').get j = (Storage.u64 data h).get j := by
  simp [get, natsOfU64]

theorem get_nat_natsOfU32 (data : Buffer UInt32) (h : data.size = n) (h' : (natsOfU32 data).size = n)
    (j : Fin n) : (Storage.nat (natsOfU32 data) h').get j = (Storage.u32 data h).get j := by
  simp [get, natsOfU32]

theorem get_u64_map (data : Buffer UInt32) (h : data.size = n)
    (h' : (data.map UInt32.toUInt64).size = n) (j : Fin n) :
    (Storage.u64 (data.map UInt32.toUInt64) h').get j = (Storage.u32 data h).get j := by
  simp [get]

theorem get_set (a : Storage n) (i j : Fin n) (v : Nat) :
    (a.set i v).get j = if j = i then v else a.get j := by
  cases a with
  | u32 data h =>
    unfold set
    refine get_setWord data h i j v _ ?_
    refine (get_setWord (data.map UInt32.toUInt64) (by simp [h]) i j v _ ?_).trans ?_
    · rw [get_setNat]
      exact congrArg (fun x => if j = i then v else x) ((get_nat_natsOfU32 data h _ j).trans (get_u64_map data h _ j).symm)
    · exact congrArg (fun x => if j = i then v else x) (get_u64_map ..)
  | u64 data h =>
    unfold set
    refine get_setWord data h i j v _ ?_
    rw [get_setNat]
    exact congrArg (fun x => if j = i then v else x) (get_nat_natsOfU64 ..)
  | nat data h => exact get_setNat data h i j v

/-- Append `v` to a `Nat` storage. -/
@[inline] def pushNat (data : Array Nat) (size_eq : data.size = n) (v : Nat) : Storage (n + 1) :=
  .nat (data.push v) (by simp [size_eq])

/-- Append `v` to the entries. A value that does not fit the words of the storage re-packs the array
to wider words first; the storage never re-packs down. -/
@[inline] def push (a : Storage n) (v : Nat) : Storage (n + 1) :=
  match a with
  | .u32 data h =>
    pushWord data h v fun _ =>
      pushWord (data.map UInt32.toUInt64) (by simp [h]) v fun _ =>
        pushNat (natsOfU32 data) (by simp [natsOfU32, h]) v
  | .u64 data h =>
    pushWord data h v fun _ => pushNat (natsOfU64 data) (by simp [natsOfU64, h]) v
  | .nat data h => pushNat data h v

theorem get_pushNat (data : Array Nat) (h : data.size = n) (v : Nat) (i : Fin (n + 1)) :
    (pushNat data h v).get i =
      if hi : i.1 < n then (Storage.nat data h).get ⟨i.1, hi⟩ else v := by
  subst h
  by_cases hi : i.1 < data.size
  · simp only [hi, ↓reduceDIte]
    simp [pushNat, get, Array.getElem_push, hi]
  · simp only [hi, ↓reduceDIte]
    have : i.1 = data.size := by have := i.2; omega
    simp [pushNat, get, this]

theorem get_push (a : Storage n) (v : Nat) (i : Fin (n + 1)) :
    (a.push v).get i = if hi : i.1 < n then a.get ⟨i.1, hi⟩ else v := by
  cases a with
  | u32 data h =>
    unfold push
    refine get_pushWord data h v _ i ?_
    refine (get_pushWord (data.map UInt32.toUInt64) (by simp [h]) v _ i ?_).trans ?_
    · rw [get_pushNat]
      exact dite_congr rfl (fun hi => (get_nat_natsOfU32 data h _ _).trans (get_u64_map data h _ _).symm) (fun _ => rfl)
    · exact dite_congr rfl (fun hi => get_u64_map ..) (fun _ => rfl)
  | u64 data h =>
    unfold push
    refine get_pushWord data h v _ i ?_
    rw [get_pushNat]
    exact dite_congr rfl (fun hi => get_nat_natsOfU64 ..) (fun _ => rfl)
  | nat data h => exact get_pushNat data h v i

variable {m : Nat}

/-- Concatenate two storages: equal widths append with one copy; with different widths the result has
the wider of the two, the narrower operand widened first. -/
@[inline] def append (a : Storage n) (b : Storage m) : Storage (n + m) :=
  match a, b with
  | .u32 x hx, .u32 y hy => .u32 (x.append y) (by simp [hx, hy])
  | .u32 x hx, .u64 y hy => .u64 ((x.map UInt32.toUInt64).append y) (by simp [hx, hy])
  | .u32 x hx, .nat y hy => .nat (natsOfU32 x ++ y) (by simp [natsOfU32, hx, hy])
  | .u64 x hx, .u32 y hy => .u64 (x.append (y.map UInt32.toUInt64)) (by simp [hx, hy])
  | .u64 x hx, .u64 y hy => .u64 (x.append y) (by simp [hx, hy])
  | .u64 x hx, .nat y hy => .nat (natsOfU64 x ++ y) (by simp [natsOfU64, hx, hy])
  | .nat x hx, .u32 y hy => .nat (x ++ natsOfU32 y) (by simp [natsOfU32, hx, hy])
  | .nat x hx, .u64 y hy => .nat (x ++ natsOfU64 y) (by simp [natsOfU64, hx, hy])
  | .nat x hx, .nat y hy => .nat (x ++ y) (by simp [hx, hy])

theorem get_append (a : Storage n) (b : Storage m) (i : Fin (n + m)) :
    (a.append b).get i =
      if hi : i.1 < n then a.get ⟨i.1, hi⟩ else b.get ⟨i.1 - n, by omega⟩ := by
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases b with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      subst hx hy <;>
      simp [append, get, natsOfU32, natsOfU64, Buffer.Lemmas.get_append_left, hi]
  · simp only [hi, ↓reduceDIte]
    have hle : n ≤ i.1 := Nat.le_of_not_lt hi
    rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases b with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      subst hx hy <;>
      simp [append, get, natsOfU32, natsOfU64, Buffer.Lemmas.get_append_right, hle]

/-- The `len` entries from the position `start` on, in the storage of `a`: one copy of the words, no
re-packing (`Buffer.extract`, `Array.extract`). -/
@[inline] def extract (a : Storage n) (start len : Nat) (h : start + len ≤ n) : Storage len :=
  match a with
  | .u32 data hd => .u32 (data.extract start (start + len)) (by simp [hd]; omega)
  | .u64 data hd => .u64 (data.extract start (start + len)) (by simp [hd]; omega)
  | .nat data hd => .nat (data.extract start (start + len)) (by simp [hd]; omega)

theorem get_extract (a : Storage n) (start len : Nat) (h : start + len ≤ n) (i : Fin len) :
    (a.extract start len h).get i = a.get ⟨start + i.1, by omega⟩ := by
  rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> subst hx <;>
    simp [extract, get, Buffer.Lemmas.get_extract, Array.getElem_extract]

end Storage

/-- One plus the largest entry of `a` (`0` for the empty array), in one pass. -/
@[inline] def succMax (a : Array Nat) : Nat := a.foldl (fun m x => max m (x + 1)) 0

theorem Internal.lt_foldl_succMax (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x < l.foldl (fun m y => max m (y + 1)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have : ∀ (l : List Nat) (init : Nat), init ≤ l.foldl (fun m y => max m (y + 1)) init := by
        intro l
        induction l with
        | nil => intro init; exact Nat.le_refl _
        | cons y l ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (this l _)
    · exact ih _ hx

theorem Internal.getElem_lt_succMax (a : Array Nat) (i : Nat) (hi : i < a.size) : a[i] < succMax a := by
  unfold succMax
  rw [← Array.foldl_toList]
  exact Internal.lt_foldl_succMax _ _ _ (by simp)

end IndexArray

end NumLean
