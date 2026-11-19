module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.Internal.IndexArray.Storage

/-!
# `IndexInteger`: the entry type of a storage, for kernels written once

A kernel on an `IndexArray` runs on one of its three storages (`IndexArray.Storage`): 32-bit words,
64-bit words or `Nat`s. `IndexInteger ι` is the class of the three entry types `UInt32`, `UInt64` and
`Nat`, with the store that holds them (`Buffer UInt32`, `Buffer UInt64`, `Array Nat`), so that a kernel
is written once over `[IndexInteger ι]` and compiled for each width by specialisation.

The loops over a position range `start ≤ k < stop` of a store run on a `USize` counter:

* `foldRange`: a left fold, through the native `Fold` over `start...stop : Std.Rco USize`;
* `allRcoNative` (of `NumLean/Loop/Internal/RcoNative.lean`) over `start...stop`: a test on each entry, stopping
  at the first failure; `IndexInteger` has no loop of its own for it;
* `allAdjacent`: a test on each pair of neighbouring entries, stopping at the first failure;
* `map`: a store of another `IndexInteger` from the entries, through the store builder.

`cast` converts an entry to another entry type (through `toUSize` and `ofNatUSize`), so that a kernel
on two arrays of different widths compares their entries in one type.

A loop that builds a store by pushing and counts the entries it has written as a `USize` appends with
`pushAt s k hk x` (`hk : k.toNat = size s`), which is `push` (`pushAt_eq`): at the word stores it is
`Buffer.pushAt`, whose byte offset is the `USize` product `k * n`, so the push has no `Nat` arithmetic, where
`push` divides the byte size and multiplies back on `Nat`s.

Instantiated at `UInt32` and `UInt64` they compile to loops on unboxed integers
(`Tests/IR/IndexArrayIR.lean` checks it); at `Nat` they are the exact `Nat` arithmetic.
`IndexArray.Internal.withStorage` (`Storage/Internal/IndexArray/Dispatch.lean`) picks the instance of an array.
The unchecked dispatch of `Tests/Storage/UnsafeStorage.lean` serves
the tests that call a kernel on a store directly.

The class states the laws that the proofs about the kernels need, once, as `Prop` fields (they are erased at
run time): reading a store gives the entry of the storage that wraps it (`toNat_uget`), the comparisons are
those of the values (`lt_iff_toNat_lt`, `le_iff_toNat_le`, `toNat_inj`), `ofNat` is exact below `2 ^ 31`
(`toNat_ofNat`; below `2 ^ 63` at `UInt64` and `Nat`, `toNat_ofNat_uint64` and `toNat_ofNat_nat`) and a value
it does not represent is above every entry (`toNat_lt_of_toNat_ofNat_ne`), `toUSize` truncates the value
(`toUSize_eq`), `ofUFn` writes `f k` at position `k` (`uget_ofUFn`), and `pushAt` is `push` (`pushAt_eq`).
The loops are described in `Nat` positions in `IndexIntegerLemmas.lean`.

The truncating `ofNat` and `toUSize` are exact only below the storage thresholds (`2 ^ 31`, `2 ^ 63`)
and below `USize.size`: a kernel uses them on values it knows to be in range.

Lemmas on the three instances, for the kernels that write an output store through `ofNatUSize` (the `hμ` of
their theorems): `toNat_ofNatUSize_uint32` (below a bound `≤ 2 ^ 31`), `toNat_ofNatUSize_uint64_of_le`
(below a bound `≤ USize.size`; `toNat_ofNatUSize_uint64` for any `USize`) and `toNat_ofNatUSize_nat`
(no bound).
-/

@[expose] public section

namespace NumLean

/-- An entry type of an `IndexArray` storage: `UInt32`, `UInt64` or `Nat`, with its store (`Store`)
and the unboxed operations a kernel needs. `ofNat` and `toUSize` truncate; they are exact on the values
of the storage (below `2 ^ 31`, `2 ^ 63` or `USize.size`). -/
class IndexInteger (ι : Type) extends LT ι, LE ι where
  /-- The array of entries: `Buffer UInt32`, `Buffer UInt64` or `Array Nat`. -/
  Store : Type
  /-- The number of entries of a store. -/
  size (s : Store) : Nat
  /-- Entry `k` of `s`, without a bounds check at run time. -/
  uget (s : Store) (k : USize) (hk : k.toNat < size s) : ι
  /-- The value of an entry. -/
  toNat (x : ι) : Nat
  /-- An entry as a `USize`, for a position in another array; truncating. -/
  toUSize (x : ι) : USize
  /-- The entry of value `v`; truncating. -/
  ofNat (v : Nat) : ι
  /-- The entry of value `v`, given also as `u = v.toUSize`: the fixed widths truncate `u`, so no `Nat`
  is formed at run time, and `Nat` takes `v`. It converts an entry of another storage (`cast`). -/
  ofNatUSize (v : Nat) (u : USize) : ι
  /-- The store of `m` entries `f k`, `k < m`, each written once. -/
  ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) : Store
  size_ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) : size (ofUFn m f) = m
  /-- The empty store with room for `c` entries. -/
  emptyWithCapacity (c : Nat) : Store
  size_emptyWithCapacity (c : Nat) : size (emptyWithCapacity c) = 0
  /-- `s` with the entry `x` appended; in place when `s` is exclusive. -/
  push (s : Store) (x : ι) : Store
  size_push (s : Store) (x : ι) : size (push s x) = size s + 1
  /-- `push s x`, given the number of entries `k` of `s` as a `USize` (`hk`): a loop that counts what it
  has written appends with no `Nat` arithmetic (the word stores form the byte offset as a `USize`
  product, `Buffer.pushAt`). -/
  pushAt (s : Store) (k : USize) (hk : k.toNat = size s) (x : ι) : Store
  /-- `pushAt` is `push`. -/
  pushAt_eq (s : Store) (k : USize) (hk : k.toNat = size s) (x : ι) : pushAt s k hk x = push s x
  /-- The `IndexArray` storage that holds `s`, without a copy. -/
  wrap {n : Nat} (s : Store) (h : size s = n) : IndexArray.Storage n
  /-- `<` on entries is decided by the machine comparison. -/
  decLt (x y : ι) : Decidable (x < y)
  /-- `≤` on entries is decided by the machine comparison. -/
  decLe (x y : ι) : Decidable (x ≤ y)
  /-- Equality of entries is decided by the machine comparison. -/
  decEq (x y : ι) : Decidable (x = y)
  /-- Reading a store gives the entry of the `IndexArray` storage that wraps it. -/
  toNat_uget (s : Store) (k : USize) (hk : k.toNat < size s) :
    toNat (uget s k hk) = (wrap (n := size s) s rfl).get ⟨k.toNat, hk⟩
  /-- `<` on entries is `<` on their values. -/
  lt_iff_toNat_lt (x y : ι) : x < y ↔ toNat x < toNat y
  /-- `≤` on entries is `≤` on their values. -/
  le_iff_toNat_le (x y : ι) : x ≤ y ↔ toNat x ≤ toNat y
  /-- Entries are equal when their values are. -/
  toNat_inj (x y : ι) : toNat x = toNat y ↔ x = y
  /-- `ofNat` is exact below `2 ^ 31`, the threshold of the 32-bit storage. At `UInt64` and `Nat` it is
  exact below `2 ^ 63` (`toNat_ofNat_uint64`, `toNat_ofNat_nat`). -/
  toNat_ofNat (v : Nat) (h : v < 2 ^ 31) : toNat (ofNat v : ι) = v
  /-- A value that `ofNat` does not represent is above every entry. -/
  toNat_lt_of_toNat_ofNat_ne (x : ι) (v : Nat) (h : toNat (ofNat v : ι) ≠ v) : toNat x < v
  /-- `toUSize` is the truncation of the value. -/
  toUSize_eq (x : ι) : toUSize x = (toNat x).toUSize
  /-- Reading position `k` of `ofUFn m f` gives `f k`. -/
  uget_ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) (k : USize) (hk : k.toNat < m) :
    uget (ofUFn m f) k (by rw [size_ofUFn]; exact hk) = f k hk
  /-- Reading `push s x`: an old position gives the old entry, the new position gives `x`. -/
  uget_push (s : Store) (x : ι) (k : USize) (hk : k.toNat < size (push s x)) :
    uget (push s x) k hk = if h : k.toNat < size s then uget s k h else x
  /-- Reading `wrap (push s x)` at a `Nat` position: an old position gives the old entry, the new position
  gives the value of `x`. No bound on the size: this is `uget_push` without a `USize` position. -/
  get_wrap_push (s : Store) (x : ι) (i : Fin (size (push s x))) :
    (wrap (n := size (push s x)) (push s x) rfl).get i =
      if h : i.1 < size s then (wrap (n := size s) s rfl).get ⟨i.1, h⟩ else toNat x
  /-- `ofNatUSize v u` is exact when `u` is `v` as a `USize` and `v < 2 ^ 31`. -/
  toNat_ofNatUSize (v : Nat) (u : USize) (hu : u.toNat = v) (h : v < 2 ^ 31) :
    toNat (ofNatUSize v u : ι) = v

/-- `<` on the entries of a kernel written over `[IndexInteger ι]`. -/
@[inline] instance (priority := low) IndexInteger.instDecidableLt {ι : Type} [IndexInteger ι]
    (x y : ι) : Decidable (x < y) :=
  IndexInteger.decLt x y

/-- `≤` on the entries of a kernel written over `[IndexInteger ι]`. -/
@[inline] instance (priority := low) IndexInteger.instDecidableLe {ι : Type} [IndexInteger ι]
    (x y : ι) : Decidable (x ≤ y) :=
  IndexInteger.decLe x y

/-- Equality of the entries of a kernel written over `[IndexInteger ι]`. -/
@[inline] instance (priority := low) IndexInteger.instDecidableEq {ι : Type} [IndexInteger ι] :
    DecidableEq ι :=
  IndexInteger.decEq

@[inline] instance : IndexInteger UInt32 where
  Store := Buffer UInt32
  size s := s.size
  uget s k hk := s.uget k hk
  toNat x := x.toNat
  toUSize x := x.toUSize
  ofNat v := v.toUInt32
  ofNatUSize _ u := u.toUInt32
  ofUFn m f := Buffer.ofUFn m f
  size_ofUFn m f := Buffer.Lemmas.size_ofUFn m f
  emptyWithCapacity c := Buffer.emptyWithCapacity c
  size_emptyWithCapacity c := Buffer.Lemmas.size_emptyWithCapacity c
  push s x := s.push x
  size_push s x := Buffer.Lemmas.size_push s x
  pushAt s k hk x := s.pushAt k hk x
  pushAt_eq s k hk x := Buffer.Lemmas.pushAt_eq s k hk x
  wrap s h := .u32 s h
  decLt x y := inferInstanceAs (Decidable (x < y))
  decLe x y := inferInstanceAs (Decidable (x ≤ y))
  decEq x y := inferInstanceAs (Decidable (x = y))
  toNat_uget s k hk := by simp [IndexArray.Storage.get]
  lt_iff_toNat_lt x y := UInt32.lt_iff_toNat_lt
  le_iff_toNat_le x y := UInt32.le_iff_toNat_le
  toNat_inj x y := UInt32.toNat_inj
  toNat_ofNat v h := by
    have : v < 4294967296 := by omega
    simp [Nat.toUInt32, this]
  toNat_lt_of_toNat_ofNat_ne x v h := by
    have hx := x.toNat_lt
    by_cases hv : v < 4294967296
    · simp [Nat.toUInt32, hv] at h
    · omega
  toUSize_eq x := USize.toNat_inj.mp (by simp [Nat.toUSize_eq])
  uget_ofUFn m f k hk := by simp [Buffer.Lemmas.uget_eq_get]
  uget_push s x k hk := by
    have hk' : k.toNat < s.size + 1 := by simpa [Buffer.Lemmas.size_push] using hk
    by_cases h : k.toNat < s.size
    · simp only [h, ↓reduceDIte]
      simp only [Buffer.Lemmas.uget_eq_get]
      exact Buffer.Lemmas.get_push_lt s x h _
    · simp only [h, ↓reduceDIte]
      have : k.toNat = s.size := by omega
      simp only [Buffer.Lemmas.uget_eq_get]
      simp [this]
  get_wrap_push s x i := by
    by_cases h : i.1 < s.size
    · simp only [h, ↓reduceDIte]
      exact congrArg UInt32.toNat (Buffer.Lemmas.get_push_lt s x h _)
    · simp only [h, ↓reduceDIte]
      have : i.1 = s.size := by have := i.2; simp only [Buffer.Lemmas.size_push] at this; omega
      show ((s.push x).get i.1 _).toNat = x.toNat
      simp [this]
  toNat_ofNatUSize v u hu h := by
    subst hu
    simp
    omega

@[inline] instance : IndexInteger UInt64 where
  Store := Buffer UInt64
  size s := s.size
  uget s k hk := s.uget k hk
  toNat x := x.toNat
  toUSize x := x.toUSize
  ofNat v := v.toUInt64
  ofNatUSize _ u := u.toUInt64
  ofUFn m f := Buffer.ofUFn m f
  size_ofUFn m f := Buffer.Lemmas.size_ofUFn m f
  emptyWithCapacity c := Buffer.emptyWithCapacity c
  size_emptyWithCapacity c := Buffer.Lemmas.size_emptyWithCapacity c
  push s x := s.push x
  size_push s x := Buffer.Lemmas.size_push s x
  pushAt s k hk x := s.pushAt k hk x
  pushAt_eq s k hk x := Buffer.Lemmas.pushAt_eq s k hk x
  wrap s h := .u64 s h
  decLt x y := inferInstanceAs (Decidable (x < y))
  decLe x y := inferInstanceAs (Decidable (x ≤ y))
  decEq x y := inferInstanceAs (Decidable (x = y))
  toNat_uget s k hk := by simp [IndexArray.Storage.get]
  lt_iff_toNat_lt x y := UInt64.lt_iff_toNat_lt
  le_iff_toNat_le x y := UInt64.le_iff_toNat_le
  toNat_inj x y := UInt64.toNat_inj
  toNat_ofNat v h := by
    have : v < 18446744073709551616 := by omega
    simp [Nat.toUInt64, this]
  toNat_lt_of_toNat_ofNat_ne x v h := by
    have hx := x.toNat_lt
    by_cases hv : v < 18446744073709551616
    · simp [Nat.toUInt64, hv] at h
    · omega
  toUSize_eq x := USize.toNat_inj.mp (by simp [Nat.toUSize_eq])
  uget_ofUFn m f k hk := by simp [Buffer.Lemmas.uget_eq_get]
  uget_push s x k hk := by
    have hk' : k.toNat < s.size + 1 := by simpa [Buffer.Lemmas.size_push] using hk
    by_cases h : k.toNat < s.size
    · simp only [h, ↓reduceDIte]
      simp only [Buffer.Lemmas.uget_eq_get]
      exact Buffer.Lemmas.get_push_lt s x h _
    · simp only [h, ↓reduceDIte]
      have : k.toNat = s.size := by omega
      simp only [Buffer.Lemmas.uget_eq_get]
      simp [this]
  get_wrap_push s x i := by
    by_cases h : i.1 < s.size
    · simp only [h, ↓reduceDIte]
      exact congrArg UInt64.toNat (Buffer.Lemmas.get_push_lt s x h _)
    · simp only [h, ↓reduceDIte]
      have : i.1 = s.size := by have := i.2; simp only [Buffer.Lemmas.size_push] at this; omega
      show ((s.push x).get i.1 _).toNat = x.toNat
      simp [this]
  toNat_ofNatUSize v u hu h := by
    subst hu
    simp

@[inline] instance : IndexInteger Nat where
  Store := Array Nat
  size s := s.size
  uget s k hk := s.uget k hk
  toNat x := x
  toUSize x := x.toUSize
  ofNat v := v
  ofNatUSize v _ := v
  ofUFn m f := Array.ofFn fun i : Fin m => f i.1.toUSize (by
    rw [Nat.toUSize_eq, USize.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.2)
  size_ofUFn _ _ := Array.size_ofFn
  emptyWithCapacity c := Array.emptyWithCapacity c
  size_emptyWithCapacity c := by simp
  push s x := s.push x
  size_push s x := Array.size_push x
  pushAt s _ _ x := s.push x
  pushAt_eq _ _ _ _ := rfl
  wrap s h := .nat s h
  decLt x y := inferInstanceAs (Decidable (x < y))
  decLe x y := inferInstanceAs (Decidable (x ≤ y))
  decEq x y := inferInstanceAs (Decidable (x = y))
  toNat_uget s k hk := by simp [IndexArray.Storage.get]
  lt_iff_toNat_lt x y := Iff.rfl
  le_iff_toNat_le x y := Iff.rfl
  toNat_inj x y := Iff.rfl
  toNat_ofNat v h := rfl
  toNat_lt_of_toNat_ofNat_ne x v h := absurd rfl h
  toUSize_eq x := rfl
  uget_ofUFn m f k hk := by
    simp [Array.uget]
  uget_push s x k hk := by
    have hk' : k.toNat < s.size + 1 := by simpa using hk
    by_cases h : k.toNat < s.size
    · simp only [h, ↓reduceDIte]
      simp [Array.uget, Array.getElem_push, h]
    · simp only [h, ↓reduceDIte]
      have : k.toNat = s.size := by omega
      simp [Array.uget, Array.getElem_push, this]
  get_wrap_push s x i := by
    by_cases h : i.1 < s.size
    · simp only [h, ↓reduceDIte]
      show (s.push x)[i.1]'_ = s[i.1]
      simp [Array.getElem_push, h]
    · simp only [h, ↓reduceDIte]
      have : i.1 = s.size := by have := i.2; simp only [Array.size_push] at this; omega
      show (s.push x)[i.1]'_ = x
      simp [Array.getElem_push, this]
  toNat_ofNatUSize v _ _ _ := rfl

namespace IndexInteger

universe u

variable {ι : Type} [IndexInteger ι]

/-- `toUSize` is exact on the values that fit a `USize`. -/
theorem toNat_toUSize (x : ι) (h : toNat x < USize.size) : (toUSize x).toNat = toNat x := by
  rw [toUSize_eq]; exact USize.toNat_toUSize_of_lt _ h

/-- `ofNat` at `UInt64` is exact below `2 ^ 63`, the threshold of the 64-bit storage. -/
theorem toNat_ofNat_uint64 (v : Nat) (h : v < 2 ^ 63) : toNat (ofNat v : UInt64) = v :=
  have : v < 18446744073709551616 := by omega
  by simp [IndexInteger.ofNat, IndexInteger.toNat, Nat.toUInt64, this]

/-- `ofNat` at `Nat` is exact. -/
theorem toNat_ofNat_nat (v : Nat) : toNat (ofNat v : Nat) = v := rfl

/-- `ofNatUSize` at `UInt64` is exact on a `USize` (so below `2 ^ 64`; the field `toNat_ofNatUSize`
needs only `2 ^ 31`). -/
theorem toNat_ofNatUSize_uint64 (v : Nat) (u : USize) (hu : u.toNat = v) :
    toNat (ofNatUSize v u : UInt64) = v := by
  subst hu
  simp [IndexInteger.ofNatUSize, IndexInteger.toNat]

/-- `ofNatUSize` at `Nat` keeps the value: no bound. -/
theorem toNat_ofNatUSize_nat (v : Nat) (u : USize) : toNat (ofNatUSize v u : Nat) = v := rfl

/-- `ofNatUSize` at `UInt32` is exact below a bound `bound ≤ 2 ^ 31`: the `hμ` of an output kernel into the
32-bit storage (`positionsKernel_eq`, `countOffsetsKernel_eq`). -/
theorem toNat_ofNatUSize_uint32 {bound : Nat} (hb : bound ≤ 2 ^ 31) (v : Nat) (hv : v < bound) :
    toNat (ofNatUSize v v.toUSize : UInt32) = v :=
  toNat_ofNatUSize v _
    (USize.toNat_toUSize_of_lt _ (by have := USize.le_size; omega)) (by omega)

/-- `ofNatUSize` at `UInt64` is exact below a bound `bound ≤ USize.size`: the `hμ` of an output kernel into
the 64-bit storage. The bound `2 ^ 63` of the 64-bit storage is not needed: the value is that of the
`USize`, which a 64-bit word holds. -/
theorem toNat_ofNatUSize_uint64_of_le {bound : Nat} (hb : bound ≤ USize.size) (v : Nat)
    (hv : v < bound) : toNat (ofNatUSize v v.toUSize : UInt64) = v :=
  toNat_ofNatUSize_uint64 v _ (USize.toNat_toUSize_of_lt _ (by omega))

/-- The number of entries of `s` as a `USize`, the end of the full range; truncating, so exact at run
time, where a store has fewer than `USize.size` entries. -/
@[inline] def usize (s : Store ι) : USize := (size s).toUSize

theorem toNat_usize_le (s : Store ι) : (usize s).toNat ≤ size s := by
  simp only [usize, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_le _ _

/-- `f (… (f (f init s[start]) s[start + 1]) …) s[stop - 1]`: the left fold of the entries at the
positions `start ≤ k < stop`, through the native `Fold` over `start...stop`. -/
@[inline] def foldRange {β : Type u} (s : Store ι) (start stop : USize) (h : stop.toNat ≤ size s)
    (init : β) (f : β → ι → β) : β :=
  Fold.fold (start...stop) init fun k hk acc =>
    f acc (uget s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2) h))

/-- `allAdjacent` from position `k` on, `prev` being the entry at `k - 1`. -/
@[specialize] def allAdjacent.loop (s : Store ι) (stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) (prev : ι) (k : USize) : Bool :=
  if hk : k < stop then
    let x := uget s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) h)
    if p prev x then loop s stop h p x (k + 1) else false
  else
    true
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- `p s[k] s[k + 1]` holds for every pair of positions `start ≤ k`, `k + 1 < stop`; each entry is
read once, and the loop stops at the first failure. -/
@[inline] def allAdjacent (s : Store ι) (start stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) : Bool :=
  if hs : start < stop then
    let first := uget s start (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hs) h)
    allAdjacent.loop s stop h p first (start + 1)
  else
    true

/-- The store of the entries `f s[k]` in the entry type `κ`, of the same size as `s`, each entry
written once. -/
@[inline] def map {κ : Type} [IndexInteger κ] (s : Store ι) (f : ι → κ) : Store κ :=
  ofUFn (size s) fun k hk => f (uget s k hk)

/-- The entry `x` of a storage of entry type `ι` as an entry of `κ`, without a `Nat` between two fixed
widths; exact when the value of `x` fits `κ` and a `USize` (`Nat` keeps every value). -/
@[inline] def cast {κ : Type} [IndexInteger κ] (x : ι) : κ := ofNatUSize (toNat x) (toUSize x)

@[simp] theorem size_map {κ : Type} [IndexInteger κ] (s : Store ι) (f : ι → κ) :
    size (map s f) = size s :=
  size_ofUFn _ _

end IndexInteger

end NumLean
