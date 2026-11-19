module

public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Storage.Internal.IndexArray.Kernels
public import NumLean.Storage.Internal.IndexArray.Predicates
public import NumLean.Storage.Internal.IndexArray.Search

/-!
# `IndexArray n`: an array of `n` natural numbers

The indices and pointers of the sparse formats are arrays of natural numbers that are small in
practice. An array is stored in one of three ways (`IndexArray.Storage`): 32-bit words, 64-bit words
(the `int32_t` and `int64_t` layouts of SuiteSparse, so the buffers go to foreign code unchanged), or
`Nat`s. `ofFn bound f h` picks the storage from the bound on the entries: 32-bit words if
`bound ≤ 2 ^ 31`, 64-bit words if `bound ≤ 2 ^ 63`, `Nat`s otherwise (below these thresholds signed
and unsigned words agree); `ofArray` takes the bound from one pass over its entries.

## The quotient

`IndexArray n` is the quotient of the storages by equal entries, as `Buffer` is the quotient of the
byte arrays. The storage is invisible in the logic: two arrays with the same entries are equal
(`IndexArray.ext`, no proof obligation) whatever their storage, equality is decided by a loop over the
entries, and no operation has to normalize its result. A normal form ("the smallest storage that
fits") was rejected: `set` of the last large entry would need an `O(n)` scan to know that a smaller
storage fits again, and every kernel output would be scanned for a statement that needs nothing of the
kind. Statements speak `Nat` entries (`x[i]`); no signature mentions the width of the words.

## `set`, `push`, `append`, `extract` and the storage

`set` writes in place when the array is exclusive. A value that does not fit the words of the storage
re-packs the array to wider words first; `set` never re-packs down, and the width after a sequence of
updates is a performance fact that no theorem mentions. `push` adds one entry at the end and re-packs the
same way (in place and amortised `O(1)` when exclusive). `append` concatenates two arrays: equal storages
take one copy, and for different widths the result has the wider storage, the narrower operand widened
first. The three are lifted through the quotient from `Storage.set`, `Storage.push` and `Storage.append`.

## Reading an entry

`x[i]` is the value of entry `i`, a `Nat`: one match on the storage, a word read at the position `i`, and its
conversion `UInt32.toNat`/`UInt64.toNat`. An entry that is used as a position or a bound in another array is
read by `Internal.uentry x i hi` instead, at a `USize` position and to a `USize`: the word converted by
`UInt32.toUSize`/`UInt64.toUSize`, with no `Nat` formed. It is `x[i]` truncated, for every entry
(`Internal.uentry_eq_getElem`). Kernels read their store directly (`IndexInteger.uget` and `toUSize`).

## Who sees the storage

Only kernels and foreign code. A kernel is written once over `IndexInteger` (the `UInt32`, `UInt64` and
`Nat` instances, `Storage/IndexInteger.lean`), with its meaning proved from the laws of that
class, and dispatched once on the storage (`Internal.withStorage`, `Storage/Internal/IndexArray/Dispatch.lean`,
which also describes the template). The operations `foldl`, `map`, `isBounded`, `isSorted`, `findSorted` and
`isOffsetsValid` are one line, a call of their kernel (`Storage/Internal/IndexArray/Kernels.lean`), and their
meaning is the theorem below each: `foldl_eq_finFoldl`, `getElem_map`, `isBounded_eq_true_iff`,
`isSorted_eq_true_iff`, `findSorted_eq_some_iff` and `findSorted_eq_none_iff`,
`isOffsetsValid_eq_true_iff`. No operation has a second body.
Foreign code reads the 32-bit and 64-bit storages as `Buffer`s without a copy, through `toBuffer UInt32` and
`toBuffer UInt64` (`Storage/Internal/IndexArray/Raw.lean`, which also has the view `unsafeStorage` of the stored
representation).

The tier-2 file `IndexArrayLemmas.lean` has the lemmas (`getElem_ofFn`, `getElem_set`, `getElem_push`,
`getElem_append`, `toList_set`, `toList_push`, `toList_append`, …).
-/

@[expose] public section

namespace NumLean

/-- An array of `n` natural numbers, in 32-bit words, in 64-bit words or as `Nat`s; arrays with
the same entries are equal. -/
def IndexArray (n : Nat) : Type := Quot (IndexArray.Storage.Equiv (n := n))

namespace IndexArray

variable {n k : Nat}

/-- Entry `i`: the entry of the representation that is stored (`Internal.entry`). -/
@[inline] def get (x : IndexArray n) (i : Fin n) : Nat := Internal.entry x i

instance : GetElem (IndexArray n) (Fin n) Nat (fun _ _ => True) where
  getElem x i _ := x.get i

instance : GetElem (IndexArray n) Nat Nat (fun _ i => i < n) where
  getElem x i h := x.get ⟨i, h⟩

/-- The machine-word read `Internal.uentry x i` (a word read and its `USize` conversion, for an entry that is
used as a position) is `x[i]` truncated to a `USize`, for every entry. -/
theorem Internal.uentry_eq_getElem (x : IndexArray n) (i : USize) (hi : i.toNat < n) :
    Internal.uentry x i hi = x[i.toNat].toUSize :=
  Internal.uentry_eq x i hi

/-- The array of the entries `f i`, all below `bound`. The storage is chosen from the bound: 32-bit
words if `bound ≤ 2 ^ 31`, 64-bit words if `bound ≤ 2 ^ 63`, `Nat`s otherwise. -/
@[inline] def ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) : IndexArray n :=
  Quot.mk _ (Storage.ofFn n bound f h)

/-- The array with the entries of `a`; the storage is chosen from one plus its largest entry,
computed in one pass. -/
@[inline] def ofArray (a : Array Nat) : IndexArray a.size :=
  ofFn (succMax a) (fun i => a[i]) (fun i => getElem_lt_succMax a i i.2)

/-- Replace entry `i` by `v`. A value that does not fit the words of the storage re-packs the array
to wider words first; the storage never re-packs down. At run time the update is in place when `x`
is exclusive. -/
@[inline] def set (x : IndexArray n) (i : Fin n) (v : Nat) : IndexArray n :=
  Quot.lift (fun a : Storage n => (Quot.mk _ (a.set i v) : IndexArray n))
    (fun a b h => Quot.sound fun j => by rw [Storage.get_set, Storage.get_set, h j]) x

/-- Append `v` as the last entry. A value that does not fit the words of the storage re-packs the
array to wider words first (32-bit words to 64-bit words if `v < 2 ^ 63`, to `Nat`s otherwise; 64-bit
words to `Nat`s); the storage never re-packs down. At run time the push is in place and amortised
`O(1)` when `x` is exclusive. -/
@[inline] def push (x : IndexArray n) (v : Nat) : IndexArray (n + 1) :=
  Quot.lift (fun a : Storage n => (Quot.mk _ (a.push v) : IndexArray (n + 1)))
    (fun a b h => Quot.sound fun j => by
      rw [Storage.get_push, Storage.get_push]
      split_ifs with hj
      · exact h ⟨j.1, hj⟩
      · rfl) x

/-- The entries of `x` followed by the entries of `y`. Equal storages are appended with one copy; for
different widths the result has the wider storage (32-bit words, then 64-bit words, then `Nat`s) and the
narrower operand is widened first. -/
@[inline] def append (x : IndexArray n) (y : IndexArray k) : IndexArray (n + k) :=
  Quot.lift (fun a : Storage n =>
    Quot.lift (fun b : Storage k => (Quot.mk _ (a.append b) : IndexArray (n + k)))
      (fun b b' h => Quot.sound fun j => by
        rw [Storage.get_append, Storage.get_append]
        split_ifs with hj
        · rfl
        · exact h _) y)
    (fun a a' h => Quot.inductionOn y fun b => Quot.sound fun j => by
        rw [Storage.get_append, Storage.get_append]
        split_ifs with hj
        · exact h _
        · rfl) x

/-- The `len` entries of `x` from the position `start` on: `x[start + k]` for `k < len`, in the storage of
`x` (one copy of the words, no re-packing: a segment of a sorted array keeps its width). -/
@[inline] def extract (x : IndexArray n) (start len : Nat) (h : start + len ≤ n) : IndexArray len :=
  Quot.lift (fun a : Storage n => (Quot.mk _ (a.extract start len h) : IndexArray len))
    (fun a b hab => Quot.sound fun i => by
      rw [Storage.get_extract, Storage.get_extract, hab ⟨start + i.1, by omega⟩]) x

/-- The left fold of `f` over the entries: `f (… (f (f init x[0]) x[1]) …) x[n - 1]`. One comparison of `n`
with `USize.size`, one match on the storage, then one loop over the entries, left to right, on unboxed
words for the 32-bit and 64-bit storages. -/
@[inline] def foldl {β : Type} (f : β → Nat → β) (init : β) (x : IndexArray n) : β :=
  Internal.foldl f init x

theorem foldl_eq_finFoldl {β : Type} (f : β → Nat → β) (init : β) (x : IndexArray n) :
    x.foldl f init = Fin.foldl n (fun acc i => f acc x[i]) init :=
  Internal.foldl_eq f init x

attribute [irreducible] foldl

/-- The array of the entries `f x[i]`, all below `bound`; the storage of the result is chosen from
the bound as in `ofFn`: 32-bit words if `bound ≤ 2 ^ 31`, 64-bit words if `bound ≤ 2 ^ 63`, `Nat`s
otherwise. One comparison of `n` with `USize.size`, one match on the storage of `x`, then one loop that
writes the output words once each, on unboxed words for the 32-bit and 64-bit storages. -/
@[inline] def map (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) : IndexArray n :=
  Internal.map bound f x h

@[simp] theorem getElem_map (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) (i : Fin n) : (x.map bound f h)[i] = f x[i] :=
  Internal.entry_map bound f x h i

attribute [irreducible] map

/-- The entries as a list. -/
def toList (x : IndexArray n) : List Nat := List.ofFn (fun i : Fin n => x[i])

/-- All entries are below `m`. -/
def Bounded (x : IndexArray n) (m : Nat) : Prop := ∀ i : Fin n, x[i] < m

/-- Strictly increasing on the positions `start ≤ k < stop`. -/
def Sorted (x : IndexArray n) (start stop : Nat) : Prop :=
  ∀ i j : Fin n, start ≤ i.1 → i < j → j.1 < stop → x[i] < x[j]

/-- Every entry is below `m`: one comparison of `n` with `USize.size`, one match on the storage, one loop
that stops at the first entry that is not. The bound is compared as an entry when it is one, and a bound
beyond the entry type is above every entry. -/
def isBounded (x : IndexArray n) (m : Nat) : Bool := Internal.isBounded x m

theorem isBounded_eq_true_iff (x : IndexArray n) (m : Nat) :
    x.isBounded m = true ↔ x.Bounded m :=
  Internal.isBounded_eq_true_iff x m

attribute [irreducible] isBounded

/-- `Bounded` is decided by the loop `isBounded`. -/
instance (x : IndexArray n) (m : Nat) : Decidable (x.Bounded m) :=
  decidable_of_iff _ (isBounded_eq_true_iff x m)

/-- The entries at the positions `start ≤ k < stop` are strictly increasing, tested on the neighbouring
positions: one comparison of `n` with `USize.size`, one match on the storage, one loop over the pairs that
reads each entry once and stops at the first failure. -/
def isSorted (x : IndexArray n) (start stop : Nat) : Bool := Internal.isSorted x start stop

theorem isSorted_eq_true_iff (x : IndexArray n) (start stop : Nat) :
    x.isSorted start stop = true ↔ x.Sorted start stop :=
  Internal.isSorted_eq_true_iff x start stop

attribute [irreducible] isSorted

/-- `Sorted` is decided by the loop `isSorted`. -/
instance (x : IndexArray n) (start stop : Nat) : Decidable (x.Sorted start stop) :=
  decidable_of_iff _ (isSorted_eq_true_iff x start stop)

/-- The position of `v` among the positions `start ≤ k < stop`, by binary search; correct when
`x.Sorted start stop`. One comparison of `n` with `USize.size`, one match on the storage, then a bisection
on `USize` positions that reads about `log₂ (stop - start)` entries and a last read to compare with `v`. `v` is
compared as an entry when it is one, and is above every entry otherwise. -/
def findSorted (x : IndexArray n) (start stop v : Nat) : Option (Fin n) :=
  Internal.findSorted x start stop v

/-- A position that is found is in the range and has the entry `v`, sorted or not. -/
theorem findSorted_eq_some_spec {x : IndexArray n} {start stop v : Nat} {k : Fin n}
    (h : x.findSorted start stop v = some k) : start ≤ k.1 ∧ k.1 < stop ∧ x[k] = v :=
  Internal.findSorted_eq_some_spec h

theorem findSorted_eq_some_iff {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop)
    (v : Nat) (k : Fin n) :
    x.findSorted start stop v = some k ↔ start ≤ k.1 ∧ k.1 < stop ∧ x[k] = v :=
  Internal.findSorted_eq_some_iff h v k

theorem findSorted_eq_none_iff {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop)
    (v : Nat) : x.findSorted start stop v = none ↔ ∀ k : Fin n, start ≤ k.1 → k.1 < stop → x[k] ≠ v :=
  Internal.findSorted_eq_none_iff h v

attribute [irreducible] findSorted

/-- `p` holds valid CSR pointers into `nValues` values: not empty, the first entry is `0`, every entry
is at most the next one, and every entry is at most `nValues`. It is `Tensor.OffsetsValid` for any
storage. -/
structure OffsetsValid (nValues : Nat) (p : IndexArray k) : Prop where
  size_pos : 0 < k
  getElem_zero : p[(⟨0, size_pos⟩ : Fin k)] = 0
  getElem_le_getElem_succ : ∀ (i : Nat) (hi : i + 1 < k), p[i]'(by omega) ≤ p[i + 1]
  getElem_le : ∀ i : Fin k, p[i] ≤ nValues

/-- The pointers are valid: one comparison of `k` with `USize.size`, one match on the storage, one fused
loop over the neighbouring pairs that stops at the first failure. `nValues` is compared as an entry when it
is one, and is above every entry otherwise. -/
def isOffsetsValid (nValues : Nat) (p : IndexArray k) : Bool := Internal.isOffsetsValid p nValues

theorem isOffsetsValid_eq_true_iff (nValues : Nat) (p : IndexArray k) :
    p.isOffsetsValid nValues = true ↔ p.OffsetsValid nValues :=
  (Internal.isOffsetsValid_eq_true_iff p nValues).trans
    ⟨fun ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩, fun ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩⟩

attribute [irreducible] isOffsetsValid

/-- `OffsetsValid` is decided by the loop `isOffsetsValid`. -/
instance (nValues : Nat) (p : IndexArray k) : Decidable (p.OffsetsValid nValues) :=
  decidable_of_iff _ (isOffsetsValid_eq_true_iff nValues p)

/-- Arrays with the same entries are equal, whatever their storage. -/
@[ext] theorem ext {x y : IndexArray n} (h : ∀ i : Fin n, x[i] = y[i]) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound h

/-- Equality of arrays, decided by the loop over the entries. -/
instance (x y : IndexArray n) : Decidable (x = y) :=
  haveI := Nat.decideForallFin n fun i => x[i] = y[i]
  decidable_of_iff _ ⟨ext, fun h _ => h ▸ rfl⟩

instance : Inhabited (IndexArray n) := ⟨ofFn 1 (fun _ => 0) (fun _ => Nat.one_pos)⟩

instance : Repr (IndexArray n) where
  reprPrec x p := Repr.addAppParen ("IndexArray.ofArray " ++ repr x.toList.toArray) p

end IndexArray

end NumLean
