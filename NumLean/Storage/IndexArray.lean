/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.Internal.IndexArray.Dispatch

/-!
# `IndexArray n`: an array of `n` natural numbers

The one index storage of the host side. It holds the tables of `Tensor.LookupMap` (`LookupMap.table`), the tables
of `Tensor.Offsets` (the offsets of `Tensor.Ragged` and `Tensor.Bucketed`, the pointers of `CompressedPattern`),
the keys of `Tensor.bucket?` and `Tensor.radixSort?`, and the indices of the sparse formats. The storage of an array
(32-bit words, 64-bit words or `Nat`s) is invisible in the logic: two arrays with the same entries are equal, and
statements speak the entries `x[i] : Nat`.

* `IndexArray n`, `get` (`x[i]`), `ofFn bound f h` and its checked form `ofFn?`, `ofArray`, `set`, `push`, `append`, `extract`,
  `toList`.
* For foreign code: `ofBuffer`, `toBuffer` and `toBuffer64Wrapping`, which wrap a `Buffer` of `UInt32` or `UInt64`
  words without a copy.
* The loops `foldl`, `map` (checked form `map?`), and the tests `isBounded`, `isSorted`, `findSorted`, `isOffsetsValid`, each
  one call of its kernel.
* The predicates `Bounded`, `Sorted` and the structure `OffsetsValid`, decided by the tests (`Decidable`
  instances), and `DecidableEq`, `Inhabited`, `Repr`.

The theorems are in `Storage/IndexArrayLemmas.lean`, in the namespace `IndexArray.Lemmas` (with
`Lemmas.Bounded`, `Lemmas.Sorted`, `Lemmas.OffsetsValid` below it): `getElem_ofFn`, `getElem_set`,
`getElem_push`, `getElem_append`, `getElem_extract`, `toList_*`, `foldl_eq_finFoldl`, `getElem_map`,
`findSorted_eq_some_iff`, `findSorted_eq_none_iff`. The proof obligations kept here are
`Lemmas.isBounded_eq_true_iff`, `Lemmas.isSorted_eq_true_iff`, `Lemmas.isOffsetsValid_eq_true_iff` and
`Lemmas.ext`, which the instances use.

The representation and the quotient are in `Storage/Internal/IndexArray/Storage.lean`, the generic
dispatch in `WithStorage.lean`, the formulas in `Formula.lean`, the loops in `Kernels.lean` (their theorems in
`KernelsSpec.lean`), the operations in `Dispatch.lean`, `unsafeStorage` in `Raw.lean`.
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

/-- The array of the entries `f i`, all below `bound`. The storage is chosen from the bound: 32-bit
words if `bound ≤ 2 ^ 31`, 64-bit words if `bound ≤ 2 ^ 63`, `Nat`s otherwise. `ofFn?` checks `h` at run time. -/
@[inline] def ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) : IndexArray n :=
  Quot.mk _ (Storage.ofFn n bound f h)

/-- The checked form of `ofFn`: `some (ofFn bound f h)` when every `f i` is below `bound` (one compiled loop over
the `n` values, `Nat.decideForallFin`), `none` otherwise. Its meaning is `Lemmas.ofFn?_eq_some` and
`Lemmas.ofFn?_eq_none`. -/
@[inline] def ofFn? (bound : Nat) (f : Fin n → Nat) : Option (IndexArray n) :=
  haveI := Nat.decideForallFin n fun i : Fin n => f i < bound
  if h : ∀ i, f i < bound then some (ofFn bound f h) else none

/-- The array with the entries of `a`; the storage is chosen from one plus its largest entry,
computed in one pass. -/
@[inline] def ofArray (a : Array Nat) : IndexArray a.size :=
  ofFn (succMax a) (fun i => a[i]) (fun i => Internal.getElem_lt_succMax a i i.2)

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
words for the 32-bit and 64-bit storages. Its meaning is `Lemmas.foldl_eq_finFoldl`. -/
@[inline] def foldl {β : Type} (f : β → Nat → β) (init : β) (x : IndexArray n) : β :=
  Internal.foldl f init x

/-- The array of the entries `f x[i]`, all below `bound`; the storage of the result is chosen from
the bound as in `ofFn`: 32-bit words if `bound ≤ 2 ^ 31`, 64-bit words if `bound ≤ 2 ^ 63`, `Nat`s
otherwise. One comparison of `n` with `USize.size`, one match on the storage of `x`, then one loop that
writes the output words once each, on unboxed words for the 32-bit and 64-bit storages. Its entries are
`Lemmas.getElem_map`. `map?` checks `h` at run time. -/
@[inline] def map (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) : IndexArray n :=
  Internal.map bound f x h

/-- The checked form of `map`: `some (map bound f x h)` when every `f x[i]` is below `bound` (one compiled loop),
`none` otherwise. Its meaning is `Lemmas.map?_eq_some` and `Lemmas.map?_eq_none`. -/
@[inline] def map? (bound : Nat) (f : Nat → Nat) (x : IndexArray n) : Option (IndexArray n) :=
  haveI := Nat.decideForallFin n fun i : Fin n => f x[i] < bound
  if h : ∀ i : Fin n, f x[i] < bound then some (map bound f x h) else none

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

/-- The entries at the positions `start ≤ k < stop` are strictly increasing, tested on the neighbouring
positions: one comparison of `n` with `USize.size`, one match on the storage, one loop over the pairs that
reads each entry once and stops at the first failure. -/
def isSorted (x : IndexArray n) (start stop : Nat) : Bool := Internal.isSorted x start stop

/-- The position of `v` among the positions `start ≤ k < stop`, by binary search; correct when
`x.Sorted start stop`. One comparison of `n` with `USize.size`, one match on the storage, then a bisection
on `USize` positions that reads about `log₂ (stop - start)` entries and a last read to compare with `v`. `v` is
compared as an entry when it is one, and is above every entry otherwise. Its meaning is
`Lemmas.findSorted_eq_some_iff` and `Lemmas.findSorted_eq_none_iff`. -/
def findSorted (x : IndexArray n) (start stop v : Nat) : Option (Fin n) :=
  Internal.findSorted x start stop v

/-- `p` holds valid CSR pointers into `nValues` values: not empty, the first entry is `0`, every entry
is at most the next one, and every entry is at most `nValues`. It is the one definition of valid offsets, for any
storage; `Tensor.Offsets` adds the last entry `nValues`. -/
structure OffsetsValid (nValues : Nat) (p : IndexArray k) : Prop where
  size_pos : 0 < k
  getElem_zero : p[(⟨0, size_pos⟩ : Fin k)] = 0
  getElem_le_getElem_succ : ∀ (i : Nat) (hi : i + 1 < k), p[i]'(by omega) ≤ p[i + 1]
  getElem_le : ∀ i : Fin k, p[i] ≤ nValues

/-- The pointers are valid: one comparison of `k` with `USize.size`, one match on the storage, one fused
loop over the neighbouring pairs that stops at the first failure. `nValues` is compared as an entry when it
is one, and is above every entry otherwise. -/
def isOffsetsValid (nValues : Nat) (p : IndexArray k) : Bool := Internal.isOffsetsValid p nValues

/-! ### Proof obligations

What the instances need: the tests decide the predicates, and arrays with the same entries are equal.
The operations become irreducible after their characterizing theorems. Those of `foldl`, `map` and
`findSorted` are in `Storage/IndexArrayLemmas.lean` and unfold them with `with_unfolding_all`. -/

/-- The check `isBounded` is `true` iff the array is `Bounded` (the decision of the `Decidable` instance). -/
theorem Lemmas.isBounded_eq_true_iff (x : IndexArray n) (m : Nat) :
    x.isBounded m = true ↔ x.Bounded m :=
  Internal.isBounded_eq_true_iff x m

/-- The check `isSorted` is `true` iff the array is `Sorted` (the decision of the `Decidable` instance). -/
theorem Lemmas.isSorted_eq_true_iff (x : IndexArray n) (start stop : Nat) :
    x.isSorted start stop = true ↔ x.Sorted start stop :=
  Internal.isSorted_eq_true_iff x start stop

/-- The check `isOffsetsValid` is `true` iff the array is `OffsetsValid` (the decision of the `Decidable`
instance). -/
theorem Lemmas.isOffsetsValid_eq_true_iff (nValues : Nat) (p : IndexArray k) :
    p.isOffsetsValid nValues = true ↔ p.OffsetsValid nValues :=
  (Internal.isOffsetsValid_eq_true_iff p nValues).trans
    ⟨fun ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩, fun ⟨h, a, b, c⟩ => ⟨h, a, b, c⟩⟩

/-! ### Foreign code

For C kernels (SuiteSparse and BLAS-like libraries) and other foreign code that read an index array as a buffer of
`UInt32` or `UInt64`. The widths are named here and nowhere else in the public API. The laws are
`Lemmas.getElem_ofBuffer`, `size_toBuffer`, `get_toBuffer`, `ofBuffer_toBuffer`, `toBuffer_ofBuffer` and
`ofBuffer_toBuffer64Wrapping`. -/

section Foreign

variable {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

/-- Wrap a buffer of words without a copy (for foreign code). The entry `i` is `IndexWord.toNat (b.get i _)`,
the word as a number (`Lemmas.getElem_ofBuffer`). -/
@[inline] def ofBuffer (b : Buffer W) (h : b.size = n) : IndexArray n :=
  Quot.mk _ (IndexWord.toStorage b h)

set_option linter.unusedVariables false in
/-- The entries as a buffer of words of `W` (`UInt32`, `UInt64`), without a copy when the storage has
words of `W` (for foreign code). With the bound `x.Bounded (IndexWord.bound W)` the bytes are those of an array of
SuiteSparse's `int32_t` (`W := UInt32`, entries below `2 ^ 31`) or `int64_t` (`W := UInt64`, entries below
`2 ^ 63`) (`Lemmas.get_toBuffer`). -/
@[inline] def toBuffer (W : Type) {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W] (x : IndexArray n)
    (h : x.Bounded (IndexWord.bound W)) : Buffer W :=
  Quot.lift (fun a : Storage n => IndexWord.ofStorage a) (fun _ _ h => Storage.ofStorage_congr h) x

/-- The entries as a buffer of 64-bit words (their `toUInt64`), without a copy when the storage has 64-bit
words (for foreign code): `toBuffer UInt64` without the bound. A word is the entry where the entry is below
`2 ^ 64` (`Lemmas.toNat_get_toBuffer64Wrapping`), so a kernel that knows its entries are below `USize.size` reads
them through it. -/
@[inline] def toBuffer64Wrapping (x : IndexArray n) : Buffer UInt64 :=
  Quot.lift (fun a : Storage n => IndexWord.ofStorage a) (fun _ _ h => Storage.ofStorage_congr h) x

end Foreign

/-- Arrays with the same entries are equal, whatever their storage. -/
@[ext] theorem Lemmas.ext {x y : IndexArray n} (h : ∀ i : Fin n, x[i] = y[i]) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound h

attribute [irreducible] foldl map isBounded isSorted findSorted isOffsetsValid

/-- `Bounded` is decided by the loop `isBounded`. -/
instance (x : IndexArray n) (m : Nat) : Decidable (x.Bounded m) :=
  decidable_of_iff _ (Lemmas.isBounded_eq_true_iff x m)

/-- `Sorted` is decided by the loop `isSorted`. -/
instance (x : IndexArray n) (start stop : Nat) : Decidable (x.Sorted start stop) :=
  decidable_of_iff _ (Lemmas.isSorted_eq_true_iff x start stop)

/-- `OffsetsValid` is decided by the loop `isOffsetsValid`. -/
instance (nValues : Nat) (p : IndexArray k) : Decidable (p.OffsetsValid nValues) :=
  decidable_of_iff _ (Lemmas.isOffsetsValid_eq_true_iff nValues p)

/-- Equality of arrays, decided by the loop over the entries. -/
instance (x y : IndexArray n) : Decidable (x = y) :=
  haveI := Nat.decideForallFin n fun i => x[i] = y[i]
  decidable_of_iff _ ⟨Lemmas.ext, fun h _ => h ▸ rfl⟩

instance : Inhabited (IndexArray n) := ⟨ofFn 1 (fun _ => 0) (fun _ => Nat.one_pos)⟩

instance : Repr (IndexArray n) where
  reprPrec x p := Repr.addAppParen ("IndexArray.ofArray " ++ repr x.toList.toArray) p

end IndexArray

end NumLean
