/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The kernels of `IndexArray`

The loops of `foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid` and `findSorted`
(`NumLean/Storage/IndexArray.lean`), written once over `[IndexInteger ι]` with the loops of `IndexInteger`, as named
`@[specialize]` definitions on a store. This file has only the loops. The rest of the family, which follows the
template of `Storage/Internal/IndexArray/WithStorage.lean`:

* `Formula.lean`: the cold formula of each operation, over `entry x i`, its meaning;
* `KernelsSpec.lean`: the theorems `…Kernel_eq` (on a store linked to the array, `Quot.mk _ (wrap s h) = x`, with
  `n < USize.size`, the kernel is the formula) and what the loops compute (`toNat_lowerBoundLoop`);
* `Dispatch.lean`: the operation `Internal.<op>`, one `withStorage` call (the size rule and one match on the
  storage, outside every loop), and its theorem `Internal.<op>_eq…`, which `IndexArray` restates.

`map` has a kernel for each output entry type, chosen by `bound` in `Dispatch.lean`. `findSorted` is a bisection on
`USize` positions (`lowerBoundLoop`), which `toNat_lowerBoundLoop` shows to be `lowerBound` on the values of the
entries (`Storage/Internal/IndexArray/Formula.lean`).

Each kernel is a named `@[specialize]` definition that the dispatch only applies, so that every branch gets
its own copy, with the function `f` of the caller specialised into it. None of them panics: the `Nat`
branch is the exact `Nat` arithmetic.

## The class `IndexInteger` as the kernels use it (`Storage/IndexInteger.lean`)

The loops over a position range `start ≤ k < stop` of a store run on a `USize` counter:
`foldRange` is a left fold through the native `Fold` over `start...stop : Std.Rco USize`; `allRcoNative`
(`Loop/Internal/RcoNative.lean`) tests each entry and stops at the first failure (`IndexInteger` has no loop
of its own for it); `allAdjacent` does the same on each pair of neighbouring entries; `map` builds a store of
another `IndexInteger` through the store builder. `cast` converts an entry to another entry type (through
`toUSize` and `ofNatUSize`), so that a kernel on two arrays of different widths compares their entries in
one type. Instantiated at `UInt32` and `UInt64` the loops compile to loops on unboxed integers
(`Tests/IR/IndexArrayIR.lean` checks it); at `Nat` they are the exact `Nat` arithmetic. The unchecked
dispatch of `Tests/Storage/UnsafeStorage.lean` serves the tests that call a kernel on a store directly.

A loop that builds a store by pushing and counts the entries it has written as a `USize` appends with
`pushAt s k hk x` (`hk : k.toNat = size s`), which is `push` (`pushAt_eq`): at the word stores it is
`Buffer.pushAt`, whose byte offset is the `USize` product `k * n`, so the push has no `Nat` arithmetic, where
`push` divides the byte size and multiplies back on `Nat`s.

The class states the laws that the proofs about the kernels need, once, as `Prop` fields: reading a store
gives the entry of the storage that wraps it (`toNat_uget`), the comparisons are those of the values
(`lt_iff_toNat_lt`, `le_iff_toNat_le`, `toNat_inj`), `ofNat` is exact below `2 ^ 31` (`toNat_ofNat`; below
`2 ^ 63` at `UInt64` and `Nat`, `toNat_ofNat_uint64` and `toNat_ofNat_nat`) and a value it does not represent
is above every entry (`toNat_lt_of_toNat_ofNat_ne`), `toUSize` truncates the value (`toUSize_eq`), `ofUFn`
writes `f k` at position `k` (`uget_ofUFn`), and `pushAt` is `push` (`pushAt_eq`). The truncating `ofNat` and
`toUSize` are exact only below the storage thresholds (`2 ^ 31`, `2 ^ 63`) and below `USize.size`: a kernel
uses them on values it knows to be in range. For the kernels that write an output store through
`ofNatUSize` (the `hμ` of their theorems) the lemmas are `toNat_ofNatUSize_uint32` (below a bound `≤ 2 ^ 31`),
`toNat_ofNatUSize_uint64_of_le` (below a bound `≤ USize.size`; `toNat_ofNatUSize_uint64` for any `USize`) and
`toNat_ofNatUSize_nat` (no bound). The loops are described in `Nat` positions in
`Storage/IndexIntegerLemmas.lean`.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger

variable {n : Nat}

/-- The left fold of `f` over the entries of `s`, as `Nat`s. -/
@[specialize] def foldlKernel {β : Type} {ι : Type} [IndexInteger ι] (s : Store ι)
    (f : β → Nat → β) (init : β) : β :=
  foldRange s 0 (usize s) (toNat_usize_le s) init fun acc e => f acc (toNat e)

/-- The entries `f e` of the entries `e` of `s`, stored in the entry type `κ`; exact when every `f e`
is below the thresholds of `κ`. -/
@[specialize] def mapKernel (κ : Type) {ι : Type} [IndexInteger ι] [IndexInteger κ]
    (s : Store ι) (h : size s = n) (f : Nat → Nat) : Storage n :=
  wrap (IndexInteger.map (κ := κ) s fun e => ofNat (f (toNat e))) ((size_map _ _).trans h)

/-- `mapKernel` into 32-bit words, as an array. A named kernel for each output type that returns the
array itself (no `Quot.mk` in the function that `withStorage` applies), so that this function is one call,
as small as the one of `foldl`: the compiler copies it into the branch of each input storage only while
it is that small, and the specialiser then fixes the instance of the input there. -/
@[specialize] def mapKernel32 {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
    (f : Nat → Nat) : Quot (Storage.Equiv (n := n)) :=
  Quot.mk _ (mapKernel UInt32 s h f)

/-- `mapKernel` into 64-bit words. -/
@[specialize] def mapKernel64 {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
    (f : Nat → Nat) : Quot (Storage.Equiv (n := n)) :=
  Quot.mk _ (mapKernel UInt64 s h f)

/-- `mapKernel` into `Nat`s. -/
@[specialize] def mapKernelNat {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
    (f : Nat → Nat) : Quot (Storage.Equiv (n := n)) :=
  Quot.mk _ (mapKernel Nat s h f)

/-- Every entry of `s` is below `m`. The entries are compared as entries when `m` is an entry
(`ofNat m` keeps its value); a bound beyond the entry type is above every entry. -/
@[specialize] def boundedKernel {ι : Type} [IndexInteger ι] (s : Store ι) (m : Nat) : Bool :=
  let mι : ι := ofNat m
  if toNat mι = m then
    allRcoNative ((0 : USize)...usize s) fun k hk =>
      decide (uget s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2)
        (toNat_usize_le s)) < mι)
  else true

/-- The entries of `s` at the positions `start ≤ k < stop` (`stop` cut at the size) are strictly
increasing: the neighbouring pairs, each entry read once. -/
@[specialize] def sortedKernel {ι : Type} [IndexInteger ι] (s : Store ι) (start stop : Nat) :
    Bool :=
  let stop' := min stop (size s)
  if start + 1 < stop' then
    allAdjacent s start.toUSize stop'.toUSize
      (by simp only [Nat.toUSize_eq, USize.toNat_ofNat']
          exact Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)) (· < ·)
  else true

/-- `s` holds valid pointers into `nValues` values: not empty, first entry `0`, monotone, every entry
at most `nValues`. One fused loop over the neighbouring pairs, which also tests the second entry of
each pair against `nValues` (the first entry is `0`); `nValues` is compared as an entry when it is one
(`ofNat nValues` keeps its value), and is above every entry otherwise. -/
@[specialize] def offsetsValidKernel {ι : Type} [IndexInteger ι] (s : Store ι) (nValues : Nat) :
    Bool :=
  if h : 0 < size s then
    let mι : ι := ofNat nValues
    decide (toNat (uget s 0 (by simpa using h)) = 0) &&
      if toNat mι = nValues then
        allAdjacent s 0 (usize s) (toNat_usize_le s) fun a b => decide (a ≤ b) && decide (b ≤ mι)
      else
        allAdjacent s 0 (usize s) (toNat_usize_le s) fun a b => decide (a ≤ b)
  else false

/-- The lower bound on the positions `lo ≤ k < hi` of `s` by bisection, for the test `below` (`e < v`
for the entry `e`): the probe sequence of `Internal.lowerBound` (midpoint `lo + (hi - lo) / 2`;
`below s[mid]` moves `lo` past it, otherwise `hi` to it). The result is `hi` if `below` holds for
every entry in the range. -/
@[specialize] def lowerBoundLoop {ι : Type} [IndexInteger ι] (s : Store ι) (below : ι → Bool)
    (lo hi : USize) (h : hi.toNat ≤ size s) : USize :=
  if hlt : lo < hi then
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    -- the midpoint does not wrap around (`toNat_midpoint` of `KernelsSpec.lean`, which imports this file)
    have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
      have h3 : (hi - lo).toNat = hi.toNat - lo.toNat := USize.toNat_sub_of_le _ _ (USize.le_of_lt hlt)
      have h4 : (2 : USize).toNat = 2 := by
        rw [USize.toNat_ofNat]
        rcases System.Platform.numBits_eq with h | h <;> rw [h]
      have h5 := hi.toNat_lt_size
      rw [USize.toNat_add, USize.toNat_div, h3, h4]
      have : lo.toNat + (hi.toNat - lo.toNat) / 2 < USize.size := by omega
      rw [USize.size] at this
      exact Nat.mod_eq_of_lt this
    have hmh : lo + (hi - lo) / 2 < hi := USize.lt_iff_toNat_lt.mpr (by omega)
    let e := uget s (lo + (hi - lo) / 2) (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hmh) h)
    if below e then
      lowerBoundLoop s below (lo + (hi - lo) / 2 + 1) hi h
    else
      lowerBoundLoop s below lo (lo + (hi - lo) / 2)
        (Nat.le_trans (Nat.le_of_lt (USize.lt_iff_toNat_lt.mp hmh)) h)
  else lo
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := USize.toNat_add_one_of_lt hmh
    omega
  · have := USize.lt_iff_toNat_lt.mp hmh
    omega

/-- The position `k` with `start ≤ k < stop` (`stop` cut at the size) whose entry is `v`, by
bisection on the lower bound of `v`: the value of `Internal.findSortedFn` on every input, sorted or
not. `v` is compared as an entry when it is one (`ofNat v` keeps its value); a value beyond the entry
type is above every entry, so the lower bound is the end of the range and nothing is found. `h` is the
size of the array that `s` stores. -/
@[specialize] def findSortedKernel {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
    (start stop v : Nat) : Option (Fin n) :=
  let stop' := min stop (size s)
  let vι : ι := ofNat v
  if start < stop' ∧ toNat vι = v then
    let hi := stop'.toUSize
    have hhi : hi.toNat ≤ size s := by
      simp only [hi, Nat.toUSize_eq, USize.toNat_ofNat']
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)
    let r := lowerBoundLoop s (fun e => decide (e < vι)) start.toUSize hi hhi
    if hr : r < hi then
      have hr' : r.toNat < size s := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi
      if uget s r hr' = vι then some ⟨r.toNat, by omega⟩ else none
    else none
  else none

/-- The position of the entry `v` among the positions `lo ≤ k < hi` of the store `s`, compared as `USize`s:
the bisection `lowerBoundLoop` for the first entry not below `v`, then `r` if `r < hi` and its entry is `v`,
and the sentinel `nx` otherwise. Neither dispatch nor allocation: it answers a `USize`, not an `Option`. The
search of a segment (`Tensor.Offsets.Internal.searchSegment`) runs it on `sp[o] ≤ k < sp[o + 1]`, and the
read `v[i]` of a sparse vector on `0 ≤ k < nnz`. -/
@[inline] def searchSorted {ι : Type} [IndexInteger ι] (s : Store ι) (nx lo hi : USize)
    (hhi : hi.toNat ≤ size s) (v : USize) : USize :=
  let r := lowerBoundLoop s (fun e => decide (toUSize e < v)) lo hi hhi
  if hr : r < hi then
    if toUSize (uget s r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r else nx
  else nx

end IndexArray.Internal

end NumLean
