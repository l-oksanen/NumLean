module

public import NumLean.Storage.Internal.IndexArray.Dispatch
public import Batteries.Data.Fin.Fold
public import NumLean.Storage.Internal.IndexArray.Predicates
public import NumLean.Storage.Internal.IndexArray.Search
public import NumLean.Storage.IndexIntegerLemmas

/-!
# The kernels of `IndexArray`

The kernels of `foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid` and `findSorted`
(`NumLean/Storage/IndexArray.lean`), written once over `[IndexInteger ι]` with the loops of `IndexInteger`.
Each follows the template of `Storage/Internal/IndexArray/Dispatch.lean`:

* the kernel, a named `@[specialize]` definition on a store;
* the cold formula, `@[noinline]`, over `entry x i`: the meaning of the operation;
* the theorem `…Kernel_eq`: on a store linked to the array (`Quot.mk _ (wrap s h) = x`), with
  `n < USize.size`, the kernel is the formula;
* the operation `Internal.<op>`, one `withStorage` call (the size rule and one match on the storage,
  outside every loop), and its theorem `Internal.<op>_eq…`, which `IndexArray` restates.

`map` chooses the output entry type by `bound`, with one `withStorage` per output type. `findSorted` is a
bisection on `USize` positions, which `toNat_lowerBoundLoop` shows to be `lowerBound` on the values of the
entries (`Storage/Internal/IndexArray/Search.lean`). The statements are about the representation
`Quot (Storage.Equiv)` and `entry`, never about `IndexArray`, because `IndexArray.lean` imports this file.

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

/-- The meaning of `foldl`: the left fold of `f` over the entries `entry x i`. The cold formula of the size
rule; it runs only for an array of `USize.size` entries or more. -/
@[noinline] def foldlFormula {β : Type} (x : Quot (Storage.Equiv (n := n))) (f : β → Nat → β)
    (init : β) : β :=
  Fin.foldl n (fun acc i => f acc (entry x i)) init

/-- The kernel on a store linked to `x` is the formula: it folds the entries `entry x i` from left to
right. -/
theorem foldlKernel_eq {β : Type} {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (f : β → Nat → β) (init : β) : foldlKernel s f init = foldlFormula x f init := by
  have hs : size s < USize.size := h ▸ hn
  unfold foldlKernel foldlFormula
  rw [foldRange_full_eq_foldl s hs, Fin.foldl_eq_foldl_finRange]
  subst h
  congr 1
  funext acc k
  rw [toNat_uget_eq_entry hx]
  congr 3
  exact USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hs)

/-- The left fold of `f` over the entries of `x`: the size rule, one match on the storage, then
`foldlKernel`. `IndexArray.foldl` is this definition. -/
@[inline] def foldl {β : Type} (f : β → Nat → β) (init : β)
    (x : Quot (Storage.Equiv (n := n))) : β :=
  withStorage x (fun _ => foldlFormula x f init) (fun s _ _ _ => foldlKernel s f init)
    (fun s h hn hx => foldlKernel_eq x s h hn hx f init)

/-- `foldl` is the left fold over the entries. -/
theorem foldl_eq {β : Type} (f : β → Nat → β) (init : β) (x : Quot (Storage.Equiv (n := n))) :
    foldl f init x = Fin.foldl n (fun acc i => f acc (entry x i)) init :=
  withStorage_eq x _ _ _

/-- The entries `f e` of the entries `e` of `s`, stored in the entry type `κ`; exact when every `f e`
is below the thresholds of `κ`. -/
@[specialize] def mapKernel (κ : Type) {ι : Type} [IndexInteger ι] [IndexInteger κ]
    (s : Store ι) (h : size s = n) (f : Nat → Nat) : Storage n :=
  wrap (IndexInteger.map (κ := κ) s fun e => ofNat (f (toNat e))) ((size_map _ _).trans h)

/-- Entry `i` of `mapKernel κ s h f` is `f` of entry `i` of `s`, when `κ` represents the values below
`bound` and `f` stays below it. -/
theorem mapKernel_get {κ ι : Type} [IndexInteger κ] [IndexInteger ι] (s : Store ι) (h : size s = n)
    (hn : n < USize.size) (f : Nat → Nat) (bound : Nat)
    (hκ : ∀ v, v < bound → toNat (ofNat v : κ) = v) (hf : ∀ i : Fin n, f ((wrap s h).get i) < bound)
    (i : Fin n) : (mapKernel κ s h f).get i = f ((wrap s h).get i) := by
  have e := get_wrap_eq_toNat_uget s h hn i
  unfold mapKernel
  rw [get_wrap_eq_toNat_uget _ _ hn i, uget_map, e]
  exact hκ _ (by rw [← e]; exact hf i)

/-- The meaning of `map`: the array of the entries `f (entry x i)`, in the storage that `bound` chooses.
The cold formula of the size rule. -/
@[noinline] def mapFormula (bound : Nat) (f : Nat → Nat) (x : Quot (Storage.Equiv (n := n)))
    (h : ∀ i : Fin n, f (entry x i) < bound) : Quot (Storage.Equiv (n := n)) :=
  Quot.mk _ (Storage.ofFn n bound (fun i => f (entry x i)) h)

/-- The kernel on a store linked to `x` is the formula, as arrays (the entries agree): `κ` represents the
values below `bound`. -/
theorem mapKernel_eq {κ ι : Type} [IndexInteger κ] [IndexInteger ι] {bound : Nat}
    (hκ : ∀ v, v < bound → toNat (ofNat v : κ) = v) (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (f : Nat → Nat) (hb : ∀ i : Fin n, f (entry x i) < bound) :
    (Quot.mk _ (mapKernel κ s h f) : Quot (Storage.Equiv (n := n))) = mapFormula bound f x hb :=
  Quot.sound fun i => by
    rw [mapKernel_get s h hn f bound hκ (fun i => by rw [get_wrap_eq_entry hx]; exact hb i),
      Storage.get_ofFn, get_wrap_eq_entry hx]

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

/-- The kernels into 32-bit words, 64-bit words and `Nat`s on a store linked to `x` are the formula, when
`bound` is at most the threshold of the output type. -/
theorem mapKernel32_eq {ι : Type} [IndexInteger ι] {bound : Nat} (hb : bound ≤ 2 ^ 31)
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernel32 s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := UInt32) (fun v hv => toNat_ofNat v (by omega)) x s h hn hx f hf

theorem mapKernel64_eq {ι : Type} [IndexInteger ι] {bound : Nat} (hb : bound ≤ 2 ^ 63)
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernel64 s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := UInt64) (fun v hv => toNat_ofNat_uint64 v (by omega)) x s h hn hx f hf

theorem mapKernelNat_eq {ι : Type} [IndexInteger ι] {bound : Nat}
    (x : Quot (Storage.Equiv (n := n))) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) (f : Nat → Nat) (hf : ∀ i : Fin n, f (entry x i) < bound) :
    mapKernelNat s h f = mapFormula bound f x hf :=
  mapKernel_eq (κ := Nat) (fun v _ => toNat_ofNat_nat v) x s h hn hx f hf

/-- The array of the entries `f (entry x i)`, all below `bound`, in the output storage that `bound`
chooses (`UInt32` if `bound ≤ 2 ^ 31`, `UInt64` if `bound ≤ 2 ^ 63`, `Nat` otherwise, as
`Storage.ofFn`): one test of the bound, then the size rule and one match on the storage of `x` for the
output type, which runs `mapKernel`. `IndexArray.map` is this definition. -/
@[inline] def map (bound : Nat) (f : Nat → Nat) (x : Quot (Storage.Equiv (n := n)))
    (h : ∀ i : Fin n, f (entry x i) < bound) : Quot (Storage.Equiv (n := n)) :=
  if h1 : bound ≤ 2 ^ 31 then
    withStorage x (fun _ => mapFormula bound f x h)
      (fun s h' _ _ => mapKernel32 s h' f)
      (fun s h' hn hx => mapKernel32_eq h1 x s h' hn hx f h)
  else if h2 : bound ≤ 2 ^ 63 then
    withStorage x (fun _ => mapFormula bound f x h)
      (fun s h' _ _ => mapKernel64 s h' f)
      (fun s h' hn hx => mapKernel64_eq h2 x s h' hn hx f h)
  else
    withStorage x (fun _ => mapFormula bound f x h)
      (fun s h' _ _ => mapKernelNat s h' f)
      (fun s h' hn hx => mapKernelNat_eq x s h' hn hx f h)

/-- Entry `i` of `map bound f x h` is `f` of entry `i` of `x`. -/
theorem entry_map (bound : Nat) (f : Nat → Nat) (x : Quot (Storage.Equiv (n := n)))
    (h : ∀ i : Fin n, f (entry x i) < bound) (i : Fin n) :
    entry (map bound f x h) i = f (entry x i) := by
  have key (m : Quot (Storage.Equiv (n := n))) (hm : m = mapFormula bound f x h) :
      entry m i = f (entry x i) := by
    rw [hm]; exact Storage.get_ofFn n bound _ h i
  unfold map
  split_ifs with h1 h2
  · exact key _ (withStorage_eq x _ _ fun s h' hn hx => mapKernel32_eq h1 x s h' hn hx f h)
  · exact key _ (withStorage_eq x _ _ fun s h' hn hx => mapKernel64_eq h2 x s h' hn hx f h)
  · exact key _ (withStorage_eq x _ _ fun s h' hn hx => mapKernelNat_eq x s h' hn hx f h)

/-- Every entry of `s` is below `m`. The entries are compared as entries when `m` is an entry
(`ofNat m` keeps its value); a bound beyond the entry type is above every entry. -/
@[specialize] def boundedKernel {ι : Type} [IndexInteger ι] (s : Store ι) (m : Nat) : Bool :=
  let mι : ι := ofNat m
  if toNat mι = m then
    allRcoNative ((0 : USize)...usize s) fun k hk =>
      decide (uget s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2)
        (toNat_usize_le s)) < mι)
  else true

/-- The meaning of `isBounded`: every entry is below `m`, as a loop. The cold formula of the size rule. -/
@[noinline] def boundedFormula (x : Quot (Storage.Equiv (n := n))) (m : Nat) : Bool :=
  Nat.all n fun i hi => decide (entry x ⟨i, hi⟩ < m)

/-- The kernel on a store linked to `x` is the formula. -/
theorem boundedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n))) (s : Store ι)
    (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x) (m : Nat) :
    boundedKernel s m = boundedFormula x m := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold boundedKernel boundedFormula
  apply Bool.eq_iff_iff.mpr
  rw [Nat.all_eq_true_iff_forall_fin (fun i : Fin (size s) => entry x i < m)]
  by_cases hm : toNat (ofNat m : ι) = m
  · simp only [hm, ↓reduceIte]
    rw [allRcoNative_eq_true]
    constructor
    · intro hall i
      have hi : i.1.toUSize ∈ ((0 : USize)...usize s) := by
        rw [Std.Rco.mem_iff]
        refine ⟨USize.zero_le, USize.lt_iff_toNat_lt.mpr ?_⟩
        rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans i.2 hs), toNat_usize s hs]
        exact i.2
      have := hall _ hi
      rw [decide_eq_true_eq, lt_iff_toNat_lt, hm] at this
      rw [he i]
      exact this
    · intro hall a ha
      have ha' := USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp ha).2
      rw [toNat_usize s hs] at ha'
      rw [decide_eq_true_eq, lt_iff_toNat_lt, hm]
      have := hall ⟨a.toNat, ha'⟩
      rw [he] at this
      have hjj : a.toNat.toUSize = a :=
        USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ a.toNat_lt_size)
      rw [uget_congr s hjj _ _] at this
      exact this
  · simp only [hm, ↓reduceIte, true_iff]
    intro i
    rw [he i]
    exact toNat_lt_of_toNat_ofNat_ne _ _ hm

/-- Every entry of `x` is below `m`: the size rule, one match on the storage, then the kernel.
`IndexArray.isBounded` is this definition. -/
@[inline] def isBounded (x : Quot (Storage.Equiv (n := n))) (m : Nat) : Bool :=
  withStorage x (fun _ => boundedFormula x m) (fun s _ _ _ => boundedKernel s m)
    (fun s h hn hx => boundedKernel_eq x s h hn hx m)

theorem isBounded_eq_true_iff (x : Quot (Storage.Equiv (n := n))) (m : Nat) :
    isBounded x m = true ↔ ∀ i : Fin n, entry x i < m := by
  rw [isBounded, withStorage_eq, boundedFormula]
  exact Nat.all_eq_true_iff_forall_fin (fun i : Fin n => entry x i < m)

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

/-- The meaning of `isSorted`: the neighbours of the positions `start ≤ k < stop` are strictly increasing
(`adjacentIncreasing`). The cold formula of the size rule. -/
@[noinline] def sortedFormula (x : Quot (Storage.Equiv (n := n))) (start stop : Nat) : Bool :=
  adjacentIncreasing n start stop (entry x)

/-- The kernel on a store linked to `x` is the formula. -/
theorem sortedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n))) (s : Store ι)
    (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x) (start stop : Nat) :
    sortedKernel s start stop = sortedFormula x start stop := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold sortedKernel sortedFormula adjacentIncreasing
  apply Bool.eq_iff_iff.mpr
  rw [Nat.all_eq_true_iff_forall_fin (fun i : Fin (size s - 1) =>
    start ≤ i.1 → i.1 + 1 < stop → entry x ⟨i.1, by omega⟩ < entry x ⟨i.1 + 1, by omega⟩)]
  by_cases hc : start + 1 < min stop (size s)
  · have h1 : start.toUSize.toNat = start := USize.toNat_toUSize_of_lt _ (by omega)
    have h2 : (min stop (size s)).toUSize.toNat = min stop (size s) :=
      USize.toNat_toUSize_of_lt _ (by omega)
    simp only [hc, ↓reduceIte]
    rw [allAdjacent_eq_true_iff]
    constructor
    · intro hall i hsi hi
      have := hall i (by rw [h2]; omega) (by rw [h1]; exact hsi)
      rw [decide_eq_true_eq, lt_iff_toNat_lt] at this
      have e1 := he ⟨i.1, by omega⟩
      have e2 := he ⟨i.1 + 1, by omega⟩
      rw [e1, e2]
      exact this
    · intro hall j hj hsj
      rw [h2] at hj
      rw [h1] at hsj
      rw [decide_eq_true_eq, lt_iff_toNat_lt]
      have := hall ⟨j, by omega⟩ hsj (by show j + 1 < stop; omega)
      rw [he ⟨j, by omega⟩, he ⟨j + 1, by omega⟩] at this
      exact this
  · simp only [hc, ↓reduceIte, true_iff]
    intro i hsi hi
    omega

/-- The entries of `x` at the positions `start ≤ k < stop` are strictly increasing: the size rule, one
match on the storage, then the kernel. `IndexArray.isSorted` is this definition. -/
@[inline] def isSorted (x : Quot (Storage.Equiv (n := n))) (start stop : Nat) : Bool :=
  withStorage x (fun _ => sortedFormula x start stop) (fun s _ _ _ => sortedKernel s start stop)
    (fun s h hn hx => sortedKernel_eq x s h hn hx start stop)

theorem isSorted_eq_true_iff (x : Quot (Storage.Equiv (n := n))) (start stop : Nat) :
    isSorted x start stop = true ↔
      ∀ i j : Fin n, start ≤ i.1 → i < j → j.1 < stop → entry x i < entry x j := by
  rw [isSorted, withStorage_eq, sortedFormula]
  exact adjacentIncreasing_eq_true_iff n start stop (entry x)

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

/-- The meaning of `isOffsetsValid`: the pointer conditions on the entries (`offsetsValidCheck`). The cold
formula of the size rule. -/
@[noinline] def offsetsFormula (x : Quot (Storage.Equiv (n := n))) (nValues : Nat) : Bool :=
  offsetsValidCheck n nValues (entry x)

/-- The kernel on a store linked to `x` is the formula. -/
theorem offsetsValidKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (nValues : Nat) : offsetsValidKernel s nValues = offsetsFormula x nValues := by
  have hs : size s < USize.size := h ▸ hn
  have he := entry_eq_toNat_uget hx hn
  subst h
  unfold offsetsFormula
  apply Bool.eq_iff_iff.mpr
  rw [offsetsValidCheck_eq_true_iff]
  unfold offsetsValidKernel
  by_cases h0 : 0 < size s
  · have e0 : toNat (uget s 0 (by simpa using h0)) = entry x ⟨0, h0⟩ := by
      rw [he ⟨0, h0⟩]
      exact congrArg toNat (uget_congr s (USize.toNat_inj.mp (by simp)) _ _)
    simp only [h0, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, e0]
    by_cases hm : toNat (ofNat nValues : ι) = nValues
    · simp only [hm, ↓reduceIte]
      rw [allAdjacent_full_eq_true_iff s hs]
      constructor
      · rintro ⟨hz, hall⟩
        refine ⟨trivial, hz, fun i hi => ?_, fun i => ?_⟩
        · have := hall i hi
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
            le_iff_toNat_le (ι := ι), hm, ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
          exact this.1
        · rcases i with ⟨i, hi⟩
          rcases i with _ | i
          · show entry x ⟨0, hi⟩ ≤ nValues
            rw [hz]; exact Nat.zero_le _
          · have := hall i hi
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
              le_iff_toNat_le (ι := ι), hm, ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
            exact this.2
      · rintro ⟨_, hz, hmono, hle⟩
        refine ⟨hz, fun j hj => ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_toNat_le (ι := ι),
          le_iff_toNat_le (ι := ι), hm, ← he ⟨j, by omega⟩, ← he ⟨j + 1, hj⟩]
        exact ⟨hmono j hj, hle ⟨j + 1, hj⟩⟩
    · simp only [hm, ↓reduceIte]
      rw [allAdjacent_full_eq_true_iff s hs]
      constructor
      · rintro ⟨hz, hall⟩
        refine ⟨trivial, hz, fun i hi => ?_, fun i => ?_⟩
        · have := hall i hi
          rw [decide_eq_true_eq, le_iff_toNat_le (ι := ι), ← he ⟨i, by omega⟩, ← he ⟨i + 1, hi⟩] at this
          exact this
        · rw [he i]
          exact Nat.le_of_lt (toNat_lt_of_toNat_ofNat_ne _ _ hm)
      · rintro ⟨_, hz, hmono, _⟩
        refine ⟨hz, fun j hj => ?_⟩
        rw [decide_eq_true_eq, le_iff_toNat_le (ι := ι), ← he ⟨j, by omega⟩, ← he ⟨j + 1, hj⟩]
        exact hmono j hj
  · simp only [h0, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨h', _⟩
    exact h'.elim

/-- The entries of `x` are valid pointers into `nValues` values: the size rule, one match on the storage,
then the kernel. `IndexArray.isOffsetsValid` is this definition. -/
@[inline] def isOffsetsValid (x : Quot (Storage.Equiv (n := n))) (nValues : Nat) : Bool :=
  withStorage x (fun _ => offsetsFormula x nValues) (fun s _ _ _ => offsetsValidKernel s nValues)
    (fun s h hn hx => offsetsValidKernel_eq x s h hn hx nValues)

theorem isOffsetsValid_eq_true_iff (x : Quot (Storage.Equiv (n := n))) (nValues : Nat) :
    isOffsetsValid x nValues = true ↔
      ∃ h : 0 < n, entry x ⟨0, h⟩ = 0 ∧
        (∀ (i : Nat) (hi : i + 1 < n), entry x ⟨i, by omega⟩ ≤ entry x ⟨i + 1, hi⟩) ∧
          ∀ i : Fin n, entry x i ≤ nValues := by
  rw [isOffsetsValid, withStorage_eq, offsetsFormula]
  exact offsetsValidCheck_eq_true_iff n nValues (entry x)

theorem toNat_two_usize : (2 : USize).toNat = 2 := by
  rw [USize.toNat_ofNat]
  rcases System.Platform.numBits_eq with h | h <;> rw [h]

/-- The midpoint `lo + (hi - lo) / 2` of `lo < hi` on `USize`s, without wrap-around. -/
theorem toNat_midpoint (lo hi : USize) (h : lo < hi) :
    (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := hi.toNat_lt_size
  have h3 : (hi - lo).toNat = hi.toNat - lo.toNat := USize.toNat_sub_of_le _ _ (USize.le_of_lt h)
  rw [USize.toNat_add, USize.toNat_div, h3, toNat_two_usize]
  have : lo.toNat + (hi.toNat - lo.toNat) / 2 < USize.size := by omega
  rw [USize.size] at this
  exact Nat.mod_eq_of_lt this

/-- The lower bound on the positions `lo ≤ k < hi` of `s` by bisection, for the test `below` (`e < v`
for the entry `e`): the probe sequence of `Internal.lowerBound` (midpoint `lo + (hi - lo) / 2`;
`below s[mid]` moves `lo` past it, otherwise `hi` to it). The result is `hi` if `below` holds for
every entry in the range. -/
@[specialize] def lowerBoundLoop {ι : Type} [IndexInteger ι] (s : Store ι) (below : ι → Bool)
    (lo hi : USize) (h : hi.toNat ≤ size s) : USize :=
  if hlt : lo < hi then
    have hmid := toNat_midpoint lo hi hlt
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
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

/-- The bisection on `USize` positions is `lowerBound` on the values of the entries: for a test `below`
that is `toNat e < w` on the entries `e` of the store, and a function `g` that is the value of the entry
at every position of the store, the loop ends at the position `lowerBound g w lo hi`. No hypothesis of
order on the entries, and none on `below` away from the entries of the store. -/
theorem toNat_lowerBoundLoop {ι : Type} [IndexInteger ι] (s : Store ι) (below : ι → Bool) (w : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size s), below (uget s k hk) = decide (toNat (uget s k hk) < w))
    (g : Nat → Nat)
    (hg : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) = g k.toNat)
    (lo hi : USize) (h : hi.toNat ≤ size s) :
    (lowerBoundLoop s below lo hi h).toNat = lowerBound g w lo.toNat hi.toNat := by
  rw [lowerBoundLoop, lowerBound]
  by_cases hlt : lo < hi
  · have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hmid := toNat_midpoint lo hi hlt
    have hmh : lo + (hi - lo) / 2 < hi := USize.lt_iff_toNat_lt.mpr (by omega)
    have hm1 := USize.toNat_add_one_of_lt hmh
    simp only [hlt, ↓reduceDIte, hlt', ↓reduceIte]
    rw [hb, hg, hmid]
    by_cases hc : g (lo.toNat + (hi.toNat - lo.toNat) / 2) < w
    · simp only [hc, decide_true, ↓reduceIte]
      rw [toNat_lowerBoundLoop s below w hb g hg, hm1, hmid]
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [toNat_lowerBoundLoop s below w hb g hg, hmid]
  · have hlt' : ¬ lo.toNat < hi.toNat := fun hh => hlt (USize.lt_iff_toNat_lt.mpr hh)
    simp only [hlt, ↓reduceDIte, hlt', ↓reduceIte]
termination_by hi.toNat - lo.toNat
decreasing_by
  · have := USize.lt_iff_toNat_lt.mp hlt
    have := toNat_midpoint lo hi hlt
    have hmh : lo + (hi - lo) / 2 < hi := USize.lt_iff_toNat_lt.mpr (by omega)
    have := USize.toNat_add_one_of_lt hmh
    omega
  · have := USize.lt_iff_toNat_lt.mp hlt
    have := toNat_midpoint lo hi hlt
    omega

/-- The position of the entry `v` among the positions `lo ≤ k < hi` of the store `s`, compared as `USize`s:
the bisection `lowerBoundLoop` for the first entry not below `v`, then `r` if `r < hi` and its entry is `v`,
and the sentinel `nx` otherwise. Neither dispatch nor allocation: it answers a `USize`, not an `Option`. The
search of a segment (`CompressedPattern.Internal.searchSegment`) runs it on `sp[o] ≤ k < sp[o + 1]`, and the
read `v[i]` of a sparse vector on `0 ≤ k < nnz`. -/
@[inline] def searchSorted {ι : Type} [IndexInteger ι] (s : Store ι) (nx lo hi : USize)
    (hhi : hi.toNat ≤ size s) (v : USize) : USize :=
  let r := lowerBoundLoop s (fun e => decide (toUSize e < v)) lo hi hhi
  if hr : r < hi then
    if toUSize (uget s r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r else nx
  else nx

/-- The last step of `searchSorted`, at the lower bound `r` of a range ending at `hi = stop`: `r` if it is in
the range and its entry is `v`, the sentinel `nx = n` otherwise, which is `pickAt` on the entries. The entries
must be below `USize.size` (`hb`), so that comparing them as `USize`s compares their values. -/
theorem toNat_pickSorted {ι : Type} [IndexInteger ι] {x : Quot (Storage.Equiv (n := n))} {s : Store ι}
    {h : size s = n} (hx : Quot.mk _ (wrap s h) = x) (hb : ∀ i : Fin n, entry x i < USize.size)
    {nx : USize} (hnx : nx.toNat = n) {hi : USize} (hhi : hi.toNat ≤ size s) {stop : Nat}
    (hstop : hi.toNat = stop) (r v : USize) :
    (if hr : r < hi then
        if toUSize (uget s r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r
        else nx
      else nx).toNat =
      match pickAt n stop (entry x) v.toNat r.toNat with
      | some k => k.1
      | none => n := by
  unfold pickAt
  by_cases hlt : r < hi
  · have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hrs : r.toNat < size s := by omega
    have hrn : r.toNat < min stop n := by omega
    have hval : (toUSize (uget s r hrs)).toNat = entry x ⟨r.toNat, by omega⟩ := by
      rw [toNat_toUSize _ (toNat_uget_lt_of_entry_lt hx hb r hrs), toNat_uget_eq_entry hx]
    simp only [hlt, ↓reduceDIte, hrn]
    by_cases hv : toUSize (uget s r hrs) = v
    · have hv' : entry x ⟨r.toNat, by omega⟩ = v.toNat := by rw [← hval, hv]
      simp only [hv, ↓reduceIte, hv']
    · have hv' : ¬ entry x ⟨r.toNat, by omega⟩ = v.toNat := fun h =>
        hv (USize.toNat_inj.mp (by rw [hval, h]))
      simp only [hv, ↓reduceIte, hv', hnx]
  · have hrn : ¬ r.toNat < min stop n := fun h => hlt (USize.lt_iff_toNat_lt.mpr (by omega))
    simp only [hlt, ↓reduceDIte, hrn, hnx]

/-- **The search with a sentinel.** On a store linked to `x` (`hx`) whose entries are below `USize.size`
(`hb`), with the sentinel `nx = n`, `searchSorted` on `lo ≤ k < hi` answers the position that
`findSortedFn n lo hi (entry x) v` finds, or `n` if it finds none. -/
theorem toNat_searchSorted {ι : Type} [IndexInteger ι] {x : Quot (Storage.Equiv (n := n))} {s : Store ι}
    {h : size s = n} (hx : Quot.mk _ (wrap s h) = x) (hb : ∀ i : Fin n, entry x i < USize.size)
    {nx : USize} (hnx : nx.toNat = n) (lo hi : USize) (hhi : hi.toNat ≤ size s) (v : USize) :
    (searchSorted s nx lo hi hhi v).toNat =
      match findSortedFn n lo.toNat hi.toNat (entry x) v.toNat with
      | some k => k.1
      | none => n := by
  have hentry : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) =
      (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) k.toNat := by
    intro k hk
    rw [toNat_uget_eq_entry hx]
    simp only [show k.toNat < n by omega, ↓reduceDIte]
  have hbelow : ∀ (k : USize) (hk : k.toNat < size s),
      decide (toUSize (uget s k hk) < v) = decide (toNat (uget s k hk) < v.toNat) := by
    intro k hk
    rw [decide_eq_decide, USize.lt_iff_toNat_lt,
      toNat_toUSize _ (toNat_uget_lt_of_entry_lt hx hb k hk)]
  have hr := toNat_lowerBoundLoop s (fun e => decide (toUSize e < v)) v.toNat hbelow
    (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) hentry lo hi hhi
  have hmin : min hi.toNat n = hi.toNat := Nat.min_eq_left (h ▸ hhi)
  unfold findSortedFn
  rw [hmin, ← hr]
  exact toNat_pickSorted hx hb hnx hhi rfl _ v

/-- The meaning of `findSorted`: the bisection on the `Nat` entries (`findSortedFn`). The cold formula of
the size rule. -/
@[noinline] def findSortedFormula (x : Quot (Storage.Equiv (n := n))) (start stop v : Nat) :
    Option (Fin n) :=
  findSortedFn n start stop (entry x) v

/-- The kernel on a store linked to `x` is the formula, on every input, sorted or not: the `USize`
positions are exact below `USize.size`, the bisection is `lowerBound` (`toNat_lowerBoundLoop`), a value
beyond the entry type is above every entry, so both sides find nothing, and the final read compares as
the values do. -/
theorem findSortedKernel_eq {ι : Type} [IndexInteger ι] (x : Quot (Storage.Equiv (n := n)))
    (s : Store ι) (h : size s = n) (hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x)
    (start stop v : Nat) :
    findSortedKernel s h start stop v = findSortedFormula x start stop v := by
  have hs : size s < USize.size := h ▸ hn
  have hentry : ∀ (k : USize) (hk : k.toNat < size s),
      toNat (uget s k hk) = (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) k.toNat := by
    intro k hk
    rw [toNat_uget_eq_entry hx]
    simp only [show k.toNat < n by omega, ↓reduceDIte]
  unfold findSortedKernel findSortedFormula findSortedFn
  generalize hg : (fun k => if h : k < n then entry x ⟨k, h⟩ else 0) = g at hentry
  subst h
  by_cases hc : start < min stop (size s) ∧ toNat (ofNat v : ι) = v
  · obtain ⟨hst, hv⟩ := hc
    have h1 : start.toUSize.toNat = start := USize.toNat_toUSize_of_lt _ (by omega)
    have h2 : (min stop (size s)).toUSize.toNat = min stop (size s) := USize.toNat_toUSize_of_lt _ (by omega)
    simp only [hst, hv, and_self, ↓reduceIte]
    have hr := toNat_lowerBoundLoop s (fun e => decide (e < (ofNat v : ι))) v
      (fun _ _ => by rw [decide_eq_decide, lt_iff_toNat_lt, hv]) g hentry start.toUSize
      (min stop (size s)).toUSize
      (by rw [h2]; exact Nat.min_le_right _ _)
    rw [h1] at hr
    replace hr := hr.trans (congrArg (lowerBound g v start) h2)
    rw [← hr]
    unfold pickAt
    split
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h2] at hlt
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      split
      · rename_i heq
        rw [ite_eq_left_of_eq_true _ _ (eq_true ?_)]
        rw [← toNat_uget_eq_entry hx _ (by omega), heq, hv]
      · rename_i hne
        rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        intro hev
        apply hne
        rw [← toNat_inj, toNat_uget_eq_entry hx, hv]
        exact hev
    · rename_i hlt
      rw [USize.lt_iff_toNat_lt, h2] at hlt
      rw [dite_eq_right_of_eq_false (eq_false hlt)]
  · simp only [hc, ↓reduceIte]
    by_cases hst : start < min stop (size s)
    · -- `v` is beyond the entry type: every entry is below it, and the bisection ends at the end
      have hv : toNat (ofNat v : ι) ≠ v := fun hv => hc ⟨hst, hv⟩
      have hall : ∀ k, start ≤ k → k < min stop (size s) → g k < v := by
        intro k _ hk
        have hk' : k.toUSize.toNat < size s := by
          rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega
        have := hentry k.toUSize hk'
        rw [USize.toNat_toUSize_of_lt _ (by omega)] at this
        rw [← this]
        exact toNat_lt_of_toNat_ofNat_ne _ _ hv
      rw [lowerBound_eq_of_forall_lt g v start _ (by omega) hall]
      unfold pickAt
      simp
    · rw [lowerBound_of_le g v start _ (by omega)]
      unfold pickAt
      simp only [hst, ↓reduceDIte]

/-- The position of `v` among the positions `start ≤ k < stop` of `x`, by binary search: the size rule,
one match on the storage, then the kernel. `IndexArray.findSorted` is this definition. -/
@[inline] def findSorted (x : Quot (Storage.Equiv (n := n))) (start stop v : Nat) : Option (Fin n) :=
  withStorage x (fun _ => findSortedFormula x start stop v)
    (fun s h _ _ => findSortedKernel s h start stop v)
    (fun s h hn hx => findSortedKernel_eq x s h hn hx start stop v)

/-- `findSorted` is the bisection on the entries. -/
theorem findSorted_eq (x : Quot (Storage.Equiv (n := n))) (start stop v : Nat) :
    findSorted x start stop v = findSortedFn n start stop (entry x) v := by
  rw [findSorted, withStorage_eq, findSortedFormula]

/-- A position that is found is in the range and has the entry `v`; no hypothesis on the entries. -/
theorem findSorted_eq_some_spec {x : Quot (Storage.Equiv (n := n))} {start stop v : Nat} {k : Fin n}
    (h : findSorted x start stop v = some k) : start ≤ k.1 ∧ k.1 < stop ∧ entry x k = v :=
  findSortedFn_spec ((findSorted_eq x start stop v).symm.trans h)

/-- On a strictly increasing range the search finds exactly the positions with the entry `v`. -/
theorem findSorted_eq_some_iff {x : Quot (Storage.Equiv (n := n))} {start stop : Nat}
    (h : StrictOn n start stop (entry x)) (v : Nat) (k : Fin n) :
    findSorted x start stop v = some k ↔ start ≤ k.1 ∧ k.1 < stop ∧ entry x k = v := by
  rw [findSorted_eq]
  exact findSortedFn_eq_some_iff h v k

/-- On a strictly increasing range the search finds nothing exactly when no entry there is `v`. -/
theorem findSorted_eq_none_iff {x : Quot (Storage.Equiv (n := n))} {start stop : Nat}
    (h : StrictOn n start stop (entry x)) (v : Nat) :
    findSorted x start stop v = none ↔ ∀ k : Fin n, start ≤ k.1 → k.1 < stop → entry x k ≠ v := by
  rw [findSorted_eq]
  exact findSortedFn_eq_none_iff h v

end IndexArray.Internal

end NumLean
