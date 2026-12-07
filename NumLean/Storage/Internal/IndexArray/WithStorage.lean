/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexIntegerLemmas

/-!
# `IndexArray.Internal.withStorage`: the width dispatch of a kernel, and the template of an operation

Every compiled operation of `IndexArray` (`foldl`, `map`, `isBounded`, `isSorted`, `findSorted`,
`isOffsetsValid`) has the same shape. Its definition is the code that runs, and its meaning is a theorem.

```
-- Tier 1, `NumLean/Storage/IndexArray.lean` (the theorems: `IndexArrayLemmas.lean`, `IndexArray.Lemmas`)
/-- what `op` means, and what it costs: one comparison of `n` with `USize.size`, one match on the storage,
one loop, in this order -/
def op (x : IndexArray n) : α := Internal.op x               -- one line; `@[inline]` for `foldl`, `map`
theorem Lemmas.op_eq (x : IndexArray n) : op x = … := Internal.op_eq x   -- the characterizing theorems
attribute [irreducible] op                                   -- after them, so that later proofs use them

-- `Storage/Internal/IndexArray/Formula.lean`
/-- the meaning of `op` over the `Nat` entries `entry x i`; runs only if `n ≥ USize.size` -/
@[noinline] def Internal.opFormula (x : Quot (Storage.Equiv (n := n))) : α := …

-- `Storage/Internal/IndexArray/Kernels.lean`
/-- written once, over `[IndexInteger ι]`, with the loops of `IndexInteger` -/
@[specialize] def Internal.opKernel {ι : Type} [IndexInteger ι] (s : IndexInteger.Store ι) … : α := …

-- `Storage/Internal/IndexArray/KernelsSpec.lean`
theorem Internal.opKernel_eq … (hn : n < USize.size) (hx : Quot.mk _ (IndexInteger.wrap s h) = x) :
    opKernel s … = opFormula x := …

-- `Storage/Internal/IndexArray/Dispatch.lean`
@[inline] def Internal.op (x : Quot (Storage.Equiv (n := n))) : α :=
  withStorage x (fun _ => opFormula x) (fun s h hn hx => opKernel s …) (fun s h hn hx => opKernel_eq …)
theorem Internal.op_eq … : Internal.op x = opFormula x := withStorage_eq …
```

**Who sees the storage.** Only kernels and foreign code. A kernel is written once over `IndexInteger` (the
`UInt32`, `UInt64` and `Nat` instances, `Storage/IndexInteger.lean`), with its meaning proved from the laws of
that class, and dispatched once on the storage by `withStorage`. The operations `foldl`, `map`, `isBounded`,
`isSorted`, `findSorted` and `isOffsetsValid` are one line, a call of their kernel
(`Storage/Internal/IndexArray/Dispatch.lean`), and their meaning is the theorem of `IndexArray.Lemmas`
(`foldl_eq_finFoldl`, `getElem_map`, `isBounded_eq_true_iff`, `isSorted_eq_true_iff`,
`findSorted_eq_some_iff`, `findSorted_eq_none_iff`, `isOffsetsValid_eq_true_iff`). No operation has a second
body. Foreign code reads the 32-bit and 64-bit storages as `Buffer`s without a copy, through `toBuffer UInt32`
and `toBuffer UInt64` (`Storage/IndexArray.lean`, section "Foreign code"; `Storage/Internal/IndexArray/Raw.lean`
has the view `unsafeStorage` of the stored representation).

**Tier 1 is the code that runs.** The tier-1 definition is one line, a call of its `Internal` operation, and
the `Internal` operation is one `withStorage` call. The characterizing theorems have the proof
`:= Internal.…` (the unfolding of the one-line definition). Those the instances need stay in tier 1, before
`attribute [irreducible] op`; the others are in the lemma file and unfold the definition with
`with_unfolding_all`. Everything later goes through the theorems. `foldl` and `map` stay `@[inline]`, so that the caller specialises their function
argument into the loop; the `Bool` decisions and `findSorted` are plain definitions, compiled once.
There is no second body and no `implemented_by`.

**Kernels and their theorems are written on the representation.** The `Internal` declarations are stated on
`Quot (Storage.Equiv)` and on `entry x i` (or on the stores, sizes and buffers), never on `IndexArray`,
because `IndexArray.lean` imports them: it defines `IndexArray` and its operations from them. `entry x i`
is entry `i` of the representation and `IndexArray.get` is defined as it, so the statements of this layer
are those about `x[i]` by unfolding.

**The size rule.** `withStorage` compares `n` with `USize.size` once per call, outside every loop. When
`n < USize.size` it matches once on the storage and runs the kernel at `UInt32`, `UInt64` or `Nat`, with
that comparison as the hypothesis `hn`, so the kernel's `USize` positions are exact by a proof and not by
a check of its own. Otherwise it runs the formula. An array of `USize.size` entries or more does not fit
in memory, so the formula never runs in practice: it is the one cold branch of the compiled code. (The
logic has no bound `size < USize.size` for `Array` or `Buffer`, so the proof needs this test.)
`matchStorage` is the match alone, with no test: `withStorage` is the test followed by `matchStorage`. An
operation that runs in a caller's loop takes the bound as a hypothesis and calls `matchStorage` (the element
reads `A[i, j]` and `v[i]`, `Tensor/Internal/Compressed/Get.lean` and `Sparse/Internal/SparseVector/Get.lean`),
because the comparison with the big constant `USize.size` is a big-number call on every read; its callers have
the bound from `fitsWord`, which is free at run time.

**The link `hx`.** The kernel receives `hx : Quot.mk _ (IndexInteger.wrap s h) = x`: the store `s` is a
representative of `x`. Through it the entries and invariants of `x` (`Bounded`, `Sorted`, `OffsetsValid`,
sizes) are those of the store (`get_wrap_eq_entry`, `toNat_uget_eq_entry`, `toNat_uget_lt_of_entry_lt` (the
bound of the reads), `entry_eq_toNat_uget`, `get_wrap_eq_toNat_uget`), so a kernel that needs such a fact takes it as a real hypothesis, derived from a
hypothesis of the operation, never checked at run time. A kernel that pushes onto an output store has the
pushed entries as a list, `IndexInteger.toList` (`toList_push`, `toList_foldl_push` of `Storage/IndexIntegerLemmas.lean`).

**The obligation `hk`.** For every storage the kernel gives the formula. Since both sides of the
well-definedness of the quotient are then the formula, it costs nothing beyond the characterizing proof,
and `withStorage_eq` makes the result the formula.

**The formula is a named cold definition**, `@[noinline]`, so that the cold branch is one call and does not
inline a second copy of the operation.

**The specialisation rule.** The kernel is a named `@[specialize]` definition, and the function passed to
`withStorage` is exactly one call of it. The compiler copies a local function into each of the three
branches only while it is that small; a kernel body written inline in the function (or an `@[inline]`
kernel, which the compiler expands into it) makes it large, and a second instruction in it, even
`Quot.mk _ (kernel s …)`, makes it a join point shared by the branches. The three branches then share one
copy that takes the instance as a run-time object, and its loop calls the entry reads through closures, with
boxed entries. A kernel that returns an array is therefore wrapped in a named definition that returns the
`Quot` (`mapKernel32`), and the function applies that.

**The two-input form** (`Tensor.Offsets.Internal.positions`, `Tensor/Internal/Offsets/Positions/Dispatch.lean`). An
operation on two arrays nests two `withStorage` calls, the outer on the first array and the inner, inside a
named `@[specialize]` definition, on the second:

```
@[specialize] def opInner (x y) {ι} [IndexInteger ι] (sx : Store ι) (hx : size sx = n) (hlx : Quot.mk _ (wrap sx hx) = x) :=
  withStorage y (fun _ => opFormula x y) (fun sy _ _ _ => opArray … sx sy) (fun sy … => opArray_eq …)
@[inline] def op (x y) :=
  withStorage x (fun _ => opFormula x y) (fun sx hx _ hlx => opInner x y sx hx hlx) (fun sx … => opInner_eq …)
```

Each function passed to `withStorage` is one call, at both levels, so the compiler copies it into the three
branches and the specialiser makes three inner dispatches and nine kernels, one per pair of storages. There is
one size test per input array (of `n` with `USize.size` outside, and of `m` inside each inner dispatch), the
formula is the cold branch of both and of the kernels' fall back, and the link `hlx` of the outer store goes
into the inner function as an argument, so that the proof of the kernel has both links. A hypothesis of the
kernel that does not depend on the storage (a bound, the exactness of the output type) is a parameter of
the inner definition, taken before the dispatch. `checkNestedDispatch` asserts the whole shape and the loops
of the nine kernels.

**The `Option` fallback wrapper.** A kernel that gives `none` when a size does not fit (`positionsKernel`) is
never passed to `withStorage` as it is: a named `@[specialize]` wrapper
`match kernel … with | some r => Quot.mk _ r | none => formula`
is the function's one call. The fallback is part of the definition and of the proof: the theorem of the
wrapper is the kernel theorem in the `some` case (`positionsArray_eq`, with the hypotheses that the
kernel needs) and `rfl` in the `none` case, so the wrapper is the formula whatever the kernel returns, and
`withStorage_eq` makes the dispatch the formula. The wrapper calls `formula` once, in the `none` branch.

With this, the specialiser compiles a copy of the kernel and of its loops for each width: the 32-bit and
64-bit branches loop on unboxed integers, and on the unbounded storage the kernel runs at `Nat`, where its
arithmetic is exact. No branch panics.

**What the IR checks assert** (`Tests/IR/IndexArrayIR.lean`). The loops of `IndexInteger` at
`UInt32` and `UInt64` have no boxing, closure, allocation or `Nat` arithmetic. `checkDispatch` is applied to a
test-local template operation and to a `@[noinline]` caller of each of the six operations (`foldl` and `map`
with a function passed in, `map` with a literal bound; the four others through their `Internal` operation,
because an importing module does not see the IR body of the compiled tier-1 definition). It asserts: the size
test is one `Nat.decLt` against the closed constant `USize.size`; there is one branch per storage with a call of
a kernel specialised to its width (no closure, no instance object); the only other call is the formula, once,
in the branch where the test fails; and the loops of the 32-bit and 64-bit kernels read the packed words, with
no `box` and only the `Nat` operations of the function that the caller passes. A dispatch whose function is
more than one call, so that the three branches share one kernel, is rejected (the same file checks that it is).
`Tests/IR/DispatchCheck.lean` has `checkNestedDispatch` for the two-input form, applied to a
`@[noinline]` caller of `positions` in `Tests/IR/CompressedIR.lean`, which also rejects two nested
dispatches whose function is two instructions.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger

universe u

variable {n : Nat}

/-- Entry `i` of an array, read on its representation. The tier-1 `IndexArray.get` is this definition. -/
@[inline] def entry (x : Quot (Storage.Equiv (n := n))) (i : Fin n) : Nat :=
  Quot.lift (fun a : Storage n => a.get i) (fun _ _ h => h i) x

/-- Entry `i` of an array as a `USize`, read at the `USize` position `i` (`Storage.ugetUSize`): one match on the
storage, then at the 32-bit and 64-bit storages one word read and `UInt32.toUSize`/`UInt64.toUSize`, with no `Nat`
formed and no size test. It is `(entry x i).toUSize` for every entry (`uentry_eq`, no bound on the entries), so it
is exact where the entry fits a `USize`. The accessors that use an entry as a position or a bound
(`CompressedPattern.Internal.ustart`, `ustop`) read with it; `entry`, the value of the entry, keeps the `Nat`
conversion of the word. -/
@[inline] def uentry (x : Quot (Storage.Equiv (n := n))) (i : USize) (hi : i.toNat < n) : USize :=
  Quot.lift (fun a : Storage n => a.ugetUSize i hi)
    (fun a b h => by rw [Storage.ugetUSize_eq, Storage.ugetUSize_eq, h]) x

/-- The `USize` read of an entry is the truncation of its value, for every entry. -/
theorem uentry_eq (x : Quot (Storage.Equiv (n := n))) (i : USize) (hi : i.toNat < n) :
    uentry x i hi = (entry x ⟨i.toNat, hi⟩).toUSize := by
  induction x using Quot.ind with | _ a => exact Storage.ugetUSize_eq a i hi

/-- Run `k` on the stored entries of `x`, at the entry type of its storage: one match, with no size test. `k`
receives the store `s`, its size and the link `hx` of `s` to `x`; `hk` says that it computes the same value on
any two storages of `x`, so the result is that value (`matchStorage_eq`). This is the match of `withStorage`,
for a caller that has the size bound its kernel needs from elsewhere (the element reads
`CompressedLayout.Internal.getUSize` and `SparseVector.Internal.getUSize` have it from `fitsWord`, which is free
at run time, where the test of `withStorage` would be a big-number comparison on every read).

There is no argument for the value itself, only the proof `hk`: a value argument is dead code that the
compiler removes late, after it has fixed the parameters of the specialised copy of the caller, so every
`Nat` that the value mentions (the dimensions of a matrix, `a * b` for a product index) would stay a
parameter, computed at every call. The result type `α` is any type, not a proposition, so the lift through
the quotient is `Quot.hrecOn` over the equal propositions `q = x`; its well-definedness is a `HEq` fact,
proved with Mathlib's `Function.hfunext` from `hk`. -/
@[inline] def matchStorage {α : Type u} (x : Quot (Storage.Equiv (n := n)))
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) →
      Quot.mk _ (wrap s h) = x → α)
    (hk : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hx : Quot.mk _ (wrap s h) = x)
      {ι' : Type} [IndexInteger ι'] (s' : Store ι') (h' : size s' = n) (hx' : Quot.mk _ (wrap s' h') = x),
      k s h hx = k s' h' hx') : α :=
  Quot.hrecOn (motive := fun q => q = x → α) x
    (fun a hx => match a, hx with
      | .u32 data h, hx => k (ι := UInt32) data h hx
      | .u64 data h, hx => k (ι := UInt64) data h hx
      | .nat data h, hx => k (ι := Nat) data h hx)
    -- both sides are values of `k`; `Function.hfunext` over the equal propositions `_ = x`
    (fun a b hab => Function.hfunext (by rw [Quot.sound hab]) fun ha hb _ => heq_of_eq <| by
      rcases a with ⟨data, h⟩ | ⟨data, h⟩ | ⟨data, h⟩ <;>
      rcases b with ⟨data', h'⟩ | ⟨data', h'⟩ | ⟨data', h'⟩ <;>
      exact hk _ _ _ _ _ _)
    rfl

/-- `matchStorage` is the value `value` that its function computes on every storage. -/
theorem matchStorage_eq {α : Type u} (x : Quot (Storage.Equiv (n := n)))
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) →
      Quot.mk _ (wrap s h) = x → α)
    (hk : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hx : Quot.mk _ (wrap s h) = x)
      {ι' : Type} [IndexInteger ι'] (s' : Store ι') (h' : size s' = n) (hx' : Quot.mk _ (wrap s' h') = x),
      k s h hx = k s' h' hx')
    (value : α) (hv : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
      (hx : Quot.mk _ (wrap s h) = x), k s h hx = value) :
    matchStorage x k hk = value := by
  induction x using Quot.ind with | _ a => ?_
  rcases a with ⟨data, h⟩ | ⟨data, h⟩ | ⟨data, h⟩ <;> exact hv _ _ _

/-- The well-definedness of `matchStorage` from a value that `k` computes on every storage. -/
theorem matchStorage_wd {α : Type u} {x : Quot (Storage.Equiv (n := n))}
    {k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) →
      Quot.mk _ (wrap s h) = x → α}
    {value : α} (hv : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n)
      (hx : Quot.mk _ (wrap s h) = x), k s h hx = value)
    {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hx : Quot.mk _ (wrap s h) = x)
    {ι' : Type} [IndexInteger ι'] (s' : Store ι') (h' : size s' = n) (hx' : Quot.mk _ (wrap s' h') = x) :
    k s h hx = k s' h' hx' :=
  (hv s h hx).trans (hv s' h' hx').symm

/-- Run `k` on the stored entries of `x`, at the entry type of its storage, if `n < USize.size`, and the
formula otherwise (the size rule of the module docstring). `k` receives the store `s`, its size, the size
rule `n < USize.size` and the link `hx` of `s` to `x`; `hk` says that it computes the formula on every
storage, so the result is the formula (`withStorage_eq`). One comparison and one match (`matchStorage`),
outside every loop. -/
@[inline] def withStorage {α : Type u} (x : Quot (Storage.Equiv (n := n))) (formula : Unit → α)
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) → n < USize.size →
      Quot.mk _ (wrap s h) = x → α)
    (hk : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hn : n < USize.size)
      (hx : Quot.mk _ (wrap s h) = x), k s h hn hx = formula ()) : α :=
  if hn : n < USize.size then
    matchStorage x (fun s h hx => k s h hn hx) (matchStorage_wd fun s h hx => hk s h hn hx)
  else
    formula ()

/-- `withStorage` is its formula. -/
theorem withStorage_eq {α : Type u} (x : Quot (Storage.Equiv (n := n))) (formula : Unit → α)
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → (h : size s = n) → n < USize.size →
      Quot.mk _ (wrap s h) = x → α)
    (hk : ∀ {ι : Type} [IndexInteger ι] (s : Store ι) (h : size s = n) (hn : n < USize.size)
      (hx : Quot.mk _ (wrap s h) = x), k s h hn hx = formula ()) :
    withStorage x formula k hk = formula () := by
  unfold withStorage
  split
  · exact matchStorage_eq _ _ (matchStorage_wd fun s h hx => hk s h _ hx) _ fun s h hx => hk s h _ hx
  · rfl

variable {ι : Type} [IndexInteger ι]

/-- Through the link `hx`, entry `i` of the wrapped store is entry `i` of `x`. -/
theorem get_wrap_eq_entry {x : Quot (Storage.Equiv (n := n))} {s : Store ι} {h : size s = n}
    (hx : Quot.mk _ (wrap s h) = x) (i : Fin n) : (wrap s h).get i = entry x i := by
  subst hx; rfl

/-- Through the link `hx`, reading position `k` of the store gives entry `k` of `x`. -/
theorem toNat_uget_eq_entry {x : Quot (Storage.Equiv (n := n))} {s : Store ι} {h : size s = n}
    (hx : Quot.mk _ (wrap s h) = x) (k : USize) (hk : k.toNat < size s) :
    toNat (uget s k hk) = entry x ⟨k.toNat, h ▸ hk⟩ := by
  subst hx h
  exact toNat_uget s k hk

/-- Through the link `hx`, every entry that the kernel reads from the store is below `bound` when the entries of
`x` are: the bound of an operation (`IndexArray.Bounded`, which is this hypothesis) is the bound of the reads. -/
theorem toNat_uget_lt_of_entry_lt {x : Quot (Storage.Equiv (n := n))} {s : Store ι} {h : size s = n}
    (hx : Quot.mk _ (wrap s h) = x) {bound : Nat} (hb : ∀ i : Fin n, entry x i < bound) (k : USize)
    (hk : k.toNat < size s) : toNat (uget s k hk) < bound := by
  rw [toNat_uget_eq_entry hx k hk]
  exact hb _

/-- Entry `i` of a wrapped store is the value of the entry read at the position `i.toUSize`, if the
size fits a `USize`. -/
theorem get_wrap_eq_toNat_uget (t : Store ι) {m : Nat} (h : size t = m) (hm : m < USize.size)
    (i : Fin m) :
    (wrap t h).get i = toNat (uget t i.1.toUSize
      (toNat_toUSize_lt_size t m i.1 (Nat.le_of_eq h.symm) hm i.2)) := by
  subst h
  rw [toNat_uget]
  congr 2
  exact Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans i.2 hm)).symm

/-- Entry `i` of a wrapped store is the value of the entry read at the position `i.toUSize`, if the
position fits a `USize` (the size need not: an output of `USize.size` entries in the logic). -/
theorem get_wrap_eq_toNat_uget_of_lt (t : Store ι) {m : Nat} (h : size t = m) (i : Fin m)
    (hi : i.1 < USize.size) :
    (wrap t h).get i = toNat (uget t i.1.toUSize (by rw [USize.toNat_toUSize_of_lt _ hi]; omega)) := by
  subst h
  rw [toNat_uget]
  congr 2
  exact Fin.ext (USize.toNat_toUSize_of_lt _ hi).symm

/-- Through the link `hx`, entry `i` of `x` is the value of the entry that the kernel reads at the position
`i.toUSize`, if `n` fits a `USize`. -/
theorem entry_eq_toNat_uget {x : Quot (Storage.Equiv (n := n))} {s : Store ι} {h : size s = n}
    (hx : Quot.mk _ (wrap s h) = x) (hn : n < USize.size) (i : Fin n) :
    entry x i = toNat (uget s i.1.toUSize (toNat_toUSize_lt_size s n i.1 (Nat.le_of_eq h.symm) hn i.2)) := by
  rw [← get_wrap_eq_entry hx]
  exact get_wrap_eq_toNat_uget s h hn i

end IndexArray.Internal

end NumLean
