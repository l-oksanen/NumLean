/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.KernelsSpec

/-!
# The operations of `IndexArray` on its storage

`foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid` and `findSorted`, each one `withStorage` call: the size
rule, one match on the storage, then the kernel (`Kernels.lean`), with the cold formula (`Formula.lean`) as the
other branch and the equation of the kernel (`KernelsSpec.lean`) as the obligation. The characterizing theorems
(`foldl_eq`, `entry_map`, `isBounded_eq_true_iff`, `isSorted_eq_true_iff`, `isOffsetsValid_eq_true_iff`,
`findSorted_eq` and the theorems of the search) are the ones that `IndexArray` and its lemma file restate. The
template of an operation is in `Storage/Internal/IndexArray/WithStorage.lean`.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger

variable {n : Nat}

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

/-- Every entry of `x` is below `m`: the size rule, one match on the storage, then the kernel.
`IndexArray.isBounded` is this definition. -/
@[inline] def isBounded (x : Quot (Storage.Equiv (n := n))) (m : Nat) : Bool :=
  withStorage x (fun _ => boundedFormula x m) (fun s _ _ _ => boundedKernel s m)
    (fun s h hn hx => boundedKernel_eq x s h hn hx m)

theorem isBounded_eq_true_iff (x : Quot (Storage.Equiv (n := n))) (m : Nat) :
    isBounded x m = true ↔ ∀ i : Fin n, entry x i < m := by
  rw [isBounded, withStorage_eq, boundedFormula]
  exact Nat.all_eq_true_iff_forall_fin (fun i : Fin n => entry x i < m)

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
