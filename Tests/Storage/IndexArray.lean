/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse

@[expose] public section

/-! Compile-time tests of `IndexArray`. No `decide`: kernel reduction through `ByteArray` is slow. -/

namespace NumLean.Tests.IndexArray

example (i : Fin 3) :
    (IndexArray.ofFn 10 (fun j : Fin 3 => 2 * j.1 + 1) (by omega))[i] = 2 * i.1 + 1 := by
  simp

example (i : Fin 2) :
    (IndexArray.ofFn (2 ^ 40) (fun j : Fin 2 => 2 ^ 35 + j.1) (by omega))[i] = 2 ^ 35 + i.1 := by
  simp

example :
    (IndexArray.ofFn 10 (fun j : Fin 3 => 2 * j.1 + 1) (by omega)).toList = [1, 3, 5] := by
  simp [IndexArray.Lemmas.toList_ofFn, List.ofFn_succ]

example (i : Fin (#[4, 7, 1] : Array Nat).size) :
    (IndexArray.ofArray #[4, 7, 1])[i] = #[4, 7, 1][i] := by
  simp

-- the same entries in different storages are equal
example :
    IndexArray.ofFn 10 (fun j : Fin 3 => j.1) (by omega) =
      IndexArray.ofFn (2 ^ 40) (fun j : Fin 3 => j.1) (by omega) := by
  ext i
  simp

end NumLean.Tests.IndexArray

namespace NumLean.Tests.IndexArray

example (b : Buffer UInt32) (h : b.size = 3) (i : Fin 3) :
    (IndexArray.ofBuffer b h)[i] = (b.get i (by have := i.2; omega)).toNat := by
  simp

end NumLean.Tests.IndexArray

namespace NumLean.Tests.IndexArray

example (x : IndexArray 5) (h : x.Sorted 1 4) (k : Fin 5) (hk : x.findSorted 1 4 7 = some k) :
    1 ≤ k.1 ∧ k.1 < 4 ∧ x[k] = 7 :=
  (IndexArray.Lemmas.findSorted_eq_some_iff h 7 k).1 hk

example (x : IndexArray 5) (h : x.Sorted 0 5) (hn : x.findSorted 0 5 3 = none) (k : Fin 5) :
    x[k] ≠ 3 :=
  (IndexArray.Lemmas.findSorted_eq_none_iff h 3).1 hn k (Nat.zero_le _) k.2

example (x : IndexArray 5) (k : Fin 5) (hk : x.findSorted 2 9 7 = some k) : x[k] = 7 :=
  (IndexArray.Lemmas.findSorted_eq_some_spec hk).2.2

/-- The checked forms are the proof-taking forms when the bound holds, and `none` when it does not. -/
example : IndexArray.ofFn? (n := 3) 10 (fun j => 2 * j.1 + 1) =
    some (IndexArray.ofFn 10 (fun j : Fin 3 => 2 * j.1 + 1) (by omega)) :=
  IndexArray.Lemmas.ofFn?_eq_some _ _ _

example : IndexArray.ofFn? (n := 3) 4 (fun j => 2 * j.1 + 1) = none :=
  IndexArray.Lemmas.ofFn?_eq_none _ _ (fun h => by have := h 2; simp at this)

example (x : IndexArray 3) (h : ∀ i : Fin 3, x[i] + 1 < 10) :
    x.map? 10 (· + 1) = some (x.map 10 (· + 1) h) :=
  IndexArray.Lemmas.map?_eq_some _ _ _ h

example (x : IndexArray 3) (h : ¬ ∀ i : Fin 3, x[i] + 1 < 10) : x.map? 10 (· + 1) = none :=
  IndexArray.Lemmas.map?_eq_none _ _ _ h

end NumLean.Tests.IndexArray

namespace NumLean.Tests.IndexArray

open IndexArray.Internal IndexInteger in
/-- A kernel obligation that needs an invariant of `x`: through the link `hx` of `withStorage`, a bound
on the entries of `x` is a bound on the entries of the wrapped store. -/
example {n m : Nat} (x : IndexArray n) (hb : x.Bounded m) {ι : Type} [IndexInteger ι] (s : Store ι)
    (h : size s = n) (_hn : n < USize.size) (hx : Quot.mk _ (wrap s h) = x) :
    ∀ i, (wrap s h).get i < m := fun i => by
  rw [get_wrap_eq_entry hx]
  exact hb i

end NumLean.Tests.IndexArray
