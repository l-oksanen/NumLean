/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Mathlib.Data.Nat.Chain

/-!
# `IndexArray`: lemmas

The theorems about `IndexArray`, in the namespace `IndexArray.Lemmas` (`Lemmas.Bounded`, `Lemmas.Sorted` and
`Lemmas.OffsetsValid` below it). The definitions are in `Storage/IndexArray.lean`, which keeps the proof
obligations `Lemmas.ext`, `Lemmas.isBounded_eq_true_iff`, `Lemmas.isSorted_eq_true_iff` and
`Lemmas.isOffsetsValid_eq_true_iff`.

* Meaning of the loops: `foldl_eq_finFoldl`, `foldl_eq_foldl_toList`, `getElem_map`, `toList_map`,
  `findSorted_eq_some_spec`, `findSorted_eq_some_iff`, `findSorted_eq_none_iff`, `findSorted_getElem`.
* Checked forms: `ofFn?_eq_some`, `ofFn?_eq_none`, `map?_eq_some`, `map?_eq_none`.
* Entries: `getElem_ofFn`, `getElem_ofArray`, `getElem_set`, `getElem_push`, `getElem_append`,
  `getElem_extract`, and the lists `toList_set`, `toList_push`, `toList_append`, `toList_extract`,
  `toList_injective`.
* Foreign code: `getElem_ofBuffer`, `size_toBuffer`, `get_toBuffer`, `ofBuffer_toBuffer`, `toBuffer_ofBuffer`,
  `size_toBuffer64Wrapping`, `toNat_get_toBuffer64Wrapping`, `ofBuffer_toBuffer64Wrapping`, `getNat!_eq_getElem`.
* Predicates: `Bounded.mono`, `Bounded.set`, `Bounded.push`, `Bounded.append`, `Bounded.extract`,
  `Sorted.mono`, `Sorted.injective`, `Sorted.extract`, `sorted_iff_adjacent`, `OffsetsValid.le_of_le`.
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Lemmas

variable {n k : Nat}

theorem foldl_eq_finFoldl {β : Type} (f : β → Nat → β) (init : β) (x : IndexArray n) :
    x.foldl f init = Fin.foldl n (fun acc i => f acc x[i]) init := by
  with_unfolding_all exact Internal.foldl_eq f init x

@[simp] theorem getElem_map (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) (i : Fin n) : (x.map bound f h)[i] = f x[i] := by
  with_unfolding_all exact Internal.entry_map bound f x h i

/-- A position that is found is in the range and has the entry `v`, sorted or not. -/
theorem findSorted_eq_some_spec {x : IndexArray n} {start stop v : Nat} {k : Fin n}
    (h : x.findSorted start stop v = some k) : start ≤ k.1 ∧ k.1 < stop ∧ x[k] = v := by
  with_unfolding_all exact Internal.findSorted_eq_some_spec h

theorem findSorted_eq_some_iff {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop)
    (v : Nat) (k : Fin n) :
    x.findSorted start stop v = some k ↔ start ≤ k.1 ∧ k.1 < stop ∧ x[k] = v := by
  with_unfolding_all exact Internal.findSorted_eq_some_iff h v k

theorem findSorted_eq_none_iff {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop)
    (v : Nat) : x.findSorted start stop v = none ↔ ∀ k : Fin n, start ≤ k.1 → k.1 < stop → x[k] ≠ v := by
  with_unfolding_all exact Internal.findSorted_eq_none_iff h v

/-- On a sorted range the search finds the position of an entry. -/
theorem findSorted_getElem {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop)
    (k : Fin n) (hk1 : start ≤ k.1) (hk2 : k.1 < stop) : x.findSorted start stop x[k] = some k :=
  (findSorted_eq_some_iff h x[k] k).2 ⟨hk1, hk2, rfl⟩

/-- On a sorted range a value that is no entry there is not found. -/
theorem findSorted_eq_none_of_forall_ne {x : IndexArray n} {start stop : Nat}
    (h : x.Sorted start stop) (v : Nat) (hv : ∀ k : Fin n, start ≤ k.1 → k.1 < stop → x[k] ≠ v) :
    x.findSorted start stop v = none :=
  (findSorted_eq_none_iff h v).2 hv

@[simp] theorem getElem_ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) (i : Fin n) :
    (ofFn bound f h)[i] = f i :=
  Storage.get_ofFn n bound f h i

@[simp] theorem getElem_set_self (x : IndexArray n) (i : Fin n) (v : Nat) : (x.set i v)[i] = v := by
  induction x using Quot.ind with | _ a =>
    change (a.set i v).get i = v
    simp [Storage.get_set]

theorem getElem_set_of_ne (x : IndexArray n) (i j : Fin n) (v : Nat) (h : j ≠ i) :
    (x.set i v)[j] = x[j] := by
  induction x using Quot.ind with | _ a =>
    change (a.set i v).get j = a.get j
    simp [Storage.get_set, h]

theorem getElem_set (x : IndexArray n) (i j : Fin n) (v : Nat) :
    (x.set i v)[j] = if j = i then v else x[j] := by
  by_cases h : j = i
  · subst h; simp
  · simp [h, getElem_set_of_ne _ _ _ _ h]

@[simp] theorem getElem_ofArray (a : Array Nat) (i : Fin a.size) : (ofArray a)[i] = a[i] :=
  getElem_ofFn ..

@[simp] theorem length_toList (x : IndexArray n) : x.toList.length = n := by
  simp [toList]

@[simp] theorem getElem_toList (x : IndexArray n) (i : Nat) (hi : i < x.toList.length) :
    x.toList[i] = x[(⟨i, by simpa using hi⟩ : Fin n)] := by
  simp [toList]

theorem toList_ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) :
    (ofFn bound f h).toList = List.ofFn f := by
  simp [toList]

theorem toList_set (x : IndexArray n) (i : Fin n) (v : Nat) :
    (x.set i v).toList = x.toList.set i v := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [getElem_toList, List.getElem_set, getElem_set]
  simp [Fin.ext_iff, eq_comm]

theorem getElem_push (x : IndexArray n) (v : Nat) (i : Fin (n + 1)) :
    (x.push v)[i] = if h : i.1 < n then x[(⟨i.1, h⟩ : Fin n)] else v := by
  induction x using Quot.ind with | _ a =>
    exact Storage.get_push a v i

@[simp] theorem getElem_push_castSucc (x : IndexArray n) (v : Nat) (i : Fin n) :
    (x.push v)[Fin.castSucc i] = x[i] := by
  rw [getElem_push]; simp

@[simp] theorem getElem_push_last (x : IndexArray n) (v : Nat) : (x.push v)[Fin.last n] = v := by
  rw [getElem_push]; simp

theorem getElem_append (x : IndexArray n) (y : IndexArray k) (i : Fin (n + k)) :
    (x.append y)[i] =
      if h : i.1 < n then x[(⟨i.1, h⟩ : Fin n)]
      else y[(⟨i.1 - n, by have := i.2; omega⟩ : Fin k)] := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
    exact Storage.get_append a b i

@[simp] theorem getElem_append_castAdd (x : IndexArray n) (y : IndexArray k) (i : Fin n) :
    (x.append y)[Fin.castAdd k i] = x[i] := by
  rw [getElem_append]; simp

@[simp] theorem getElem_append_natAdd (x : IndexArray n) (y : IndexArray k) (j : Fin k) :
    (x.append y)[Fin.natAdd n j] = y[j] := by
  have h : ¬ (Fin.natAdd n j).1 < n := by simp
  rw [getElem_append]; simp only [h, ↓reduceDIte]; simp

/-- The entry `k` of the extracted range is the entry `start + k`. -/
theorem getElem_extract (x : IndexArray n) (start len : Nat) (h : start + len ≤ n) (k : Fin len) :
    (x.extract start len h)[k] = x[(⟨start + k.1, by omega⟩ : Fin n)] := by
  induction x using Quot.ind with | _ a =>
    exact Storage.get_extract a start len h k

theorem toList_extract (x : IndexArray n) (start len : Nat) (h : start + len ≤ n) :
    (x.extract start len h).toList = (x.toList.drop start).take len := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp [getElem_extract]

theorem toList_push (x : IndexArray n) (v : Nat) : (x.push v).toList = x.toList ++ [v] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [getElem_toList, getElem_push, List.getElem_append]
  by_cases hi : i < n
  · simp [hi]
  · have : i = n := by simp at h1; omega
    subst this; simp

theorem toList_append (x : IndexArray n) (y : IndexArray k) :
    (x.append y).toList = x.toList ++ y.toList := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [getElem_toList, getElem_append, List.getElem_append]
  simp [length_toList]

theorem toList_injective : Function.Injective (toList : IndexArray n → List Nat) := by
  intro x y h
  refine ext fun i => ?_
  have := congrArg (fun l => l[i.1]?) h
  simpa [toList] using this

/-- `v` is an entry of the list exactly when it is an entry of the array. -/
theorem mem_toList (x : IndexArray n) (v : Nat) : v ∈ x.toList ↔ ∃ k : Fin n, x[k] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, e⟩
    exact ⟨⟨j, by simpa using hj⟩, by simpa using e⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp, by simpa using hk⟩

theorem foldl_ofFn {β : Type} (f : β → Nat → β) (m : Nat) (g : Fin m → Nat) (init : β) :
    Fin.foldl m (fun acc i => f acc (g i)) init = (List.ofFn g).foldl f init := by
  induction m generalizing init with
  | zero => simp
  | succ m ih => simp [Fin.foldl_succ, List.ofFn_succ, ih]

theorem foldl_eq_foldl_toList {β : Type} (f : β → Nat → β) (init : β) (x : IndexArray n) :
    x.foldl f init = x.toList.foldl f init :=
  (foldl_eq_finFoldl f init x).trans (foldl_ofFn f n (fun i => x[i]) init)

theorem toList_map (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) : (x.map bound f h).toList = x.toList.map f := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem Bounded.mono {x : IndexArray n} {m m' : Nat} (h : x.Bounded m) (hm : m ≤ m') :
    x.Bounded m' :=
  fun i => Nat.lt_of_lt_of_le (h i) hm

theorem Sorted.mono {x : IndexArray n} {start stop start' stop' : Nat} (h : x.Sorted start stop)
    (h1 : start ≤ start') (h2 : stop' ≤ stop) : x.Sorted start' stop' :=
  fun i j hi hij hj => h i j (Nat.le_trans h1 hi) hij (Nat.lt_of_lt_of_le hj h2)

theorem Sorted.lt {x : IndexArray n} {start stop : Nat} (h : x.Sorted start stop) {i j : Fin n}
    (hi : start ≤ i.1) (hij : i < j) (hj : j.1 < stop) : x[i] < x[j] :=
  h i j hi hij hj

/-- A sorted array has distinct entries. -/
theorem Sorted.injective {x : IndexArray n} (h : x.Sorted 0 n) :
    Function.Injective fun i : Fin n => x[i] := by
  intro i j hij
  rcases Nat.lt_trichotomy i.1 j.1 with hl | he | hg
  · exact absurd hij (Nat.ne_of_lt (h i j (Nat.zero_le _) hl j.2))
  · exact Fin.ext he
  · exact absurd hij (Nat.ne_of_gt (h j i (Nat.zero_le _) hg i.2))

theorem bounded_ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) :
    (ofFn bound f h).Bounded bound :=
  fun i => by simpa using h i

theorem Bounded.set {x : IndexArray n} {m : Nat} (hx : x.Bounded m) (i : Fin n) {v : Nat}
    (hv : v < m) : (x.set i v).Bounded m := fun j => by
  rw [getElem_set]; split_ifs
  · exact hv
  · exact hx j

theorem Bounded.push {x : IndexArray n} {m : Nat} (hx : x.Bounded m) {v : Nat} (hv : v < m) :
    (x.push v).Bounded m := fun j => by
  rw [getElem_push]; split_ifs
  · exact hx _
  · exact hv

theorem Bounded.append {x : IndexArray n} {y : IndexArray k} {m : Nat} (hx : x.Bounded m)
    (hy : y.Bounded m) : (x.append y).Bounded m := fun j => by
  rw [getElem_append]; split_ifs
  · exact hx _
  · exact hy _

theorem Bounded.extract {x : IndexArray n} {m : Nat} (hx : x.Bounded m) (start len : Nat)
    (h : start + len ≤ n) : (x.extract start len h).Bounded m := fun k => by
  rw [getElem_extract]; exact hx _

/-- The extracted range of an array that is sorted on it is sorted. -/
theorem Sorted.extract {x : IndexArray n} {a b : Nat} (hx : x.Sorted a b) (start len : Nat)
    (h : start + len ≤ n) (ha : a ≤ start) (hb : start + len ≤ b) :
    (x.extract start len h).Sorted 0 len := fun i j _ hij _ => by
  rw [getElem_extract, getElem_extract]
  exact hx _ _ (by simp; omega) (by have := Fin.lt_def.mp hij; simp; omega) (by simp; omega)

/-- Strictly increasing on a range is strictly increasing between neighbours. -/
theorem sorted_iff_adjacent (x : IndexArray n) (start stop : Nat) :
    x.Sorted start stop ↔ ∀ (i : Nat) (h : i + 1 < min stop n), start ≤ i →
      x[i]'(by omega) < x[i + 1]'(by omega) := by
  constructor
  · intro h i hi hs
    have := h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ hs (by simp [Fin.lt_def]) (by show i + 1 < stop; omega)
    exact this
  · intro h i j hi hij hj
    have := Nat.rel_of_forall_rel_succ_of_Ico (· < ·) (f := fun k => if h : k < n then x[k] else 0)
      (a := i.1) (b := j.1) (fun k hk hkj => by
        have hkn : k + 1 < n := by have := j.2; omega
        simpa [hkn, show k < n by omega] using h k (by omega) (by omega)) hij
    have this' : x[i.1]'i.2 < x[j.1]'j.2 := by simpa [i.2, j.2] using this
    exact this'

/-- `ofFn?` is `some (ofFn bound f h)` when every entry is below `bound`. -/
theorem ofFn?_eq_some (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) :
    ofFn? bound f = some (ofFn bound f h) := by
  simp [ofFn?, h]

/-- `ofFn?` is `none` when some entry is not below `bound`. -/
theorem ofFn?_eq_none (bound : Nat) (f : Fin n → Nat) (h : ¬ ∀ i, f i < bound) :
    ofFn? bound f = none := by
  simp [ofFn?, h]

/-- `map?` is `some (map bound f x h)` when every `f x[i]` is below `bound`. -/
theorem map?_eq_some (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ∀ i : Fin n, f x[i] < bound) : map? bound f x = some (map bound f x h) := by
  simp [map?, h]

/-- `map?` is `none` when some `f x[i]` is not below `bound`. -/
theorem map?_eq_none (bound : Nat) (f : Nat → Nat) (x : IndexArray n)
    (h : ¬ ∀ i : Fin n, f x[i] < bound) : map? bound f x = none := by
  simp [map?, h]

/-! ### Foreign code -/

section Foreign

variable {W : Type} {nW : Nat} [ByteRepr W nW] [NeZero nW] [IndexWord W]

@[simp] theorem toNat_uint32 (x : UInt32) : IndexWord.toNat x = x.toNat := rfl

@[simp] theorem toNat_uint64 (x : UInt64) : IndexWord.toNat x = x.toNat := rfl

@[simp] theorem getElem_ofBuffer (b : Buffer W) (h : b.size = n) (i : Fin n) :
    (ofBuffer b h)[i] = IndexWord.toNat (b.get i (h ▸ i.2)) :=
  IndexWord.get_toStorage b h i

@[simp] theorem size_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) :
    (x.toBuffer W h).size = n := by
  induction x using Quot.ind with | _ a => exact IndexWord.size_ofStorage a

theorem get_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) (i : Fin n) :
    IndexWord.toNat ((x.toBuffer W h).get i (by simp)) = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  have hi : a.get i < IndexWord.bound W := h i
  change IndexWord.toNat ((IndexWord.ofStorage a : Buffer W).get i _) = a.get i
  rw [IndexWord.get_ofStorage a i]
  exact IndexWord.toNat_ofNat _ hi

@[simp] theorem size_toBuffer64Wrapping (x : IndexArray n) : x.toBuffer64Wrapping.size = n := by
  induction x using Quot.ind with | _ a => exact IndexWord.size_ofStorage a

/-- A word of `toBuffer64Wrapping` is the entry, where the entry is below `2 ^ 64`. -/
theorem toNat_get_toBuffer64Wrapping (x : IndexArray n) (i : Fin n) (h : x[i] < 2 ^ 64) :
    (x.toBuffer64Wrapping.get i (by simp)).toNat = x[i] := by
  induction x using Quot.ind with | _ a => ?_
  change ((IndexWord.ofStorage a : Buffer UInt64).get i _).toNat = a.get i
  rw [IndexWord.get_ofStorage a i]
  have : a.get i < 18446744073709551616 := h
  simp [IndexWord.ofNat, Nat.toUInt64, this]

/-- Wrapping the words of `toBuffer64Wrapping` gives the array back, where the entries are below `2 ^ 64`. -/
theorem ofBuffer_toBuffer64Wrapping (x : IndexArray n) (h : x.Bounded (2 ^ 64)) :
    ofBuffer x.toBuffer64Wrapping (size_toBuffer64Wrapping x) = x :=
  ext fun i => by simp [toNat_get_toBuffer64Wrapping x i (h i)]

theorem ofBuffer_toBuffer (x : IndexArray n) (h : x.Bounded (IndexWord.bound W)) :
    ofBuffer (x.toBuffer W h) (size_toBuffer x h) = x :=
  ext fun i => by rw [getElem_ofBuffer, get_toBuffer x h i]

theorem toBuffer_ofBuffer (b : Buffer W) (hb : b.size = n)
    (h : (ofBuffer b hb).Bounded (IndexWord.bound W)) : (ofBuffer b hb).toBuffer W h = b :=
  IndexWord.ofStorage_toStorage b hb

theorem getNat!_eq_getElem (b : Buffer UInt64) (h : b.size = n) (i : Fin n) :
    b.getNat! i = (ofBuffer b h)[i] := by
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (h ▸ i.2)]
  rfl

end Foreign

namespace OffsetsValid

/-- The first pointer is `0`. -/
theorem zero {nValues : Nat} {p : IndexArray k} (h : p.OffsetsValid nValues) :
    p[(⟨0, h.size_pos⟩ : Fin k)] = 0 :=
  h.getElem_zero

theorem le_nValues {nValues : Nat} {p : IndexArray k} (h : p.OffsetsValid nValues) (i : Fin k) :
    p[i] ≤ nValues :=
  h.getElem_le i

/-- Pointers are monotone. -/
theorem le_of_le {nValues : Nat} {p : IndexArray k} (h : p.OffsetsValid nValues) {i j : Fin k}
    (hij : i ≤ j) : p[i] ≤ p[j] := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by simp [Fin.le_def] at hij; omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.le_trans (ih (by omega) (by simp [Fin.le_def])) (h.getElem_le_getElem_succ (i + d) hj)

end OffsetsValid

end IndexArray.Lemmas

end NumLean
