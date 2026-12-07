/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexInteger
public import NumLean.Storage.Internal.IndexArray.Adjacent

/-!
# The loops of `IndexInteger`, in `Nat` positions

What `foldRange`, `allAdjacent` and `map` of `IndexInteger.lean` compute, from the laws of
the class (`toNat_toUSize`, `uget_ofUFn`): the position of an entry is the `Nat` `k`, its reading is
`uget s k.toUSize`, and a loop over `start...stop` visits `start.toNat, …, stop.toNat - 1` in order.
The kernel proofs of `Storage/Internal/IndexArray/` use only these statements.

* `foldRange_eq_foldl`, `foldRange_full_eq_foldl`: the fold, over a range and over a whole store;
* `allAdjacent_eq_true_iff`: the early-exit test, as the `∀` it decides;
* `uget_map`: reading the mapped store;
* `toNat_uget_uint64`: reading a `UInt64` store is reading the `Buffer`;
* `toNat_cast_of_lt`: `cast` into another store type keeps the value of an entry below a bound that it
  represents;
* `toNat_ofNat_uint64`, `toNat_ofNat_nat`, `toNat_ofNatUSize_uint32`, `toNat_ofNatUSize_uint64`,
  `toNat_ofNatUSize_uint64_of_le`, `toNat_ofNatUSize_nat`: the exactness of `ofNat` and `ofNatUSize` at each entry type;
* `toNat_usize`, `toNat_usize_le`: the size of a store as a `USize`; `size_map`: the size of a mapped store;
* `uget_congr`: reading at equal positions;
* `toNat_toUSize_lt_size`, `toNat_toUSize_lt_size_of_lt`: the position `k.toUSize` of a position below a
  range of the store is a position of the store;
* `toNat_uget_push_lt`, `toNat_uget_push_size`: reading a pushed store, in values;
* `size_pushAt`: the size after `pushAt` (which is `push`, `pushAt_eq`);
* `length_toList`, `get_wrap_eq_getElem_toList`, `toList_uset`: the values of a store as a list, of a wrapped store, and of a
  store written in place;
* `toList_emptyWithCapacity`, `toList_push`, `toList_pushAt`, `toList_foldl_push`, `toList_foldl_ite_push`,
  `toList_foldl_ite_push_of_eq`: the values of a store built by pushing in a loop.
-/

@[expose] public section

namespace NumLean

namespace IndexInteger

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

/-- The size of a store as a `USize` is at most the size. -/
theorem toNat_usize_le (s : Store ι) : (usize s).toNat ≤ size s := by
  simp only [usize, Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_le _ _

@[simp] theorem size_map {κ : Type} [IndexInteger κ] (s : Store ι) (f : ι → κ) :
    size (map s f) = size s :=
  size_ofUFn _ _

/-- A fold over two lists whose elements have the same positions is the same fold. -/
private theorem foldl_eq_of_map_eq {α β γ : Type _} (φ : α → Nat) (ψ : β → Nat) (xs : List α)
    (ys : List β) (h : xs.map φ = ys.map ψ) (F : γ → α → γ) (G : γ → β → γ)
    (hFG : ∀ c a b, φ a = ψ b → F c a = G c b) (init : γ) :
    xs.foldl F init = ys.foldl G init := by
  induction xs generalizing ys init with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.foldl_cons]
      rw [hFG init x y h.1]
      exact ih ys h.2 _

theorem toNat_usize (s : Store ι) (h : size s < USize.size) : (usize s).toNat = size s :=
  USize.toNat_toUSize_of_lt _ h

/-- The `USize` of a position below `stop` is a position of `s`. -/
theorem toNat_toUSize_lt_size (s : Store ι) (stop k : Nat) (hstop : stop ≤ size s)
    (hsize : stop < USize.size) (hk : k < stop) : k.toUSize.toNat < size s :=
  Internal.toNat_toUSize_lt_size s stop k hstop hsize hk

/-- The position `j.toUSize` of a position `j < n` of a range `n ≤ size s` is a position of the store. -/
theorem toNat_toUSize_lt_size_of_lt {s : Store ι} {n : USize} (hn : n.toNat ≤ size s) {j : Nat}
    (hj : j < n.toNat) : j.toUSize.toNat < size s :=
  toNat_toUSize_lt_size s n.toNat j hn n.toNat_lt_size hj

/-- Reading two equal positions gives the same entry. -/
theorem uget_congr (s : Store ι) {a b : USize} (h : a = b) (ha : a.toNat < size s)
    (hb : b.toNat < size s) : uget s a ha = uget s b hb :=
  Internal.uget_congr s h ha hb

/-- The position of `k ∈ List.range' start (stop - start)` is below `stop`. -/
theorem lt_of_mem_range' {start stop k : Nat}
    (hk : k ∈ List.range' start (stop - start)) : k < stop := by
  rw [List.mem_range'_1] at hk
  omega

/-- The fold `foldRange s start stop h init f` visits the positions `start.toNat, …, stop.toNat - 1`
in order, reading each entry once: entry `k` is `uget s k.toUSize`. -/
theorem foldRange_eq_foldl {β : Type _} (s : Store ι) (start stop : USize)
    (h : stop.toNat ≤ size s) (init : β) (f : β → ι → β) :
    foldRange s start stop h init f =
      (List.range' start.toNat (stop.toNat - start.toNat)).attach.foldl
        (fun acc k => f acc (uget s k.1.toUSize
          (toNat_toUSize_lt_size s stop.toNat k.1 h stop.toNat_lt_size
            (lt_of_mem_range' k.2)))) init := by
  unfold foldRange
  change foldRcoNativeLoop (start...stop) stop rfl start (RcoNativeStep.le_refl start) init _ = _
  rw [foldRcoNativeLoop_eq_foldl]
  refine foldl_eq_of_map_eq (fun a => a.1.toNat) (fun k => k.1) _ _ ?_ _ _ ?_ init
  · rw [rcoNativeEntriesFrom_usize_map_toNat]
    exact (List.attach_map_subtype_val _).symm
  · rintro c ⟨a, ha⟩ ⟨k, hk⟩ hak
    simp only at hak
    have : k.toUSize = a := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans (lt_of_mem_range' hk)
        stop.toNat_lt_size), hak]
    subst this
    rfl

/-- On a whole store (`size s < USize.size`), `foldRange s 0 (usize s) _ init f` is the left fold of `f`
over the entries `uget s k.toUSize`, `k < size s`, in order. -/
theorem foldRange_full_eq_foldl {β : Type _} (s : Store ι) (hs : size s < USize.size)
    (h : (usize s).toNat ≤ size s) (init : β) (f : β → ι → β) :
    foldRange s 0 (usize s) h init f =
      (List.finRange (size s)).foldl
        (fun acc k => f acc (uget s k.1.toUSize
          (toNat_toUSize_lt_size s (size s) k.1 (Nat.le_refl _) hs k.2))) init := by
  unfold foldRange
  change foldRcoNativeLoop (0...usize s) (usize s) rfl 0 (RcoNativeStep.le_refl 0) init _ = _
  rw [foldRcoNativeLoop_eq_foldl]
  refine foldl_eq_of_map_eq (fun a => a.1.toNat) (fun k => k.1) _ _ ?_ _ _ ?_ init
  · rw [rcoNativeEntriesFrom_usize_map_toNat, List.map_coe_finRange_eq_range, toNat_usize s hs]
    simp [List.range_eq_range']
  · rintro c ⟨a, ha⟩ k hak
    simp only at hak
    have : k.1.toUSize = a := by
      apply USize.toNat_inj.mp
      rw [USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hs), hak]
    subst this
    rfl

/-- `allAdjacent.loop` from the position `k` on, `prev` being the entry before `k`: `p prev s[k]` holds
if `k < stop`, and `p` holds for every pair of positions `j`, `j'` with `j' = j + 1`, `k ≤ j` and
`j' < stop`. -/
theorem allAdjacent.loop_eq_true_iff (s : Store ι) (stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) (prev : ι) (k : USize) :
    allAdjacent.loop s stop h p prev k = true ↔
      (∀ hk : k.toNat < stop.toNat, p prev (uget s k (Nat.lt_of_lt_of_le hk h)) = true) ∧
      ∀ (j j' : USize) (hj : j.toNat < size s) (hj' : j'.toNat < size s), k.toNat ≤ j.toNat →
        j'.toNat = j.toNat + 1 → j'.toNat < stop.toNat → p (uget s j hj) (uget s j' hj') = true :=
  Internal.allAdjacent_loop_eq_true_iff s stop h p prev k

/-- `p s[j] s[j + 1]` holds for every pair of positions `start.toNat ≤ j`, `j + 1 < stop.toNat`:
what `allAdjacent` decides. -/
theorem allAdjacent_eq_true_iff (s : Store ι) (start stop : USize) (h : stop.toNat ≤ size s)
    (p : ι → ι → Bool) :
    allAdjacent s start stop h p = true ↔
      ∀ (j : Nat) (hj : j + 1 < stop.toNat), start.toNat ≤ j →
        p (uget s j.toUSize (toNat_toUSize_lt_size s stop.toNat j h stop.toNat_lt_size
              (Nat.lt_of_succ_lt hj)))
          (uget s (j + 1).toUSize (toNat_toUSize_lt_size s stop.toNat (j + 1) h
              stop.toNat_lt_size hj)) = true :=
  Internal.allAdjacent_eq_true_iff s start stop h p

/-- On a whole store (`size s < USize.size`), `allAdjacent s 0 (usize s) _ p` decides `p s[j] s[j + 1]` for
every `j + 1 < size s`. -/
theorem allAdjacent_full_eq_true_iff (s : Store ι) (hs : size s < USize.size)
    (h : (usize s).toNat ≤ size s) (p : ι → ι → Bool) :
    allAdjacent s 0 (usize s) h p = true ↔
      ∀ (j : Nat) (hj : j + 1 < size s),
        p (uget s j.toUSize (toNat_toUSize_lt_size s (size s) j (Nat.le_refl _) hs
              (Nat.lt_of_succ_lt hj)))
          (uget s (j + 1).toUSize (toNat_toUSize_lt_size s (size s) (j + 1) (Nat.le_refl _) hs hj))
            = true := by
  rw [allAdjacent_eq_true_iff]
  constructor
  · intro hall j hj
    exact hall j (by rw [toNat_usize s hs]; exact hj) (Nat.zero_le _)
  · intro hall j hj _
    exact hall j (by rwa [toNat_usize s hs] at hj)

/-- Entry `k` of `map s f` is `f` of entry `k` of `s`. -/
theorem uget_map {κ : Type} [IndexInteger κ] (s : Store ι) (f : ι → κ) (k : USize)
    (hk : k.toNat < size s) :
    uget (map s f) k (by rw [size_map]; exact hk) = f (uget s k hk) :=
  uget_ofUFn (size s) (fun k hk => f (uget s k hk)) k hk

/-- An entry of a `UInt64` store read with `uget` is the `Buffer` entry. -/
theorem toNat_uget_uint64 (b : Buffer UInt64) (k : USize) (hk : k.toNat < size (ι := UInt64) b) :
    toNat (uget (ι := UInt64) b k hk) = (b.get k.toNat hk).toNat := by
  show (b.uget k hk).toNat = _
  rw [Buffer.Lemmas.uget_eq_get]

/-- `pushAt` appends one entry. -/
@[simp] theorem size_pushAt (s : Store ι) (k : USize) (hk : k.toNat = size s) (x : ι) :
    size (pushAt s k hk x) = size s + 1 := by
  rw [pushAt_eq, size_push]

/-- An old position of `push s x` reads the old entry. -/
theorem toNat_uget_push_lt (s : Store ι) (x : ι) (k : USize) (hk : k.toNat < size (push s x))
    (h : k.toNat < size s) : toNat (uget (push s x) k hk) = toNat (uget s k h) := by
  simp only [uget_push, h, ↓reduceDIte]

/-- The new last position of `push s x` reads `x`. -/
theorem toNat_uget_push_size (s : Store ι) (x : ι) (k : USize) (hk : k.toNat < size (push s x))
    (h : k.toNat = size s) : toNat (uget (push s x) k hk) = toNat x := by
  simp only [uget_push, show ¬ k.toNat < size s by omega, ↓reduceDIte]

/-- `cast` into `κ` keeps the value of an entry below `nI`, when `κ` represents the values below `nI`
(through `ofNatUSize`, as `cast` converts). -/
theorem toNat_cast_of_lt {κ : Type} [IndexInteger κ] {nI : Nat}
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (x : ι) (hx : toNat x < nI) :
    toNat (IndexInteger.cast x : κ) = toNat x := by
  unfold IndexInteger.cast
  rw [toUSize_eq]
  exact hκ _ hx

/-! ### The entries of a store as a list -/

/-- The entries of a store as values, in order: the one view that the specifications of the kernels that push
onto a store speak of (`toList_push`, `toList_foldl_ite_push`). -/
def toList (s : Store ι) : List Nat :=
  List.ofFn fun i : Fin (size s) => (wrap (n := size s) s rfl).get i

@[simp] theorem length_toList (s : Store ι) : (toList s).length = size s :=
  List.length_ofFn

/-- Entry `i` of `toList s` is the entry `i` of the `IndexArray` storage that wraps `s`. -/
theorem getElem_toList_wrap (s : Store ι) (i : Nat) (hi : i < (toList s).length) :
    (toList s)[i] = (wrap (n := size s) s rfl).get ⟨i, by simpa using hi⟩ := by
  simp [toList]

/-- Entry `k` of `toList s`, at a `USize` position, is the value of the entry read with `uget`. -/
theorem getElem_toList (s : Store ι) (k : USize) (hk : k.toNat < size s) :
    (toList s)[k.toNat]'(by simpa using hk) = toNat (uget s k hk) := by
  rw [getElem_toList_wrap, toNat_uget]

/-- Entry `i` of a wrapped store is entry `i` of the list of its values. -/
theorem get_wrap_eq_getElem_toList (s : Store ι) {m : Nat} (h : size s = m) (i : Fin m) :
    (wrap s h).get i = (toList s)[i.1]'(by rw [length_toList, h]; exact i.2) := by
  subst h
  rw [getElem_toList_wrap]

/-- Writing `x` at the position `k` sets entry `k` of the values to the value of `x`, if the size of the store
fits a `USize` (`uget_uset` reads at `USize` positions). -/
theorem toList_uset (s : Store ι) (k : USize) (hk : k.toNat < size s) (x : ι) (hs : size s < USize.size) :
    toList (uset s k hk x) = (toList s).set k.toNat (toNat x) := by
  apply List.ext_getElem
  · simp [size_uset]
  · intro i h1 h2
    have hi : i < size s := by simpa using h2
    have hiu : i.toUSize.toNat = i := USize.toNat_toUSize_of_lt _ (by omega)
    have e1 := getElem_toList (uset s k hk x) i.toUSize (by rw [size_uset, hiu]; exact hi)
    have e2 := getElem_toList s i.toUSize (by rw [hiu]; exact hi)
    simp only [hiu] at e1 e2
    rw [e1, uget_uset, List.getElem_set]
    by_cases h : i.toUSize = k
    · have : k.toNat = i := by rw [← h, hiu]
      simp [h, this]
    · have : k.toNat ≠ i := fun e => h (USize.toNat_inj.mp (by rw [hiu, e]))
      simp only [h, this, ite_false]
      exact e2.symm

/-- An empty store has no entries. -/
@[simp] theorem toList_emptyWithCapacity (c : Nat) : toList (emptyWithCapacity (ι := ι) c) = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_toList, size_emptyWithCapacity])

/-- Pushing `x` appends its value. No bound on the size of the store. -/
theorem toList_push (s : Store ι) (x : ι) : toList (push s x) = toList s ++ [toNat x] := by
  apply List.ext_getElem
  · simp [size_push]
  · intro i h1 h2
    rw [getElem_toList_wrap, get_wrap_push]
    by_cases h : i < size s
    · simp only [h, ↓reduceDIte]
      rw [List.getElem_append_left (by simpa using h), getElem_toList_wrap]
    · simp only [h, ↓reduceDIte]
      have hlen : i = (toList s).length := by
        have : i < size s + 1 := by simpa [size_push] using h1
        rw [length_toList]; omega
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-- `pushAt` appends the value of `x`, as `push`. -/
theorem toList_pushAt (s : Store ι) (k : USize) (hk : k.toNat = size s) (x : ι) :
    toList (pushAt s k hk x) = toList s ++ [toNat x] := by
  rw [pushAt_eq, toList_push]

/-- **Pushes at the counted steps.** The fold that pushes `y t` onto a store at the steps `t` with `Q t` appends
the values of the pushed entries, for the steps in order. -/
theorem toList_foldl_ite_push {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (y : Fin n → ι)
    (b : Store ι) :
    toList (Fin.foldl n (fun (s : Store ι) t => if Q t then push s (y t) else s) b) =
      toList b ++ ((List.finRange n).filter fun t => decide (Q t)).map fun t => toNat (y t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : ((List.finRange (n + 1)).filter fun t => decide (Q t)) =
        ((List.finRange n).filter fun t => decide (Q t.castSucc)).map Fin.castSucc ++
          if Q (Fin.last n) then [Fin.last n] else [] := by
      rw [List.finRange_succ_last, List.filter_append, List.filter_map]
      by_cases h : Q (Fin.last n) <;> simp [h, Function.comp_def]
    rw [hf, Fin.foldl_succ_last]
    have h2 := ih (fun t => Q t.castSucc) (fun t => y t.castSucc)
    by_cases h : Q (Fin.last n)
    · simp only [h, ↓reduceIte, toList_push, h2, List.map_append, List.map_map, List.map_cons,
        List.map_nil, List.append_assoc, Function.comp_def]
    · simp only [h, ↓reduceIte, h2, List.map_map, List.append_nil, Function.comp_def]

/-- `toList_foldl_ite_push` with every step pushing: the values of the pushed entries, in order. -/
theorem toList_foldl_push {n : Nat} (y : Fin n → ι) (b : Store ι) :
    toList (Fin.foldl n (fun (s : Store ι) t => push s (y t)) b) =
      toList b ++ (List.finRange n).map fun t => toNat (y t) := by
  have := toList_foldl_ite_push (fun _ : Fin n => True) y b
  simpa using this

/-- `toList_foldl_ite_push` with the appended list named, so that the fold is found from the goal. -/
theorem toList_foldl_ite_push_of_eq {n : Nat} (Q : Fin n → Prop) [DecidablePred Q] (y : Fin n → ι)
    (b : Store ι) (K : List Nat)
    (hK : (((List.finRange n).filter fun t => decide (Q t)).map fun t => toNat (y t)) = K) :
    toList (Fin.foldl n (fun (s : Store ι) t => if Q t then push s (y t) else s) b) = toList b ++ K := by
  rw [toList_foldl_ite_push, hK]

end IndexInteger

end NumLean
