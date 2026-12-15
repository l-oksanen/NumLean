/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Mathlib.Data.UInt

/-!
# Loops over the entries of a vector with a machine-word index

The Lean loops of the element-wise maps and of their reductions (`Kernel/Map.lean`), each equal to a `Fin.foldl`:

* `Tensor.ugetEntry x i`, `Tensor.usetEntry x i v`: the entry at a `USize` index, with no `Nat` arithmetic;
* `Tensor.updateLoop g x`: every entry `x[i]` replaced by `g i x[i]`, in place when nothing else holds `x`
  (`Lemmas.getElem_updateLoop`);
* `Tensor.foldLoop op a x`, `Tensor.foldTailLoop op a x`: the left fold of `op` over the entries, and over the entries after
  the first one (`Lemmas.foldLoop_eq`, `Lemmas.foldTailLoop_eq`).

A loop over `Fin n` costs two to four times as much per entry of a short body: its index is a tagged `Nat`, tested and
converted at every step. The branches for a storage that does not fit the machine word, and for entries without components,
are constant in compiled code (`fitsWord`).
-/

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {Ks : Type} {K : Type} {nX n : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

omit [HasDefaultFlatRepr X Ks] in
/-- The machine-word offset of entry `i`. -/
theorem Lemmas.toNat_uoffset {i : USize} (hi : i.toNat < n) (hf : n * nX < USize.size) :
    (i * HasFlatRepr.nXUSize X Ks).toNat = i.toNat * nX := by
  have h1 : i.toNat * nX < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right nX (Nat.le_of_lt hi)) hf
  rw [HasFlatRepr.nXUSize_eq, Nat.toUSize_eq, USize.toNat_mul, USize.toNat_ofNat', Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1)

/-- The entry at the machine-word index `i`. -/
@[inline] def ugetEntry (x : Tensor X (Fin n)) (i : USize) (hi : i.toNat < n) (hf : n * nX < USize.size) : X :=
  HasFlatRepr.uget x.data (i * HasFlatRepr.nXUSize X Ks) (by
    rw [Lemmas.toNat_uoffset hi hf]; exact Lemmas.offset_add_width_le_size x (⟨i.toNat, hi⟩ : Fin n))

/-- The tensor with the entry at the machine-word index `i` replaced. -/
@[inline] def usetEntry (x : Tensor X (Fin n)) (i : USize) (v : X) (hi : i.toNat < n) (hf : n * nX < USize.size) :
    Tensor X (Fin n) :=
  { data := HasFlatRepr.uset x.data (i * HasFlatRepr.nXUSize X Ks) v (by
      rw [Lemmas.toNat_uoffset hi hf]; exact Lemmas.offset_add_width_le_size x (⟨i.toNat, hi⟩ : Fin n))
    size_data := by rw [HasFlatRepr.uset_eq, HasFlatRepr.size_set]; exact x.size_data }

theorem Lemmas.ugetEntry_eq (x : Tensor X (Fin n)) (i : USize) (hi : i.toNat < n) (hf : n * nX < USize.size) :
    ugetEntry x i hi hf = x[(⟨i.toNat, hi⟩ : Fin n)] := by
  unfold ugetEntry
  rw [HasFlatRepr.uget_eq]
  simp only [Lemmas.toNat_uoffset hi hf]
  rfl

theorem Lemmas.usetEntry_eq (x : Tensor X (Fin n)) (i : USize) (v : X) (hi : i.toNat < n) (hf : n * nX < USize.size) :
    usetEntry x i v hi hf = x.set (⟨i.toNat, hi⟩ : Fin n) v := by
  unfold usetEntry Tensor.set
  simp only [HasFlatRepr.uset_eq, Lemmas.toNat_uoffset hi hf]
  rfl

/-- The length of a vector whose storage fits the machine word, as a machine word. -/
theorem Lemmas.toNat_length (x : Tensor X (Fin n)) (h0 : ¬ nX = 0) (h : fitsWord x.data = true) :
    n.toUSize.toNat = n ∧ n * nX < USize.size := by
  have h := lt_usize_size_half_of_fitsWord h
  rw [x.size_data] at h
  have h1 : n ≤ n * nX := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h0)
  refine ⟨?_, by omega⟩
  rw [Nat.toUSize_eq, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at h; omega)

private theorem Lemmas.getElem_set (y : Tensor X (Fin n)) (i j : Fin n) (v : X) :
    (y.set i v)[j] = if i = j then v else y[j] := by
  split
  · rename_i h; subst h; exact Tensor.Lemmas.getElem_set_eq y i v trivial
  · rename_i h; exact Tensor.Lemmas.getElem_set_ne y i j v trivial trivial h

/-! ### The update -/

/-- The steps `i, i + 1, …` of `updateLoop`. -/
@[specialize] def updateLoop.go (hf : n * nX < USize.size) (g : (i : USize) → i.toNat < n → X → X) (N : USize)
    (hN : N.toNat = n) (i : USize) (x : Tensor X (Fin n)) : Tensor X (Fin n) :=
  if h : i < N then
    have hi : i.toNat < n := hN ▸ USize.lt_iff_toNat_lt.mp h
    updateLoop.go hf g N hN (i + 1) (usetEntry x i (g i hi (ugetEntry x i hi hf)) hi hf)
  else x
termination_by n - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt h; omega

private theorem Lemmas.getElem_updateLoop_go (hf : n * nX < USize.size) (g : (i : USize) → i.toNat < n → X → X) (N : USize)
    (hN : N.toNat = n) (g' : Fin n → X → X) (hg : ∀ i hi, g i hi = g' ⟨i.toNat, hi⟩) (i : USize) (x : Tensor X (Fin n))
    (j : Fin n) : (updateLoop.go hf g N hN i x)[j] = if i.toNat ≤ j.val then g' j x[j] else x[j] := by
  fun_induction updateLoop.go hf g N hN i x with
  | case1 i x h hi ih =>
    rw [ih, USize.toNat_add_one_of_lt h, Lemmas.usetEntry_eq, Lemmas.ugetEntry_eq, hg, Lemmas.getElem_set]
    by_cases hj : (⟨i.toNat, hi⟩ : Fin n) = j
    · subst hj; simp
    · have hne : i.toNat ≠ j.val := fun h => hj (Fin.ext h)
      simp only [hj, ite_false, show (i.toNat + 1 ≤ j.val) ↔ (i.toNat ≤ j.val) by omega]
  | case2 i x h =>
    have : n ≤ i.toNat := by rw [← hN]; exact Nat.le_of_not_lt fun h' => h (USize.lt_iff_toNat_lt.mpr h')
    have := j.isLt
    rw [ite_eq_right (by omega)]

/-- The entries of the first `m` steps of the loop over `Fin n`. -/
private theorem Lemmas.getElem_updateSteps (g : Fin n → X → X) (x : Tensor X (Fin n)) :
    ∀ (m : Nat) (hm : m ≤ n) (j : Fin n),
      (Fin.foldl m (fun (y : Tensor X (Fin n)) i => y.set (i.castLE hm) (g (i.castLE hm) y[i.castLE hm])) x)[j]
        = if j.val < m then g j x[j] else x[j]
  | 0, _, j => by simp
  | m + 1, hm, j => by
    have ih := Lemmas.getElem_updateSteps g x m (Nat.le_of_succ_le hm)
    rw [Fin.foldl_succ_last, Lemmas.getElem_set]
    have hl : (Fin.last m).castLE hm = (⟨m, hm⟩ : Fin n) := rfl
    have hc : ∀ i : Fin m, i.castSucc.castLE hm = i.castLE (Nat.le_of_succ_le hm) := fun _ => rfl
    simp only [hl, hc]
    rw [ih, ih]
    by_cases hj : j.val = m
    · have : (⟨m, hm⟩ : Fin n) = j := Fin.ext hj.symm
      subst this
      simp
    · have h1 : (⟨m, hm⟩ : Fin n) ≠ j := fun h => hj (by rw [← h])
      have h2 : (j.val < m + 1) ↔ (j.val < m) := by omega
      simp only [h1, ite_false, h2]

/-- **Every entry `x[i]` replaced by `g' i x[i]`**, in order, in place when nothing else holds `x`. `g` is `g'` at a
machine-word index, which the loop calls; it may read other vectors of the same length by `Tensor.ugetEntry`. -/
@[inline] def updateLoop (g' : Fin n → X → X) (g : n * nX < USize.size → (i : USize) → i.toNat < n → X → X)
    (_hg : ∀ hf i hi, g hf i hi = g' ⟨i.toNat, hi⟩) (x : Tensor X (Fin n)) : Tensor X (Fin n) :=
  if h0 : nX = 0 then Fin.foldl n (fun y i => y.set i (g' i y[i])) x
  else if h : fitsWord x.data then
    updateLoop.go (Lemmas.toNat_length x h0 h).2 (g (Lemmas.toNat_length x h0 h).2) n.toUSize
      (Lemmas.toNat_length x h0 h).1 0 x
  else Fin.foldl n (fun y i => y.set i (g' i y[i])) x

/-- An entry of `updateLoop`. -/
@[simp] theorem Lemmas.getElem_updateLoop (g' : Fin n → X → X)
    (g : n * nX < USize.size → (i : USize) → i.toNat < n → X → X) (hg : ∀ hf i hi, g hf i hi = g' ⟨i.toNat, hi⟩)
    (x : Tensor X (Fin n)) (j : Fin n) : (updateLoop g' g hg x)[j] = g' j x[j] := by
  have hs := Lemmas.getElem_updateSteps g' x n (Nat.le_refl n) j
  rw [ite_eq_left j.isLt] at hs
  unfold updateLoop
  split
  · exact hs
  split
  · rename_i h0 h
    rw [Lemmas.getElem_updateLoop_go _ _ _ _ g' (hg _), ite_eq_left (by simp)]
  · exact hs

/-! ### The folds -/

section Fold

variable {A : Type w}

/-- The steps `i, i + 1, …` of `foldLoop`. -/
@[specialize] def foldLoop.go (op : A → X → A) (x : Tensor X (Fin n)) (hf : n * nX < USize.size) (N : USize)
    (hN : N.toNat = n) (i : USize) (a : A) : A :=
  if h : i < N then
    foldLoop.go op x hf N hN (i + 1) (op a (ugetEntry x i (hN ▸ USize.lt_iff_toNat_lt.mp h) hf))
  else a
termination_by n - i.toNat
decreasing_by have := USize.toNat_add_one_of_lt h; have := USize.lt_iff_toNat_lt.mp h; omega

/-- The steps from `i` are the fold over the `k` entries that are left. -/
private theorem Lemmas.foldLoop_go_eq (op : A → X → A) (x : Tensor X (Fin n)) (hf : n * nX < USize.size) (N : USize)
    (hN : N.toNat = n) : ∀ (k : Nat) (i : USize) (a : A) (hk : i.toNat + k = n),
      foldLoop.go op x hf N hN i a = Fin.foldl k (fun a j => op a x[(⟨i.toNat + j.val, by omega⟩ : Fin n)]) a
  | 0, i, a, hk => by
    unfold foldLoop.go
    rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega), Fin.foldl_zero]
  | k + 1, i, a, hk => by
    have h : i < N := USize.lt_iff_toNat_lt.mpr (by omega)
    have h1 := USize.toNat_add_one_of_lt h
    unfold foldLoop.go
    rw [dite_eq_left h, Lemmas.foldLoop_go_eq op x hf N hN k (i + 1) _ (by omega), Fin.foldl_succ, Lemmas.ugetEntry_eq]
    congr 1
    funext a j
    congr 2
    exact Fin.ext (by simp only [h1, Fin.val_succ]; omega)

/-- **The left fold of `op` over the entries of `x`**, from `a` (`Lemmas.foldLoop_eq`). -/
@[inline] def foldLoop (op : A → X → A) (a : A) (x : Tensor X (Fin n)) : A :=
  if h0 : nX = 0 then Fin.foldl n (fun a i => op a x[i]) a
  else if h : fitsWord x.data then
    foldLoop.go op x (Lemmas.toNat_length x h0 h).2 n.toUSize (Lemmas.toNat_length x h0 h).1 0 a
  else Fin.foldl n (fun a i => op a x[i]) a

/-- `foldLoop` is the fold over `Fin n`. -/
theorem Lemmas.foldLoop_eq (op : A → X → A) (a : A) (x : Tensor X (Fin n)) :
    foldLoop op a x = Fin.foldl n (fun a i => op a x[i]) a := by
  unfold foldLoop
  split
  · rfl
  split
  · rw [Lemmas.foldLoop_go_eq _ _ _ _ _ n _ _ (by simp)]
    congr 1
    funext a j
    congr 2
    exact Fin.ext (by simp)
  · rfl

/-- **The left fold of `op` over the entries of `x` after the first one**, from `a` (`Lemmas.foldTailLoop_eq`). -/
@[inline] def foldTailLoop (op : A → X → A) (a : A) (x : Tensor X (Fin (n + 1))) : A :=
  if h0 : nX = 0 then Fin.foldl n (fun a i => op a x[i.succ]) a
  else if h : fitsWord x.data then
    foldLoop.go op x (Lemmas.toNat_length x h0 h).2 (n + 1).toUSize (Lemmas.toNat_length x h0 h).1 1 a
  else Fin.foldl n (fun a i => op a x[i.succ]) a

/-- `foldTailLoop` is the fold over `Fin n` of the entries `i + 1`. -/
theorem Lemmas.foldTailLoop_eq (op : A → X → A) (a : A) (x : Tensor X (Fin (n + 1))) :
    foldTailLoop op a x = Fin.foldl n (fun a i => op a x[i.succ]) a := by
  unfold foldTailLoop
  split
  · rfl
  split
  · have h1 : (1 : USize).toNat = 1 := by simp
    rw [Lemmas.foldLoop_go_eq _ _ _ _ _ n _ _ (by omega)]
    congr 1
    funext a j
    congr 2
    exact Fin.ext (by simp only [h1, Fin.val_succ]; omega)
  · rfl

end Fold

end NumLean.Tensor
