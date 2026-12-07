/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.SparseVector.MergeKernels
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.MergeFormula

/-!
# The merge loop of `SparseVector.add`: its specification

`mergeLoop` (`Internal/SparseVector/MergeKernels.lean`) is a two-pointer pass over two stores of keys and their
flat values. This file states what it computes, on the stores, the flat data and `Nat` keys, without
`SparseVector`:

* the law of `pushBlock` (`ArrayType.Internal.get_pushBlock`, `Storage/Internal/Scatter.lean`): the components of `out`
  are kept and component `size out + c` is `src[off + c]`. At the width `nX`, `ArrayType.Internal.get_pushBlock_flat_lt` and
  `ArrayType.Internal.get_pushBlock_flat_size` read it by blocks (`HasFlatRepr.get`): earlier blocks are unchanged and the
  new block is the block of `src` at `off`.
* `mergeList` (`Internal/SparseVector/MergeFormula.lean`): the merge of two lists of (key, value), with the branch order
  of `mergeLoop`, the model of the loop.
* `entryList s v hv`: the (key, value) list of a store `s` and its flat values `v`: the keys `IndexInteger.toList s`
  (`Storage/IndexIntegerLemmas.lean`; entry `j` is `toNat (uget s j)`, `toNat_uget`) zipped with the blocks of `v`
  (`valueList`). `entryList_push` takes its key half from `toList_push` and proves only the value half
  (`valueList_push`) from the block lemmas of `HasFlatRepr`.
* `entryList_mergeLoop`: the simulation. The entries of the result of `mergeLoop … i j idx vals` are those
  of `idx`/`vals` followed by `mergeList (A.drop i) (B.drop j)`, where `A` and `B` are the entry lists of the
  two inputs. It holds when `cast` into the output entry type `κ` is exact on the keys of both inputs
  (`hκ`, for keys below `nI`) and when every pushed position fits a `USize` (`hU`): `IndexInteger` reads
  a store only at `USize` positions, and the logic has no bound on the size of a store.
  The proof is an induction of its own (on the number of entries left): the loop has two pointers `i` and `j`, one of
  which moves at each step, so it is neither a range loop (`rangeLoop_eq_foldl`) nor a native fold.
* `mergeKernel_spec`: the entries of a result `c` of `mergeKernel`, its indices `Quot.mk _ c.indices` with its
  values (`entries`, `MergeFormula.lean`), are `mergeList` of the entries of the two inputs. Exact for every `X`:
  one-sided values are copies and two-sided values are `X`'s `+`. No sortedness is assumed; for sorted inputs
  the lemmas of `mergeList` in `MergeFormula.lean` give the sortedness, the keys and the values of the result.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v


section Entries

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX]
  {ι : Type} [IndexInteger ι]

/-- The blocks of the flat values `v`, in order: block `k < n` of `v`, as an `X`. The value half of
`entryList`. -/
def valueList (v : Ks) (n : Nat) (hv : ArrayType.size v = n * nX) : List X :=
  List.ofFn fun k : Fin n =>
    HasFlatRepr.get (X := X) v (k.1 * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ k.2)

@[simp] theorem length_valueList (v : Ks) (n : Nat) (hv : ArrayType.size v = n * nX) :
    (valueList (X := X) v n hv).length = n := by
  simp [valueList]

/-- The entries of the store `s` with the flat values `v`, in order: the keys `toList s`
(`IndexInteger.toList`, entry `j` is `toNat (uget s j)`, `toNat_uget`) paired with the blocks of `v`
(`valueList`). Pushing onto the store is `toList_push` on the key half; only the value half needs the block
lemmas of `HasFlatRepr`. -/
def entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) : List (Nat × X) :=
  (toList s).zip (valueList (X := X) v (size s) hv)

@[simp] theorem length_entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) :
    (entryList (X := X) s v hv).length = size s := by
  simp [entryList]

/-- The entry `j` of the entries is the key `(wrap s rfl).get j` and the block `j` of `v`. -/
theorem entryList_eq_ofFn (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) :
    entryList (X := X) s v hv =
      List.ofFn fun k : Fin (size s) =>
        ((wrap s rfl).get k,
          HasFlatRepr.get (X := X) v (k.1 * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ k.2)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [entryList, valueList, List.getElem_zip, List.getElem_ofFn, getElem_toList_wrap]

/-- A store without entries has no entries. -/
theorem entryList_of_size_eq_zero (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX)
    (h : size s = 0) : entryList (X := X) s v hv = [] :=
  List.eq_nil_of_length_eq_zero (by simp [h])

/-- From the position `i < size s` on, the entries are entry `i` followed by those from `i + 1` on. -/
theorem drop_entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) (i : Nat)
    (hi : i < size s) :
    (entryList (X := X) s v hv).drop i =
      ((wrap s rfl).get ⟨i, hi⟩,
        HasFlatRepr.get (X := X) v (i * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ hi)) ::
        (entryList (X := X) s v hv).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp [entryList_eq_ofFn]

/-- From the position `size s` on, there are no entries. -/
theorem drop_entryList_of_le (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) (i : Nat)
    (hi : size s ≤ i) : (entryList (X := X) s v hv).drop i = [] :=
  List.drop_eq_nil_of_le (by simpa using hi)

/-- The value half of a push: pushing a block that keeps the old blocks and has `e` as the new block
appends `e` to the blocks. -/
theorem valueList_push (vals vals' : Ks) (n n' : Nat) (hn : n' = n + 1)
    (hv : ArrayType.size vals = n * nX) (hv' : ArrayType.size vals' = n' * nX)
    (hold : ∀ (o : Nat) (ho : o + nX ≤ ArrayType.size vals) (ho' : o + nX ≤ ArrayType.size vals'),
      HasFlatRepr.get (X := X) vals' o ho' = HasFlatRepr.get (X := X) vals o ho)
    (e : X) (hnew : ∀ ho : ArrayType.size vals + nX ≤ ArrayType.size vals',
      HasFlatRepr.get (X := X) vals' (ArrayType.size vals) ho = e) :
    valueList (X := X) vals' n' hv' = valueList (X := X) vals n hv ++ [e] := by
  subst hn
  rw [valueList, List.ofFn_succ', List.concat_eq_append]
  congr 1
  · apply List.ext_getElem
    · simp [valueList]
    · intro j h1 h2
      simp only [List.getElem_ofFn, valueList, Fin.val_castSucc]
      exact hold _ _ _
  · simp only [Fin.val_last]
    refine congrArg (fun x => [x]) ?_
    rw [← hnew (by rw [hv', hv]; exact Nat.le_of_eq (by rw [Nat.add_mul, Nat.one_mul]))]
    exact HasFlatRepr.get_congr (X := X) _ _ rfl _ _ (by rw [hv]) _ _

/-- Pushing the key `y` onto `idx` and a block onto the values, which keeps the old blocks and has
`e` as the new block, appends `(toNat y, e)` to the entries. The key half is `toList_push`
(`Storage/IndexIntegerLemmas.lean`); the value half is `valueList_push`. -/
theorem entryList_push (idx : Store ι) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) (y : ι)
    (vals' : Ks) (hv' : ArrayType.size vals' = size (push idx y) * nX)
    (hold : ∀ (o : Nat) (ho : o + nX ≤ ArrayType.size vals) (ho' : o + nX ≤ ArrayType.size vals'),
      HasFlatRepr.get (X := X) vals' o ho' = HasFlatRepr.get (X := X) vals o ho)
    (e : X) (hnew : ∀ ho : ArrayType.size vals + nX ≤ ArrayType.size vals',
      HasFlatRepr.get (X := X) vals' (ArrayType.size vals) ho = e) :
    entryList (X := X) (push idx y) vals' hv' = entryList (X := X) idx vals hv ++ [(toNat y, e)] := by
  rw [entryList, entryList, toList_push,
    valueList_push vals vals' (size idx) (size (push idx y)) (size_push idx y) hv hv' hold e hnew,
    List.zip_append (by simp)]
  rfl

end Entries

section Loop

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {nX : Nat}
  [HasFlatRepr X Ks nX] [Add X] {ι ι' κ : Type} [IndexInteger ι] [IndexInteger ι'] [IndexInteger κ]

/-- The entries of a result of the loop. -/
private def entriesOf (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX }) :
    List (Nat × X) :=
  entryList (X := X) r.1.1 r.1.2 r.2

private theorem mergeLoop_sim (sa : Store ι) (sb : Store ι') (xv yv : Ks) (na nb : USize)
    (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFit nX (size sa) (size sb))
    (hca : ∀ (k : USize) (hk : k.toNat < size sa),
      toNat (IndexInteger.cast (uget sa k hk) : κ) = toNat (uget sa k hk))
    (hcb : ∀ (k : USize) (hk : k.toNat < size sb),
      toNat (IndexInteger.cast (uget sb k hk) : κ) = toNat (uget sb k hk)) (d : Nat) :
    ∀ (i j : USize) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX),
      (na.toNat - i.toNat) + (nb.toNat - j.toNat) ≤ d →
      size idx + (na.toNat - i.toNat) + (nb.toNat - j.toNat) < USize.size →
      entriesOf (X := X)
          (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv) =
        entryList (X := X) idx vals hv ++
          mergeList ((entryList (X := X) sa xv hxv).drop i.toNat)
            ((entryList (X := X) sb yv hyv).drop j.toNat) := by
  induction d with
  | zero =>
    intro i j idx vals hv hd hU
    have hi : ¬ i < na := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    have hj : ¬ j < nb := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [mergeLoop]
    simp only [hi, hj, ↓reduceDIte]
    rw [drop_entryList_of_le _ _ _ _ (by omega), drop_entryList_of_le _ _ _ _ (by omega)]
    simp [entriesOf]
  | succ d ih =>
    intro i j idx vals hv hd hU
    have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
    rw [mergeLoop]
    by_cases hi : i < na
    · have hi' : i.toNat < size sa := hna ▸ USize.lt_iff_toNat_lt.mp hi
      have hi1 := USize.toNat_add_one_of_lt hi
      have ox : (i * nX.toUSize).toNat = i.toNat * nX ∧ i.toNat * nX + nX ≤ size sa * nX := by
        have h := USize.toNat_mul_toUSize_block i nX (size sa) hi' hfit.2.2.2.1; omega
      have ka : toNat (IndexInteger.cast (uget sa i hi') : κ) = (wrap sa rfl).get ⟨i.toNat, hi'⟩ :=
        (hca i hi').trans (toNat_uget sa i hi')
      have hA := drop_entryList (X := X) sa xv hxv i.toNat hi'
      rw [dite_eq_left hi]
      dsimp only
      by_cases hj : j < nb
      · have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
        have hj1 := USize.toNat_add_one_of_lt hj
        have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
          have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
        have kb : toNat (IndexInteger.cast (uget sb j hj') : κ) =
            (wrap sb rfl).get ⟨j.toNat, hj'⟩ :=
          (hcb j hj').trans (toNat_uget sb j hj')
        have hB := drop_entryList (X := X) sb yv hyv j.toNat hj'
        rw [dite_eq_left hj]
        split
        · -- the key of `sa` is smaller
          rename_i hab
          rw [lt_iff_toNat_lt, ka, kb] at hab
          rw [ih (i + 1) j _ _ _ (by omega) (by rw [size_push]; omega),
            entryList_push idx vals hv _ _ _
              (fun o ho ho' => ArrayType.Internal.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
              (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
              (fun ho => by
                rw [ArrayType.Internal.get_pushBlock_flat_size _ _ _ hw]
                congr 1
                exact ox.1),
            List.append_assoc, hi1, hA, hB, mergeList_cons_cons, ite_eq_left hab, ka]
          rfl
        · split
          · -- the key of `sb` is smaller
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hba
            rw [ih i (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _
                (fun o ho ho' => ArrayType.Internal.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
                (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
                (fun ho => by
                  rw [ArrayType.Internal.get_pushBlock_flat_size _ _ _ hw]
                  congr 1
                  exact oy.1),
              List.append_assoc, hj1, hA, hB, mergeList_cons_cons, ite_eq_right (by omega),
              ite_eq_left hba, kb]
            rfl
          · -- equal keys
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hab hba
            rw [ih (i + 1) (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _
                (fun o ho ho' => HasFlatRepr.get_push_lt _ _ _ ho)
                (HasFlatRepr.uget (X := X) xv (i * nX.toUSize) (by rw [hxv, ox.1]; exact ox.2) +
                  HasFlatRepr.uget (X := X) yv (j * nX.toUSize) (by rw [hyv, oy.1]; exact oy.2))
                (fun ho => HasFlatRepr.get_push_eq _ _),
              List.append_assoc, hi1, hj1, hA, hB, mergeList_cons_cons, ite_eq_right hab,
              ite_eq_right hba, ka]
            simp only [HasFlatRepr.uget_eq]
            rw [HasFlatRepr.get_congr (X := X) xv xv rfl _ (i.toNat * nX) ox.1 _
                (by rw [hxv]; exact ox.2),
              HasFlatRepr.get_congr (X := X) yv yv rfl _ (j.toNat * nX) oy.1 _
                (by rw [hyv]; exact oy.2)]
            rfl
      · -- `sb` is exhausted
        rw [dite_eq_right hj]
        have hB := drop_entryList_of_le (X := X) sb yv hyv j.toNat
          (by have := USize.lt_iff_toNat_lt.not.mp hj; omega)
        rw [ih (i + 1) j _ _ _ (by omega) (by rw [size_push]; omega),
          entryList_push idx vals hv _ _ _
            (fun o ho ho' => ArrayType.Internal.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
            (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
            (fun ho => by
              rw [ArrayType.Internal.get_pushBlock_flat_size _ _ _ hw]
              congr 1
              exact ox.1),
          List.append_assoc, hi1, hA, hB, mergeList_nil_right, mergeList_nil_right, ka]
        rfl
    · -- `sa` is exhausted
      have hA := drop_entryList_of_le (X := X) sa xv hxv i.toNat
        (by have := USize.lt_iff_toNat_lt.not.mp hi; omega)
      rw [dite_eq_right hi]
      by_cases hj : ¬ j < nb
      · rw [dite_eq_right hj, hA, drop_entryList_of_le _ _ _ _
          (by have := USize.lt_iff_toNat_lt.not.mp hj; omega)]
        simp [entriesOf]
      rw [not_not] at hj
      have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
      have hj1 := USize.toNat_add_one_of_lt hj
      have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
        have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
      have kb : toNat (IndexInteger.cast (uget sb j hj') : κ) = (wrap sb rfl).get ⟨j.toNat, hj'⟩ :=
        (hcb j hj').trans (toNat_uget sb j hj')
      have hB := drop_entryList (X := X) sb yv hyv j.toNat hj'
      rw [dite_eq_left hj]
      dsimp only
      rw [ih i (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
        entryList_push idx vals hv _ _ _
          (fun o ho ho' => ArrayType.Internal.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
          (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
          (fun ho => by
            rw [ArrayType.Internal.get_pushBlock_flat_size _ _ _ hw]
            congr 1
            exact oy.1),
        List.append_assoc, hj1, hA, hB, mergeList_nil_left, mergeList_nil_left, kb]
      rfl

/-- **The merge loop.** The entries of a result of `mergeLoop … i j idx vals` are those of `idx`/`vals`
followed by the merge `mergeList` of the entries of the inputs from the positions `i` and `j` on.

`hκ`: `κ` represents the keys below `nI`, so that `cast` keeps the keys of both inputs (`hba`, `hbb`).
It is `toNat_ofNatUSize_uint32` at `UInt32` when `nI ≤ 2 ^ 31`, `toNat_ofNatUSize_uint64_of_le` at
`UInt64` when `nI ≤ USize.size` and `toNat_ofNatUSize_nat` at `Nat`. `hU`: every position that the loop
pushes fits a `USize`. No sortedness is needed. -/
theorem entryList_mergeLoop {nI : Nat} (sa : Store ι) (sb : Store ι') (xv yv : Ks) (na nb : USize)
    (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFit nX (size sa) (size sb))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (hba : ∀ (k : USize) (hk : k.toNat < size sa), toNat (uget sa k hk) < nI)
    (hbb : ∀ (k : USize) (hk : k.toNat < size sb), toNat (uget sb k hk) < nI)
    (i j : USize) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX)
    (hU : size idx + (size sa - i.toNat) + (size sb - j.toNat) < USize.size) :
    entryList (X := X)
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).1.1
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).1.2
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).2 =
      entryList (X := X) idx vals hv ++
        mergeList ((entryList (X := X) sa xv hxv).drop i.toNat)
          ((entryList (X := X) sb yv hyv).drop j.toNat) :=
  mergeLoop_sim sa sb xv yv na nb hna hnb hxv hyv hfit
    (fun k hk => IndexInteger.toNat_cast_of_lt hκ _ (hba k hk))
    (fun k hk => IndexInteger.toNat_cast_of_lt hκ _ (hbb k hk))
    _ i j idx vals hv (Nat.le_refl _) (by rw [hna, hnb]; exact hU)

/-- **The whole merge loop.** From the positions `0, 0` and an empty output, the entries of the result of
`mergeLoop` are the merge `mergeList A B` of the entries `A`, `B` of the two inputs, when `κ` represents the
keys (`hκ`, `hba`, `hbb`) and the `size sa + size sb` pushed positions fit a `USize`. -/
theorem entryList_mergeLoop_zero {nI : Nat} (sa : Store ι) (sb : Store ι') (xv yv : Ks)
    (na nb : USize) (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFit nX (size sa) (size sb))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (hba : ∀ (k : USize) (hk : k.toNat < size sa), toNat (uget sa k hk) < nI)
    (hbb : ∀ (k : USize) (hk : k.toNat < size sb), toNat (uget sb k hk) < nI)
    (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) (h0 : size idx = 0)
    (hU : size sa + size sb < USize.size) :
    entryList (X := X)
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).1.1
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).1.2
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).2 =
      mergeList (entryList (X := X) sa xv hxv) (entryList (X := X) sb yv hyv) := by
  rw [entryList_mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit hκ hba hbb 0 0 idx vals hv
    (by simp only [h0, USize.toNat_zero, Nat.sub_zero, Nat.zero_add]; exact hU),
    entryList_of_size_eq_zero idx vals hv h0]
  simp

end Loop

section Kernel

variable {Ks : Type} {K : Type} [ArrayType Ks K] {X : Type u} {nX : Nat} [HasDefaultFlatRepr X Ks]
  [HasFlatRepr X Ks nX] {ι : Type} [IndexInteger ι] {p q nI : Nat}

/-- Through the link `hla`, the entries of the store `sa` with the flat values `xv` are the entries of the
array `a` with the values of the tensor `⟨xv, hxv⟩`. -/
private theorem entryList_eq_entries {a : IndexArray p} (sa : Store ι) (ha : size sa = p)
    (hla : Quot.mk _ (wrap sa ha) = a) (xv : Ks) (hxv : ArrayType.size xv = p * nX)
    (hxv' : ArrayType.size xv = size sa * nX) :
    entryList (X := X) sa xv hxv' = entries a fun k => (⟨xv, hxv⟩ : Tensor X (Fin p))[k] := by
  subst ha
  rw [entries_eq_ofFn, entryList_eq_ofFn]
  congr 1
  funext k
  exact Prod.ext (get_wrap_eq_entry hla k) rfl

/-- The entries of a result `r` of the loop, as an array and a tensor, are its `entryList`. -/
private theorem entries_eq_entryList {κ : Type} [IndexInteger κ]
    (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX }) :
    entries (Quot.mk _ (wrap r.1.1 rfl) : IndexArray (size r.1.1))
        (fun k => (⟨r.1.2, r.2⟩ : Tensor X (Fin (size r.1.1)))[k]) =
      entryList (X := X) r.1.1 r.1.2 r.2 :=
  (entryList_eq_entries _ rfl rfl _ _ _).symm

variable {ι' : Type} [IndexInteger ι'] [Add X]

/-- **The merge kernel.** If `mergeKernel κ sa ha sb hb xv hxv yv hyv` returns `c`, the stores `sa`, `sb` hold
the indices `a`, `b` (the links `hla`, `hlb`) bounded by `nI`, and `κ` represents the values below `nI` (`hκ`,
see `entryList_mergeLoop`), then the entries of `c` (its indices with its values) are the merge `mergeList` of
the entries of the two inputs. No sortedness is needed. The `p + q` positions that the loop may push fit a
`USize` by the size test of the kernel. -/
theorem mergeKernel_spec (κ : Type) [IndexInteger κ] {a : IndexArray p} {b : IndexArray q}
    (sa : Store ι) (ha : size sa = p) (sb : Store ι') (hb : size sb = q) (xv : Ks)
    (hxv : ArrayType.size xv = p * nX) (yv : Ks) (hyv : ArrayType.size yv = q * nX)
    {c : Compacted Ks nX} (hc : mergeKernel (X := X) κ sa ha sb hb xv hxv yv hyv = some c)
    (hla : Quot.mk _ (wrap sa ha) = a) (hlb : Quot.mk _ (wrap sb hb) = b) (hba : a.Bounded nI)
    (hbb : b.Bounded nI) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) :
    let x : Tensor X (Fin p) := ⟨xv, hxv⟩
    let y : Tensor X (Fin q) := ⟨yv, hyv⟩
    let z : Tensor X (Fin c.nnz) := ⟨c.values, c.size_values⟩
    entries (Quot.mk _ c.indices : IndexArray c.nnz) (z[·]) =
      mergeList (entries a (x[·])) (entries b (y[·])) := by
  intro x y z
  unfold mergeKernel at hc
  split at hc
  · rename_i hfit
    obtain rfl := Option.some.inj hc
    rw [← entryList_eq_entries sa ha hla xv hxv (by rw [ha]; exact hxv),
      ← entryList_eq_entries sb hb hlb yv hyv (by rw [hb]; exact hyv)]
    refine (entries_eq_entryList _).trans ?_
    exact entryList_mergeLoop_zero (nI := nI) _ _ _ _ _ _ _ _ _ _ _ hκ
      (fun k hk => by rw [toNat_uget_eq_entry hla]; exact hba _)
      (fun k hk => by rw [toNat_uget_eq_entry hlb]; exact hbb _) _ _ _
      (size_emptyWithCapacity _) (by rw [ha, hb]; exact hfit.2)
  · cases hc

end Kernel

end SparseVector.Internal

end NumLean
