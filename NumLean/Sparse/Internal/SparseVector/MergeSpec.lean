module

public import NumLean.Sparse.Internal.SparseVector.Merge
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.SparseVector.Add

/-!
# The merge loop of `SparseVector.add`: its specification

`mergeLoop` (`Internal/SparseVector/Merge.lean`) is a two-pointer pass over two stores of keys and their
flat values. This file states what it computes, on the stores, the flat data and `Nat` keys, without
`SparseVector`:

* the law of `pushBlock` (`ArrayType.get_pushBlock`, `Interface/ArrayTypeScatterLemmas.lean`): the components of `out`
  are kept and component `size out + c` is `src[off + c]`. At the width `nX`, `ArrayType.get_pushBlock_flat_lt` and
  `ArrayType.get_pushBlock_flat_size` read it by blocks (`HasFlatRepr.get`): earlier blocks are unchanged and the
  new block is the block of `src` at `off`.
* `mergeList` (`Internal/SparseVector/Add.lean`): the merge of two lists of (key, value), with the branch order
  of `mergeLoop`, the model of the loop.
* `entryList s v hv`: the (key, value) list of a store `s` and its flat values `v`. Entry `j` is the key
  `(wrap s rfl).get j` (which is `toNat (uget s j)`, `toNat_uget`) and the block `j` of `v`.
* `entryList_mergeLoop`: the simulation. The entries of the result of `mergeLoop … i j idx vals` are those
  of `idx`/`vals` followed by `mergeList (A.drop i) (B.drop j)`, where `A` and `B` are the entry lists of the
  two inputs. It holds when `cast` into the output entry type `κ` is exact on the keys of both inputs
  (`hκ`, for keys below `nI`) and when every pushed position fits a `USize` (`hU`): `IndexInteger` reads
  a store only at `USize` positions, and the logic has no bound on the size of a store.
* `mergeKernel_spec`: the entries of a result `c` of `mergeKernel`, its indices `Quot.mk _ c.indices` with its
  values (`entries`, `Add.lean`), are `mergeList` of the entries of the two inputs. Exact for every `X`:
  one-sided values are copies and two-sided values are `X`'s `+`. No sortedness is assumed; for sorted inputs
  the lemmas of `mergeList` in `Add.lean` give the sortedness, the keys and the values of the result.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v


section Entries

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX]
  {ι : Type} [IndexInteger ι]

/-- The entries of the store `s` with the flat values `v`, in order: entry `j` is the key
`(wrap s rfl).get j` (the value `toNat (uget s j)` of the entry read at `j`, `toNat_uget`) and the block
`j` of `v`. -/
def entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) : List (Nat × X) :=
  List.ofFn fun k : Fin (size s) =>
    ((wrap s rfl).get k,
      HasFlatRepr.get (X := X) v (k.1 * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ k.2))

@[simp] theorem length_entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) :
    (entryList (X := X) s v hv).length = size s := by
  simp [entryList]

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
  simp [entryList]

/-- From the position `size s` on, there are no entries. -/
theorem drop_entryList_of_le (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) (i : Nat)
    (hi : size s ≤ i) : (entryList (X := X) s v hv).drop i = [] :=
  List.drop_eq_nil_of_le (by simpa using hi)

/-- Pushing the key `y` onto `idx` and a block onto the values, which keeps the old blocks and has
`e` as the new block, appends `(toNat y, e)` to the entries. -/
theorem entryList_push (idx : Store ι) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) (y : ι)
    (vals' : Ks) (hv' : ArrayType.size vals' = size (push idx y) * nX) (hU : size idx < USize.size)
    (hold : ∀ (o : Nat) (ho : o + nX ≤ ArrayType.size vals) (ho' : o + nX ≤ ArrayType.size vals'),
      HasFlatRepr.get (X := X) vals' o ho' = HasFlatRepr.get (X := X) vals o ho)
    (e : X) (hnew : ∀ ho : ArrayType.size vals + nX ≤ ArrayType.size vals',
      HasFlatRepr.get (X := X) vals' (ArrayType.size vals) ho = e) :
    entryList (X := X) (push idx y) vals' hv' = entryList (X := X) idx vals hv ++ [(toNat y, e)] := by
  have hs := size_push idx y
  apply List.ext_getElem
  · simp [hs]
  · intro j hj1 hj2
    simp only [length_entryList] at hj1
    rw [List.getElem_append]
    simp only [entryList, List.getElem_ofFn, List.length_ofFn]
    split
    · rename_i hj
      rw [get_wrap_push_lt idx y j hj1 hj (by omega),
        hold _ (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ hj)]
    · rename_i hj
      have hj' : j = size idx := by omega
      simp only [hj', Nat.sub_self, List.getElem_cons_zero]
      rw [get_wrap_push_size idx y (size idx) (by omega) rfl hU, ← hnew (by rw [hv', hv, hs]; grind)]
      congr 2
      exact hv.symm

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
    (hfit : MergeFits nX (size sa) (size sb))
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
            entryList_push idx vals hv _ _ _ (by omega)
              (fun o ho ho' => ArrayType.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
              (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
              (fun ho => by
                rw [ArrayType.get_pushBlock_flat_size _ _ _ hw]
                congr 1
                exact ox.1),
            List.append_assoc, hi1, hA, hB, mergeList_cons_cons, ite_eq_left hab, ka]
          rfl
        · split
          · -- the key of `sb` is smaller
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hba
            rw [ih i (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _ (by omega)
                (fun o ho ho' => ArrayType.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
                (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
                (fun ho => by
                  rw [ArrayType.get_pushBlock_flat_size _ _ _ hw]
                  congr 1
                  exact oy.1),
              List.append_assoc, hj1, hA, hB, mergeList_cons_cons, ite_eq_right (by omega),
              ite_eq_left hba, kb]
            rfl
          · -- equal keys
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hab hba
            rw [ih (i + 1) (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _ (by omega)
                (fun o ho ho' => HasFlatRepr.get_push_lt _ _ _ ho)
                (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2) +
                  HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
                (fun ho => HasFlatRepr.get_push_eq _ _),
              List.append_assoc, hi1, hj1, hA, hB, mergeList_cons_cons, ite_eq_right hab,
              ite_eq_right hba, ka]
            rfl
      · -- `sb` is exhausted
        rw [dite_eq_right hj]
        have hB := drop_entryList_of_le (X := X) sb yv hyv j.toNat
          (by have := USize.lt_iff_toNat_lt.not.mp hj; omega)
        rw [ih (i + 1) j _ _ _ (by omega) (by rw [size_push]; omega),
          entryList_push idx vals hv _ _ _ (by omega)
            (fun o ho ho' => ArrayType.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
            (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
            (fun ho => by
              rw [ArrayType.get_pushBlock_flat_size _ _ _ hw]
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
        entryList_push idx vals hv _ _ _ (by omega)
          (fun o ho ho' => ArrayType.get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
          (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
          (fun ho => by
            rw [ArrayType.get_pushBlock_flat_size _ _ _ hw]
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
    (hfit : MergeFits nX (size sa) (size sb))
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
    (hfit : MergeFits nX (size sa) (size sb))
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
  rw [entries_eq_ofFn]
  simp only [entryList]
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
