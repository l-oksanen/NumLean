module

public import NumLean.Sparse.SparseVectorPattern
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.SparseVector.Add
public import NumLean.Sparse.Internal.SparseVector.MergeSpec
public import NumLean.Sparse.Internal.SparseVector.OfDenseSpec

/-!
# `SparseVector.Internal.add`: the dispatch of the merge kernel

`add px py xv yv` is the sum of the sparse vectors with the patterns `px`, `py` and the values `xv`, `yv`: the
pattern is the sorted union `px.union py` and the values are `mergeValues` (`addFormula`). Its code is the
two-input form of the template of `Storage/Internal/IndexArray/Dispatch.lean`, as `CompressedPattern.Internal.positions`:

* the output entry type `κ` is chosen from `nI` outside the loops, as `IndexArray.ofFn` chooses: `UInt32` if
  `nI ≤ 2 ^ 31`, `UInt64` if `nI ≤ 2 ^ 63` (and `nI ≤ USize.size`, so that `cast` is exact; the formula
  otherwise, only on a 32-bit platform), `Nat` otherwise. The test `nI ≤ 2 ^ 31` comes first, so a caller
  with a literal `nI` below it compiles to one dispatch;
* the outer `withStorage` on `px.indices` applies one call, `addInner`, which takes the store of `px.indices`
  and its link, and the exactness `hκ` of `κ`; its `withStorage` on `py.indices` applies one call, `addArray`,
  at each of the 9 pairs of storages;
* `addArray` runs the merge kernel (`Internal/SparseVector/Merge.lean`) and falls back to the formula where it
  gives `none` (a size that does not fit a `USize`). Its `some` result is a pattern whose sortedness and bound
  are proved from the kernel's specification (`mergeKernel_spec`, `sorted_bounded_of_mergesTo` of
  `MergeSpec.lean`), with the links of both stores, so no proof by assumption is used; the same specification
  makes it the formula (`addArray_eq`), so each level is the formula (`addInner_eq`, by `withStorage_eq`) and
  `add_eq` holds.
-/

@[expose] public section

namespace NumLean

universe u

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [Add X] [Zero X]

/-- The meaning of `add`: the sorted union of the patterns, with the merged values. The cold branch of the
size rules and the fallback of the kernel. -/
@[noinline] def addFormula (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) : (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  ⟨px.union py, mergeValues px.indices py.indices xv yv⟩

variable {ι ι' : Type} [IndexInteger ι] [IndexInteger ι']

/-- The merge kernel into `κ` entries on the stores `sa` of `px.indices` and `sb` of `py.indices` (linked by
`hla`, `hlb`), as a pattern and its values; the formula where the kernel gives `none`. `hκ`: `κ` holds the
positions below `nI`. -/
@[specialize] def addArray (κ : Type) [IndexInteger κ] (px py : Pattern nI)
    (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (sa : Store ι)
    (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices) (sb : Store ι')
    (hb : size sb = py.nnz) (hlb : Quot.mk _ (wrap sb hb) = py.indices) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  match hc : mergeKernel (X := X) κ sa ha sb hb xv.data xv.size_data yv.data yv.size_data with
  | some c =>
    ⟨⟨c.nnz, Quot.mk _ c.indices,
        (sorted_bounded_of_mergesTo (mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb px.sorted
          py.sorted px.bounded py.bounded hκ) px.bounded py.bounded rfl).1,
        (sorted_bounded_of_mergesTo (mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb px.sorted
          py.sorted px.bounded py.bounded hκ) px.bounded py.bounded rfl).2⟩,
      ⟨c.values, c.size_values⟩⟩
  | none => addFormula px py xv yv

/-- On the stores of `px.indices` and `py.indices`, `addArray` is the formula. -/
theorem addArray_eq (κ : Type) [IndexInteger κ] (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (sa : Store ι) (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices) (sb : Store ι')
    (hb : size sb = py.nnz) (hlb : Quot.mk _ (wrap sb hb) = py.indices) :
    addArray κ px py xv yv hκ sa ha hla sb hb hlb = addFormula px py xv yv := by
  unfold addArray
  split
  · rename_i c hc
    have hm := mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb px.sorted py.sorted px.bounded
      py.bounded hκ
    refine sigma_eq_of_entries _ _ hm.nnz_eq (fun j => ?_) (fun j => ?_)
    · exact (getElem_of_mergesTo hm rfl j.1 j.2).trans
        (getElem_unionIndices nI px.indices py.indices px.bounded py.bounded
          ⟨j.1, hm.nnz_eq ▸ j.2⟩).symm
    · exact hm.values_get j.1 (hm.nnz_eq ▸ j.2)
  · rfl

/-- The dispatch on the storage of `py.indices`, on the store `sa` of `px.indices` (linked by `hla`): the size
rule, then `addArray` at the entry type of `py.indices`. The function passed to `withStorage` is one call. -/
@[specialize] def addInner (κ : Type) [IndexInteger κ] (px py : Pattern nI)
    (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (sa : Store ι)
    (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  withStorage py.indices (fun _ => addFormula px py xv yv)
    (fun sb hb _ hlb => addArray κ px py xv yv hκ sa ha hla sb hb hlb)
    (fun sb hb _ hlb => addArray_eq κ px py xv yv hκ sa ha hla sb hb hlb)

theorem addInner_eq (κ : Type) [IndexInteger κ] (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (sa : Store ι) (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices) :
    addInner κ px py xv yv hκ sa ha hla = addFormula px py xv yv :=
  withStorage_eq _ _ _ _

/-- The sum of two sparse vectors: the output entry type chosen from `nI` (module docstring), then the size
rule and one match on the storage of `px.indices`, whose branch runs the dispatch on `py.indices`.
`SparseVector.add` is this definition. -/
@[inline] def add (px py : Pattern nI) (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz)) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  if h1 : nI ≤ 2 ^ 31 then
    withStorage px.indices (fun _ => addFormula px py xv yv)
      (fun sa ha _ hla => addInner UInt32 px py xv yv (toNat_ofNatUSize_uint32 h1) sa ha hla)
      (fun sa ha _ hla => addInner_eq UInt32 px py xv yv (toNat_ofNatUSize_uint32 h1) sa ha hla)
  else if nI ≤ 2 ^ 63 then
    if h3 : nI ≤ USize.size then
      withStorage px.indices (fun _ => addFormula px py xv yv)
        (fun sa ha _ hla => addInner UInt64 px py xv yv (toNat_ofNatUSize_uint64_of_le h3) sa ha hla)
        (fun sa ha _ hla => addInner_eq UInt64 px py xv yv (toNat_ofNatUSize_uint64_of_le h3) sa ha
          hla)
    else
      addFormula px py xv yv
  else
    withStorage px.indices (fun _ => addFormula px py xv yv)
      (fun sa ha _ hla => addInner Nat px py xv yv (fun v _ => toNat_ofNatUSize_nat v _) sa ha hla)
      (fun sa ha _ hla => addInner_eq Nat px py xv yv (fun v _ => toNat_ofNatUSize_nat v _) sa ha hla)

/-- `add` is its formula. -/
theorem add_eq (px py : Pattern nI) (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz)) :
    add px py xv yv = addFormula px py xv yv := by
  unfold add
  split_ifs <;> first
    | rfl
    | exact withStorage_eq _ _ _ fun _ _ _ _ => addInner_eq ..

end SparseVector.Internal

end NumLean
