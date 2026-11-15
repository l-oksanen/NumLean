module

public import NumLean.Storage.CopyInto
public import NumLean.Interface.TensorType
public import NumLean.Tensor.BasicLemmas

/-!
# `CopyInto` for tensors

The instance `CopyInto (Tensor X I)`: `copyInto x dst` is the identity-layout `copySlice` of the flat
components of `x` into those of `dst` (`copySlice_id_eq`: the result does not depend on `dst`). A
routine instance for `Tensor/Basic.lean`.
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorType Ks] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The identity-layout `copySlice` of `x` into `dst` is `x`, whatever `dst` holds: every index of
the flat view is in the range of `Layout.id`. -/
theorem copySlice_id_eq {n : Nat} (x dst : Tensor K (Fin n)) :
    TensorType.copySlice x (Layout.id h(n)) dst (Layout.id h(n))
      (FinHTupleMap.injective_id h(n)) = x := by
  apply Tensor.ext
  intro i
  have hmem : (i : ℕ) ∈ (Layout.id h(n)).rangeNat := ⟨⟨h(i.1), by simp⟩, by simp⟩
  have hinv : (↑((Layout.id h(n)).rangeNatInv i.1 hmem).val : ℕ) = i.1 := by
    simp
  rw [getElem_fin_eq_getElem_nat, TensorType.getElem_copySlice]
  simp only [hmem, ↓reduceDIte]
  rw [getElem_fin_eq_getElem_nat]
  simp [hinv]

instance instCopyInto : CopyInto (Tensor X I) where
  copyInto x dst :=
    ofFlat (TensorType.copySlice x.flat (Layout.id h(nI * nX)) dst.flat (Layout.id h(nI * nX))
      (Layout.injective_id _))
  copyInto_eq x dst := by
    refine Eq.trans (congrArg ofFlat (copySlice_id_eq x.flat dst.flat)) (ofFlat_flat x)

end NumLean.Tensor
