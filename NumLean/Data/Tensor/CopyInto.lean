module

public import NumLean.Interfaces.CopyInto
public import NumLean.Interfaces.TensorType
public import NumLean.Data.Tensor.Basic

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
    simpa using (Layout.id h(n)).eval_rangeNatInv i.1 hmem
  rw [getElem_fin_eq_getElem_nat, TensorType.getElem_copySlice]
  simp only [hmem, ↓reduceDIte]
  rw [getElem_fin_eq_getElem_nat]
  simp [hinv]

instance instCopyInto : CopyInto (Tensor X I) where
  copyInto x dst :=
    let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
    let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
    ofFlat (TensorType.copySlice x.flat map dst.flat map hmap)
  copyInto_eq x dst := by
    refine Eq.trans (congrArg ofFlat (copySlice_id_eq x.flat dst.flat)) (ofFlat_flat x)

theorem copyInto_def (x dst : Tensor X I) :
    CopyInto.copyInto x dst =
      let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
      let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
      ofFlat (TensorType.copySlice x.flat map dst.flat map hmap) := rfl

end NumLean.Tensor
