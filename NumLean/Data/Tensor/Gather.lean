module

public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Lookup
public import NumLean.Interfaces.TensorType
public import NumLean.Data.ArrayType.TensorType

@[expose] public section

namespace NumLean
namespace Tensor

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather rank-one tensor elements through a packed, possibly non-affine lookup map.

The result is allocated by `TensorType.copyGather` on the flat components (no destination to
fill first). -/
def gather {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) : Tensor X (Fin m) :=
  ofFlat (TensorType.copyGather (width := nX) xs.flat map)

@[simp]
theorem getElem_gather {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) (i : Fin m) :
    (gather xs map)[i] = xs[map.get i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro component hcomponent
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  have h := TensorType.getElem_copyGather (Ks := Ks) (width := nX) xs.flat map i
    ⟨component, hcomponent⟩
  rw [Tensor.getElem_eq_arrayType_get, Tensor.getElem_eq_arrayType_get] at h
  exact h

end Tensor
end NumLean
