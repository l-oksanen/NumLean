module

public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Lookup
public import NumLean.Data.Vector.TensorType.CopyGather

@[expose] public section

namespace NumLean
namespace Tensor

variable {X : Type} {Ks : Nat → Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [VectorType Ks K] [HasFlatRepr X Ks nX]
  [Inhabited K]

/-- Gather rank-one tensor elements through a packed, possibly non-affine lookup map. -/
def gather {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) : Tensor X (Fin m) :=
  { data := VectorType.copyGather xs.data map
      (VectorType.replicate (As := Ks) (m * nX) (default : K)) }

@[simp]
theorem gather_access {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) (i : Fin m) :
    (gather xs map)[i] = xs[map.get i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro component hcomponent
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  change VectorType.get (VectorType.copyGather xs.data map _) (i.1 * nX + component)
      _ = VectorType.get xs.data ((map.get i).1 * nX + component) _
  rw [VectorType.get_spec, VectorType.toVector_copyGather, VectorType.get_spec]
  exact Vector.getElem_copyGather (VectorType.toVector xs.data) map
    (VectorType.toVector (VectorType.replicate (As := Ks) (m * nX) (default : K)))
    i ⟨component, hcomponent⟩

end Tensor
end NumLean
