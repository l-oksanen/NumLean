module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Lookup
public import NumLean.Interface.TensorType
public import NumLean.Interface.Host.Internal.TensorType

/-!
# Gathering tensor entries through a lookup map

`Tensor.gather xs map` is the tensor whose entry `i` is `xs[map.get i]`, for a packed lookup map
`LookupMap m n` (`Tensor/Lookup.lean`) that need not be affine. It is one `TensorType.copyGather`
on the flat components, and `getElem_gather` is its entry law.
-/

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
  have hk : (map.get i : Nat) * nX + component < ArrayType.size xs.data := by
    rw [xs.size_data]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get i).2 hcomponent
  rw [← get_data_eq_getElem_flat xs _ hk] at h
  exact (get_data_eq_getElem_flat _ _ _).trans h

end Tensor
end NumLean
