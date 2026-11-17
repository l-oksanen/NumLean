module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Lookup
public import NumLean.Interface.TensorType
public import NumLean.Interface.Host.Internal.TensorType
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.GatherAt.GatherAt
public import NumLean.Tensor.Internal.IndexArrayGather

/-!
# Gathering tensor entries through a lookup map

`Tensor.gather xs map` is the tensor whose entry `i` is `xs[map.get i]`, for a packed lookup map
`LookupMap m n` (`Tensor/Lookup.lean`) that need not be affine. It is one `TensorType.copyGather`
on the flat components, and `getElem_gather` is its entry law.

`Tensor.gatherAt xs idx h` is the tensor of the entries `xs[idx[k]]`, `k < m`, for an `IndexArray` `idx` whose
entries are below the length `n` of `xs` (`h`): the same gather with the index array in place of a
`LookupMap`, which is a `Buffer UInt64` and so a 64-bit table. `gatherAt` is one line, a call of
`Tensor.Internal.gatherAt` (`Internal/GatherAt/GatherAt.lean`), and `@[inline]`: it is generic in the entry
type, so a caller specialises it, as for `IndexArray.foldl`. The size rule and one match on the storage of
`idx` run one kernel (`Internal/GatherAt/Kernels.lean`, spec in `Internal/GatherAt/Spec.lean`) at `UInt32`,
`UInt64` or `Nat`, built like `copyGatherImpl` (one `ArrayType.ofFnBlocks`, the reads unchecked); the cold
formula runs where a size does not fit a `USize`. Its meaning is the theorem `getElem_gatherAt`.

`IndexArray.gather x map` is the index array of the entries `x[map.get i]`, `i < m`, for a `LookupMap m n` and an
`IndexArray n` of any storage and any values: the same gather with an index array as the source in place of a
tensor. The output keeps the entry type of `x`. It is one line, a call of `IndexArray.Internal.gather`
(`Internal/IndexArrayGather.lean`): the size rule and one match on the storage of `x` run one kernel at `UInt32`,
`UInt64` or `Nat`, and the cold formula runs where `n` or `m` does not fit a `USize`. Its meaning is the theorem
`IndexArray.getElem_gather`, and a bound of `x` is a bound of the result (`IndexArray.Bounded.gather`).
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

namespace Tensor

variable {X : Type} {Ks : Type} {K : Type} {nX n m : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- The tensor of the entries `xs[idx[k]]`: the size rule and one match on the storage of `idx`, which runs
the gather kernel at the entry type of the storage. -/
@[inline] def gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) : Tensor X (Fin m) :=
  Internal.gatherAt xs idx h

@[simp] theorem getElem_gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) (k : Fin m) :
    (xs.gatherAt idx h)[k] = xs[(⟨idx[k], h k⟩ : Fin n)] :=
  Internal.getElem_gatherAt xs idx h k

attribute [irreducible] gatherAt

end Tensor

namespace IndexArray

variable {n m : Nat}

/-- The index array of the entries `x[map.get i]`: the size rule and one match on the storage of `x`, which runs
the gather kernel at the entry type of the storage. -/
@[inline] def gather (x : IndexArray n) (map : Tensor.LookupMap m n) : IndexArray m :=
  Internal.gather x map

/-- Entry `i` of `gather` is the entry of `x` at the position that `map` holds at `i`. -/
@[simp] theorem getElem_gather (x : IndexArray n) (map : Tensor.LookupMap m n) (i : Fin m) :
    (x.gather map)[i] = x[map.get i] :=
  Internal.getElem_gather x map i

/-- A bound of `x` is a bound of its gather. -/
theorem Bounded.gather {b : Nat} {x : IndexArray n} (h : x.Bounded b) (map : Tensor.LookupMap m n) :
    (x.gather map).Bounded b := fun i => by
  rw [getElem_gather]
  exact h _

attribute [irreducible] gather

end IndexArray
end NumLean
