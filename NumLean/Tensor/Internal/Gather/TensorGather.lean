/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Gather.Dispatch
public import NumLean.Tensor.BasicLemmas

/-!
# The gather dispatch on a tensor of any scalar type

`Tensor.Internal.gatherTensor xs map` is the tensor of the entries `xs[map.get k]`, `k < m`, for a tensor `xs` of any
`X` over any storage `Ks` and a lookup map `map : LookupMap m n`: the gather dispatch `gatherBlocks`
(`Gather/Dispatch.lean`) on the storage of `xs` with the width `nX` of one entry. It needs only `[ArrayType Ks K]`
and `[HasFlatRepr X Ks nX]`, so the sparse kernels, whose signatures have no `TensorType` instance, call it. It is the
tensor that `Tensor.gather` (`Tensor/Indirect.lean`) computes through `TensorType.copyGather`, and its entry law is
`getElem_gatherTensor`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open NumLean.Tensor.Lemmas

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {m n : Nat}

/-- The tensor of the entries `xs[map.get k]`: the gather dispatch `gatherBlocks` on the storage of `xs`, with one
block of `nX` scalars per entry. -/
@[inline] def gatherTensor (xs : Tensor X (Fin n)) (map : LookupMap m n) : Tensor X (Fin m) where
  data := gatherBlocks xs.data nX xs.size_data map
  size_data := size_gatherBlocks xs.data nX xs.size_data map

/-- Entry `k` of `gatherTensor xs map` is the entry of `xs` at `map.get k`. -/
theorem getElem_gatherTensor (xs : Tensor X (Fin n)) (map : LookupMap m n) (k : Fin m) :
    (gatherTensor xs map)[k] = xs[map.get k] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  simp only [gatherTensor, gatherBlocks_eq, gatherFormula]
  exact ArrayType.get_ofFnBlocks (Ks := Ks) m nX map.get _ k ⟨j, hj⟩ _

end Tensor.Internal

end NumLean
