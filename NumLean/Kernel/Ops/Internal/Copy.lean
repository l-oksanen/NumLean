module

public import NumLean.Interface.Spec.TensorTypeLemmas
public import NumLean.Kernel.Ops.Copy
public import NumLean.Kernel.Ops.Internal.Axpy
public import NumLean.Tensor.BasicLemmas

/-!
# `copySlice` through NumLean's layouts as one launch: the proofs

The proofs of the theorems about `copySliceR` (`Ops/Copy.lean`), in the namespace `Ops.Internal`; they are stated
in `Ops/CopyLemmas.lean`.

* `toVector_copySliceR`: the result is `Vector.copySlice`, in every model: the entries of `update .set`
  (`Ops.Internal.getElem_updateRef`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`copySliceR` is `Vector.copySlice`**, in every model. -/
theorem toVector_copySliceR {n m : Nat} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m])
    (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) :
    (copySliceR src srcMap dst dstMap hdst).toVector = Vector.copySlice src.toVector srcMap dst.toVector dstMap hdst := by
  apply Vector.ext
  intro idx hidx
  rw [Vector.getElem_copySlice, Tensor.Lemmas.getElem_toVector]
  unfold copySliceR
  rw [Internal.update_eq]
  show (updateRef Update.Op.set 0 src srcMap dst dstMap hdst)[(⟨idx, hidx⟩ : Fin m)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Internal.getElem_updateRef]
  split
  · simp only [HTuple.Lemmas.getElem_leaf, Tensor.Lemmas.getElem_toVector]
    rfl
  · rw [Tensor.Lemmas.getElem_toVector]
    rfl

end NumLean.KernelLang.Ops.Internal
