module

public import NumLean.Kernel.Ops.Internal.Update
public import NumLean.Kernel.Ops.Scatter

/-!
# Scattering a row-major tensor into a destination given by a NumLean layout: the proofs

The proofs of the theorems about `scatterOpt` (`Ops/Scatter.lean`), in the namespace `Ops.Internal`; they are
stated in `Ops/ScatterLemmas.lean`.

* `getElem_scatterOpt_dest`: the entry at the position of the work item `i`;
* `getElem_scatterOpt_other`: an entry outside the destination layout is the entry of `C`;
* `getElem_scatterOpt`: every entry of the result, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scatterOpt` at the position of the work item `i`.** -/
theorem getElem_scatterOpt_dest {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOpt beta P C cmap hc)[j] = newVal beta P[i] C[j] := by
  cases beta with
  | none => exact getElem_scatterOp_dest .set 0 P C cmap hc i j hj
  | some β => exact getElem_scatterOp_dest .xpby β P C cmap hc i j hj

/-- **An entry of `scatterOpt` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOpt_other {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOpt beta P C cmap hc)[j] = C[j] := by
  cases beta with
  | none => exact getElem_scatterOp_other .set 0 P C cmap hc j hno
  | some β => exact getElem_scatterOp_other .xpby β P C cmap hc j hno

open Classical in
/-- **Every entry of `scatterOpt`, in every model**: inside the range of the layout the new value for the index
`t` that goes to `idx` (`P` is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOpt beta P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then newVal beta P[IndexType.toFin (cmap.rangeNatInv idx hi)] C[idx]
        else C[idx] := by
  split
  · rename_i hi
    have hspec : (cmap.eval (cmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (cmap.rangeNatInv idx hi))
        = cmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_scatterOpt_dest beta P C cmap hc (IndexType.toFin (cmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_scatterOpt_other beta P C cmap hc ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

end NumLean.KernelLang.Ops.Internal
