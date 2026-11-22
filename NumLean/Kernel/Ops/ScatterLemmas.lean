module

public import NumLean.Kernel.Ops.Internal.Scatter

/-!
# Scattering a row-major tensor into a destination given by a NumLean layout: what it computes

The theorems about `scatterOpt` (`Ops/Scatter.lean`), in the namespace `Ops.Lemmas`. They are proved in
`Ops/Internal/Scatter.lean`; the ones to use:

* `getElem_scatterOpt`: **every entry of the result, in every model**: inside the range of the layout the new value
  `newVal beta P[t] C[idx]` for the index `t` that goes to `idx` (`P` is read at the row-major position of `t`),
  outside it `C[idx]`;
* `getElem_scatterOpt_dest`, `getElem_scatterOpt_other`: the same by work item (the entry at the position of the
  work item `i`, and an entry no work item stores at).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

section

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scatterOpt` at the position of the work item `i`.** -/
theorem getElem_scatterOpt_dest {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOpt beta P C cmap hc)[j] = newVal beta P[i] C[j] :=
  Internal.getElem_scatterOpt_dest beta P C cmap hc i j hj

/-- **An entry of `scatterOpt` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOpt_other {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOpt beta P C cmap hc)[j] = C[j] :=
  Internal.getElem_scatterOpt_other beta P C cmap hc j hno

open Classical in
/-- **Every entry of `scatterOpt`, in every model**: inside the range of the layout the new value for the index
`t` that goes to `idx` (`P` is read at the row-major position of `t`), outside it `C[idx]`. -/
theorem getElem_scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (scatterOpt beta P C cmap hc)[idx]
      = if hi : idx ∈ cmap.rangeNat then newVal beta P[IndexType.toFin (cmap.rangeNatInv idx hi)] C[idx]
        else C[idx] :=
  Internal.getElem_scatterOpt beta P C cmap hc idx hidx

end

end NumLean.KernelLang.Ops.Lemmas
