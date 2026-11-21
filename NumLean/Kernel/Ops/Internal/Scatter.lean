module

public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# Scattering a row-major tensor into a destination given by a NumLean layout: the proofs

The theorems about `scatterOpt` (`Ops/Scatter.lean`), in the namespace `Ops.Lemmas`; `Ops/ScatterLemmas.lean` lists
the ones to use.

* `getElem_scatterOpt_dest`: the entry at the position of the work item `i`;
* `getElem_scatterOpt_other`: an entry outside the destination layout is the entry of `C`;
* `getElem_scatterOpt`: every entry of the result, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `scatterOpt` at the position of the work item `i`.** -/
theorem getElem_scatterOpt_dest {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (i : Fin shape.numel) (j : Fin cn)
    (hj : (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scatterOpt beta P C cmap hc)[j] = newVal beta P[i] C[j] := by
  have hpos := Layout.Lemmas.posN_ints0 cmap i.val i.isLt
  rw [hj] at hpos
  cases beta with
  | none =>
    show (scatterR P C cmap hc)[j] = P[i]
    unfold scatterR
    refine (StoreKernel.Lemmas.getElem_run (scatterN (Layout.grid1 cmap).dims.length) _ _ (Layout.grid1 cmap) C _ j).trans ?_
    have hd := Update.Lemmas.scatterN_destAt (Layout.grid1 cmap).dims.length (Layout.ints0 cmap)
      (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
    rw [hpos] at hd
    have key := StoreKernel.Lemmas.evalSeq_dest (scatterN (Layout.grid1 cmap).dims.length)
      (Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor P).view, ()) (Layout.grid1 cmap) cn
      (Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc)) (initFn C)
      (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.scatterN_countAt]; omega)
      (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
    rw [hd, Update.Lemmas.scatterN_valAt, AnyBuf.Lemmas.read_ofTensor] at key
    exact key
  | some β =>
    show (scatterAddR β P C cmap hc)[j] = ROps.fma β C[j] P[i]
    unfold scatterAddR
    refine (StoreKernel.Lemmas.getElem_runInPlace (scatterAddN (Layout.grid1 cmap).dims.length) _
      (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
    have hd := Update.Lemmas.scatterAddN_destAt (Layout.grid1 cmap).dims.length β (Layout.ints0 cmap)
      (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
    have hv := Update.Lemmas.scatterAddN_valAt (Layout.grid1 cmap).dims.length β (Layout.ints0 cmap)
      (AnyBuf.ofTensor C).view (AnyBuf.ofTensor P).view (Layout.grid1 cmap) i.val 0
    rw [hpos] at hd
    rw [hpos, AnyBuf.Lemmas.read_ofTensor, AnyBuf.Lemmas.read_ofTensor] at hv
    have key := StoreKernel.Lemmas.evalSeq_dest (scatterAddN (Layout.grid1 cmap).dims.length)
      (β, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
      (Layout.grid1 cmap) cn
      (Update.Lemmas.scatterAddN_independent _ β _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc)) (initFn C)
      (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.scatterAddN_countAt]; omega)
      (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
    rw [hd, hv] at key
    exact key

/-- **An entry of `scatterOpt` outside the destination layout is the entry of `C`.** -/
theorem getElem_scatterOpt_other {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (j : Fin cn)
    (hno : ∀ i : Fin shape.numel,
      (cmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scatterOpt beta P C cmap hc)[j] = C[j] := by
  cases beta with
  | none =>
    show (scatterR P C cmap hc)[j] = C[j]
    unfold scatterR
    refine (StoreKernel.Lemmas.getElem_run (scatterN (Layout.grid1 cmap).dims.length) _ _ (Layout.grid1 cmap) C _ j).trans ?_
    refine (StoreKernel.Lemmas.evalSeq_untouched (scatterN (Layout.grid1 cmap).dims.length)
      (Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor P).view, ()) (Layout.grid1 cmap) cn
      (initFn C) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin C j)
    rw [Update.Lemmas.scatterN_destAt, Layout.Lemmas.posN_ints0 cmap i hi]
    intro h
    exact hno ⟨i, hi⟩ (by exact_mod_cast h)
  | some β =>
    show (scatterAddR β P C cmap hc)[j] = C[j]
    unfold scatterAddR
    refine (StoreKernel.Lemmas.getElem_runInPlace (scatterAddN (Layout.grid1 cmap).dims.length) _
      (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here _ _ j).trans ?_
    refine (StoreKernel.Lemmas.evalSeq_untouched (scatterAddN (Layout.grid1 cmap).dims.length)
      (β, Env.ints (Layout.ints0 cmap) _) ((AnyBuf.ofTensor C).view, ((AnyBuf.ofTensor P).view, ()))
      (Layout.grid1 cmap) cn (initFn C) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin C j)
    rw [Update.Lemmas.scatterAddN_destAt, Layout.Lemmas.posN_ints0 cmap i hi]
    intro h
    exact hno ⟨i, hi⟩ (by exact_mod_cast h)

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

end NumLean.KernelLang.Ops.Lemmas
