module

public import NumLean.Kernel.Lib.AxpySelfNLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# `tensorAxpySelf` as one launch in place

`axpySelfD a data srcMap dstMap hd h`: `data[dst t] := a * data[src t] + data[dst t]`, fused, for two layouts
`Layout shape h(n)` of **any shape** into the one tensor `data`, the injectivity of the destination layout and
the disjointness of the two ranges: the arguments of NumLean's `tensorAxpySelf`. **One launch** of the store
kernel `axpySelfN` over the normalised axes of the shape for both layouts (`axpyAxes`, `axpyGrid`, `axpyInts` of
`Ops/Axpy.lean`, with the source in the place of `x`), in place: nothing is gathered. The disjointness is what
lets the launch read the buffer it stores into.

`Ops.axpySelfR` (`Ops/Update.lean`) is the same tensor by a gather and a launch; it does not use the
disjointness. The theorems are in `Ops/AxpySelfLemmas.lean`, proved in `Ops/Internal/AxpySelf.lean`: every entry
of the result in every model (`Lemmas.getElem_axpySelfD`), and **`Lemmas.axpySelfD_eq`: `axpySelfD` is
`axpySelfR`**, so every theorem about `axpySelfR` holds for it.

Proof obligation kept here, for `axpySelfD` (the launch may store into the buffer it reads):
`Lemmas.axpySelf_disj`. The independence of the launch is `Lemmas.axpy_posY_inj` (`Ops/Axpy.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-! ### Proof obligations: the launch of `axpySelfD` may store into the buffer it reads -/

/-- Disjoint layouts: no position of a work item in the source layout is a position of a work item in the
destination layout. (The hypothesis of `Update.Lemmas.axpySelfN_inPlace`, for `axpySelfD`.) -/
theorem Lemmas.axpySelf_disj {n : Nat} (srcMap dstMap : Layout shape h(n))
    (h : Disjoint srcMap.range dstMap.range) :
    ∀ i i' : Nat, i < (axpyGrid srcMap dstMap).n → i' < (axpyGrid srcMap dstMap).n →
      Update.posN (axpyInts srcMap dstMap) (axpyGrid srcMap dstMap).dims.length 0 (axpyGrid srcMap dstMap) i
        ≠ Update.posN (axpyInts srcMap dstMap) (axpyGrid srcMap dstMap).dims.length
            ((axpyGrid srcMap dstMap).dims.length + 1) (axpyGrid srcMap dstMap) i' := by
  intro i i' hi hi' he
  rw [Lemmas.axpy_posX srcMap dstMap i hi, Lemmas.axpy_posY srcMap dstMap i' hi'] at he
  have key : srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val
      = dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩).val := by
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  exact Set.disjoint_left.mp h ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩, rfl⟩
    ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩, key.symm⟩

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`data[dst t] := a * data[src t] + data[dst t]` through two disjoint layouts of any shape**, in place: what
NumLean's `tensorAxpySelf` takes. One launch over the normalised axes of the shape; nothing is gathered. It is
`axpySelfR` (`Lemmas.axpySelfD_eq`). -/
def axpySelfD {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective)
    (h : Disjoint srcMap.range dstMap.range) : R^[n] :=
  (axpySelfN (axpyGrid srcMap dstMap).dims.length).runInPlaceWith (axpySelfN.built _) rfl
    (a, Env.ints (axpyInts srcMap dstMap) _) (AnyBuf.ofTensor data, ()) (axpyGrid srcMap dstMap) .here
    (Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Lemmas.axpy_posY_inj srcMap dstMap hd))
    (Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Lemmas.axpySelf_disj srcMap dstMap h))

end NumLean.KernelLang.Ops
