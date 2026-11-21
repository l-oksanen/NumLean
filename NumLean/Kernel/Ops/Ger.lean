module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GerNLemmas
public import NumLean.Kernel.Lib.UpdateNLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The rank-one update through NumLean's layouts of any rank

`gerR alpha x xmap y ymap A amap ha`: `A[amap (i, j)] := A[…] + alpha * x[xmap i] * y[ymap j]` for the indices
`i` of `rows` and `j` of `cols`, shapes of **any rank**: the arguments of NumLean's `tensorGer`. The two vectors
are gathered (`Layout.gather`), then one launch of `gerN` over the normalised axes of the layout of `A`, in place.

The theorems are in `Ops/GerLemmas.lean`, proved in `Ops/Internal/Ger.lean`: every entry of the result in every
model, in the form of NumLean's `getElem_tensorGer` with the fused product (`Lemmas.getElem_gerR`), and over `ℝ`
`gerR` is NumLean's `tensorGer` (`Lemmas.gerR_eq_tensorGer`).

Proof obligations kept here, for `gerR` (the independence of the launch, from the injectivity of the layout):
`Lemmas.ger_posA`, `Lemmas.ger_posA_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The integer parameters of `gerN`: the number of column indices, then the layout of `A` on its normalised
axes. -/
def gerInts {an : Nat} (amap : Layout (.prod rows cols) h(an)) : Nat → Int :=
  fun j => ((cols.numel : Int) :: Layout.offZ amap :: Axes.strides (Layout.axes1 amap) 0).getD j 0

/-! ### Proof obligations: the launch of `gerR` is independent -/

/-- The position the kernel computes in the layout of `A`: the entry of the index `fromFin i`. (For
`Lemmas.ger_posA_inj`.) -/
theorem Lemmas.ger_posA {an : Nat} (amap : Layout (.prod rows cols) h(an)) (i : Nat) (hi : i < (rows.prod cols).numel) :
    Update.posN (gerInts amap) (Layout.grid1 amap).dims.length 1 (Layout.grid1 amap) i
      = (((amap.eval (IndexType.fromFin (I := FinHTuple (rows.prod cols)) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD [(cols.numel : Int)] [] (Layout.offZ amap) (Axes.strides (Layout.axes1 amap) 0)
    (Layout.grid1 amap) (by simp [Axes.strides, Layout.grid1, Layout.dims1]) i
  rw [List.append_nil] at h
  have hd := Axes.Lemmas.dot_normOf (rows.prod cols).toList [Layout.strsZ amap] 0 (by simp)
    (Axes.Lemmas.length_strsZ amap) i (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ amap + ·) hd)

/-- An injective layout sends different work items to different positions: the hypothesis of the independence of
the launch of `gerR`. -/
theorem Lemmas.ger_posA_inj {an : Nat} (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    ∀ i i' : Nat, i < (Layout.grid1 amap).n → i' < (Layout.grid1 amap).n →
      Update.posN (gerInts amap) (Layout.grid1 amap).dims.length 1 (Layout.grid1 amap) i
        = Update.posN (gerInts amap) (Layout.grid1 amap).dims.length 1 (Layout.grid1 amap) i' → i = i' := by
  intro i i' hi hi' he
  rw [Lemmas.ger_posA amap i hi, Lemmas.ger_posA amap i' hi'] at he
  have key : amap.evalFin (IndexType.fromFin (I := FinHTuple (rows.prod cols)) ⟨i, hi⟩)
      = amap.evalFin (IndexType.fromFin (I := FinHTuple (rows.prod cols)) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have h2 := congrArg (fun t : FinHTuple (rows.prod cols) => (IndexType.toFin t).val) (ha key)
  simp only [IndexType.toFin_fromFin] at h2
  exact h2

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` through layouts of any rank**, in place: what NumLean's `tensorGer` takes. -/
def gerR {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  (gerK (Layout.grid1 amap).dims.length).runInPlaceWith (gerK.built _) rfl (alpha, Env.ints (gerInts amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), (AnyBuf.ofTensor (Layout.gather y ymap), ())))
    (Layout.grid1 amap) .here
    (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Lemmas.ger_posA_inj amap ha))
    (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)

end NumLean.KernelLang.Ops
