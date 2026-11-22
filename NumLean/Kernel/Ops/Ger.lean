module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GerNLemmas
public import NumLean.Kernel.Lib.GerRowsLemmas
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Lib.UpdateNLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.StoreKernelP.Run

/-!
# `tensorGer` through NumLean's layouts of any rank

`A[amap (i, j)] := A[…] + alpha * x[xmap i] * y[ymap j]` for the indices `i` of `rows` and `j` of `cols`: the
arguments of NumLean's `tensorGer`. Three operations, the same tensor in every model (`Ops/GerLemmas.lean`):

| operation | for a matrix (`rows = .leaf I`, `cols = .leaf J`) | other shapes | who runs it |
|---|---|---|---|
| `gerByEntry` | `gerByEntryMat`: one launch of `gerS` in place, a work item per entry, the column fastest | `gerGathered` | a device (`tensorRingOpsOfKernels`), the host model |
| `gerByRows` | `gerByRowsMat`: one launch in place, a work item per row (`gerRowsMat`) or per column (`gerColsMat`) | `gerGathered` | the compiled host (`Host.Ops.gerByRows`) |
| `gerGathered` | the two vectors gathered (`Layout.gather`), then one launch of `gerN` over the normalised axes of the layout of `A` | the same | the fallback of both |

For a matrix the layout gives an offset and two strides (`Layout.offZ`, `rowStride`, `colStride`: row-major,
column-major, strided) and the vectors are read through their one-axis layouts (`leafStride`): nothing is gathered
and no entry is found by a division. `gerByEntry` is the form for a GPU: neighbouring work items store
neighbouring entries of a row-major matrix; `gerByRows` the form for a CPU: the loop of the slots walks the matrix
with the smaller stride (by rows when the stride of the columns is at most the stride of the rows). An entry
stores the same expression in all of them, `fma(alpha * x[xo + i xs], y[yo + j ys], A[ao + i ar + j ac])`.

The theorems are in `Ops/GerLemmas.lean`, proved in `Ops/Internal/Ger.lean`.

Proof obligations kept here (the independence of the launches, from the injectivity of the layout):
`Lemmas.ger_posA`, `ger_posA_inj`, `pos_mat`, `gerRows_dest_inj`, `gerCols_dest_inj`, `gerByEntry_dest_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-! ## Through gathered vectors: `gerGathered` -/

section Gathered

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The integer parameters of `gerN`: the number of column indices, then the layout of `A` on its normalised
axes. -/
def gerInts {an : Nat} (amap : Layout (.prod rows cols) h(an)) : Nat → Int :=
  fun j => ((cols.numel : Int) :: Layout.offZ amap :: Axes.strides (Layout.axes1 amap) 0).getD j 0

/-! ### Proof obligations: the launch of `gerGathered` is independent -/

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
the launch of `gerGathered`. -/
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
def gerGathered {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  (gerK (Layout.grid1 amap).dims.length).runInPlaceWith (gerK.built _) rfl (alpha, Env.ints (gerInts amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), (AnyBuf.ofTensor (Layout.gather y ymap), ())))
    (Layout.grid1 amap) .here
    (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Lemmas.ger_posA_inj amap ha))
    (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)

end Gathered

/-! ## A matrix by rows or by columns: `gerByRows` -/

section Rows

/-- The stride of the rows of a layout of a matrix: from an entry to the entry below it. -/
@[inline] def rowStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.fst.toScalar.toScalar : Nat) : Int)

/-- The stride of the columns of a layout of a matrix: from an entry to the entry on its right. -/
@[inline] def colStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.snd.toScalar.toScalar : Nat) : Int)

/-! ### Proof obligations: the launches of `gerRowsMat` and `gerColsMat` are independent -/

/-- The entry of the row `i` and the column `j` in the layout of a matrix: the offset plus the two strides. (For
`Lemmas.gerRows_dest_inj`.) -/
theorem Lemmas.pos_mat {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (i j : Nat) :
    (((l.eval (.prod (.leaf i) (.leaf j))).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) * rowStride l + (j : Int) * colStride l := by
  obtain ⟨⟨o, s⟩, hb⟩ := l
  cases o with | leaf o =>
  cases s with | prod sr sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  simp [FinHTupleMap.eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith, Layout.offZ, rowStride, colStride,
    HTuple.toScalar, HTuple.fst, HTuple.snd, nsmul_eq_mul]
  ring

/-- An injective layout of a matrix sends different pairs of a row and a column to different entries: the
hypothesis of the independence of the launch of `gerRowsMat`. -/
theorem Lemmas.gerRows_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ i s i' s' : Nat, i < I → s < J → i' < I → s' < J →
      Layout.offZ l + (i : Int) * rowStride l + (s : Int) * colStride l
        = Layout.offZ l + (i' : Int) * rowStride l + (s' : Int) * colStride l → i = i' ∧ s = s' := by
  intro i s i' s' hi hs hi' hs' he
  rw [← Lemmas.pos_mat, ← Lemmas.pos_mat] at he
  have key : l.evalFin (⟨.prod (.leaf i) (.leaf s), ⟨hi, hs⟩⟩ : FinHTuple (.prod (.leaf I) (.leaf J)))
      = l.evalFin ⟨.prod (.leaf i') (.leaf s'), ⟨hi', hs'⟩⟩ := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have h2 := congrArg FinHTuple.val (hl key)
  simp only [HTuple.prod.injEq, HTuple.leaf.injEq] at h2
  exact h2

/-- The same, with the column as the work item and the row as the slot: the hypothesis of the independence of the
launch of `gerColsMat`. -/
theorem Lemmas.gerCols_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ j s j' s' : Nat, j < J → s < I → j' < J → s' < I →
      Layout.offZ l + (s : Int) * rowStride l + (j : Int) * colStride l
        = Layout.offZ l + (s' : Int) * rowStride l + (j' : Int) * colStride l → j = j' ∧ s = s' :=
  fun j s j' s' hj hs hj' hs' he => (Lemmas.gerRows_dest_inj l hl s j s' j' hs hj hs' hj' he).symm

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` for a matrix, by rows**, in place: one launch of `gerRows` on the grid of the rows,
with the offsets and the strides of the three layouts. Nothing is gathered. -/
def gerRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerRows.runInPlaceWith gerRowsK rfl
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (I : Grid) .here
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Lemmas.gerRows_dest_inj amap ha))
    (Update.Lemmas.gerRows_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- **`A := alpha x yᵀ + A` for a matrix, by columns**, in place: one launch of `gerCols` on the grid of the
columns, with the offsets and the strides of the three layouts. Nothing is gathered. -/
def gerColsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerCols.runInPlaceWith gerColsK rfl
    (alpha, ((I : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (J : Grid) .here
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (Lemmas.gerCols_dest_inj amap ha))
    (Update.Lemmas.gerCols_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- **`A := alpha x yᵀ + A` for a matrix**, in place, by one launch: by rows when the stride of the columns is
at most the stride of the rows (a row-major matrix), by columns otherwise (a column-major matrix), so that the
loop of the slots walks the matrix with the smaller stride. -/
def gerByRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  if colStride amap ≤ rowStride amap then gerRowsMat alpha x xmap y ymap A amap ha
  else gerColsMat alpha x xmap y ymap A amap ha

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank**, in place: what NumLean's `tensorGer` takes. For a
matrix (`rows` and `cols` of one axis each) one launch by rows or by columns, without gathers and without a
division (`gerByRowsMat`); otherwise `gerGathered`. It is `gerGathered` (`Lemmas.gerByRows_eq`). -/
def gerByRows {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerByRowsMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerGathered alpha x xmap y ymap A amap ha

end Rows

/-! ## A matrix with a work item per entry: `gerByEntry` -/

section Entry

/-! ### Proof obligation: the launch of `gerByEntryMat` is independent -/

/-- An injective layout of a matrix with `J` columns sends different work items `g < I * J` (the entry of the row
`g / J` and the column `g % J`) to different entries: the hypothesis of the independence of the launch of
`gerByEntryMat`. -/
theorem Lemmas.gerByEntry_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ g g' : Nat, g < I * J → g' < I * J →
      Update.gerDest (J : Int) (Layout.offZ l) (rowStride l) (colStride l) g
        = Update.gerDest (J : Int) (Layout.offZ l) (rowStride l) (colStride l) g' → g = g' := by
  intro g g' hg hg' he
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hg
  have hd : ∀ t : Nat, Update.gerDest (J : Int) (Layout.offZ l) (rowStride l) (colStride l) t
      = Layout.offZ l + ((t / J : Nat) : Int) * rowStride l + ((t % J : Nat) : Int) * colStride l := fun _ => rfl
  rw [hd, hd] at he
  have hq : ∀ t : Nat, t < I * J → t / J < I := fun t ht => Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨h1, h2⟩ := Lemmas.gerRows_dest_inj l hl _ _ _ _ (hq g hg) (Nat.mod_lt g hJ) (hq g' hg')
    (Nat.mod_lt g' hJ) he
  rw [← Nat.div_add_mod g J, ← Nat.div_add_mod g' J, h1, h2]

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` for a matrix, one work item per entry**, in place: one launch of `gerS` on the grid of
the `I * J` entries, the column fastest, with the offsets and the strides of the three layouts. Nothing is
gathered. -/
def gerByEntryMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerS.runInPlaceWith gerS.built rfl
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) ((I * J : Nat) : Grid) .here
    (Update.Lemmas.gerS_independent alpha _ _ _ _ _ _ _ _ _ _ _ (I * J) an (Lemmas.gerByEntry_dest_inj amap ha))
    (Update.Lemmas.gerS_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank, one work item per entry of a matrix**, in place: the
arguments of `gerByRows`. For a matrix (`rows` and `cols` of one axis each) one launch of `gerS` over the entries,
without gathers (`gerByEntryMat`); otherwise `gerGathered`. It is `gerGathered` (`Lemmas.gerByEntry_eq`). -/
def gerByEntry {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerByEntryMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerGathered alpha x xmap y ymap A amap ha

end Entry

end NumLean.KernelLang.Ops
