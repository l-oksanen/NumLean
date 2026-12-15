/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Update.LayoutLemmas
public import NumLean.Kernel.Lib.GerRowsLemmas
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The rank-one update: `gerGathered`, `gerByEntry`, `gerByRows`

`A[amap (i, j)] := A[…] + alpha * x[xmap i] * y[ymap j]` for the indices `i` of `rows` and `j` of `cols`: the
arguments of NumLean's `tensorGer`. **Three operations, the same tensor in every model**
(`Ops.Lemmas.gerByEntry_eq`, `gerByRows_eq`: each is `gerGathered`; `Ops/GerLemmas.lean`):

| operation | for a matrix (`rows = .leaf I`, `cols = .leaf J`) | other shapes | who runs it |
|---|---|---|---|
| `gerGathered` | the two vectors gathered (`Layout.gather`), then one launch of `gerN` over the normalised axes of the layout of `A` | the same | the fallback of the other two |
| `gerByEntry` | `gerByEntryMat`: one launch of `gerS` in place over the two axes of the matrix, a work item per entry, the column fastest | `gerGathered` | a device (`tensorRingOpsByLanes`), the host specification (`Host.tensorRingOpsSpec`) |
| `gerByRows` | `gerByRowsMat`: one launch in place, a work item per row (`gerRowsMat`) or per column (`gerColsMat`) | `gerGathered` | what the host compiles |

For a matrix the layout gives an offset and two strides (`Layout.offZ`, `Layout.rowStride`, `Layout.colStride`:
row-major, column-major, strided) and the vectors are read through their one-axis layouts (`Layout.leafStride`):
nothing is gathered and no entry is found by a division. `gerByEntry` is the form for a GPU: neighbouring work
items store neighbouring entries of a row-major matrix; `gerByRows` the form for a CPU: the loop of the slots walks
the matrix with the smaller stride (by rows when the stride of the columns is at most the stride of the rows). An
entry stores the same expression in all of them, `fma(alpha * x[xo + i xs], y[yo + j ys], A[ao + i ar + j ac])`.

The theorems are in `Ops/GerLemmas.lean`, proved in `Ops/Internal/Ger.lean`.

Proof obligations kept here (the independence of the launches, from the injectivity of the layout):
`Lemmas.ger_posA`, `ger_posA_inj`, `gerCols_dest_inj`, `gerByEntry_dest_inj` (with `Layout.Lemmas.mat_inj`,
`Run/LayoutLemmas.lean`).

Compiled counterpart: `Host.Ops.gerByRows` (`Host/Ops/Ger.lean`) and `Host.Ops.gerGathered` (`Host/Ops.lean`),
joined by `Host.Ops.Lemmas.gerByRows_eq`, `gerGathered_eq`. `gerByEntry` has none: a device backend runs it, and
the host specification is joined to the compiled `gerByRows` by `Ops.Lemmas.gerByEntry_eq_gerByRows`.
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
    (Axes.Lemmas.length_strsZ amap) i (by rw [← HTuple.Lemmas.numel_eq_prod]; exact hi)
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

/-- **`A := alpha x yᵀ + A` through layouts of any rank**, in place: what NumLean's `tensorGer` takes. The two
vectors are gathered to row-major tensors, then one launch of `gerN` over the normalised axes of the layout of `A`
updates the entries. -/
@[jit_unfold]
def gerGathered {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  (gerN (Layout.grid1 amap).dims.length).runInPlace (K := gerN.built _) (alpha, Env.ints (gerInts amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), (AnyBuf.ofTensor (Layout.gather y ymap), ())))
    (Layout.grid1 amap) .here
    (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Lemmas.ger_posA_inj amap ha))
    (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)

end Gathered

/-! ## A matrix by rows or by columns: `gerByRows` -/

section Rows

/-! ### Proof obligations: the launches of `gerRowsMat` and `gerColsMat` are independent -/

/-- An injective layout of a matrix sends different pairs of a column (the work item) and a row (the slot) to
different entries (`Layout.Lemmas.mat_inj` with the two swapped): the hypothesis of the independence of the launch
of `gerColsMat`. -/
theorem Lemmas.gerCols_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ j s j' s' : Nat, j < J → s < I → j' < J → s' < I →
      Layout.offZ l + (s : Int) * Layout.rowStride l + (j : Int) * Layout.colStride l
        = Layout.offZ l + (s' : Int) * Layout.rowStride l + (j' : Int) * Layout.colStride l → j = j' ∧ s = s' :=
  fun j s j' s' hj hs hj' hs' he => (Layout.Lemmas.mat_inj l hl s j s' j' hs hj hs' hj' he).symm

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` for a matrix, by rows**, in place: one launch of `gerRows` on the grid of the rows,
with the offsets and the strides of the three layouts as arguments (`StoreKernel.runOperands`: on the host nothing is built for
them). Nothing is gathered. -/
@[jit_unfold]
def gerRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerRows.runOperands gerRowsK rfl true 8 2 rfl rfl alpha (J : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) A x y true I
    (Update.Lemmas.gerRows_independent alpha J _ _ _ _ _ _ _ _ _ _ _ an (Layout.Lemmas.mat_inj amap ha))
    (Update.Lemmas.gerRows_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- **`A := alpha x yᵀ + A` for a matrix, by columns**, in place: one launch of `gerCols` on the grid of the
columns, as `gerRowsMat`. Nothing is gathered. -/
@[jit_unfold]
def gerColsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerCols.runOperands gerColsK rfl true 8 2 rfl rfl alpha (I : Int) (Layout.offZ xmap) (Layout.leafStride xmap) (Layout.offZ ymap)
    (Layout.leafStride ymap) (Layout.offZ amap) (Layout.rowStride amap) (Layout.colStride amap) A x y true J
    (Update.Lemmas.gerCols_independent alpha I _ _ _ _ _ _ _ _ _ _ _ an (Lemmas.gerCols_dest_inj amap ha))
    (Update.Lemmas.gerCols_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

/-- **`A := alpha x yᵀ + A` for a matrix**, in place, by one launch: by rows when the stride of the columns is
at most the stride of the rows (a row-major matrix), by columns otherwise (a column-major matrix), so that the
loop of the slots walks the matrix with the smaller stride. -/
@[jit_unfold]
def gerByRowsMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  if Layout.colStride amap ≤ Layout.rowStride amap then gerRowsMat alpha x xmap y ymap A amap ha
  else gerColsMat alpha x xmap y ymap A amap ha

/-- The entries of a matrix from which `gerByRows` gathers a strided vector first: `64 x 64`, where the gather wins (f64); it
loses 3.5 times at `16 x 16`. -/
def gerGatherFrom : Nat := 4096

/-- **`y` is gathered first** (`gerByRows`): the launch goes by rows (`gerByRowsMat`), the columns of `A` have the
stride `1` and `y` has not. Gathered, `y` is read with vector loads like the row of `A`; in place, every entry of
`y` is loaded by itself. The gather is one pass over `J` entries and one launch, so only for a matrix of
`gerGatherFrom` entries or more. -/
@[inline] def gerGatherY {I J an yn : Nat} (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ymap : Layout (.leaf J) h(yn)) : Bool :=
  decide (gerGatherFrom ≤ I * J) && decide (Layout.colStride amap ≤ Layout.rowStride amap) && Layout.colStride amap == 1 &&
    Layout.leafStride ymap != 1

/-- **`x` is gathered first** (`gerByRows`): the launch goes by columns, the rows of `A` have the stride `1` and `x`
has not (`gerGatherY` with the roles of the rows and the columns swapped). -/
@[inline] def gerGatherX {I J an xn : Nat} (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (xmap : Layout (.leaf I) h(xn)) : Bool :=
  decide (gerGatherFrom ≤ I * J) && decide (Layout.rowStride amap < Layout.colStride amap) && Layout.rowStride amap == 1 &&
    Layout.leafStride xmap != 1

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank**, in place: what NumLean's `tensorGer` takes. For a
matrix (`rows` and `cols` of one axis each) one launch by rows or by columns, without a division (`gerByRowsMat`), after a
gather of the vector that the launch reads along the consecutive entries of `A` when that vector is strided
(`gerGatherY`, `gerGatherX`); otherwise `gerGathered`. It is `gerGathered` (`Lemmas.gerByRows_eq`). -/
@[jit_unfold]
def gerByRows {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf I, _, .leaf J, xmap, ymap, amap, ha =>
    if gerGatherY amap ymap then
      gerByRowsMat alpha x xmap (Layout.gather y ymap) (Layout.rowMajor (.leaf J)) A amap ha
    else if gerGatherX amap xmap then
      gerByRowsMat alpha (Layout.gather x xmap) (Layout.rowMajor (.leaf I)) y ymap A amap ha
    else gerByRowsMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerGathered alpha x xmap y ymap A amap ha

end Rows

/-! ## A matrix with a work item per entry: `gerByEntry` -/

section Entry

/-! ### Proof obligation: the launch of `gerByEntryMat` is independent -/

/-- An injective layout of a matrix with `J` columns sends different work items `g < I * J` (the entry of the row
`g / J` and the column `g % J` of a launch over `I x J`) to different entries: the hypothesis of the independence
of the launch of `gerByEntryMat`. -/
theorem Lemmas.gerByEntry_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ g g' : Nat, g < I * J → g' < I * J →
      Update.gerDest J (Layout.offZ l) (Layout.rowStride l) (Layout.colStride l) g
        = Update.gerDest J (Layout.offZ l) (Layout.rowStride l) (Layout.colStride l) g' → g = g' := by
  intro g g' hg hg' he
  have hJ : 0 < J := Nat.pos_of_ne_zero fun h => by simp [h] at hg
  have hq : ∀ t : Nat, t < I * J → t / J < I := fun t ht => Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  obtain ⟨h1, h2⟩ := Layout.Lemmas.mat_inj l hl _ _ _ _ (hq g hg) (Nat.mod_lt g hJ) (hq g' hg')
    (Nat.mod_lt g' hJ) he
  rw [← Nat.div_add_mod g J, ← Nat.div_add_mod g' J, h1, h2]

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` for a matrix, one work item per entry**, in place: one launch of `gerS` over the two
axes `I x J` (the column fastest), with the offsets and the strides of the three layouts. Nothing is gathered and
nothing is divided. -/
@[jit_unfold]
def gerByEntryMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerS.runInPlace (K := gerS.built)
    (alpha, (Layout.offZ xmap, (Layout.leafStride xmap, (Layout.offZ ymap, (Layout.leafStride ymap,
      (Layout.offZ amap, (Layout.rowStride amap, (Layout.colStride amap, ()))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) (Grid.ofDims [I, J]) .here
    (Update.Lemmas.gerS_independent alpha _ _ _ _ _ _ _ _ _ _ I J an (Lemmas.gerByEntry_dest_inj amap ha))
    (Update.Lemmas.gerS_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ an)

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank, one work item per entry of a matrix**, in place: the
arguments of `gerByRows`. For a matrix (`rows` and `cols` of one axis each) one launch of `gerS` over the entries,
without gathers (`gerByEntryMat`); otherwise `gerGathered`. It is `gerGathered` (`Lemmas.gerByEntry_eq`). -/
@[jit_unfold]
def gerByEntry {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerByEntryMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerGathered alpha x xmap y ymap A amap ha

end Entry

end NumLean.KernelLang.Ops
