module

public import NumLean.Kernel.Lib.GerRowsLemmas
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernelP.Run

/-!
# The rank-one update of a matrix by rows or by columns, without a division and without gathers

`gerD alpha x xmap y ymap A amap ha` has the arguments of `Ops.gerR` (those of NumLean's `tensorGer`) and is the
same tensor (`Lemmas.gerD_eq`, `Ops/GerRowsLemmas.lean`):

* for a **matrix**, `rows = .leaf I` and `cols = .leaf J`, it is `gerMat`: **one launch in place** of a store
  kernel with a prelude (`Lib/GerRows.lean`). The layout of the matrix gives an offset and two strides
  (`Layout.offZ`, `rowStride`, `colStride`: row-major, column-major, strided), and the vectors are read through
  their one-axis layouts (`leafStride`): nothing is gathered and no entry is found by a division.
  * `gerRowsL`: the launch of `gerRows` on the grid of the `I` rows; the work item of a row stores its `J`
    entries. Taken when the stride of the columns is at most the stride of the rows (a row-major matrix): the
    loop of the slots then walks the matrix with the smaller stride;
  * `gerColsL`: the launch of `gerCols` on the grid of the `J` columns; the work item of a column stores its `I`
    entries. Taken otherwise (a column-major matrix);
* for shapes of any other rank it is `Ops.gerR` (two gathers and a launch of `gerK`).

The theorems are in `Ops/GerRowsLemmas.lean`, proved in `Ops/Internal/GerRows.lean`.

Proof obligations kept here, for `gerRowsL` and `gerColsL` (the independence of the launch, from the injectivity
of the layout): `Lemmas.pos_mat` (the entry of a row and a column in the layout of a matrix is the offset plus
the two strides), `Lemmas.gerRows_dest_inj`, `Lemmas.gerCols_dest_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-- The stride of a layout of one axis, as an integer of a kernel. -/
@[inline] def leafStride {e n : Nat} (l : Layout (.leaf e) h(n)) : Int :=
  ((l.stride.toScalar.toScalar : Nat) : Int)

/-- The stride of the rows of a layout of a matrix: from an entry to the entry below it. -/
@[inline] def rowStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.fst.toScalar.toScalar : Nat) : Int)

/-- The stride of the columns of a layout of a matrix: from an entry to the entry on its right. -/
@[inline] def colStride {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) : Int :=
  ((l.stride.snd.toScalar.toScalar : Nat) : Int)

/-! ### Proof obligations: the launches of `gerRowsL` and `gerColsL` are independent -/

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
hypothesis of the independence of the launch of `gerRowsL`. -/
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
launch of `gerColsL`. -/
theorem Lemmas.gerCols_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
    ∀ j s j' s' : Nat, j < J → s < I → j' < J → s' < I →
      Layout.offZ l + (s : Int) * rowStride l + (j : Int) * colStride l
        = Layout.offZ l + (s' : Int) * rowStride l + (j' : Int) * colStride l → j = j' ∧ s = s' :=
  fun j s j' s' hj hs hj' hs' he => (Lemmas.gerRows_dest_inj l hl s j s' j' hs hj hs' hj' he).symm

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`A := alpha x yᵀ + A` for a matrix, by rows**, in place: one launch of `gerRows` on the grid of the rows,
with the offsets and the strides of the three layouts. Nothing is gathered. -/
def gerRowsL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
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
def gerColsL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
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
def gerMat {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  if colStride amap ≤ rowStride amap then gerRowsL alpha x xmap y ymap A amap ha
  else gerColsL alpha x xmap y ymap A amap ha

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank**, in place: what NumLean's `tensorGer` takes. For a
matrix (`rows` and `cols` of one axis each) one launch by rows or by columns, without gathers and without a
division (`gerMat`); otherwise `gerR`. It is `gerR` (`Lemmas.gerD_eq`). -/
def gerD {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn))
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerMat alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerR alpha x xmap y ymap A amap ha

end NumLean.KernelLang.Ops
