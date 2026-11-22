module

public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.GerRows

/-!
# The rank-one update of a matrix, one work item per entry

`gerDE alpha x xmap y ymap A amap ha` has the arguments of `Ops.gerR` and `Ops.gerD` and is the same tensor
(`Lemmas.gerDE_eq`, `Ops/GerELemmas.lean`):

* for a **matrix**, `rows = .leaf I` and `cols = .leaf J`, it is `gerEL`: **one launch in place** of the store
  kernel `gerS` (`Lib/Update.lean`) on the grid of the `I * J` entries, one work item per entry, the column
  fastest: the work item `g` is the entry of the row `g / J` and the column `g % J`. The layout of the matrix gives
  an offset and two strides (`Layout.offZ`, `rowStride`, `colStride`) and the vectors are read through their
  one-axis layouts (`leafStride`): nothing is gathered. The parameters are those of `gerRowsL`;
* for shapes of any other rank it is `Ops.gerR` (two gathers and a launch of `gerK`).

This is the form for a GPU: `gerRowsL` and `gerColsL` (`Ops/GerRows.lean`) have one work item per row or per
column, few work items whose neighbours stride by a row; here neighbouring work items store neighbouring entries
of a row-major matrix. An entry stores the same expression as in `gerRowsL`,
`fma(alpha * x[xo + i xs], y[yo + j ys], A[ao + i ar + j ac])`, so the two agree bit for bit.

The theorems are in `Ops/GerELemmas.lean`, proved in `Ops/Internal/GerE.lean`.

Proof obligation kept here, for `gerEL` (the independence of the launch, from the injectivity of the layout):
`Lemmas.gerE_dest_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-! ### Proof obligation: the launch of `gerEL` is independent -/

/-- An injective layout of a matrix with `J` columns sends different work items `g < I * J` (the entry of the row
`g / J` and the column `g % J`) to different entries: the hypothesis of the independence of the launch of
`gerEL`. -/
theorem Lemmas.gerE_dest_inj {I J n : Nat} (l : Layout (.prod (.leaf I) (.leaf J)) h(n)) (hl : l.Injective) :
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
def gerEL {I J an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout (.leaf I) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf J) h(yn)) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf J)) h(an))
    (ha : amap.Injective) : R^[an] :=
  gerS.runInPlaceWith gerS.built rfl
    (alpha, ((J : Int), (Layout.offZ xmap, (leafStride xmap, (Layout.offZ ymap, (leafStride ymap,
      (Layout.offZ amap, (rowStride amap, (colStride amap, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) ((I * J : Nat) : Grid) .here
    (Update.Lemmas.gerS_independent alpha _ _ _ _ _ _ _ _ _ _ _ (I * J) an (Lemmas.gerE_dest_inj amap ha))
    (Update.Lemmas.gerS_inPlace alpha _ _ _ _ _ _ _ _ _ _ _ _ an)

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`A := alpha x yᵀ + A` through layouts of any rank, one work item per entry of a matrix**, in place: the
arguments of `gerD`. For a matrix (`rows` and `cols` of one axis each) one launch of `gerS` over the entries,
without gathers (`gerEL`); otherwise `gerR`. It is `gerR` (`Lemmas.gerDE_eq`). -/
def gerDE {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  match rr, rows, rc, cols, xmap, ymap, amap, ha with
  | _, .leaf _, _, .leaf _, xmap, ymap, amap, ha => gerEL alpha x xmap y ymap A amap ha
  | _, _, _, _, xmap, ymap, amap, ha => gerR alpha x xmap y ymap A amap ha

end NumLean.KernelLang.Ops
