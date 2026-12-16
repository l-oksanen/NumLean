/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.TileC

/-!
# The tiles of the product on the host: what they compute

The theorems about `gemmTileC` (`Lib/Gemm/TileC.lean`), in the namespace `Gemm.Lemmas`, proved in
`Lib/Internal/Gemm/TileC.lean`:

* **`tileC_independent`**: the launch of `gemmTileC` is independent, for every size of tile, extents, strides of
  the operands, inputs, grid of groups and output size: the proposition that `Kernel.run` demands. Overlapping
  tiles do not store the entries they share twice: a tile stores an entry only if no tile before it on an axis has
  it;
* `evalGroup_tileC`, `outStores_tileC`: what a group and a launch store (`Gemm.tileCStores`), in every model;
* `tileC_store_mem`: every entry of every product of the batch is stored by the launch over
  `NB x ⌈J / tn⌉ x ⌈I / tm⌉` groups; `tileC_covers`: so every position is (the hypothesis of a fresh output that
  is not filled);
* `batch_pos_lt`: the entry `(i, j)` of the matrix `b` is inside the row-major batch (the index of the entries of
  the launches).

The entries of the launch `Gemm.tiledC` are `Gemm.Lemmas.getElem_tiledC` (`Lib/Gemm/EntryLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- **What a group of `gemmTileC` stores**, in every model and for every grid of `NB x GX x GY` groups: the stores
of its tile, `Gemm.tileCStores` for the matrix `g / (GX GY)` of the batch, the row `g mod GY` and the column
`g / GY mod GX` of tiles. -/
theorem Lemmas.evalGroup_tileC (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (g : Nat) :
    (gemmTileC tm tn).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] g
      = (tileCStores tm tn I J K alpha ao ab ar ac bo bb bg br bq A B (axisIndex [NB, GX, GY] g 3 0)
          (axisIndex [NB, GX, GY] g 3 2) (axisIndex [NB, GX, GY] g 3 1)).map fun p =>
          ({ τ := .real, target := .here, idx := p.1, val := p.2 } : Write R [.real]) :=
  Internal.evalGroup_tileC tm tn I J K NB GX GY alpha ao ab ar ac bo bb bg br bq A B g

/-- **The stores of a launch of `gemmTileC`** to the product, over a grid of `NB x GX x GY` groups: the stores of
the tiles, the group `g` being the tile in the row `g mod GY` and the column `g / GY mod GX` of tiles of the matrix
`g / (GX GY)` of the batch. -/
theorem Lemmas.outStores_tileC (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) :
    (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] 0
      = (List.range (NB * (GX * GY))).flatMap fun g =>
          tileCStores tm tn I J K alpha ao ab ar ac bo bb bg br bq A B (axisIndex [NB, GX, GY] g 3 0)
            (axisIndex [NB, GX, GY] g 3 2) (axisIndex [NB, GX, GY] g 3 1) :=
  Internal.outStores_tileC tm tn I J K NB GX GY alpha ao ab ar ac bo bb bg br bq A B

/-- **The launch of `gemmTileC` is independent**, for every size of tile, extents, strides of the operands,
inputs, grid of groups and output size: the proposition that `Kernel.run` demands. A position of the product is
stored by the one tile of its matrix that has it and no tile before it. -/
theorem Lemmas.tileC_independent (tm tn I J K NB GX GY : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int)
    (A B : BufView R .real) (m : Nat) :
    (gemmTileC tm tn).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ())) [NB, GX, GY] m :=
  Internal.tileC_independent tm tn I J K NB GX GY alpha ao ab ar ac bo bb bg br bq A B m

omit [ROps R] [SmallTensorOps R Rt] in
/-- **`B` read where it is**: with `bg = 0` and `bq = 1` the tiles read the entry `(k, j)` of the matrix `b` at
`bo + b * bb + k * br + j`, the position of a matrix whose columns have the stride `1`. -/
theorem Lemmas.readB_inPlace (tn J : Nat) (bo bb br : Int) (b k j : Nat) :
    Gemm.readB tn J bo bb 0 br 1 b k j = bo + (b : Int) * bb + (k : Int) * br + (j : Int) := by
  unfold Gemm.readB
  omega

omit [ROps R] [SmallTensorOps R Rt] in
/-- **`B` read from its panels**: with `bo = 0`, `bb = GX K tn`, `bg = K tn`, `br = tn`, `bq = 0` the tiles read
the entry `(k, j)` of the matrix `b` at `((b GX + j / tn) K + k) tn + (j - start)`: the scalar `j - start` of the
row `k` of the panel `j / tn` of the matrix `b`, where `gemmPackB` puts it (`start` is the first column of the
column of tiles `j / tn`). -/
theorem Lemmas.readB_panels (tn J K GX : Nat) (b k j : Nat) :
    Gemm.readB tn J 0 ((GX * K * tn : Nat) : Int) ((K * tn : Nat) : Int) (tn : Int) 0 b k j
      = (((b : Int) * (GX : Int) + ((j / tn : Nat) : Int)) * (K : Int) + (k : Int)) * (tn : Int)
        + ((j : Int) - Gemm.tileStart J tn (j / tn)) := by
  unfold Gemm.readB
  push_cast
  ring

omit [ROps R] [SmallTensorOps R Rt] in
/-- The entry `(i, j)` of the matrix `b` of a row-major batch of `N` matrices `I x J` is inside the batch. -/
theorem Lemmas.batch_pos_lt {N I J b i j : Nat} (hb : b < N) (hi : i < I) (hj : j < J) :
    b * (I * J) + (i * J + j) < N * (I * J) :=
  Internal.batch_pos_lt hb hi hj

/-- **The launch of `gemmTileC` stores every entry of the products**: for `0 < tm ≤ I`, `0 < tn ≤ J` and the grid
of `NB x ⌈J / tn⌉ x ⌈I / tm⌉` groups, the store of `alpha` times the fused fold of the terms of the entry `(i, j)`
of the matrix `b` (the operands read through their strides, `B` at `Gemm.readB`), at `b * (I * J) + (i * J + j)`,
is one of the stores of the launch. -/
theorem Lemmas.tileC_store_mem (tm tn I J K NB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I)
    (hj : j < J) :
    ((((b * (I * J) + (i * J + j) : Nat)) : Int),
        alpha * Update.fmaSum (fun k => A.read (ao + (b : Int) * ab + (i : Int) * ar + (k : Int) * ac))
          (fun k => B.read (Gemm.readB tn J bo bb bg br bq b k j)) K)
      ∈ (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ()))
          [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] 0 :=
  Internal.tileC_store_mem tm tn I J K NB htm htn hI hJ alpha ao ab ar ac bo bb bg br bq A B b i j hb hi hj

/-- **The launch of `gemmTileC` stores to every position of the products** (`NB` matrices `I x J`, `0 < tm ≤ I`,
`0 < tn ≤ J`, the grid of `NB x ⌈J / tn⌉ x ⌈I / tm⌉` groups): the hypothesis of a launch into a fresh output that
is not filled (`Kernel.runNewCovered`). -/
theorem Lemmas.tileC_covers (tm tn I J K NB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : BufView R .real) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) (A, (B, ()))
      [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] 0 :=
  Internal.tileC_covers tm tn I J K NB htm htn hI hJ alpha ao ab ar ac bo bb bg br bq A B d

end Gemm

end NumLean.KernelLang
