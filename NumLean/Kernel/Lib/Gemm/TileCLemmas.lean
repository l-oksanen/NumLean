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

* **`tileC_independent`**: the launch of `gemmTileC` is independent, for every size of tile, extents, inputs,
  grid of groups and output size: the proposition that `Kernel.run` demands. Overlapping tiles do not store the
  entries they share twice: a tile stores an entry only if no tile before it on an axis has it;
* `evalGroup_tileC`, `outStores_tileC`: what a group and a launch store (`Gemm.tileCStores`), in every model;
* `tileC_store_mem`: every entry of the product is stored by the launch over `⌈J / tn⌉ x ⌈I / tm⌉` groups;
  `tileC_covers`: so every position is (the hypothesis of a fresh output that is not filled).

The entries of the launch `Gemm.tiledC` are `Gemm.Lemmas.getElem_tiledC` (`Lib/Gemm/EntryLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- **What a group of `gemmTileC` stores**, in every model and for every grid of `GX x GY` groups: the stores of
its tile, `Gemm.tileCStores` for the row `g mod GY` and the column `g / GY` of tiles. -/
theorem Lemmas.evalGroup_tileC (tm tn I J K GX GY : Nat) (alpha : R) (A B : BufView R .real) (g : Nat) :
    (gemmTileC tm tn).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [GX, GY] g
      = (tileCStores tm tn I J K alpha A B (axisIndex [GX, GY] g 2 1) (axisIndex [GX, GY] g 2 0)).map fun p =>
          ({ τ := .real, target := .here, idx := p.1, val := p.2 } : Write R [.real]) :=
  Internal.evalGroup_tileC tm tn I J K GX GY alpha A B g

/-- **The stores of a launch of `gemmTileC`** to the product, over a grid of `GX x GY` groups: the stores of the
tiles, the group `g` being the tile in the row `g mod GY` and the column `g / GY` of tiles. -/
theorem Lemmas.outStores_tileC (tm tn I J K GX GY : Nat) (alpha : R) (A B : BufView R .real) :
    (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [GX, GY] 0
      = (List.range (GX * GY)).flatMap fun g =>
          tileCStores tm tn I J K alpha A B (axisIndex [GX, GY] g 2 1) (axisIndex [GX, GY] g 2 0) :=
  Internal.outStores_tileC tm tn I J K GX GY alpha A B

/-- **The launch of `gemmTileC` is independent**, for every size of tile, extents, inputs, grid of groups and
output size: the proposition that `Kernel.run` demands. A position of the product is stored by the one tile that
has it and no tile before it. -/
theorem Lemmas.tileC_independent (tm tn I J K GX GY : Nat) (alpha : R) (A B : BufView R .real) (m : Nat) :
    (gemmTileC tm tn).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
      [GX, GY] m :=
  Internal.tileC_independent tm tn I J K GX GY alpha A B m

/-- **The launch of `gemmTileC` stores every entry of the product**: for `0 < tm ≤ I`, `0 < tn ≤ J` and the grid
of `⌈J / tn⌉ x ⌈I / tm⌉` groups, the store of `alpha` times the fused fold of the terms of the entry `(i, j)`, at
`i * J + j`, is one of the stores of the launch. -/
theorem Lemmas.tileC_store_mem (tm tn I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (A B : BufView R .real) (i j : Nat) (hi : i < I) (hj : j < J) :
    ((((i * J + j : Nat)) : Int), alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
        (fun k => B.read (((k * J + j : Nat) : Int))) K)
      ∈ (gemmTileC tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
          [(J + tn - 1) / tn, (I + tm - 1) / tm] 0 :=
  Internal.tileC_store_mem tm tn I J K htm htn hI hJ alpha A B i j hi hj

/-- **The launch of `gemmTileC` stores to every position of the product** (`I x J`, `0 < tm ≤ I`, `0 < tn ≤ J`, the
grid of `⌈J / tn⌉ x ⌈I / tm⌉` groups): the hypothesis of a launch into a fresh output that is not filled
(`Host.Code.runNew`, `Kernel.runNewCovered`). -/
theorem Lemmas.tileC_covers (tm tn I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (A B : BufView R .real) (d : Fin (I * J)) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmTileC tm tn).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [(J + tn - 1) / tn, (I + tm - 1) / tm] 0 :=
  Internal.tileC_covers tm tn I J K htm htn hI hJ alpha A B d

end Gemm

end NumLean.KernelLang
