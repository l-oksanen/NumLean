/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.TileCP

/-!
# The tiles on packed panels of `B`: what they compute

The theorems about `gemmPackB` and `gemmTileCP` (`Lib/Gemm/TileCP.lean`), in the namespace `Gemm.Lemmas`, proved in
`Lib/Internal/Gemm/TileCP.lean`:

* **`tileCP_independent`**, **`packB_independent`**: both launches are independent (the tiles over a grid
  `[YB, GX, MB]`, the panels over `[K, ⌈J / tn⌉]`), for every size of tile and panel, extents and inputs;
* `evalGroup_tileCP`, `outStores_tileCP` (`Gemm.tileCPStores`), `evalGroup_packB`, `outStores_packB`
  (`Gemm.packStores`): what a group and a launch store, in every model;
* `tileCP_store_mem`: every entry of the product is stored, its terms read from the panel of its tile column;
  `packB_store_mem`: the panels hold `B[k, j]` where `gemmTileCP` reads it;
* `tileCP_covers`, `packB_covers`: every position of the product and of the panels is stored (the hypothesis of a
  fresh output that is not filled, `Kernel.runNewCovered`).

The entries of the launch `Gemm.tiledCP` are `Gemm.Lemmas.getElem_tiledCP` (`Lib/Gemm/PackedLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- **The launch of `gemmTileCP` is independent** over a grid `[YB, GX, MB]`, for every size of tile, extents,
inputs, grid and output size: the groups are distinct tiles, whose positions are those of `gemmTileC`. -/
theorem Lemmas.tileCP_independent (tm tn I J K YB GX MB : Nat) (alpha : R) (A Bp : BufView R .real) (m : Nat) :
    (gemmTileCP tm tn).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (Bp, ()))
      [YB, GX, MB] m :=
  Internal.tileCP_independent tm tn I J K YB GX MB alpha A Bp m

/-- **The launch of `gemmTileCP` stores every entry of the product**, over a grid `[YB, ⌈J / tn⌉, MB]` whose
blocks cover the rows of tiles, the term `k` read from the panel of the tile column `j / tn` at its column
`j - start`. -/
theorem Lemmas.tileCP_store_mem (tm tn I J K YB MB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I)
    (hJ : tn ≤ J) (hMB : 0 < MB) (hcov : (I + tm - 1) / tm ≤ YB * MB) (alpha : R) (A Bp : BufView R .real) (i j : Nat) (hi : i < I) (hj : j < J) :
    ((((i * J + j : Nat)) : Int), alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
        (fun k => Bp.read ((((j / tn : Nat) : Int) * (K : Int) + (k : Int)) * (tn : Int)
          + ((j - min (j / tn * tn) (J - tn) : Nat) : Int))) K)
      ∈ (gemmTileCP tm tn).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (Bp, ()))
          [YB, (J + tn - 1) / tn, MB] 0 :=
  Internal.tileCP_store_mem tm tn I J K YB MB htm htn hI hJ hMB hcov alpha A Bp i j hi hj

/-- **The launch of `gemmPackB` is independent** over the grid `[NB, K, GX]`, for every offset and strides of `B`. -/
theorem Lemmas.packB_independent (tn J K NB GX : Nat) (bo bb br bc : Int) (B : BufView R .real) (m : Nat) :
    (gemmPackB tn).Independent (R := R) ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) (B, ()) [NB, K, GX] m :=
  Internal.packB_independent tn J K NB GX bo bb br bc B m

/-- **The launch of `gemmPackB` stores the entry `(k, j)` of the matrix `b` of `B`** (read at
`bo + b bb + k br + j bc`) **where the tiles read it**: at `((b ⌈J / tn⌉ + j / tn) K + k) tn + (j - start)` of the
panels (`Gemm.Lemmas.readB_panels`; with `b = 0`, where `gemmTileCP` reads it). -/
theorem Lemmas.packB_store_mem (tn J K NB : Nat) (htn : 0 < tn) (hJ : tn ≤ J) (bo bb br bc : Int)
    (B : BufView R .real) (b j k : Nat) (hb : b < NB) (hj : j < J) (hk : k < K) :
    (((((b * ((J + tn - 1) / tn) + j / tn) * K + k) * tn + (j - min (j / tn * tn) (J - tn)) : Nat) : Int),
        B.read (bo + (b : Int) * bb + (k : Int) * br + (j : Int) * bc))
      ∈ (gemmPackB tn).outStores (R := R) ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) (B, ()) [NB, K, (J + tn - 1) / tn] 0 :=
  Internal.packB_store_mem tn J K NB htn hJ bo bb br bc B b j k hb hj hk

/-- **The launch of `gemmTileCP` stores to every position of the product** over a grid `[YB, ⌈J / tn⌉, MB]` whose
blocks cover the rows of tiles: the hypothesis of `Kernel.runNewCovered`. -/
theorem Lemmas.tileCP_covers (tm tn I J K YB MB : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I)
    (hJ : tn ≤ J) (hMB : 0 < MB) (hcov : (I + tm - 1) / tm ≤ YB * MB) (alpha : R) (A Bp : BufView R .real)
    (d : Fin (I * J)) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmTileCP tm tn).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (Bp, ())) [YB, (J + tn - 1) / tn, MB] 0 :=
  Internal.tileCP_covers tm tn I J K YB MB htm htn hI hJ hMB hcov alpha A Bp d

/-- **The launch of `gemmPackB` stores to every position of the panels** (`NB ⌈J / tn⌉ K tn` scalars, the grid
`[NB, K, ⌈J / tn⌉]`, for every `J`): the hypothesis of `Kernel.runNewCovered`. -/
theorem Lemmas.packB_covers (tn J K NB : Nat) (htn : 0 < tn) (bo bb br bc : Int) (B : BufView R .real)
    (d : Fin (NB * ((J + tn - 1) / tn * K * tn))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmPackB tn).outStores (R := R) ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) (B, ())
      [NB, K, (J + tn - 1) / tn] 0 :=
  Internal.packB_covers tn J K NB htn bo bb br bc B d

end Gemm

end NumLean.KernelLang
