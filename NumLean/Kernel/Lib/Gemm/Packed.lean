/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.TileCPLemmas

/-!
# The matrix product on packed panels of `B`: the launches

* `Gemm.packB tn NB J K bo bb br bc B`: the panels of a batch of `NB` matrices `B`, the entry `(k, j)` of the matrix
  `b` at `bo + b bb + k br + j bc`, one launch of `gemmPackB` (`Lib/Gemm/TileCP.lean`); read where the tiles read
  them, they are the entries of `B` (`Gemm.Lemmas.read_packB`);
* `Gemm.tiledCP tm tn I J K alpha A bo br bc B`: the panels of one matrix, then one launch of `gemmTileCP`. Its
  entries are those of `Gemm.tiledC` (`Lib/Gemm/Entry.lean`), bit for bit: `Gemm.Lemmas.getElem_tiledCP`
  (`Lib/Gemm/PackedLemmas.lean`).

Both are the host's, for large products and for a `B` without consecutive columns (`Host.Ops.tiledCP`,
`Host.Ops.tiledPanels`, `Kernel/Host/Ops/Gemm.lean`).

* `Gemm.rowBlocks GY mb`: the blocks of the rows of tiles of a launch of `gemmTileCP`.

Proof obligation kept here: `Gemm.Lemmas.rowBlocks_cover` (the blocks cover the rows of tiles).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The panels of a batch of `NB` matrices `B` of `K x J`**, the entry `(k, j)` of the matrix `b` at
`bo + b bb + k br + j bc` of `B` (any strides): one launch of `gemmPackB tn` over the grid `[NB, K, ⌈J / tn⌉]` into
`NB ⌈J / tn⌉ K tn` scalars (`Lib/Gemm/TileCP.lean`). For `0 < tn ≤ J`; read where the tiles read them
(`gemmTileC` with `Gemm.Lemmas.readB_panels`, `gemmTileCP`), they are the entries of `B`
(`Gemm.Lemmas.packB_store_mem`). -/
@[jit_unfold]
def Gemm.packB (tn NB J K : Nat) (bo bb br bc : Int) (B : AnyBuf R .real) :
    Tensor R (Fin (NB * ((J + tn - 1) / tn * K * tn))) :=
  (gemmPackB tn).run ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) (B, ()) [NB, K, (J + tn - 1) / tn] (Tensor.ofFn fun _ => 0)
    (Gemm.Lemmas.packB_independent tn J K NB _ bo bb br bc B.view _)

/-- **The blocks of the rows of tiles** for `GY` rows of tiles and about `mb` of them per block: `(YB, MB)`, `YB`
blocks of `MB` rows of tiles, as even as they can be (`YB = ⌈GY / mb⌉`, `MB = ⌈GY / YB⌉`, so that at most `YB - 1`
rows of tiles beyond the last are run, which store nothing). `mb = 0` is one block of every row of tiles: the order
of `gemmTileC`. They cover the rows of tiles (`Gemm.Lemmas.rowBlocks_cover`). -/
def Gemm.rowBlocks (GY mb : Nat) : Nat × Nat :=
  let YB := if mb = 0 then 1 else max 1 ((GY + mb - 1) / mb)
  (YB, (GY + YB - 1) / YB)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [ROps R] [SmallTensorOps R Rt] in
/-- **The blocks of `Gemm.rowBlocks` cover the rows of tiles**, and a block has a row of tiles when there is one. -/
theorem Gemm.Lemmas.rowBlocks_cover (GY mb : Nat) (hGY : 0 < GY) :
    0 < (Gemm.rowBlocks GY mb).2 ∧ GY ≤ (Gemm.rowBlocks GY mb).1 * (Gemm.rowBlocks GY mb).2 := by
  unfold Gemm.rowBlocks
  generalize hY : (if mb = 0 then 1 else max 1 ((GY + mb - 1) / mb)) = YB
  have hYB : 0 < YB := by
    rw [← hY]
    split
    · omega
    · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have e1 := Nat.div_add_mod (GY + YB - 1) YB
  have e2 := Nat.mod_lt (GY + YB - 1) hYB
  dsimp only
  constructor
  · exact Nat.div_pos (by omega) hYB
  · generalize YB * ((GY + YB - 1) / YB) = P at e1 ⊢
    omega

/-- **`Gemm.tiledC` on the panels of `B`**: `alpha` times the product of a row-major matrix `A` given flat and a
matrix `B` through any strides (the entry `(k, j)` at `bo + k br + j bc`), by tiles of `tm x tn` stored into the
product, `B` read from its panels (`Gemm.packB`), the rows of tiles in blocks of about `mb` (`Gemm.rowBlocks`; `0`:
one block). Two launches: the panels, then `gemmTileCP` over the grid `[YB, ⌈J / tn⌉, MB]`. For `0 < tm ≤ I` and
`0 < tn ≤ J` its entries are those of `Gemm.tiledC`, bit for bit, for every `mb` (`Gemm.Lemmas.getElem_tiledCP`). -/
@[jit_unfold]
def Gemm.tiledCP (tm tn mb I J K : Nat) (alpha : R) (A : AnyBuf R .real) (bo br bc : Int) (B : AnyBuf R .real) :
    Tensor R (Fin (I * J)) :=
  (gemmTileCP tm tn).run ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
    (A, (AnyBuf.ofTensor (Gemm.packB tn 1 J K bo 0 br bc B), ()))
    [(Gemm.rowBlocks ((I + tm - 1) / tm) mb).1, (J + tn - 1) / tn, (Gemm.rowBlocks ((I + tm - 1) / tm) mb).2]
    (Tensor.ofFn fun _ => 0)
    (Gemm.Lemmas.tileCP_independent tm tn I J K _ _ _ alpha A.view
      (AnyBuf.ofTensor (Gemm.packB tn 1 J K bo 0 br bc B)).view (I * J))

end NumLean.KernelLang
