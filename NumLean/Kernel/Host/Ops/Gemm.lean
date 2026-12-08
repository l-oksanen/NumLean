/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.Packed

/-!
# The matrix product of the host, by tiles: `Host.gemmNewByTiles`, `Host.gemmByTiles`

The compiled counterpart of the plain matrix product `Ops.gemmNew`, `Ops.gemm` (`Kernel/Ops/Gemm.lean`). It is not
a copy of it launch for launch: the plain product computes an entry per work item, this one a tile.

`Host.gemmNewByTiles L alpha A amap B bmap`: the arguments of `Ops.gemmNew` (NumLean's `tensorGemmNew` without the
conjugation flags) and the codes `L : Host.GemmCodes R`; **the same tensor as `Ops.gemmNew`**
(`Host.Lemmas.gemmNewByTiles_eq`, `Host/Ops/GemmLemmas.lean`), computed

* with room for a tile (`Host.GemmCodes.pick`), with a batch or without (`Host.Ops.tiledAuto`): by tiles,
  `Host.Ops.tiledC` (one launch of `gemmTileC` over the tiles of every matrix of the batch, whose tiles store into
  the product, `B` read in place), or with `B` packed into panels first (`gemmPackB`, the panels of every matrix of
  the batch): `Host.Ops.tiledCP` (one matrix with `A` row-major from position `0`: the tiles read the panels by
  `gemmTileCP`, the rows of tiles in blocks) or `Host.Ops.tiledPanels` (the tiles of the whole batch by `gemmTileC`
  reading the panels). `B` is packed from the work `Host.GemmCodes.packFrom` of one product on for a product on one
  thread, from a footprint of `B` relative to the L3 cache (`Host.GemmCodes.packPar`) for a product on several
  threads (tuning entries), and always when its columns are not consecutive;
* smaller than a tile: entry by entry, `Host.Ops.entries` (one launch of `gemmEntryA`) without a batch,
  `gemmBatch` (one launch) with one.

`Host.gemmByTiles L alpha beta A amap B bmap C cmap hc` is the product into a destination layout, the arguments of
`Ops.gemm` (NumLean's `tensorGemm`), **the same tensor as `Ops.gemm`** (`Host.Lemmas.gemmByTiles_eq`): the fresh
product, which is the result when the destination is row-major from position 0 and `beta` is not given, and is
put into the destination by one launch otherwise.

**An operand is read where it is** when its layout is row-major from position 0 (`Layout.plain`) or reads each of
its three groups of axes (the batch, the rows, the columns) as one axis with a stride (`Layout.matStrides`: a
transposed, strided, offset or shared operand): the tiles read `A` through its offset and strides, and `B` too when
its columns are consecutive, else from the panels, which copy it through its strides (`Host.Ops.matSource`; walks
over the strides, no list and no launch). Another operand (a group of axes that is not one axis, as a group of rank
2 stored column-major) is gathered first (`Host.Ops.rowMajorBuf`, one launch of `gatherN`), and so is every operand
that is not plain in a product without room for a tile (`entries`, `gemmBatch` read row-major operands).

`Host.Tile R` is one size of tile with its compiled kernel; `Host.GemmCodes R` is the three sizes of a
scalar (two for a CPU with AVX-512, one for 256-bit vectors), the flag of the CPU, the code of `gemmEntryA` and
the codes of the library (`Host/Codes.lean`); `Host.gemmCodes32` and `Host.gemmCodes64` (`Host/Lib.lean`) are the two
values.

`Layout.plain` and its specification are in `Run/Layout.lean`. Proof obligations kept here:
`Host.Lemmas.numel_of_batch_one` (without a batch the product has the entries of one matrix), for the type of
`Host.gemmNewByTiles`; `Host.Ops.Lemmas.rowTiles_pos` (a matrix with room for a tile has a row of tiles), for the covered
launch of `Host.Ops.tiledCP`.

**Fresh outputs without a fill.** The product of the tiles and the panels of `B` are fresh tensors that the launches
store entirely (`Gemm.Lemmas.tileC_covers`, `tileCP_covers`, `packB_covers`): they run on memory that is not
initialised (`Host.Code.runNew`), no fill first. The theorems are in `Host/Ops/GemmLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Host

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-! ### The launches -/

namespace Ops

variable {q : Rank} {shape : Shape q}

/-- A matrix with room for a tile has a row of tiles. (Proof obligation of `tiledCP`.) -/
theorem Lemmas.rowTiles_pos (T : Tile R) {I : Nat} (h : T.tm ≤ I) : 0 < (I + T.tm - 1) / T.tm :=
  Nat.div_pos (by have := T.tm_pos; omega) T.tm_pos

/-- `Gemm.tiledC` with the compiled launch: **`alpha` times a batch of `NB` matrix products, by tiles stored into
the row-major batch of products**, the operands read through their offsets and strides (`Gemm.tiledC`), the entry
`(i, j)` of the product `b` at `b (I J) + i J + j`. One launch over the tiles of every matrix of the batch, so the
team of the schedule shares the tiles of the whole batch. When the tiles fit the matrices (`T.tm ≤ I`, `T.tn ≤ J`,
as `GemmCodes.pick` chooses them) they store every entry (`Gemm.Lemmas.tileC_covers`): the product is a fresh
tensor that is not filled first (`Host.Code.runNew`); otherwise the launch starts from zeros. -/
def tiledC (T : Tile R) (NB I J K : Nat) (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : AnyBuf R .real)
    (team : Nat := 1) : Tensor R (Fin (NB * (I * J))) :=
  if hf : T.tm ≤ I ∧ T.tn ≤ J then
    T.code.runNew
      ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ())))))))))))))
      (A, (B, ())) [NB, (J + T.tn - 1) / T.tn, (I + T.tm - 1) / T.tm] (NB * (I * J))
      (Gemm.Lemmas.tileC_independent T.tm T.tn I J K NB _ _ alpha ao ab ar ac bo bb bg br bq A.view B.view
        (NB * (I * J)))
      (Gemm.Lemmas.tileC_covers T.tm T.tn I J K NB T.tm_pos T.tn_pos hf.1 hf.2 alpha ao ab ar ac bo bb bg br bq
        A.view B.view) team
  else
    T.code.run
      ((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ())))))))))))))
      (A, (B, ())) [NB, (J + T.tn - 1) / T.tn, (I + T.tm - 1) / T.tm] Host.Compiled.zeroT
      (Gemm.Lemmas.tileC_independent T.tm T.tn I J K NB _ _ alpha ao ab ar ac bo bb bg br bq A.view B.view
        (NB * (I * J))) team

/-- **`tiledC` on a row-major batch**: `NB` matrices `A_b` of `I x K` and `B_b` of `K x J`, one after the other
from position `0` of `A` and of `B`. -/
def tiledRowMajor (T : Tile R) (NB I J K : Nat) (alpha : R) (A B : AnyBuf R .real) (team : Nat := 1) :
    Tensor R (Fin (NB * (I * J))) :=
  tiledC T NB I J K alpha 0 ((I * K : Nat) : Int) (K : Int) 1 0 ((K * J : Nat) : Int) 0 (J : Int) 1 A B team

/-- `Gemm.packB` with the compiled launch: **the panels of a batch of `NB` matrices `B`** of `K x J` for the tiles
`T`, the entry `(k, j)` of the matrix `b` read at `bo + b bb + k br + j bc`; a fresh tensor that is not filled
first: the launch stores every scalar of the panels (`Gemm.Lemmas.packB_covers`). -/
def packB (T : Tile R) (NB J K : Nat) (bo bb br bc : Int) (B : AnyBuf R .real) (team : Nat := 1) :
    Tensor R (Fin (NB * ((J + T.tn - 1) / T.tn * K * T.tn))) :=
  T.pack.runNew ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) (B, ()) [NB, K, (J + T.tn - 1) / T.tn] _
    (Gemm.Lemmas.packB_independent T.tn J K NB _ bo bb br bc B.view _)
    (Gemm.Lemmas.packB_covers T.tn J K NB T.tn_pos bo bb br bc B.view) team

/-- `Gemm.tiledCP` with the compiled launches: **`tiledC` on the panels of `B`**, `A` row-major from position `0`
and `B` through its offset and strides (the entry `(k, j)` at `bo + k br + j bc`), the rows of tiles in blocks of
about `mb` (`Gemm.rowBlocks`), the same tensor (`Gemm.Lemmas.getElem_tiledCP`); two launches. The product is a
fresh tensor that is not filled first when the tiles fit the matrix (`Gemm.Lemmas.tileCP_covers`), as in `tiledC`. -/
def tiledCP (T : Tile R) (mb I J K : Nat) (alpha : R) (A : AnyBuf R .real) (bo br bc : Int) (B : AnyBuf R .real)
    (packTeam team : Nat := 1) : Tensor R (Fin (I * J)) :=
  if hf : T.tm ≤ I ∧ T.tn ≤ J then
    T.pcode.runNew ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
      (A, (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B packTeam), ()))
      [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn,
        (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] (I * J)
      (Gemm.Lemmas.tileCP_independent T.tm T.tn I J K _ _ _ alpha A.view
        (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B packTeam)).view (I * J))
      (Gemm.Lemmas.tileCP_covers T.tm T.tn I J K _ _ T.tm_pos T.tn_pos hf.1 hf.2
        (Gemm.Lemmas.rowBlocks_cover _ mb (Lemmas.rowTiles_pos T hf.1)).1
        (Gemm.Lemmas.rowBlocks_cover _ mb (Lemmas.rowTiles_pos T hf.1)).2
        alpha A.view (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B packTeam)).view) team
  else
    T.pcode.run ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
      (A, (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B packTeam), ()))
      [(Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).1, (J + T.tn - 1) / T.tn,
        (Gemm.rowBlocks ((I + T.tm - 1) / T.tm) mb).2] Host.Compiled.zeroT
      (Gemm.Lemmas.tileCP_independent T.tm T.tn I J K _ _ _ alpha A.view
        (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B packTeam)).view (I * J)) team

/-- **The tiles of a batch on the panels of `B`**: `B` (through its offset and strides) packed into the panels of
every matrix of the batch (`packB`, one launch), then the tiles of the whole batch reading `A` through its offset and
strides and `B` from the panels (`tiledC` with the parameters of `Gemm.Lemmas.readB_panels`, one launch). -/
def tiledPanels (T : Tile R) (NB I J K : Nat) (alpha : R) (A : AnyBuf R .real) (ao ab ar ac : Int)
    (B : AnyBuf R .real) (bo bb br bc : Int) (packTeam team : Nat := 1) : Tensor R (Fin (NB * (I * J))) :=
  tiledC T NB I J K alpha ao ab ar ac 0 (((J + T.tn - 1) / T.tn * K * T.tn : Nat) : Int) ((K * T.tn : Nat) : Int)
    (T.tn : Int) 0 A (AnyBuf.ofTensor (packB T NB J K bo bb br bc B packTeam)) team

/-- **The tiles of a batch of `NB` products of `I J K` multiply-adds each**, the operands through their offsets and
strides (`A`: the entry `(i, k)` of the matrix `b` at `ao + b ab + i ar + k ac`; `B`: `(k, j)` at
`bo + b bb + k br + j bc`), in one of two regimes (`GemmCodes.parallel`, on the work of the whole batch, `NB I J K`):

* **parallel** (the work is at least the floor `L.parFloor` of the schedule `gemm fast` and the process may run
  several threads): the tiles of the whole batch on the team of the schedule; `B` packed into panels when the
  footprint of one matrix `B` is at least `L.packParPct` percent of the L3 cache of a domain (`GemmCodes.packPar`;
  packed panels scale worse than `B` read in place while `B` fits the caches), the rows of tiles in blocks of
  about `L.rowBlockPar`;
* **serial**: the tiles on the calling thread; `B` packed from the work `L.packFrom` of one product on, the rows
  of tiles in blocks of about `L.rowBlock`.

`B` is packed in both regimes when its columns are not consecutive (`bc ≠ 1`): the panels copy it anyway. Packed,
one matrix whose `A` is row-major from position `0` runs `tiledCP` (the rows of tiles in blocks), anything else
`tiledPanels` (the panels of the whole batch, then its tiles, one launch each); not packed, `tiledC` reads `B` in
place. The panels run on several threads from the floor `L.packParFloor` of the entries of `B` on. The same tensor in
every case: every decision here is one of speed, by the shape, the strides, the table and the machine
(`GemmCodes.packs`, `tileTeam`, `rowBlockOf`; `Host.Ops.Lemmas.getElem_tiledAuto`). -/
def tiledAuto (L : GemmCodes R) (T : Tile R) (NB I J K : Nat) (alpha : R) (A : AnyBuf R .real) (ao ab ar ac : Int)
    (B : AnyBuf R .real) (bo bb br bc : Int) : Tensor R (Fin (NB * (I * J))) :=
  if L.packs NB I J K || bc != 1 then
    if hb : NB = 1 ∧ ao = 0 ∧ ar = (K : Int) ∧ ac = 1 then
      (tiledCP T (L.rowBlockOf NB I J K) I J K alpha A bo br bc B (teamOf L.packParFloor L.packParTeam (K * J))
        (L.tileTeam NB I J K)).reindex (J := Fin (NB * (I * J))) (by rw [hb.1, Nat.one_mul])
    else
      tiledPanels T NB I J K alpha A ao ab ar ac B bo bb br bc
        (teamOf L.packParFloor L.packParTeam (NB * (K * J))) (L.tileTeam NB I J K)
  else tiledC T NB I J K alpha ao ab ar ac bo bb 0 br 1 A B (L.tileTeam NB I J K)

/-- `Gemm.entries` with the compiled launch: **`alpha` times the product of two row-major matrices, entry by
entry**. -/
def entries (c : Code gemmEntryA.toKernel R) (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) :
    Tensor R (Fin I × Fin J) :=
  gemmEntryA.runHost c ((K : Int), (alpha, ())) (A, (B, ())) (Fin I × Fin J)

/-- **An operand as a row-major buffer**: the tensor itself when its layout is row-major from position `0`
(`Layout.plain`), else its entries gathered through the layout (one launch). Read inside the shape, both are the
gathered tensor (`Host.Ops.Lemmas.read_rowMajorBuf`). -/
def rowMajorBuf (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : AnyBuf R .real :=
  if Layout.plain xmap then AnyBuf.ofTensor xs else AnyBuf.ofTensor (gather L xs xmap)

/-- **An operand of the matrix product as the tiles read it**: a buffer, the offset and the strides of the
batch, the rows and the columns, so that the entry `(x, y)` of the matrix `b` is at `o + b sb + x sx + y sy` and is
the entry of the operand there (`Host.Ops.Lemmas.read_matSource`). The tensor itself when its layout is row-major from
position `0` or reads every group of axes as one axis (`Layout.matStrides`: a transposed, strided, offset or shared
operand) with strides that `keep` accepts; its entries gathered into a row-major buffer otherwise (`rowMajorBuf`,
one launch). -/
def matSource (L : LibCodes R) {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) :
    AnyBuf R .real × Int × Int × Int × Int :=
  if Layout.plain l then (AnyBuf.ofTensor xs, 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1)
  else
    match (Layout.matStrides l).filter keep with
    | some (sb, sx, sy) => (AnyBuf.ofTensor xs, Layout.offZ l, (sb : Int), (sx : Int), (sy : Int))
    | none => (AnyBuf.ofTensor (gather L xs l), 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1)

end Ops

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- Without a batch, the entries of the product are the entries of one matrix. (Proof obligation of the type of
`gemmNewByTiles`.) -/
theorem Lemmas.numel_of_batch_one (hb : bs.numel = 1) : is.numel * js.numel = (bs.prod (is.prod js)).numel := by
  show _ = bs.numel * (is.numel * js.numel)
  rw [hb, Nat.one_mul]

/-- **The product through layouts of any rank on the host, by tiles**: what `Ops.gemmNew` computes
(`Host.Lemmas.gemmNewByTiles_eq`), into a fresh row-major tensor. With room for a tile (`Host.GemmCodes.pick`), with
a batch or without: by the tiles (`Host.Ops.tiledAuto`, one launch over the tiles of every matrix of the batch);
without room for a tile: entry by entry, `Host.Ops.entries` without a batch, `gemmBatch` with one. An operand with
a row-major layout from position `0` is not gathered. -/
def gemmNewByTiles (L : GemmCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    R^[(bs.prod (is.prod js)).numel] :=
  match L.pick is.numel js.numel with
  | some T =>
    -- both operands row-major from position `0`: their numbers directly, without `matSource` (its tuples cost
    -- about 150 ns per operand, measurable at `n ≤ 64`)
    if Layout.plain amap && Layout.plain bmap then
      Ops.tiledAuto L T bs.numel is.numel js.numel ks.numel alpha (AnyBuf.ofTensor A) 0
        ((is.numel * ks.numel : Nat) : Int) (ks.numel : Int) 1 (AnyBuf.ofTensor B) 0
        ((ks.numel * js.numel : Nat) : Int) (js.numel : Int) 1
    else
    let a := Ops.matSource L.lib A amap fun s => s.2.2 == 1 || decide (is.numel * ks.numel * L.bytes < L.copyAFrom)
    let b := Ops.matSource L.lib B bmap fun _ => true
    Ops.tiledAuto L T bs.numel is.numel js.numel ks.numel alpha a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
      b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
  | none =>
    if hb : bs.numel = 1 then
      (Ops.entries L.entry is.numel js.numel ks.numel alpha (Ops.rowMajorBuf L.lib A amap)
        (Ops.rowMajorBuf L.lib B bmap)).reindex (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
    else
      gemmBatch.runHost L.lib.gemmBatch ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
        (Ops.rowMajorBuf L.lib A amap, (Ops.rowMajorBuf L.lib B bmap, ())) (Fin (bs.prod (is.prod js)).numel)

/-- **The product through layouts into a destination layout on the host, by tiles**: what `Ops.gemm` computes
(`Host.Lemmas.gemmByTiles_eq`), the arguments of NumLean's `tensorGemm` (without the conjugation flags). The fresh
product is `Host.gemmNewByTiles`; it is the result itself when the destination is row-major from position `0`, has
the size of the product and there is no `beta` (nothing is copied), and is put into `C` through `cmap` by one
launch otherwise (`Host.Ops.scatterOpt`: overwriting, or `β * C + product`, fused, in place). -/
def gemmByTiles (L : GemmCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none =>
    if h : Layout.plain cmap = true ∧ (bs.prod (is.prod js)).numel = cn then
      (gemmNewByTiles L alpha A amap B bmap).reindex (J := Fin cn) h.2
    else Ops.scatterOpt L.lib none (gemmNewByTiles L alpha A amap B bmap) C cmap hc
  | some β => Ops.scatterOpt L.lib (some β) (gemmNewByTiles L alpha A amap B bmap) C cmap hc

end Host

end NumLean.KernelLang
