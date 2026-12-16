/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.TileCLemmas
public import NumLean.Kernel.Lib.Gemm.TileCPLemmas
public import NumLean.Kernel.Lib.Gemm.TileSizes
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.GemmBlocks

/-!
# The matrix product by tiles: `gemmNewByTiles`, `gemmByTiles`

The batched product through layouts of any rank by tiles whose sums a CPU keeps in registers (`Lib/Gemm/TileC.lean`,
`TileCP.lean`): what the host runs for `tensorGemmNew` and `tensorGemm`. **The same tensor as the plain product** `Ops.gemmNew`,
`Ops.gemm` in every model, whatever the tiles, the tuning and the machine (`Ops.Lemmas.gemmNewByTiles_eq`,
`gemmByTiles_eq`, `Ops/GemmTilesLemmas.lean`).

| matrices | launches |
|---|---|
| with room for a tile (`GemmTune.pick`) | the tiles of every matrix of the batch, one launch (`tiledC`); with a packed `B` one launch for the panels before it (`tiledPanels`, `tiledCP`) |
| without room, no batch | an entry per work item (`Gemm.entries`) |
| without room, a batch | an entry per work item (`gemmBatch`) |

**Operands.** The tiles read an operand through its offset and strides whenever its layout reads each group of axes as one axis
(`matSource`): a transposed, strided or shared operand is not copied. Any other operand is gathered first.

**The choices** are arguments: `GemmTune` (the tiles of a scalar and the numbers of the tuning table) and `GemmMachine` (what is
asked of the machine that runs: vectors of 512 bits, several threads, the L3 cache). Every one is a choice of speed. This file does
not ask the machine: `Host/Gemm.lean` does, with the theorem that the result does not depend on the answer.

The product of a tile is a fresh tensor that is not filled first (`Kernel.runNewCovered`): the tiles that are picked fit the
matrices, so they store every entry (`Gemm.Lemmas.tileC_covers`, `tileCP_covers`, `packB_covers`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-! ### The choices -/

/-- **What the product asks of the machine that runs it.** Any value gives the same product. -/
structure GemmMachine where
  /-- The CPU has vectors of 512 bits. -/
  wide : Bool
  /-- A launch of this process may run on several threads. -/
  several : Bool
  /-- The L3 cache of a domain in bytes; `0`: unknown, read as `GemmMachine.l3Unknown`. -/
  l3 : Nat
  deriving Nonempty

/-- The L3 cache of a domain that is assumed when the machine does not say: 8 MiB, small for a desktop of 2025, so that such a
machine packs early (packing costs a few percent where it is not needed, and gains up to two times where `B` does not fit the
cache). -/
def GemmMachine.l3Unknown : Nat := 8 * 1024 * 1024

/-- **The tiles of a scalar and the numbers of its tuning table.** Any value gives the same product. -/
structure GemmTune where
  /-- The tiles for 512-bit vectors: three vectors a row, 24 of the 32 registers. -/
  big : GemmTile
  /-- The tiles for 512-bit vectors and a matrix without room for `big`. -/
  small : GemmTile
  /-- The tiles for 256-bit vectors: 12 of the 16 registers. -/
  narrow : GemmTile
  /-- The bytes of a scalar: the footprint of `B` is `K J bytes`. -/
  bytes : Nat
  /-- The footprint `I K bytes` of one matrix `A` from which an `A` whose columns are not consecutive (a transposed `A`) is read
  from a row-major copy (`matSource`) rather than through its strides: the tiles walk `A` down `K` with the stride of a column,
  which a CPU follows badly once a column stride is a page. -/
  copyAFrom : Nat := 2 ^ 20
  /-- The work `I J K` from which the tiles of a product on one thread read `B` from packed panels. -/
  packFrom : Nat
  /-- The rows of tiles per block of a packed product on one thread (`Gemm.rowBlocks`): a block is multiplied by every panel of
  `B` before the next one, so that its rows of `A` stay in the cache. -/
  rowBlock : Nat
  /-- The work `I J K` from which the tiles may run on several threads; `0`: never. -/
  parFloor : Nat
  /-- On several threads `B` is packed when its footprint is at least this percent of the L3 cache of a domain; `none`: never. -/
  packParPct : Option Nat
  /-- The rows of tiles per block of a packed product on several threads. -/
  rowBlockPar : Nat

/-- **Whether a product of the work `I J K` is tuned for several threads**: the work is at least `parFloor` and the process has
several threads. -/
@[inline] def GemmTune.parallel (t : GemmTune) (m : GemmMachine) (work : Nat) : Bool :=
  m.several && t.parFloor != 0 && decide (t.parFloor ≤ work)

/-- **Whether a product on several threads packs `B`** (`K x J`), by its footprint (`packParPct`). -/
@[inline] def GemmTune.packPar (t : GemmTune) (m : GemmMachine) (K J : Nat) : Bool :=
  match t.packParPct with
  | none => false
  | some pct => decide (pct * (if m.l3 = 0 then GemmMachine.l3Unknown else m.l3) ≤ 100 * (K * J * t.bytes))

/-- **Whether the tiles of a batch of `NB` products of `I J K` read `B` from packed panels**: by the footprint of one matrix `B`
when the work of the batch is tuned for several threads, from the work `packFrom` of one product on otherwise. -/
@[inline] def GemmTune.packs (t : GemmTune) (m : GemmMachine) (NB I J K : Nat) : Bool :=
  if t.parallel m (NB * (I * J * K)) then t.packPar m K J else decide (t.packFrom ≤ I * J * K)

/-- The rows of tiles per block of a packed product. -/
@[inline] def GemmTune.rowBlockOf (t : GemmTune) (m : GemmMachine) (NB I J K : Nat) : Nat :=
  if t.parallel m (NB * (I * J * K)) then t.rowBlockPar else t.rowBlock

/-- **The tiles of a matrix of `I x J`**, with the proof that they fit: for 512-bit vectors when the CPU has them (`big`, else
`small`), for 256-bit vectors otherwise (`narrow`); none when the matrix has no room for a tile. -/
def GemmTune.pick (t : GemmTune) (m : GemmMachine) (I J : Nat) : Option { T : GemmTile // T.tm ≤ I ∧ T.tn ≤ J } :=
  if h : m.wide = true ∧ t.big.tm ≤ I ∧ t.big.tn ≤ J then some ⟨t.big, h.2⟩
  else if h : m.wide = true ∧ t.small.tm ≤ I ∧ t.small.tn ≤ J then some ⟨t.small, h.2⟩
  else if h : t.narrow.tm ≤ I ∧ t.narrow.tn ≤ J then some ⟨t.narrow, h⟩
  else none

/-- **A matrix of `I x J` has room for a tile on every machine**, with vectors of 512 bits or without: a function of the size
only, for a choice that changes the bits of a result (`Host.choice32`). -/
@[inline] def GemmTune.room (t : GemmTune) (I J : Nat) : Bool :=
  decide (t.small.tm ≤ I ∧ t.small.tn ≤ J ∧ t.narrow.tm ≤ I ∧ t.narrow.tn ≤ J)

/-! ### The launches -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A matrix with room for a tile has a row of tiles. (Proof obligation of `tiledCP`.) -/
theorem Lemmas.rowTiles_pos {tm I : Nat} (htm : 0 < tm) (h : tm ≤ I) : 0 < (I + tm - 1) / tm :=
  Nat.div_pos (by omega) htm

/-- The launch of the constant kernel `k`, which is `gemmTileC tm tn`, for tiles that fit: into a fresh tensor that is not filled
first. The launch is of `k` itself (the object the driver keeps the code of). -/
@[jit_unfold]
def launchTileC (k : Kernel) (tm tn : Nat) (hk : k = gemmTileC tm tn) (htm : 0 < tm) (htn : 0 < tn) (NB I J K : Nat)
    (hI : tm ≤ I) (hJ : tn ≤ J) (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : AnyBuf R .real) :
    Tensor R (Fin (NB * (I * J))) :=
  k.runNewCovered
    (hk ▸ (((I : Int), ((J : Int), ((K : Int), (alpha, (ao, (ab, (ar, (ac, (bo, (bb, (bg, (br, (bq, ()))))))))))))) :
      Env R (gemmTileC tm tn).sig.params))
    (hk ▸ ((A, (B, ())) : Ins R (gemmTileC tm tn).sig.bufs)) [NB, (J + tn - 1) / tn, (I + tm - 1) / tm] (NB * (I * J))
    (by
      subst hk
      exact Gemm.Lemmas.tileC_independent tm tn I J K NB _ _ alpha ao ab ar ac bo bb bg br bq A.view B.view _)
    (by
      subst hk
      exact Gemm.Lemmas.tileC_covers tm tn I J K NB htm htn hI hJ alpha ao ab ar ac bo bb bg br bq A.view B.view)

/-- The launch of the constant kernel `k`, which is `gemmPackB tn`, into a fresh tensor that is not filled first. -/
@[jit_unfold]
def launchPackB (k : Kernel) (tn : Nat) (hk : k = gemmPackB tn) (htn : 0 < tn) (NB J K : Nat) (bo bb br bc : Int)
    (B : AnyBuf R .real) : Tensor R (Fin (NB * ((J + tn - 1) / tn * K * tn))) :=
  k.runNewCovered
    (hk ▸ (((J : Int), ((K : Int), (bo, (bb, (br, (bc, ())))))) : Env R (gemmPackB tn).sig.params))
    (hk ▸ ((B, ()) : Ins R (gemmPackB tn).sig.bufs)) [NB, K, (J + tn - 1) / tn] _
    (by
      subst hk
      exact Gemm.Lemmas.packB_independent tn J K NB _ bo bb br bc B.view _)
    (by
      subst hk
      exact Gemm.Lemmas.packB_covers tn J K NB htn bo bb br bc B.view)

/-- The launch of the constant kernel `k`, which is `gemmTileCP tm tn`, for one matrix and tiles that fit, on the panels `P` of `B`:
the rows of tiles in blocks of about `mb`; into a fresh tensor that is not filled first. -/
@[jit_unfold]
def launchTileCP (k : Kernel) (tm tn : Nat) (hk : k = gemmTileCP tm tn) (htm : 0 < tm) (htn : 0 < tn) (mb I J K : Nat)
    (hI : tm ≤ I) (hJ : tn ≤ J) (alpha : R) (A P : AnyBuf R .real) : Tensor R (Fin (I * J)) :=
  k.runNewCovered
    (hk ▸ (((I : Int), ((J : Int), ((K : Int), (alpha, ())))) : Env R (gemmTileCP tm tn).sig.params))
    (hk ▸ ((A, (P, ())) : Ins R (gemmTileCP tm tn).sig.bufs))
    [(Gemm.rowBlocks ((I + tm - 1) / tm) mb).1, (J + tn - 1) / tn, (Gemm.rowBlocks ((I + tm - 1) / tm) mb).2] (I * J)
    (by
      subst hk
      exact Gemm.Lemmas.tileCP_independent tm tn I J K _ _ _ alpha A.view P.view (I * J))
    (by
      subst hk
      have hg := Gemm.Lemmas.rowBlocks_cover _ mb (Lemmas.rowTiles_pos htm hI)
      exact Gemm.Lemmas.tileCP_covers tm tn I J K _ _ htm htn hI hJ hg.1 hg.2 alpha A.view P.view)

/-- **`Gemm.tiledC` by tiles that fit**: `alpha` times a batch of `NB` matrix products, the operands read through their offsets and
strides, one launch over the tiles of every matrix of the batch. -/
@[jit_unfold]
def tiledC (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R)
    (ao ab ar ac bo bb bg br bq : Int) (A B : AnyBuf R .real) : Tensor R (Fin (NB * (I * J))) :=
  launchTileC T.code T.tm T.tn T.code_eq T.tm_pos T.tn_pos NB I J K hf.1 hf.2 alpha ao ab ar ac bo bb bg br bq A B

/-- **`Gemm.packB` for the tiles `T`**: the panels of a batch of `NB` matrices `B` of `K x J`, the entry `(k, j)` of the matrix `b`
read at `bo + b bb + k br + j bc`. -/
@[jit_unfold]
def packB (T : GemmTile) (NB J K : Nat) (bo bb br bc : Int) (B : AnyBuf R .real) :
    Tensor R (Fin (NB * ((J + T.tn - 1) / T.tn * K * T.tn))) :=
  launchPackB T.pack T.tn T.pack_eq T.tn_pos NB J K bo bb br bc B

/-- **`Gemm.tiledCP` by tiles that fit**: `tiledC` for one matrix on the panels of `B`, `A` row-major from position `0`, the rows
of tiles in blocks of about `mb` (`Gemm.rowBlocks`); two launches. -/
@[jit_unfold]
def tiledCP (T : GemmTile) (mb I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R) (A : AnyBuf R .real) (bo br bc : Int)
    (B : AnyBuf R .real) : Tensor R (Fin (I * J)) :=
  launchTileCP T.pcode T.tm T.tn T.pcode_eq T.tm_pos T.tn_pos mb I J K hf.1 hf.2 alpha A
    (AnyBuf.ofTensor (packB T 1 J K bo 0 br bc B))

/-- **The tiles of a batch on the panels of `B`**: `B` (through its offset and strides) packed into the panels of every matrix of
the batch (`packB`), then the tiles of the whole batch reading `A` through its offset and strides and `B` from the panels
(`tiledC` with the parameters of `Gemm.Lemmas.readB_panels`); two launches. -/
@[jit_unfold]
def tiledPanels (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R) (A : AnyBuf R .real)
    (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) : Tensor R (Fin (NB * (I * J))) :=
  tiledC T NB I J K hf alpha ao ab ar ac 0 (((J + T.tn - 1) / T.tn * K * T.tn : Nat) : Int) ((K * T.tn : Nat) : Int)
    (T.tn : Int) 0 A (AnyBuf.ofTensor (packB T NB J K bo bb br bc B))

/-- **The tiles of a batch of `NB` products**, the operands through their offsets and strides (`A`: the entry `(i, k)` of the
matrix `b` at `ao + b ab + i ar + k ac`; `B`: `(k, j)` at `bo + b bb + k br + j bc`). `B` is packed by the tuning
(`GemmTune.packs`), and whenever its columns are not consecutive (`bc ≠ 1`): the panels copy it anyway. Packed, one matrix whose
`A` is row-major from position `0` runs `tiledCP`, anything else `tiledPanels`; not packed, `tiledC` reads `B` in place. The same
entries in every case (`Ops.Lemmas.getElem_tiledAuto`). -/
@[jit_unfold]
def tiledAuto (t : GemmTune) (m : GemmMachine) (T : GemmTile) (NB I J K : Nat) (hf : T.tm ≤ I ∧ T.tn ≤ J) (alpha : R)
    (A : AnyBuf R .real) (ao ab ar ac : Int) (B : AnyBuf R .real) (bo bb br bc : Int) : Tensor R (Fin (NB * (I * J))) :=
  if t.packs m NB I J K || bc != 1 then
    if hb : NB = 1 ∧ ao = 0 ∧ ar = (K : Int) ∧ ac = 1 then
      (tiledCP T (t.rowBlockOf m NB I J K) I J K hf alpha A bo br bc B).reindex (J := Fin (NB * (I * J)))
        (by rw [hb.1, Nat.one_mul])
    else tiledPanels T NB I J K hf alpha A ao ab ar ac B bo bb br bc
  else tiledC T NB I J K hf alpha ao ab ar ac bo bb 0 br 1 A B

/-- **An operand of the matrix product as the tiles read it**: a buffer, the offset and the strides of the batch, the rows and the
columns, so that the entry `(x, y)` of the matrix `b` is at `o + b sb + x sx + y sy` and is the entry of the operand there
(`Ops.Lemmas.read_matSource`). The tensor itself when its layout is row-major from position `0` or reads every group of axes as
one axis (`Layout.matStrides`) with strides that `keep` accepts; its entries gathered otherwise (one launch). -/
@[jit_unfold]
def matSource {pb px py : Rank} {gb : Shape pb} {gx : Shape px} {gy : Shape py} {n : Nat}
    (xs : R^[n]) (l : Layout (.prod gb (.prod gx gy)) h(n)) (keep : Nat × Nat × Nat → Bool) :
    AnyBuf R .real × Int × Int × Int × Int :=
  if Layout.plain l then (AnyBuf.ofTensor xs, 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1)
  else
    match (Layout.matStrides l).filter keep with
    | some (sb, sx, sy) => (AnyBuf.ofTensor xs, Layout.offZ l, (sb : Int), (sx : Int), (sy : Int))
    | none => (AnyBuf.ofTensor (Layout.gather xs l), 0, ((gx.numel * gy.numel : Nat) : Int), (gy.numel : Int), 1)

end

/-! ### The operations -/

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]
variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- Without a batch, the entries of the product are the entries of one matrix. (Proof obligation of the type of
`gemmNewByTiles`.) -/
theorem Lemmas.numel_of_batch_one (hb : bs.numel = 1) : is.numel * js.numel = (bs.prod (is.prod js)).numel := by
  show _ = bs.numel * (is.numel * js.numel)
  rw [hb, Nat.one_mul]

/-- **The product through layouts of any rank by tiles**, into a fresh row-major tensor: what `Ops.gemmNew` computes
(`Ops.Lemmas.gemmNewByTiles_eq`), for every `t` and `m`. With room for a tile (`GemmTune.pick`) by the tiles
(`tiledAuto`), else entry by entry. An operand with a row-major layout from position `0` is not gathered. -/
@[jit_unfold]
def gemmNewByTiles (t : GemmTune) (m : GemmMachine) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    R^[(bs.prod (is.prod js)).numel] :=
  match t.pick m is.numel js.numel with
  | some T =>
    -- both operands row-major from position `0`: their numbers directly, without the tuples of `matSource`
    -- (about 150 ns per operand, measurable at `n ≤ 64`)
    if Layout.plain amap && Layout.plain bmap then
      tiledAuto t m T.1 bs.numel is.numel js.numel ks.numel T.2 alpha (AnyBuf.ofTensor A) 0
        ((is.numel * ks.numel : Nat) : Int) (ks.numel : Int) 1 (AnyBuf.ofTensor B) 0
        ((ks.numel * js.numel : Nat) : Int) (js.numel : Int) 1
    else
      let a := matSource A amap fun s => s.2.2 == 1 || decide (is.numel * ks.numel * t.bytes < t.copyAFrom)
      let b := matSource B bmap fun _ => true
      tiledAuto t m T.1 bs.numel is.numel js.numel ks.numel T.2 alpha a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
        b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
  | none =>
    if hb : bs.numel = 1 then
      (Gemm.entries is.numel js.numel ks.numel alpha (operandD A amap) (operandD B bmap)).reindex
        (J := Fin (bs.prod (is.prod js)).numel) (Lemmas.numel_of_batch_one hb)
    else
      gemmBatch.run (K := gemmBatch.built) ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
        (operandD A amap, (operandD B bmap, ())) (Fin (bs.prod (is.prod js)).numel)

/-- **A fresh product put into a destination layout**: the product itself when the destination is row-major from position `0`, has
the size of the product and there is no `beta` (nothing is copied); else one launch into `C` through `cmap` (`scatterOpt`:
overwriting, or `β * C + product`, fused, in place). It is `scatterOpt` (`Ops.Lemmas.putProduct_eq`). -/
@[jit_unfold]
def putProduct {q : Rank} {shape : Shape q} {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none =>
    if h : Layout.plain cmap = true ∧ shape.numel = cn then P.reindex (J := Fin cn) h.2 else scatterOpt none P C cmap hc
  | some β => scatterOpt (some β) P C cmap hc

/-- **The product through layouts into a destination layout by tiles**: what `Ops.gemm` computes (`Ops.Lemmas.gemmByTiles_eq`),
the arguments of NumLean's `tensorGemm` without the conjugation flags: the fresh product `gemmNewByTiles`, put into `C`
(`putProduct`). -/
@[jit_unfold]
def gemmByTiles (t : GemmTune) (m : GemmMachine) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  putProduct beta (gemmNewByTiles t m alpha A amap B bmap) C cmap hc

end NumLean.KernelLang.Ops
