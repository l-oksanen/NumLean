module

public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.GemmTile
public import NumLean.Kernel.Lib.GemmTileRun

/-!
# The fast matrix product on the host: tiles, on NumLean's layouts

`Host.gemmNewTile L alpha A amap B bmap`: the arguments of `Ops.gemmNewR` (NumLean's `tensorGemmNew` without the
conjugation flags) and the codes `L : Host.TileCodes R`; **the same tensor as `Ops.gemmNewR`**
(`Host.Lemmas.gemmNewTile_eq`, `Host/GemmFastLemmas.lean`), computed

* without a batch and with room for a tile (`Host.TileCodes.pick`): by tiles, `Host.Ops.tiledC` (one launch of
  `gemmTileC`, whose tiles store into the product);
* without a batch and smaller than a tile: entry by entry, `Host.Ops.entries` (one launch of `gemmEntryA`);
* with a batch: `gemmBatch`, one launch.

`Host.gemmTileR L alpha beta A amap B bmap C cmap hc` is the product into a destination layout, the arguments of
`Ops.gemmR` (NumLean's `tensorGemm`), **the same tensor as `Ops.gemmR`** (`Host.Lemmas.gemmTileR_eq`): the fresh
product, which is the result when the destination is row-major from position 0 and `beta` is not given, and is
put into the destination by one launch otherwise.

**An operand whose layout is row-major from position 0 is not gathered** (`Layout.plain`: a walk over its strides,
no list and no launch); another operand is gathered first (`Host.Ops.rowMajorBuf`). A transposed or strided
operand therefore costs one launch of `gatherK` more.

`Host.Tile R` is one size of tile with its compiled kernel; `Host.TileCodes R` is the three sizes of a
scalar (two for a CPU with AVX-512, one for 256-bit vectors), the flag of the CPU, the code of `gemmEntryA` and
the codes of the library; `Host.tiles32` and `Host.tiles64` are the two values.

**The integers of the tiles.** `Host.Compiled.runAt64` launches a compiled kernel with the C that has 64-bit
integers also when the integers of the launch fit 32 bits. The C compiler loads the 48 consecutive entries of a
row of `B` as three vectors from that text, and one by one (`vgatherdps`) from the text with 32-bit integers,
whose wrapping index arithmetic hides that they are consecutive; measured 5 times faster (`gemmTile8x48` at
`1000 x 1000`, `Float32`: 300 against 40 to 75 GFLOP/s). The tiles are launched through
`Host.Code.run64`.

`Layout.rowStrides`, `Layout.rowStridesAcc` and `Layout.rowMajorStrides` are the specification side of
`Layout.plain`. Proof obligation kept here: `Host.numel_of_batch_one` (without a batch the product has the entries
of one matrix), for the type of `Host.gemmNewTile`. The theorems are in `Host/GemmFastLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Layouts that are row-major from position 0 -/

/-- The row-major strides of axes with the extents `dims`: the stride of an axis is the product of the extents of
the axes after it. The specification side of `Layout.plain`. -/
def Layout.rowStrides : List Nat → List Int
  | [] => []
  | _ :: es => (es.prod : Int) :: Layout.rowStrides es

/-- The row-major strides of axes with the extents `dims` that are followed by axes of `acc` entries. The
specification side of `Layout.rowGo` (`Layout.Lemmas.rowGo_spec`). -/
def Layout.rowStridesAcc : List Nat → Nat → List Int
  | [], _ => []
  | _ :: es, acc => ((es.prod * acc : Nat) : Int) :: Layout.rowStridesAcc es acc

/-- The layout has the row-major strides of the shape: with its offset it is contiguous. The specification side
of `Layout.plain` (`Layout.Lemmas.rowMajorStrides_of_rowGo`). -/
def Layout.rowMajorStrides {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.strsZ l == Layout.rowStrides shape.toList

/-- The walk over the strides of a layout from the last axis: `c` is `0` when a stride was not the row-major one,
else one more than the number of entries of the axes walked. No list is built. -/
def Layout.rowGo : {p : HTuple.Profile} → HTuple Nat p → HTuple (HTuple Nat .leaf) p → Nat → Nat
  | .unit, .unit, .unit, c => c
  | .leaf, .leaf e, .leaf s, c => if c ≠ 0 ∧ s.toScalar = c - 1 then (c - 1) * e + 1 else 0
  | .prod _ _, .prod a b, .prod sa sb, c => Layout.rowGo a sa (Layout.rowGo b sb c)

/-- **The layout is the row-major one from position `0`**: the entry of an index is at its row-major position
(`Layout.Lemmas.pos_plain`). A walk over the strides (it starts after no axis: one entry), and the offset.

```
shape 2 x 3, flat storage of 6:   strides (3, 1), offset 0     plain
                                  strides (1, 2), offset 0     not plain (column-major)
                                  strides (3, 1), offset 6     not plain (the second matrix of a batch)
``` -/
def Layout.plain {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) : Bool :=
  Layout.rowGo shape l.stride 2 != 0 && l.offset.toScalar == 0

namespace Host

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-! ### Launches with the C that has 64-bit integers -/

/-- **The output number `o` of a launch of the compiled kernel, by the C with 64-bit integers**: as
`Host.Compiled.runAt`, but a launch whose integers fit 32 bits also runs the text with 64-bit integers. The same
tensor (`Host.Compiled.Lemmas.runAt64_eq`).

It calls `Host.Compiled.store` (the trusted declaration of the backend, `Host/Compiled.lean`) inside its stated
assumption: the test of the launch gave the width `w' = 32` bits, and the text that runs has `w = 64`, so `w'` is
at most `w`; the flag `all_in` is the one of the verdict of the test. -/
def Compiled.runAt64 (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat)
    (o : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  match (c.plan ()).test c.k params ins gdims o m with
  | .semantics => c.slowAt params ins gdims o init
  | .i32 => c.store .i64 o c.noAlias params ins gdims init
  | .i32In => c.store .i64In o c.noAlias params ins gdims init
  | v => c.store v o c.noAlias params ins gdims init

/-- **The launch of the compiled kernel `k`, by the C with 64-bit integers**: `Kernel.run k`
(`Host.Code.Lemmas.run64_eq_run`). -/
@[inline] def Code.run64 {k : Kernel} (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (_h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => c.runAt64 params ins gdims 0 init

/-! ### The codes of the tiles -/

/-- **One size of tile with its compiled kernel** at the scalar `R`: `gemmTileC tm tn`. -/
structure Tile (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The rows of a tile. -/
  tm : Nat
  /-- The columns of a tile. -/
  tn : Nat
  /-- A tile has a row. -/
  tm_pos : 0 < tm
  /-- A tile has a column. -/
  tn_pos : 0 < tn
  /-- The compiled tiles. -/
  code : Code (gemmTileC tm tn) R

/-- A matrix of `I x J` has room for a tile. -/
def Tile.fits (T : Tile R) (I J : Nat) : Bool := decide (T.tm ≤ I) && decide (T.tn ≤ J)

/-- **The compiled code of the fast matrix product** at the scalar `R`. -/
structure TileCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The CPU that runs has 512-bit vectors. Any value gives the same product. -/
  wide : Bool
  /-- The tiles for 512-bit vectors: three vectors a row, 24 of the 32 registers. -/
  big : Tile R
  /-- The tiles for 512-bit vectors and a matrix without room for `big`. -/
  small : Tile R
  /-- The tiles for 256-bit vectors: 12 of the 16 registers. -/
  narrow : Tile R
  /-- One entry per work item: a matrix without room for a tile. -/
  entry : Code gemmEntryA.toKernel R
  /-- The kernels of the library: the gathers and the batched product. -/
  lib : LibCodes R

/-- **The tiles of a matrix of `I x J`**: for 512-bit vectors when the CPU has them (`big`, else `small`), for
256-bit vectors otherwise (`narrow`); none when the matrix has no room for a tile. -/
def TileCodes.pick (L : TileCodes R) (I J : Nat) : Option (Tile R) :=
  if L.wide && L.big.fits I J then some L.big
  else if L.wide && L.small.fits I J then some L.small
  else if L.narrow.fits I J then some L.narrow
  else none

/-- **The compiled code of the fast matrix product at `Float32`**: tiles of `8 x 48` and `4 x 16` for a CPU with
AVX-512, of `6 x 16` otherwise. -/
def tiles32 : TileCodes Float32 where
  wide := gemmTileC8x48.cpu ()
  big := { tm := 8, tn := 48, tm_pos := by decide, tn_pos := by decide, code := gemmTileC8x48.host32 }
  small := { tm := 4, tn := 16, tm_pos := by decide, tn_pos := by decide, code := gemmTileC4x16.host32 }
  narrow := { tm := 6, tn := 16, tm_pos := by decide, tn_pos := by decide, code := gemmTileC6x16.host32 }
  entry := gemmEntryA.host32
  lib := codes32

/-- **The compiled code of the fast matrix product at `Float64`**: tiles of `8 x 24` and `4 x 8` for a CPU with
AVX-512, of `6 x 8` otherwise. -/
def tiles64 : TileCodes Float64 where
  wide := gemmTileC8x24.cpu ()
  big := { tm := 8, tn := 24, tm_pos := by decide, tn_pos := by decide, code := gemmTileC8x24.host64 }
  small := { tm := 4, tn := 8, tm_pos := by decide, tn_pos := by decide, code := gemmTileC4x8.host64 }
  narrow := { tm := 6, tn := 8, tm_pos := by decide, tn_pos := by decide, code := gemmTileC6x8.host64 }
  entry := gemmEntryA.host64
  lib := codes64

/-! ### The launches -/

namespace Ops

variable {q : Rank} {shape : Shape q}

/-- `Gemm.tiledC` with the compiled launch, by the C with 64-bit integers: **`alpha` times the product of two
row-major matrices, by tiles stored into the product**, the entry `(i, j)` at `i * J + j`. -/
def tiledC (T : Tile R) (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) : Tensor R (Fin (I * J)) :=
  T.code.run64 ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
    [(J + T.tn - 1) / T.tn, (I + T.tm - 1) / T.tm] (Tensor.ofFn fun _ => 0)
    (Gemm.Lemmas.tileC_independent T.tm T.tn I J K _ _ alpha A.view B.view (I * J))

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

end Ops

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- Without a batch, the entries of the product are the entries of one matrix. -/
theorem numel_of_batch_one (hb : bs.numel = 1) : is.numel * js.numel = (bs.prod (is.prod js)).numel := by
  show _ = bs.numel * (is.numel * js.numel)
  rw [hb, Nat.one_mul]

/-- **The product through layouts of any rank on the host, by tiles**: what `Ops.gemmNewR` computes
(`Host.Lemmas.gemmNewTile_eq`), into a fresh row-major tensor. Without a batch: by the tiles of
`Host.TileCodes.pick`, or entry by entry for a matrix without room for a tile; with a batch: `gemmBatch`. An
operand with a row-major layout from position `0` is not gathered. -/
def gemmNewTile (L : TileCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    R^[(bs.prod (is.prod js)).numel] :=
  if hb : bs.numel = 1 then
    match L.pick is.numel js.numel with
    | some T =>
      (Ops.tiledC T is.numel js.numel ks.numel alpha (Ops.rowMajorBuf L.lib A amap)
        (Ops.rowMajorBuf L.lib B bmap)).reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb)
    | none =>
      (Ops.entries L.entry is.numel js.numel ks.numel alpha (Ops.rowMajorBuf L.lib A amap)
        (Ops.rowMajorBuf L.lib B bmap)).reindex (J := Fin (bs.prod (is.prod js)).numel) (numel_of_batch_one hb)
  else
    gemmBatch.runHost L.lib.gemmBatch ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
      (Ops.rowMajorBuf L.lib A amap, (Ops.rowMajorBuf L.lib B bmap, ())) (Fin (bs.prod (is.prod js)).numel)

/-- **The product through layouts into a destination layout on the host, by tiles**: what `Ops.gemmR` computes
(`Host.Lemmas.gemmTileR_eq`), the arguments of NumLean's `tensorGemm` (without the conjugation flags). The fresh
product is `Host.gemmNewTile`; it is the result itself when the destination is row-major from position `0`, has
the size of the product and there is no `beta` (nothing is copied), and is put into `C` through `cmap` by one
launch otherwise (`Host.Ops.scatterOpt`: overwriting, or `β * C + product`, fused, in place). -/
def gemmTileR (L : TileCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none =>
    if h : Layout.plain cmap = true ∧ (bs.prod (is.prod js)).numel = cn then
      (gemmNewTile L alpha A amap B bmap).reindex (J := Fin cn) h.2
    else Ops.scatterOpt L.lib none (gemmNewTile L alpha A amap B bmap) C cmap hc
  | some β => Ops.scatterOpt L.lib (some β) (gemmNewTile L alpha A amap B bmap) C cmap hc

end Host

end NumLean.KernelLang
