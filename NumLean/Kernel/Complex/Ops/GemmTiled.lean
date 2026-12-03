module

public import NumLean.Kernel.Ops.DeviceTune
public import NumLean.Kernel.Complex.Lib.GemmTiledLemmas
public import NumLean.Kernel.Complex.Lib.GemmTiled
public import NumLean.Kernel.Complex.Lib.GemmRegBLemmas
public import NumLean.Kernel.Complex.Ops.Products
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Run.Launch

/-!
# The batched complex matrix product through NumLean's layouts, by tiles

The operations `cgemmNew` and `cgemm` of `Complex/Ops/Products.lean` with the tiled kernel `cgemmTiled16`
(`Complex/Lib/GemmTiled.lean`) in place of the per-element kernel `cgemmK`: the work of a `16 x 16` tile of the
product is shared by a work-group of `256` work items, which stage the tiles of the operands in shared arrays.

* `Cx.tiled conjA conjB nb I J K alpha A B N`: **one launch of `cgemmTiled16`** over the grid of
  `nb x ⌈I / 16⌉ x ⌈J / 16⌉` groups into a fresh flat output, read as `N` pairs; for `N = nb I J` the launch
  carries the proof that it stores every scalar (`Kernel.runNewCovered`: no fill). It is the launch of `cgemmK`
  (`Cx.Tile.Lemmas.tiled_eq`);
* `operandPairs xs xmap`: an operand as a row-major buffer of pairs: the tensor itself when its layout is plain, else
  gathered;
* `Cx.regB conjA conjB nb I J K alpha A B N`: **one launch of the register-blocked `cgemmRegB64`** (blocks of
  `64 x 64` entries, `4 x 4` per work item) over the grid of `nb ⌈I / 64⌉ x ⌈J / 64⌉` groups, also without a fill;
  `Cx.gemmDevice`: `Cx.regB` for a 4-byte scalar and at least `64` blocks (`Cx.regBPick`), else `Cx.tiled`;
* `cgemmNewByTilesPairs`, `cgemmNewByTiles conjA conjB alpha A amap B bmap tune`: the fresh batched product, the arguments of
  `tensorGemmNew`. **One launch for plain operands** (each other operand gathered first, `operandPairs`):
  `Cx.gemmDevice` with `alpha` as its parameter and every batch element in the one launch;
* `cgemmByTiles conjA conjB alpha beta A amap B bmap C cmap hc`: the product into a destination layout, the arguments
  of `tensorGemm`: the fresh product, then the update `Ops.cscatterOpt`.

The theorems are listed in `Complex/Ops/GemmTiledLemmas.lean` and proved in `Complex/Internal/GemmTiledOps.lean`:
**the operations are `cgemmNew` and `cgemm`, in every model** (`Ops.Lemmas.cgemmNewByTiles_eq_cgemmNew`,
`Ops.Lemmas.cgemmByTiles_eq_cgemm`): every entry is the left fold of `cgemmK`, floats included.

No theorem is kept here: the proof the launch takes is `Cx.Tile.Lemmas.independent`
(`Complex/Lib/GemmTiledLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The batched complex product of row-major operands by tiles of `16`**, as `N` pairs: one launch of
`cgemmTiled16 conjA conjB` over the grid of `nb x ⌈I / 16⌉ x ⌈J / 16⌉` groups, into a fresh flat output of `2 N`
scalars. For `N = nb I J` every entry is stored, and the launch carries the proof (`Kernel.runNewCovered`,
`Cx.Tile.Lemmas.covers`: a device never fills the output). -/
def Cx.tiled (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  if hN : N = nb * (I * J) then
    Cx.pairsOfFlat ((cgemmTiled16 conjA conjB).runNewCovered ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
      (A, (B, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
      (Cx.Tile.Lemmas.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2))
      (by subst hN; exact Cx.Tile.Lemmas.covers conjA conjB I J K nb alpha _ _))
  else
    Cx.pairsOfFlat ((cgemmTiled16 conjA conjB).runNew ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
      [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
      (Cx.Tile.Lemmas.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2)))

/-- The number of blocks of `64` of `n` entries: `⌈n / 64⌉`. -/
def Cx.blocks64 (n : Nat) : Nat := (n + 64 - 1) / 64

/-- **The register-blocked complex product of row-major operands**, as `N` pairs: one launch of
`cgemmRegB64 conjA conjB` over the grid of `nb ⌈I / 64⌉ x ⌈J / 64⌉` groups (blocks of `64 x 64` entries), into a
fresh flat output of `2 N` scalars. For `N = nb I J` every entry is stored, and the launch carries the proof
(`Kernel.runNewCovered`, `Cx.RegB.Lemmas.covers`). Every entry is the value of `Cx.tiled`
(`Cx.RegB.Lemmas.regB_eq`). -/
def Cx.regB (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  if hN : N = nb * (I * J) then
    Cx.pairsOfFlat ((cgemmRegB64 conjA conjB).runNewCovered (Cx.RegB.params I J K (Cx.blocks64 I) alpha)
      (A, (B, ())) [nb * Cx.blocks64 I, Cx.blocks64 J] (N * 2)
      (Cx.RegB.Lemmas.independent conjA conjB 16 16 4 4 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))
      (by
        subst hN
        refine Cx.RegB.Lemmas.covers conjA conjB 16 16 4 4 8 (by decide) I J K _ nb _ alpha _ _ ?_ ?_
        · have h1 := Nat.div_add_mod (I + 64 - 1) 64
          have h2 := Nat.mod_lt (I + 64 - 1) (show 0 < 64 by decide)
          unfold Cx.blocks64; omega
        · have h1 := Nat.div_add_mod (J + 64 - 1) 64
          have h2 := Nat.mod_lt (J + 64 - 1) (show 0 < 64 by decide)
          unfold Cx.blocks64; omega))
  else
    Cx.pairsOfFlat ((cgemmRegB64 conjA conjB).runNew (Cx.RegB.params I J K (Cx.blocks64 I) alpha) (A, (B, ()))
      [nb * Cx.blocks64 I, Cx.blocks64 J] (N * 2)
      (Cx.RegB.Lemmas.independent conjA conjB 16 16 4 4 8 (by decide) I J K _ alpha _ _ _ _ (N * 2)))

/-- **The register-blocked product is taken when it has at least `64` blocks of `64 x 64` entries**: fewer
groups leave compute units of the device idle, and the tiles of `16` are then faster. -/
def Cx.regBPick (tune : DeviceTune) (nb I J : Nat) : Bool := tune.cxMinGroups ≤ nb * Cx.blocks64 I * Cx.blocks64 J

/-- **The batched complex product of row-major operands on a device**, as `N` pairs: `Cx.regB` for products of at
least `64` blocks of `64 x 64` (`Cx.regBPick`) of a 4-byte scalar, else `Cx.tiled`. With 8-byte scalars
(`tune.cxRegB` false, as for `DeviceTune.c64`) the tiles of `16`: the register-blocked product of `Complex64` measured
2–8 % slower on the RTX 5070 Ti (`1024³` 27.7 against 25.6 ms; the device multiplies `double` at a small fraction of
the `float` rate, and four times the registers per work item cost more than the loads they save). The same tensor in
every model (`Cx.Lemmas.gemmDevice_eq`). -/
def Cx.gemmDevice (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (N : Nat) (tune : DeviceTune := {}) : Tensor (SmallTensor R h(2)) (Fin N) :=
  if tune.cxRegB && Cx.regBPick tune nb I J then Cx.regB conjA conjB nb I J K alpha A B N
  else Cx.tiled conjA conjB nb I J K alpha A B N

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **An operand of the product as a row-major buffer of `real[2]`**: the pairs of the tensor itself when its
layout is plain (`Layout.plain`, no launch), else its pairs gathered through the layout (one launch). Read inside
the shape, both are the gathered pairs (`Ops.Lemmas.read_operandPairs`). -/
def operandPairs {q : Rank} {shape : Shape q} {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    AnyBuf R (.vec 2) :=
  if Layout.plain xmap then AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)
  else AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap)

/-- The fresh batched product on a device, as a row-major buffer of `real[2]` over `bs x (is x js)`: an operand is
gathered only when its layout is not plain (`operandPairs`), then one launch of `Cx.gemmDevice` (`tune`: an 8-byte
scalar). -/
def cgemmNewByTilesPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  Cx.gemmDevice conjA conjB bs.numel is.numel js.numel ks.numel (Cx.toPair alpha)
    (operandPairs (R := R) A amap) (operandPairs (R := R) B bmap) (bs.prod (is.prod js)).numel tune

/-- **The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])` by tiles**, row-major over
`bs x (is x js)`: what NumLean's `tensorGemmNew` takes. It is `cgemmNew` (`Lemmas.cgemmNewByTiles_eq_cgemmNew`).
One launch for plain operands. -/
def cgemmNewByTiles {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewByTilesPairs conjA conjB alpha A amap B bmap tune)

/-- **`C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` on complex tensors through layouts of any rank, by
tiles**: what NumLean's `tensorGemm` takes. The fresh product, then one update that puts it into `C` through
`cmap`. It is `cgemm` (`Lemmas.cgemmByTiles_eq_cgemm`). Two launches for plain operands. -/
def cgemmByTiles {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewByTilesPairs conjA conjB alpha A amap B bmap tune) C cmap hc

end Ops

end NumLean.KernelLang
