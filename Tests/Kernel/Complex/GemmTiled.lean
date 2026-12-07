/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.Ops.GemmTiledLemmas
public meta import NumLean.Kernel.Complex.Ops.GemmTiledLemmas
public import NumLean.Kernel.Complex.Lib.GemmTiledLemmas
public meta import NumLean.Kernel.Complex.Lib.GemmTiledLemmas
public import NumLean.Kernel.Complex.Lib.GemmRegBLemmas
public meta import NumLean.Kernel.Complex.Lib.GemmRegBLemmas
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# The batched complex matrix product by tiles on host tensors

`cgemmNewByTiles` and `cgemmByTiles` (`Complex/Ops/GemmTiled.lean`) run by the interpreter on host tensors of `Complex64` and
`Complex32`, against `cgemmNew` and `cgemm` (the per-element kernel) **bit for bit** on data that rounds (they
are equal by `Ops.Lemmas.cgemmNewByTiles_eq_cgemmNew`, `cgemmByTiles_eq_cgemm`; this runs the launches), and against
NumLean's `TensorRingOps` methods of the host: every conjugation flag, `beta` given or not, row-major and
column-major layouts of the operands and of the destination (a column-major layout is a strided one in the
row-major numbering the kernel works in), a batch, extents below, at and above the tile size `16`; with a batch of
`64` elements the product has `64` blocks of `64 x 64` and the launch is the register-blocked `cgemmRegB64`
(`Cx.regBPick`), with `DeviceTune.c64` the tiles. Then the register-blocked kernel with small blocks against the tiles,
`Kernel.bound` of the kernels, the test `Kernel.launchInBounds` of the launches (`lz := true`) and of launches with
a buffer one entry short, and the axioms of the theorems.
-/

-- the checks below are functions of `Unit`, not constants: a constant is computed when the test program starts
set_option compiler.extract_closed false

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.GemmTiled

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- `cgemmNewByTiles` and `cgemmByTiles` on `Complex64` for the four groups of axes. -/
def testGemm64 {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (name : String) (flags : List (Bool × Bool)) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A := t64 an (c64 5)
  let B := t64 bn (c64 61)
  let C := t64 cn (c64 97)
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    for (conjA, conjB) in flags do
      let P := cgemmNewByTiles conjA conjB alpha A amap B bmap
      check (same64 P (cgemmNew conjA conjB alpha A amap B bmap))
        s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewByTiles differs from cgemmNew"
      check (same64 P (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
        s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewByTiles differs from tensorGemmNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex64)] do
        let Q := cgemmByTiles conjA conjB alpha beta A amap B bmap C cmap hc
        check (same64 Q (cgemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmByTiles differs from cgemm"
        check (same64 Q (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmByTiles differs from tensorGemm"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/col/row"

/-- `cgemmNewByTiles` and `cgemmByTiles` on `Complex32` for the four groups of axes. -/
def testGemm32 {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (name : String) (flags : List (Bool × Bool)) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A := t32 an (c32 5)
  let B := t32 bn (c32 61)
  let C := t32 cn (c32 97)
  let alpha : Complex32 := ⟨1.1, 0.7⟩
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    for (conjA, conjB) in flags do
      let P := cgemmNewByTiles conjA conjB alpha A amap B bmap
      check (same32 P (cgemmNew conjA conjB alpha A amap B bmap))
        s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewByTiles differs from cgemmNew"
      check (same32 P (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
        s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewByTiles differs from tensorGemmNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex32)] do
        let Q := cgemmByTiles conjA conjB alpha beta A amap B bmap C cmap hc
        check (same32 Q (cgemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmByTiles differs from cgemm"
        check (same32 Q (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmByTiles differs from tensorGemm"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/col/row"

/-- The four pairs of conjugation flags. -/
def allFlags : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

-- below the tile size, with a batch and axes of rank two
#eval testGemm64 h(2) h(3) h(4) h(2) "2 x (3 x 2) (2 x 4)" allFlags
#eval testGemm64 h(1) h(2, 2) h(3) h(2) "1 x ((2 x 2) x 2) (2 x 3)" allFlags
#eval testGemm32 h(1, 2) h(2) h(2) h(1, 3) "(1 x 2) x (2 x (1 x 3)) ((1 x 3) x 2)" allFlags
-- at the tile size
#eval testGemm64 h(1) h(16) h(16) h(16) "16 x 16 x 16" [(true, false)]
#eval testGemm32 h(2) h(16) h(16) h(16) "2 x (16 x 16 x 16)" [(false, true)]
-- above the tile size in every extent: several groups per batch element, a last tile of `k` that is not full
#eval testGemm64 h(2) h(17) h(33) h(19) "2 x (17 x 19) (19 x 33)" [(false, false), (true, true)]
#eval testGemm32 h(3) h(18) h(5) h(35) "3 x (18 x 35) (35 x 5)" [(true, false)]

/-- With 64 batch elements the product has `64` blocks of `64 x 64` and `cgemmNewByTiles` launches the register-blocked
kernel (`Cx.regBPick`): the same bits as `cgemmNew`. (One launch of `64` groups of `256` work items takes the
interpreter about ten seconds.) -/
def regBPathOK (_ : Unit) : Bool :=
  let A := t32 (64 * 2 * 9) (c32 5)
  let B := t32 (64 * 9 * 3) (c32 61)
  let alpha : Complex32 := ⟨1.1, 0.7⟩
  let amap : Layout (h(64).prod (h(2).prod h(9))) h(64 * 2 * 9) := Layout.rowMajor _
  let bmap : Layout (h(64).prod (h(9).prod h(3))) h(64 * 9 * 3) := Layout.rowMajor _
  Cx.regBPick {} 64 2 3 &&
    same32 (cgemmNewByTiles true false alpha A amap B bmap) (cgemmNew true false alpha A amap B bmap)

#guard regBPathOK ()

/-- `Cx.gemmDevice` with `DeviceTune.c64` takes the tiles: the same bits as without (both are `cgemmK`). -/
def wideSame (_ : Unit) : Bool :=
  let A := t32 (64 * 3 * 10) (c32 5)
  let B := t32 (64 * 10 * 5) (c32 61)
  let pa := AnyBuf.ofTensorArr (Cx.toPairs (R := Float32) A)
  let pb := AnyBuf.ofTensorArr (Cx.toPairs (R := Float32) B)
  let al : SmallTensor Float32 h(2) := Cx.mk 1.1 0.7
  let P := Cx.gemmDevice false true 64 3 5 10 al pa pb (64 * (3 * 5)) DeviceTune.c64
  let Q := Cx.gemmDevice false true 64 3 5 10 al pa pb (64 * (3 * 5))
  same32 (Cx.ofPairs (K := Complex32) P) (Cx.ofPairs Q)

#guard wideSame ()

/-! ### The register-blocked kernel with small blocks

`cgemmRegB c c wy wx tm tn bk` with blocks smaller than the extents (several groups per batch element and several
tiles of `k`, the last one partial) is the product by tiles bit for bit: both store `alpha` times `Cx.Tile.entry`.
-/

/-- The register-blocked product with `wy x wx` work items of `tm x tn` entries and tiles of `bk`, as host pairs. -/
def regBSmall (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (nb I J K : Nat)
    (A B : AnyBuf Float64 (.vec 2)) (al : SmallTensor Float64 h(2)) : Tensor Float64 (Fin (nb * (I * J) * 2)) :=
  (cgemmRegB conjA conjB wy wx tm tn bk).runNew (Cx.RegB.params I J K ((I + wy * tm - 1) / (wy * tm)) al) (A, (B, ()))
    [nb * ((I + wy * tm - 1) / (wy * tm)), (J + wx * tn - 1) / (wx * tn)] (nb * (I * J) * 2)
    (Cx.RegB.Lemmas.independent conjA conjB wy wx tm tn bk hbk I J K _ al _ _ _ _ _)

/-- The register-blocked product with small blocks is the product by tiles, bit for bit. -/
def regBSmallOK (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (nb I J K : Nat) : Bool :=
  let A := t64 (nb * I * K) (c64 5)
  let B := t64 (nb * K * J) (c64 61)
  let pa := AnyBuf.ofTensorArr (Cx.toPairs (R := Float64) A)
  let pb := AnyBuf.ofTensorArr (Cx.toPairs (R := Float64) B)
  let al : SmallTensor Float64 h(2) := Cx.mk 1.1 0.7
  let P := Cx.pairsOfFlat (regBSmall conjA conjB wy wx tm tn bk hbk nb I J K pa pb al)
  let Q := Cx.tiled conjA conjB nb I J K al pa pb (nb * (I * J))
  same64 (Cx.ofPairs (K := Complex64) P) (Cx.ofPairs Q)

#guard regBSmallOK false false 2 3 2 2 3 (by decide) 2 9 13 7
#guard regBSmallOK true false 3 2 1 3 4 (by decide) 1 10 11 9
#guard regBSmallOK false true 2 2 2 1 5 (by decide) 3 5 6 11
#guard regBSmallOK true true 1 1 3 2 2 (by decide) 2 7 4 5

/-! ### `Kernel.bound` and the test of a launch -/

#guard (cgemmTiled16 false false).bound.isSome
#guard (cgemmTiled16 true false).bound.isSome
#guard (cgemmTiled16 false true).bound.isSome
#guard (cgemmTiled16 true true).bound.isSome
-- the register-blocked kernel has no polynomial (as `gemmRegB`): its launches are tested by their own analysis
#guard (cgemmRegB64 false false).bound.isNone

/-- A buffer of `n` pairs of zeros. -/
def zeroPairs (n : Nat) : Tensor (SmallTensor Float32 h(2)) (Fin n) := Tensor.replicate 0

#guard (cgemmRegB64 true true).widthAt (R := Float32) (Cx.RegB.params 512 512 512 8 0)
    ((AnyBuf.ofTensorArr (zeroPairs (512 * 512))).view, ((AnyBuf.ofTensorArr (zeroPairs (512 * 512))).view, ()))
    [8, 8] [2 * 512 * 512] [] == some .i32

/-- The test of the launch of `Cx.tiled conjA conjB nb I J K` on operands of `na` and `nbB` entries, into an
output of `no` entries of `real[2]`. -/
def tiledOK (conjA conjB : Bool) (nb I J K na nbB no : Nat) : Bool :=
  (cgemmTiled16 conjA conjB).launchInBounds ((I : Int), ((J : Int), ((K : Int), ((0 : SmallTensor Float32 h(2)), ()))))
    (AnyBuf.ofTensorArr (zeroPairs na), (AnyBuf.ofTensorArr (zeroPairs nbB), ()))
    [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] [no] true

#guard tiledOK false false 1 3 4 2 (3 * 2) (2 * 4) (3 * 4)
#guard tiledOK true false 2 17 33 19 (2 * 17 * 19) (2 * 19 * 33) (2 * 17 * 33)
#guard tiledOK false true 3 16 16 16 (3 * 16 * 16) (3 * 16 * 16) (3 * 16 * 16)
#guard tiledOK true true 1 40 50 70 (40 * 70) (70 * 50) (40 * 50)

/-- The test of the launch of `Cx.regB conjA conjB nb I J K` on operands of `na` and `nbB` entries, into an
output of `no` reals. -/
def regBOK (conjA conjB : Bool) (nb I J K na nbB no : Nat) : Bool :=
  (cgemmRegB64 conjA conjB).launchInBounds (Cx.RegB.params I J K (Cx.blocks64 I) (0 : SmallTensor Float32 h(2)))
    (AnyBuf.ofTensorArr (zeroPairs na), (AnyBuf.ofTensorArr (zeroPairs nbB), ()))
    [nb * Cx.blocks64 I, Cx.blocks64 J] [no] true

#guard regBOK false false 1 512 512 512 (512 * 512) (512 * 512) (2 * 512 * 512)
#guard regBOK true false 2 70 130 19 (2 * 70 * 19) (2 * 19 * 130) (2 * 2 * 70 * 130)
#guard !regBOK true false 2 70 130 19 (2 * 70 * 19 - 1) (2 * 19 * 130) (2 * 2 * 70 * 130)
#guard !regBOK true false 2 70 130 19 (2 * 70 * 19) (2 * 19 * 130) (2 * 2 * 70 * 130 - 1)
-- an operand or the output one entry short: refused
#guard !tiledOK true false 2 17 33 19 (2 * 17 * 19 - 1) (2 * 19 * 33) (2 * 17 * 33)
#guard !tiledOK true false 2 17 33 19 (2 * 17 * 19) (2 * 19 * 33 - 1) (2 * 17 * 33)
#guard !tiledOK true false 2 17 33 19 (2 * 17 * 19) (2 * 19 * 33) (2 * 17 * 33 - 1)

/-! ### The axioms of the theorems -/

/--
info: 'NumLean.KernelLang.Cx.Tile.Lemmas.evalGroup_tiled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Tile.Lemmas.evalGroup_tiled

/--
info: 'NumLean.KernelLang.Cx.Tile.Lemmas.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Tile.Lemmas.independent

/--
info: 'NumLean.KernelLang.Cx.RegB.Lemmas.evalGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.RegB.Lemmas.evalGroup

/--
info: 'NumLean.KernelLang.Cx.RegB.Lemmas.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.RegB.Lemmas.independent

/--
info: 'NumLean.KernelLang.Cx.RegB.Lemmas.regB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.RegB.Lemmas.regB_eq

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmNewByTiles_eq_cgemmNew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmNewByTiles_eq_cgemmNew

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmByTiles_eq_cgemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmByTiles_eq_cgemm

end NumLean.Tests.KernelLang.Cx.GemmTiled
