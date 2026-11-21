module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.Ops.LanesGemmLemmas
public meta import NumLean.Kernel.Complex.Ops.LanesGemmLemmas
public import NumLean.Kernel.Complex.Lib.LanesGemmLemmas
public meta import NumLean.Kernel.Complex.Lib.LanesGemmLemmas
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# The batched complex matrix product by tiles on host tensors

`cgemmNewL` and `cgemmL` (`Complex/Ops/LanesGemm.lean`) run by the interpreter on host tensors of `Complex64` and
`Complex32`, against `cgemmNewR` and `cgemmR` (the per-element kernel) **bit for bit** on data that rounds (they
are equal by `Ops.Lemmas.cgemmNewL_eq_cgemmNewR`, `cgemmL_eq_cgemmR`; this runs the launches), and against
NumLean's `TensorRingOps` methods of the host: every conjugation flag, `beta` given or not, row-major and
column-major layouts of the operands and of the destination (a column-major layout is a strided one in the
row-major numbering the kernel works in), a batch, extents below, at and above the tile size `16`. Then
`Kernel.bound` of the four kernels, the test `Kernel.launchInBounds` of the launches (`lz := true`) and of launches
with a buffer one entry short, and the axioms of the theorems.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.LanesGemm

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- `cgemmNewL` and `cgemmL` on `Complex64` for the four groups of axes. -/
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
      let P := cgemmNewL conjA conjB alpha A amap B bmap
      check (same64 P (cgemmNewR conjA conjB alpha A amap B bmap))
        s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewL differs from cgemmNewR"
      check (same64 P (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
        s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewL differs from tensorGemmNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex64)] do
        let Q := cgemmL conjA conjB alpha beta A amap B bmap C cmap hc
        check (same64 Q (cgemmR conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmL differs from cgemmR"
        check (same64 Q (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex64 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmL differs from tensorGemm"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "row/col/row"

/-- `cgemmNewL` and `cgemmL` on `Complex32` for the four groups of axes. -/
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
      let P := cgemmNewL conjA conjB alpha A amap B bmap
      check (same32 P (cgemmNewR conjA conjB alpha A amap B bmap))
        s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewL differs from cgemmNewR"
      check (same32 P (TensorRingOps.tensorGemmNew conjA conjB alpha A amap B bmap))
        s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}: cgemmNewL differs from tensorGemmNew"
      for beta in [none, some (⟨-0.3, 2.1⟩ : Complex32)] do
        let Q := cgemmL conjA conjB alpha beta A amap B bmap C cmap hc
        check (same32 Q (cgemmR conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmL differs from cgemmR"
        check (same32 Q (TensorRingOps.tensorGemm conjA conjB alpha beta A amap B bmap C cmap hc))
          s!"Complex32 {name}, {lname}, conj = {conjA} {conjB}, beta = {beta.isSome}: cgemmL differs from tensorGemm"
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

/-! ### `Kernel.bound` and the test of a launch -/

#guard (cgemmTiled16 false false).bound.isSome
#guard (cgemmTiled16 true false).bound.isSome
#guard (cgemmTiled16 false true).bound.isSome
#guard (cgemmTiled16 true true).bound.isSome

/-- A buffer of `n` pairs of zeros. -/
def zeroPairs (n : Nat) : Tensor (SmallTensor Float32 h(2)) (Fin n) := Tensor.replicate 0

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
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmNewL_eq_cgemmNewR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmNewL_eq_cgemmNewR

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemmL_eq_cgemmR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemmL_eq_cgemmR

end NumLean.Tests.KernelLang.Cx.LanesGemm
