module

public import NumLean
public import Tests.Kernel.Host.TableLayouts

/-!
# The tuning tables of the host

* **The default tables make the decisions of the measured thresholds**: `Host.Choice.ofTable` of
  `Host.Tuning.Tables.default` against a copy of the decisions before the tables (`old`, the rules of
  `Choice.ofThresholds` of `Host/Auto.lean` before the tuning tables), method by method, on shapes of one and two
  axes, contiguous, strided and column-major layouts, matrices and matrix products with and without a batch, and
  sizes around every threshold;
* the keys of the data movement (`scatterAdd`, `copySlice`): their defaults are the thresholds measured before;
* the default tables of the complex scalars give the cutoffs measured before the tables (`Host.Cx.Cutoffs.ofTable`),
  and a line of a file changes the cutoff of its method;
* the text format: the default tables read back from their text are the same tables; a file of one line changes
  one entry and keeps the others; the errors of a file;
* the setting: `Tuning.load` with a file given by the environment cannot be tested in this process (the variable
  is read when the program starts); `Tuning.loadFile` and `Tuning.fileIn` are tested instead.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.TuningTest

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host
open NumLean.Tests.KernelLang.Host.Table

/-! ### The decisions before the tuning tables -/

namespace old

@[inline] def vecSmall {r : Rank} (shape : Shape r) (one strided many : Nat) (stridedOK : Bool) (rm : Unit → Bool) :
    Bool :=
  match shape with
  | .leaf e =>
    if e < one then true
    else if rm () then false
    else if stridedOK then decide (e < strided) else true
  | s =>
    if s.numel < one then true
    else if rm () then decide (s.numel < many) else true

@[inline] def matSmall {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (one many : Nat) (rm rmA : Unit → Bool) :
    Bool :=
  match rows, cols with
  | .leaf I, .leaf J =>
    if I * J < one then true
    else if rm () then false else decide (I * J < many)
  | rows, cols =>
    if rows.numel * cols.numel < one then true
    else if rmA () then decide (rows.numel * cols.numel < many) else true

@[inline] def mulSmall {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (one many : Nat) (plain : Unit → Bool) : Bool :=
  if bs.numel = 1 then
    (if is.numel * js.numel * ks.numel < one then true
     else if plain () then false
     else decide (is.numel * js.numel * ks.numel < many))
  else true

def choice (one strided many : Thresholds) : Choice where
  sum {_ _ shape} xmap := vecSmall shape one.sum strided.sum many.sum false fun _ => rowMajor xmap
  axpy {_ _ _ shape} xmap ymap :=
    vecSmall shape one.axpy strided.axpy many.axpy true fun _ => rowMajor xmap && rowMajor ymap
  axpySelf {_ _ shape} src dst :=
    vecSmall shape one.axpySelf strided.axpySelf many.axpySelf true fun _ => rowMajor src && rowMajor dst
  scal {_ _ shape} xmap := vecSmall shape one.scal strided.scal many.scal true fun _ => rowMajor xmap
  dot {_ _ _ shape} xmap ymap :=
    vecSmall shape one.dot strided.dot many.dot false fun _ => rowMajor xmap && rowMajor ymap
  mul {_ _ _ shape} xmap ymap :=
    vecSmall shape one.mul strided.mul many.mul false fun _ => rowMajor xmap && rowMajor ymap
  gemv {_ _ _ _ _ rows cols} amap xmap _ :=
    matSmall rows cols one.gemv many.gemv (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  ger {_ _ _ _ _ rows cols} _ _ _ :=
    match rows, cols with
    | .leaf I, .leaf J => decide (I * J < one.ger)
    | _, _ => true
  gemm {_ _ _ _ _ _ _ bs is js ks} amap bmap cmap :=
    mulSmall bs is js ks one.gemm many.gemm fun _ => Layout.plain amap && Layout.plain bmap && Layout.plain cmap
  gemvNew {_ _ _ _ rows cols} amap xmap :=
    matSmall rows cols one.gemvNew many.gemvNew (fun _ => rowMajor amap && rowMajor xmap) fun _ => rowMajor amap
  gemmNew {_ _ _ _ _ _ bs is js ks} amap bmap :=
    mulSmall bs is js ks one.gemmNew many.gemmNew fun _ => Layout.plain amap && Layout.plain bmap

end old

/-! ### The comparison -/

/-- The sizes of the vectors: around every threshold. -/
def vecNs : List Nat :=
  [0, 1, 3, 4, 100, 127, 128, 129, 159, 160, 161, 255, 256, 257, 319, 320, 321, 383, 384, 385, 511, 512, 513,
    1999, 2000, 2001, 3999, 4000, 4001, 6999, 7000, 7001, 100000]

/-- The sizes `n` of the matrices `n x n`: around every threshold of `rows * cols` and of `n ^ 3`. -/
def matNs : List Nat := [0, 1, 2, 9, 10, 11, 15, 16, 17, 18, 19, 39, 40, 70, 71, 99, 100, 101, 386, 387, 388, 400]

/-- The decisions of the vector methods of two choices agree at `n` entries through the layout `L` of `shape`. -/
def vecSame (a b : Choice) {r : Rank} {shape : Shape r} {N : Nat} (L : Layout shape h(N)) : Bool :=
  a.sum L == b.sum L && a.axpy L L == b.axpy L L && a.axpySelf L L == b.axpySelf L L && a.scal L == b.scal L &&
    a.dot L L == b.dot L L && a.mul L L == b.mul L L

/-- The vector methods at every size of `vecNs`, through the four kinds of layouts. -/
def vecAll (a b : Choice) : Bool :=
  vecNs.all fun n =>
    vecSame a b (Layout.rowMajor h(n)) && vecSame a b (stride2 n) &&
      vecSame a b (Layout.rowMajor (colShape (4 * n))) && vecSame a b (Layout.colMajor (colShape (4 * n)))

/-- The matrix methods of two choices agree on the matrix `amap` (and the vectors `xmap`, `ymap`). -/
def matSame (a b : Choice) {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {AN XN YN : Nat}
    (amap : Layout (.prod rows cols) h(AN)) (xmap : Layout cols h(XN)) (ymap : Layout rows h(YN)) : Bool :=
  a.gemv amap xmap ymap == b.gemv amap xmap ymap && a.gemvNew amap xmap == b.gemvNew amap xmap &&
    a.ger ymap xmap amap == b.ger ymap xmap amap

/-- The matrix products of two choices agree on the operand `amap` for every operand. -/
def mulSame (a b : Choice) {rb ri rk : Rank} {bs : Shape rb} {is : Shape ri} {ks : Shape rk} {AN : Nat}
    (amap : Layout (.prod bs (.prod is ks)) h(AN)) (bmap : Layout (.prod bs (.prod ks is)) h(AN))
    (cmap : Layout (.prod bs (.prod is is)) h(AN)) : Bool :=
  a.gemm amap bmap cmap == b.gemm amap bmap cmap && a.gemmNew amap bmap == b.gemmNew amap bmap

/-- The matrix methods at every size of `matNs`: row-major, sub-matrix and column-major matrices, rows of two axes,
products with and without a batch. -/
def matAll (a b : Choice) : Bool :=
  matNs.all fun n =>
    matSame a b (Layout.rowMajor (h(n).prod h(n))) (Layout.rowMajor h(n)) (Layout.rowMajor h(n)) &&
    matSame a b (subMatrix n) (stride2 n) (stride2 n) &&
    matSame a b (Layout.colMajor (h(n).prod h(n))) (Layout.rowMajor h(n)) (Layout.rowMajor h(n)) &&
    matSame a b (Layout.rowMajor ((colShape (4 * n)).prod h(n))) (Layout.rowMajor h(n))
      (Layout.rowMajor (colShape (4 * n))) &&
    matSame a b (Layout.colMajor ((colShape (4 * n)).prod h(n))) (Layout.rowMajor h(n))
      (Layout.rowMajor (colShape (4 * n))) &&
    mulSame a b (Layout.rowMajor (h(n).prod h(n))).unitBatch (Layout.rowMajor (h(n).prod h(n))).unitBatch
      (Layout.rowMajor (h(n).prod h(n))).unitBatch &&
    mulSame a b (subMatrix n).unitBatch (subMatrix n).unitBatch (subMatrix n).unitBatch &&
    mulSame a b (Layout.rowMajor (h(2).prod (h(n).prod h(n)))) (Layout.rowMajor (h(2).prod (h(n).prod h(n))))
      (Layout.rowMajor (h(2).prod (h(n).prod h(n))))

/-- The default table of `Float32` makes the decisions of the thresholds of `Float32`. -/
def default32_same : Bool :=
  let a := Choice.ofTable Tuning.Tables.default.f32
  let b := old.choice thresholds32 thresholdsStrided32 thresholdsMany32
  vecAll a b && matAll a b

/-- The default table of `Float64` makes the decisions of the thresholds of `Float64`. -/
def default64_same : Bool :=
  let a := Choice.ofTable Tuning.Tables.default.f64
  let b := old.choice thresholds64 thresholdsStrided64 thresholdsMany64
  vecAll a b && matAll a b


/-! ### The text format -/

/-- The default tables read back from their text. -/
def roundTrip : Bool :=
  match Tuning.Tables.default.parse Tuning.Tables.default.toText with
  | .ok ts => ts.toText == Tuning.Tables.default.toText
  | .error _ => false


/-- A file of one line over the default tables. -/
def oneLine : Except String Tuning.Tables :=
  Tuning.Tables.default.parse "# a comment\nnumlean-tuning 1\n\nf64 sum strided 64:0 1000:1\n"

/-- The line changes its entry and the floor of `sum`; the others keep their value. -/
def oneLineOK : Bool :=
  match oneLine with
  | .ok ts =>
    ts.f64.get .sum .strided == #[(64, 0), (1000, 1)] && ts.f64.get .sum .fast == #[(320, 1)] &&
      ts.f64.floor .sum == 320 && ts.f32.get .sum .strided == #[] &&
      ts.f64.variant .sum .strided 999 == 0 && ts.f64.variant .sum .strided 1000 == 1
  | .error _ => false

/-- The floor of a method follows a new first breakpoint below the others, and the class `other` of `dot` then
runs the compiled kernel. -/
def floorOK : Bool :=
  match Tuning.Tables.default.parse "numlean-tuning 1\nf32 dot other 50:1\n" with
  | .ok ts =>
    ts.f32.floor .dot == 50 &&
      (Choice.ofTable ts.f32).dot (Layout.colMajor (colShape 64)) (Layout.colMajor (colShape 64)) == false
  | .error _ => false

/-- A line without breakpoints: always the generic loop. -/
def emptyOK : Bool :=
  match Tuning.Tables.default.parse "numlean-tuning 1\nf64 axpy fast\n" with
  | .ok ts => ts.f64.get .axpy .fast == #[] && ts.f64.variant .axpy .fast 1000000 == 0
  | .error _ => false

/-- **The data movement**: the default thresholds of the scatter-add and of `copySlice` are those measured before
the tuning tables (`256` and `512` at both precisions; the constants `Host.scatterAddThreshold32`, …), only the
class `fast` has an entry, and a line of a file moves the threshold of one precision. -/
def movementOK : Bool :=
  let d := Tuning.Tables.default
  let one (t : Tuning.Table) (op : Tuning.Op) (thr : Nat) : Bool :=
    t.get op .fast == #[(thr, 1)] && t.get op .strided == #[] && t.get op .many == #[] && t.get op .other == #[] &&
      t.threshold op == thr
  one d.f32 .scatterAdd 256 && one d.f64 .scatterAdd 256 && one d.f32 .copySlice 512 && one d.f64 .copySlice 512 &&
    scatterAddThreshold32 == 256 && scatterAddThreshold64 == 256 && copyThreshold32 == 512 &&
    copyThreshold64 == 512 &&
    match d.parse "numlean-tuning 1\nf64 scatterAdd fast 4096:1\nf32 copySlice fast\n" with
    | .ok ts =>
      ts.f64.threshold .scatterAdd == 4096 && ts.f32.threshold .scatterAdd == 256 &&
        ts.f32.threshold .copySlice == Tuning.never && ts.f64.threshold .copySlice == 512
    | .error _ => false

/-- Fails with the name of a check that is `false`. -/
def check (name : String) (b : Bool) : IO Unit :=
  unless b do throw <| IO.userError s!"Tuning: the check {name} failed"

/-- Whether a file is refused. -/
def refused (text : String) : Bool :=
  match Tuning.Tables.default.parse text with
  | .ok _ => false
  | .error _ => true


/-! ### Files and directories, and the test -/

/-- **The test**: the checks above, and a file written and read back through `Tuning.loadFile` (a missing file
and a broken file give the default tables). -/
def run : IO Unit := do
  -- the default tables of the complex scalars give the cutoffs measured before the tables
  let old : Host.Cx.Cutoffs :=
    { sum := Host.Cx.Cutoffs.never, dot := 512, axpy := 512, axpySelf := Host.Cx.Cutoffs.never, scal := 512,
      mul := 512, gemv := 2048, ger := Host.Cx.Cutoffs.never, gemm := 2048, gemvNew := 2048, gemmNew := 1024,
      gemmCols := 0, gemvRows := 0 }
  check "complex32_same" (Host.Cx.Cutoffs.ofTable Tuning.Tables.default.c32 == old)
  check "complex64_same" (Host.Cx.Cutoffs.ofTable Tuning.Tables.default.c64 == old)
  check "complexFile" (match Tuning.Tables.default.parse "numlean-tuning 1\nc64 dot fast 100:1\nc64 gemmCols fast 8:1\n" with
    | .ok ts => (Host.Cx.Cutoffs.ofTable ts.c64).dot == 100 && (Host.Cx.Cutoffs.ofTable ts.c64).gemmCols == 8 &&
        (Host.Cx.Cutoffs.ofTable ts.c32).dot == 512
    | .error _ => false)
  check "default32_same" default32_same
  check "default64_same" default64_same
  check "roundTrip" roundTrip
  check "oneLine" oneLineOK
  check "floor" floorOK
  check "empty" emptyOK
  check "movement" movementOK
  check "refused 0" (refused "")
  check "refused 1" (refused "numlean-tuning 2\n")
  check "refused 2" (refused "numlean-tuning 1\nf16 sum fast 1:1\n")
  check "refused 3" (refused "numlean-tuning 1\nf64 summ fast 1:1\n")
  check "refused 4" (refused "numlean-tuning 1\nf64 sum fastest 1:1\n")
  check "refused 5" (refused "numlean-tuning 1\nf64 sum fast 1:2\n")
  check "refused 6" (refused "numlean-tuning 1\nf64 sum fast 10:1 5:0\n")
  check "refused 7" (refused "numlean-tuning 1\nf64 sum fast 10\n")
  check "refused 8" (refused "numlean-tuning 1\nf64 sum\n")
  check "files 0" (Tuning.sanitize "AMD Ryzen 9 9950X3D 16-Core Processor" == "AMD_Ryzen_9_9950X3D_16-Core_Processor")
  check "files 1" (Tuning.sanitize "  " == "unknown")
  check "files 2" (Tuning.envName "host" == "NUMLEAN_TUNING_HOST")
  check "files 3" ((Tuning.fileIn Host.Tuning.spec "/c" "My CPU").toString == "/c/host/My_CPU/tuning-v1.txt")
  let dir : System.FilePath := ".lake/build/tuning-test"
  IO.FS.createDirAll dir
  let f := dir / "t.txt"
  IO.FS.writeFile f "numlean-tuning 1\nf32 gemm fast 77:1\n"
  let ts ← Tuning.loadFile Host.Tuning.spec f
  unless ts.f32.get .gemm .fast == #[(77, 1)] do throw <| IO.userError "Tuning: the file was not read"
  IO.FS.writeFile f "numlean-tuning 1\nf32 gemm fast x\n"
  let ts ← Tuning.loadFile Host.Tuning.spec f
  unless ts.toText == Tuning.Tables.default.toText do throw <| IO.userError "Tuning: a broken file was used"
  let ts ← Tuning.loadFile Host.Tuning.spec (dir / "missing.txt")
  unless ts.toText == Tuning.Tables.default.toText do throw <| IO.userError "Tuning: a missing file was used"
  -- without a setting, the tables of this run are the default ones
  if (← IO.getEnv "NUMLEAN_TUNING").isNone && (← IO.getEnv "NUMLEAN_TUNING_HOST").isNone then
    unless Host.Tuning.current.toText == Tuning.Tables.default.toText do
      throw <| IO.userError "Tuning: the tables of this run are not the default ones"
  IO.println "Tuning: ok"

end NumLean.Tests.KernelLang.Host.TuningTest
