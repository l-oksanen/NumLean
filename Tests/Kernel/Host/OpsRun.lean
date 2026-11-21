module

public import NumLean.Kernel.Host.Lib
public import Tests.Kernel.Host.Util

/-!
# Operations with compiled launches against the interpreter, and updates in place

`run`, at `Float32` and at `Float64`, with the compiled kernels of the library (`Host.codes32`, `Host.codes64`):

* `Host.Ops.axpyR` (the family `axpyN` over the normalised axes of two layouts, in place) against `Ops.axpyR`
  through the interpreter, for shapes of ranks 1 to 8 and the row-major and column-major layouts of `x` and of
  `y`: **strided layouts**, and a launch over more axes than the compiled members of the family, which runs the
  semantics;
* `Host.Ops.sumR`, `Host.Ops.dotR` (work-group programs with shared memory) against `Ops.sumR`, `Ops.dotR`;
* `Host.Ops.gemmNewR`, `Host.Ops.gemmNewFast` (gathers, the batched product, the register-blocked product, the
  scaling in place) against `Ops.gemmNewR`, `Ops.gemmNewFast`;
* `Host.Ops.scalR`, `mulR`, `axpySelfR`, `scatterR`, `scatterAddR` (the updates through one or two layouts, in
  place, and the scatters) against the operations of `Ops/`, for the same shapes and layouts as `axpyR`;
* `Host.Ops.gemvNewR`, `gemvR` (with and without `beta`), `gerR` against `Ops.gemvNewR`, `Ops.gemvR`, `Ops.gerR`,
  for row and column shapes of ranks 1 and 2 and row-major and column-major layouts of the matrix and of the
  vectors;
* `Host.Ops.gemmNewLoop` (a slice, the register-blocked product and a placement per batch element), `gemmNew`
  and `gemmR` (with and without `beta`, into a row-major and a column-major destination) against
  `Ops.gemmNewLoop`, `Ops.gemmNew`, `Ops.gemmR`;

every scalar bit for bit; and `runInPlace` (unsafe: it reads addresses):

* **an update in place of a tensor that nothing else holds stores into its buffer**: the result is the same
  object;
* **an update in place of a tensor that is still held does not change it**: the result is another object, and
  the held tensor has its contents.

It is a compiled test.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- `axpyR` over a shape, for the four pairs of layouts. -/
def opsAxpy (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {q : Rank} (shape : Shape q) (name : String) :
    IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  have hcol : col.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1
  let x : R^[N] := vec N (g X 61)
  let y : R^[N] := vec N (g X 62)
  let a : R := X.ofFloat 0.7
  let one (xmap ymap : Layout shape h(N)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    same X s!"axpyR {name} {lname}" (Host.Ops.axpyR L a x xmap y ymap hy) (Ops.axpyR a x xmap y ymap hy)
    T.launches.modify (· + 1)
  one row row hrow "row/row"
  one col row hrow "col/row"
  one row col hcol "row/col"
  one col col hcol "col/col"

/-- `sumR` and `dotR` over a shape, through the row-major and the column-major layouts. -/
def opsReduce (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {q : Rank} (shape : Shape q) (name : String) :
    IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  let x : R^[N] := vec N (g X 63)
  let y : R^[N] := vec N (g X 64)
  for G in [1, 3] do
    let z : R^[G] := vec G fun _ => X.ofFloat 0
    let z1 : R^[1] := vec 1 fun _ => X.ofFloat 0
    for (xmap, lname) in [(row, "row"), (col, "col")] do
      same X s!"sumR {name} {lname} G = {G}" (Host.Ops.sumR L G x xmap z z1) (Ops.sumR G x xmap z z1)
      same X s!"dotR {name} {lname}/row G = {G}" (Host.Ops.dotR L G x xmap y row z z1) (Ops.dotR G x xmap y row z z1)
      same X s!"dotR {name} {lname}/col G = {G}" (Host.Ops.dotR L G x xmap y col z z1) (Ops.dotR G x xmap y col z z1)
      T.launches.modify (· + 6)

/-- The products over four groups of axes, through row-major and column-major layouts of the operands. -/
def opsGemm (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri)
    (js : Shape rj) (ks : Shape rk) (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let A : R^[an] := vec an (g X 65)
  let B : R^[bn] := vec bn (g X 66)
  let zero : R^[(bs.prod (is.prod js)).numel] := vec _ fun _ => X.ofFloat 0
  let alpha : R := X.ofFloat (-1.3)
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (lname : String) : IO Unit := do
    same X s!"gemmNewR {name} {lname}" (Host.Ops.gemmNewR L alpha A amap B bmap) (Ops.gemmNewR alpha A amap B bmap)
    T.launches.modify (· + 3)
    if bs.numel == 1 then
      same X s!"gemmNewFast {name} {lname}" (Host.Ops.gemmNewFast L alpha A amap B bmap zero)
        (Ops.gemmNewFast alpha A amap B bmap zero)
      T.launches.modify (· + 4)
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"

/-- `scalR`, `mulR`, `axpySelfR`, `scatterR` and `scatterAddR` over a shape, through row-major and column-major
layouts. -/
def opsUpdate (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {q : Rank} (shape : Shape q) (name : String) :
    IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  have hcol : col.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1
  let x : R^[N] := vec N (g X 81)
  let y : R^[N] := vec N (g X 82)
  let P : R^[shape.numel] := vec _ (g X 83)
  let a : R := X.ofFloat (-0.6)
  let one (xmap ymap : Layout shape h(N)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    same X s!"scalR {name} {lname}" (Host.Ops.scalR L a y ymap hy) (Ops.scalR a y ymap hy)
    same X s!"mulR {name} {lname}" (Host.Ops.mulR L x xmap y ymap hy) (Ops.mulR x xmap y ymap hy)
    same X s!"axpySelfR {name} {lname}" (Host.Ops.axpySelfR L a y xmap ymap hy) (Ops.axpySelfR a y xmap ymap hy)
    same X s!"scatterR {name} {lname}" (Host.Ops.scatterR L P y ymap hy) (Ops.scatterR P y ymap hy)
    same X s!"scatterAddR {name} {lname}" (Host.Ops.scatterAddR L a P y ymap hy) (Ops.scatterAddR a P y ymap hy)
    T.launches.modify (· + 6)
  one row row hrow "row/row"
  one col row hrow "col/row"
  one row col hcol "row/col"
  one col col hcol "col/col"

/-- `gemvNewR`, `gemvR` and `gerR` over a row shape and a column shape, through row-major and column-major
layouts of the matrix and of the vectors. -/
def opsGemv (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {rr rc : Rank} (rows : Shape rr) (cols : Shape rc)
    (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let A : R^[an] := vec an (g X 84)
  let x : R^[cols.numel] := vec _ (g X 85)
  let y : R^[rows.numel] := vec _ (g X 86)
  let zero : R^[rows.numel] := vec _ fun _ => X.ofFloat 0
  let alpha : R := X.ofFloat 1.7
  let arow : Layout (rows.prod cols) h(an) := Layout.rowMajor _
  let acol : Layout (rows.prod cols) h(an) := Layout.colMajor _
  have harow : arow.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  have hacol : acol.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  let xrow : Layout cols h(cols.numel) := Layout.rowMajor _
  let xcol : Layout cols h(cols.numel) := Layout.colMajor _
  let yrow : Layout rows h(rows.numel) := Layout.rowMajor _
  let ycol : Layout rows h(rows.numel) := Layout.colMajor _
  have hyrow : yrow.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  have hycol : ycol.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  let one (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (xmap : Layout cols h(cols.numel))
      (ymap : Layout rows h(rows.numel)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    same X s!"gemvNewR {name} {lname}" (Host.Ops.gemvNewR L alpha A amap x xmap zero)
      (Ops.gemvNewR alpha A amap x xmap zero)
    same X s!"gemvR {name} {lname}, no beta" (Host.Ops.gemvR L alpha none A amap x xmap y ymap hy zero)
      (Ops.gemvR alpha none A amap x xmap y ymap hy zero)
    same X s!"gemvR {name} {lname}, beta" (Host.Ops.gemvR L alpha (some (X.ofFloat 0.4)) A amap x xmap y ymap hy zero)
      (Ops.gemvR alpha (some (X.ofFloat 0.4)) A amap x xmap y ymap hy zero)
    -- the rank-one update `A := A + alpha y xᵀ` (`y` over the rows, `x` over the columns)
    same X s!"gerR {name} {lname}" (Host.Ops.gerR L alpha y ymap x xmap A amap ha)
      (Ops.gerR alpha y ymap x xmap A amap ha)
    T.launches.modify (· + 14)
  one arow harow xrow yrow hyrow "row, row, row"
  one acol hacol xrow yrow hyrow "col, row, row"
  one arow harow xcol ycol hycol "row, col, col"
  one acol hacol xcol ycol hycol "col, col, col"

/-- `gemmNewLoop`, `gemmNew` and `gemmR` over four groups of axes, through row-major and column-major layouts of
the operands and of the destination. -/
def opsGemmR (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri)
    (js : Shape rj) (ks : Shape rk) (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A : R^[an] := vec an (g X 87)
  let B : R^[bn] := vec bn (g X 88)
  let C : R^[cn] := vec cn (g X 89)
  let zero : R^[(bs.prod (is.prod js)).numel] := vec _ fun _ => X.ofFloat 0
  let alpha : R := X.ofFloat 0.9
  let crow : Layout (bs.prod (is.prod js)) h(cn) := Layout.rowMajor _
  let ccol : Layout (bs.prod (is.prod js)) h(cn) := Layout.colMajor _
  have hcrow : crow.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  have hccol : ccol.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    same X s!"gemmNewLoop {name} {lname}" (Host.Ops.gemmNewLoop L alpha A amap B bmap zero)
      (Ops.gemmNewLoop alpha A amap B bmap zero)
    same X s!"gemmNew {name} {lname}" (Host.Ops.gemmNew L alpha A amap B bmap zero) (Ops.gemmNew alpha A amap B bmap zero)
    same X s!"gemmR {name} {lname}, no beta" (Host.Ops.gemmR L alpha none A amap B bmap C cmap hc zero)
      (Ops.gemmR alpha none A amap B bmap C cmap hc zero)
    same X s!"gemmR {name} {lname}, beta" (Host.Ops.gemmR L alpha (some (X.ofFloat (-0.3))) A amap B bmap C cmap hc zero)
      (Ops.gemmR alpha (some (X.ofFloat (-0.3))) A amap B bmap C cmap hc zero)
    T.launches.modify (· + 4)
  one (Layout.rowMajor _) (Layout.rowMajor _) crow hcrow "row/row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) ccol hccol "col/row/col"
  one (Layout.rowMajor _) (Layout.colMajor _) crow hcrow "row/col/row"

/-- The operations at one precision. -/
def opsAll (T : Tally) (X : PrecOps R) (L : Host.LibCodes R) : IO Unit := do
  opsAxpy T X L h(7) "h(7)"
  opsAxpy T X L h(0) "h(0)"
  opsAxpy T X L h(3, 5) "h(3, 5)"
  opsAxpy T X L h(2, 3, 4) "h(2, 3, 4)"
  opsAxpy T X L h(5, 3, 4) "h(5, 3, 4)"
  opsAxpy T X L h(2, 1, 3, 1, 4) "h(2, 1, 3, 1, 4)"
  opsAxpy T X L h(3, 2, 2, 3, 2) "h(3, 2, 2, 3, 2)"
  -- eight axes, two layouts in opposite orders: more axes than the compiled members
  opsAxpy T X L h(2, 3, 2, 2, 3, 2, 2, 2) "h(2, 3, 2, 2, 3, 2, 2, 2)"
  opsReduce T X L h(7) "h(7)"
  opsReduce T X L h(300) "h(300)"
  opsReduce T X L h(1000) "h(1000)"
  opsReduce T X L h(3, 5) "h(3, 5)"
  opsReduce T X L h(5, 3, 4) "h(5, 3, 4)"
  opsReduce T X L h(2, 1, 3, 1, 4) "h(2, 1, 3, 1, 4)"
  opsGemm T X L h(1) h(3) h(5) h(4) "1 x (3 x 4) (4 x 5)"
  opsGemm T X L h(1) h(37) h(21) h(18) "1 x (37 x 18) (18 x 21)"
  opsGemm T X L h(1) h(130) h(9) h(17) "1 x (130 x 17) (17 x 9)"
  opsGemm T X L h(2) h(3) h(5) h(4) "2 x (3 x 4) (4 x 5)"
  opsGemm T X L h(2, 2) h(2, 3) h(5) h(2, 2) "(2, 2) x ((2, 3) x (2, 2)) ((2, 2) x 5)"
  opsUpdate T X L h(7) "h(7)"
  opsUpdate T X L h(0) "h(0)"
  opsUpdate T X L h(1) "h(1)"
  opsUpdate T X L h(3, 5) "h(3, 5)"
  opsUpdate T X L h(5, 3, 4) "h(5, 3, 4)"
  opsUpdate T X L h(2, 1, 3, 1, 4) "h(2, 1, 3, 1, 4)"
  opsUpdate T X L h(3, 2, 2, 3, 2) "h(3, 2, 2, 3, 2)"
  opsUpdate T X L h(2, 3, 2, 2, 3, 2, 2, 2) "h(2, 3, 2, 2, 3, 2, 2, 2)"
  opsGemv T X L h(4) h(5) "4 x 5"
  opsGemv T X L h(1) h(7) "1 x 7"
  opsGemv T X L h(3) h(300) "3 x 300"
  opsGemv T X L h(2, 3) h(3, 2) "(2, 3) x (3, 2)"
  opsGemv T X L h(5) h(2, 3, 2) "5 x (2, 3, 2)"
  opsGemmR T X L h(1) h(3) h(5) h(4) "1 x (3 x 4) (4 x 5)"
  opsGemmR T X L h(1) h(37) h(21) h(18) "1 x (37 x 18) (18 x 21)"
  opsGemmR T X L h(2) h(3) h(5) h(4) "2 x (3 x 4) (4 x 5)"
  opsGemmR T X L h(3) h(9) h(17) h(6) "3 x (9 x 6) (6 x 17)"
  opsGemmR T X L h(2, 2) h(2, 3) h(5) h(2, 2) "(2, 2) x ((2, 3) x (2, 2)) ((2, 2) x 5)"

end

/-- **Updates in place**: a tensor that nothing else holds is stored into; a tensor that is still held is not
changed. -/
unsafe def runInPlace : IO Unit := do
  -- a size that the compiler does not know: a tensor that is a constant of the program is held by the program
  let N := 1000 + (← IO.rand 0 0)
  let shape : Shape _ := h(N)
  let row : Layout shape h(N) := Layout.rowMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  let x : Float64^[N] := vec N (g p64 71)
  let y0 : Float64^[N] := vec N (g p64 72)
  let a : Float64 := 0.3
  let want := Ops.axpyR a x row y0 row hrow
  -- a tensor of its own (built from `y0` by another expression: the compiler shares equal expressions)
  let y : Float64^[N] := Tensor.ofFn fun i => y0[i]
  let addr := ptrAddrUnsafe y.data
  let r := Host.Ops.axpyR Host.codes64 a x row y row hrow
  same p64 "axpyR in place, a tensor of its own" r want
  unless ptrAddrUnsafe r.data == addr do
    throw <| IO.userError "host backend test failed: an update in place of a tensor that nothing else holds made a copy"
  -- a tensor that is still held
  let y' : Float64^[N] := Tensor.ofFn fun i => y0[i] + 0
  let addr' := ptrAddrUnsafe y'.data
  let r' := Host.Ops.axpyR Host.codes64 a x row y' row hrow
  same p64 "axpyR in place, a held tensor" r' want
  if ptrAddrUnsafe r'.data == addr' then
    throw <| IO.userError "host backend test failed: an update in place stored into a tensor that is still held"
  same p64 "axpyR in place, the held tensor afterwards" y' y0
  -- the same for the scaling of every entry
  let s : Float64^[N] := vec N (g p64 73)
  let addrS := ptrAddrUnsafe s.data
  let rs := Host.Ops.scalAll Host.codes64 a s
  unless ptrAddrUnsafe rs.data == addrS do
    throw <| IO.userError "host backend test failed: scalAll of a tensor that nothing else holds made a copy"
  IO.println "host backend: an update in place stores into a tensor that nothing else holds, and copies one that is held"

/-- The operations at both precisions. -/
def runOps : IO Unit := do
  let T ← Tally.new
  opsAll T p32 Host.codes32
  opsAll T p64 Host.codes64
  IO.println s!"host backend: {← T.launches.get} compiled launches of the operations (axpyR, sumR, dotR, gemmNewR, gemmNewFast, scalR, mulR, axpySelfR, scatterR, scatterAddR, gemvNewR, gemvR, gerR, gemmNewLoop, gemmNew, gemmR) agree with the interpreter bit for bit"

end NumLean.Tests.KernelLang.Host
