/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.AxpySelf
public import NumLean.Kernel.Host.Ops.Ger
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Lib.AxpySelf
public import NumLean.Kernel.Host.Lib.GerRows
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.Ger
public import Tests.Kernel.Host.AxpySelfGerUtil
public import Tests.Kernel.Host.Util

/-!
# `axpySelf` and `gerByRows` with compiled launches against the interpreter

`runSelfGer`, at `Float32` and at `Float64`, every scalar bit for bit:

* `Host.Ops.axpySelf` (one launch in place of the family `axpySelfN`) against `Ops.axpySelfRef` (a gather and a
  launch) and `Ops.axpySelf` through the interpreter, on: the two contiguous halves of a tensor; the entries at
  even and at odd positions (stride 2); two blocks of a row-major matrix (a layout of two axes that stay two
  axes); a shape of one entry and the empty shape; sizes that are not multiples of a vector width;
* `Host.Ops.gerByRows` (for a matrix one launch in place, of `gerRows` on the grid of the rows or of `gerCols` on
  the grid of the columns) against `Ops.gerGathered`
  (two gathers and a launch of `gerN`) and `Ops.gerByRows` through the interpreter, on row-major, column-major and
  strided layouts of the matrix, vectors read contiguously and with strides, matrices with one row, one column,
  no row, and sizes that are not multiples of a vector width; and for row and column shapes of two axes, where
  `gerByRows` is `gerGathered`;

and `runSelfInPlace` (unsafe: it reads addresses): `Host.Ops.axpySelf` of a tensor that nothing else holds stores
into its buffer, and of a tensor that is still held does not change it; likewise `Host.Ops.gerByRows`.

`lake test` runs it (`runSelfGer`, `runSelfInPlace`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- `axpySelf` through one pair of layouts: the compiled launch against `Ops.axpySelfRef` and `Ops.axpySelf`
through the interpreter. -/
def selfOne (T : Tally) (X : PrecOps R) (F : Host.Family (fun r => (axpySelfN r).toKernel) R) {q : Rank}
    {shape : Shape q} {n : Nat} (name : String) (src dst : Layout shape h(n)) (hd : dst.Injective)
    (h : Disjoint src.range dst.range) : IO Unit := do
  let data : R^[n] := vec n (g X 91)
  let a : R := X.ofFloat (-0.6)
  let want := Ops.axpySelfRef a data src dst hd
  same X s!"axpySelf {name}, compiled against axpySelfRef" (Host.Ops.axpySelf F a data src dst hd h) want
  -- on the team of all the cores, and of 3 threads (the groups on the pool): the same bits
  same X s!"axpySelf {name}, compiled on the team `cores`" (Host.Ops.axpySelf F a data src dst hd h 0x10000) want
  same X s!"axpySelf {name}, compiled on 3 threads" (Host.Ops.axpySelf F a data src dst hd h 3) want
  same X s!"axpySelf {name}, interpreted against axpySelfRef" (Ops.axpySelf a data src dst hd h) want
  T.launches.modify (· + 1)

/-- `axpySelf` at one precision. -/
def selfAll (T : Tally) (X : PrecOps R) (F : Host.Family (fun r => (axpySelfN r).toKernel) R) : IO Unit := do
  -- the two contiguous halves
  for n in [0, 1, 2, 3, 7, 8, 13, 16, 37, 64, 67, 300] do
    selfOne T X F s!"halves n = {n}" (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega))
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega))
      (FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)) (SelfGer.halves_disjoint n)
    -- the second half into the first
    selfOne T X F s!"halves, backwards n = {n}" (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega))
      (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega))
      (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)) (SelfGer.halves_disjoint n).symm
  -- the entries at even positions into the entries at odd positions, and back
  for n in [0, 1, 2, 5, 8, 13, 33, 64, 131] do
    selfOne T X F s!"even into odd n = {n}" (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 0 2 (by omega))
      (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 (by omega))
      (FinHTupleMap.Lemmas.injective_strided1D 1 2 (by omega)) (SelfGer.evenOdd_disjoint n)
    selfOne T X F s!"odd into even n = {n}" (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 (by omega))
      (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 0 2 (by omega))
      (FinHTupleMap.Lemmas.injective_strided1D 0 2 (by omega)) (SelfGer.evenOdd_disjoint n).symm
  -- two blocks of a row-major matrix
  for (r, c) in [(1, 1), (2, 3), (3, 5), (4, 9), (5, 17)] do
    selfOne T X F s!"blocks {r} x {c}"
      (SelfGer.block (2 * r + 1) (c + 3) r c 0 1 (by omega) (by omega))
      (SelfGer.block (2 * r + 1) (c + 3) r c (r + 1) 2 (by omega) (by omega))
      (SelfGer.block_injective _ _ _ _ _ _ _ _) (SelfGer.blocks_disjoint _ _ _ _ _ _ _ _ _ _ _ _ (by omega))
    -- blocks of full rows: the two axes chain, the launch has one axis
    selfOne T X F s!"blocks of rows {r} x {c}"
      (SelfGer.block (2 * r) c r c 0 0 (by omega) (by omega))
      (SelfGer.block (2 * r) c r c r 0 (by omega) (by omega))
      (SelfGer.block_injective _ _ _ _ _ _ _ _) (SelfGer.blocks_disjoint _ _ _ _ _ _ _ _ _ _ _ _ (by omega))

/-- `gerByRows` through one triple of layouts: the compiled launch against `Ops.gerGathered` and `Ops.gerByRows` through the
interpreter. -/
def gerOne (T : Tally) (X : PrecOps R) (G : Host.GerCodes R) (L : Host.LibCodes R) {rr rc : Rank}
    {rows : Shape rr} {cols : Shape rc} {an xn yn : Nat} (name : String) (xmap : Layout rows h(xn))
    (ymap : Layout cols h(yn)) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : IO Unit := do
  let A : R^[an] := vec an (g X 93)
  let x : R^[xn] := vec xn (g X 94)
  let y : R^[yn] := vec yn (g X 95)
  let alpha : R := X.ofFloat 1.7
  let want := Ops.gerGathered alpha x xmap y ymap A amap ha
  same X s!"gerByRows {name}, compiled against gerGathered" (Host.Ops.gerByRows G L alpha x xmap y ymap A amap ha) want
  same X s!"gerByRows {name}, interpreted against gerGathered" (Ops.gerByRows alpha x xmap y ymap A amap ha) want
  T.launches.modify (· + 1)

/-- `gerByRows` at one precision. -/
def gerAll (T : Tally) (X : PrecOps R) (G : Host.GerCodes R) (L : Host.LibCodes R) : IO Unit := do
  for (I, J) in [(1, 1), (1, 7), (7, 1), (0, 3), (3, 0), (2, 3), (4, 5), (3, 8), (5, 13), (9, 16), (6, 37), (11, 67), (64, 65), (67, 70)] do
    let xrow : Layout h(I) h(I) := Layout.rowMajor h(I)
    let yrow : Layout h(J) h(J) := Layout.rowMajor h(J)
    -- the vectors with strides, inside longer tensors
    let xstr : Layout h(I) h(2 + I * 3) := FinHTupleMap.strided1D 2 3 (by omega)
    let ystr : Layout h(J) h(1 + J * 2) := FinHTupleMap.strided1D 1 2 (by omega)
    let arow : Layout (h(I).prod h(J)) h((h(I).prod h(J)).numel) := Layout.rowMajor _
    let acol : Layout (h(I).prod h(J)) h((h(I).prod h(J)).numel) := Layout.colMajor _
    have harow : arow.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
    have hacol : acol.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    -- every second row and every third column of a larger row-major matrix, from the row 1 and the column 2
    let astr := SelfGer.stridedMat (1 + I * 2) (2 + J * 3) I J 1 2 2 3 (by omega) (by omega)
    have hastr : astr.Injective := SelfGer.stridedMat_injective _ _ _ _ _ _ _ _ _ _
    gerOne T X G L s!"{I} x {J} row-major" xrow yrow arow harow
    gerOne T X G L s!"{I} x {J} column-major" xrow yrow acol hacol
    gerOne T X G L s!"{I} x {J} strided" xrow yrow astr hastr
    gerOne T X G L s!"{I} x {J} row-major, strided vectors" xstr ystr arow harow
    gerOne T X G L s!"{I} x {J} column-major, strided vectors" xstr ystr acol hacol
    gerOne T X G L s!"{I} x {J} strided, strided vectors" xstr ystr astr hastr
  -- row and column shapes of two axes: `gerByRows` is `gerGathered`
  let rows : Shape _ := h(2, 3)
  let cols : Shape _ := h(3, 2)
  gerOne T X G L "(2, 3) x (3, 2) row-major" (Layout.rowMajor rows) (Layout.rowMajor cols)
    (Layout.rowMajor (rows.prod cols)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
  gerOne T X G L "(2, 3) x (3, 2) column-major" (Layout.colMajor rows) (Layout.colMajor cols)
    (Layout.colMajor (rows.prod cols)) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
  gerOne T X G L "5 x (2, 3) row-major" (Layout.rowMajor h(5)) (Layout.rowMajor rows)
    (Layout.rowMajor (h(5).prod rows)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)

end

/-- **`axpySelf` in place**: a tensor that nothing else holds is stored into; a tensor that is still held is not
changed. -/
unsafe def runSelfInPlace : IO Unit := do
  -- a size that the compiler does not know: a tensor that is a constant of the program is held by the program
  let n := 1000 + (← IO.rand 0 0)
  let src : Layout h(n) h(2 * n) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(n) h(2 * n) := Layout.contiguous1D n (by omega)
  have hdst : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)
  have hdis : Disjoint src.range dst.range := SelfGer.halves_disjoint n
  let d0 : Float64^[2 * n] := vec (2 * n) (g p64 92)
  let a : Float64 := 0.3
  let want := Ops.axpySelfRef a d0 src dst hdst
  -- a tensor of its own (built from `d0` by another expression: the compiler shares equal expressions)
  let d : Float64^[2 * n] := Tensor.ofFn fun i => d0[i]
  let addr := ptrAddrUnsafe d.data
  let r := Host.Ops.axpySelf axpySelfN.host64 a d src dst hdst hdis
  same p64 "axpySelf in place, a tensor of its own" r want
  unless ptrAddrUnsafe r.data == addr do
    throw <| IO.userError "host backend test failed: axpySelf of a tensor that nothing else holds made a copy"
  -- a tensor that is still held
  let d' : Float64^[2 * n] := Tensor.ofFn fun i => d0[i] + 0
  let addr' := ptrAddrUnsafe d'.data
  let r' := Host.Ops.axpySelf axpySelfN.host64 a d' src dst hdst hdis
  same p64 "axpySelf in place, a held tensor" r' want
  if ptrAddrUnsafe r'.data == addr' then
    throw <| IO.userError "host backend test failed: axpySelf stored into a tensor that is still held"
  same p64 "axpySelf in place, the held tensor afterwards" d' d0
  IO.println "host backend: axpySelf stores into a tensor that nothing else holds, and copies one that is held"
  -- the rank-one update of a matrix
  let m := 40 + (← IO.rand 0 0)
  let row : Layout h(m) h(m) := Layout.rowMajor h(m)
  let amap : Layout (h(m).prod h(m)) h((h(m).prod h(m)).numel) := Layout.rowMajor _
  have hamap : amap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let x : Float64^[m] := vec m (g p64 96)
  let y : Float64^[m] := vec m (g p64 97)
  let A0 : Float64^[(h(m).prod h(m)).numel] := vec _ (g p64 98)
  let wantA := Ops.gerGathered a x row y row A0 amap hamap
  let A : Float64^[(h(m).prod h(m)).numel] := Tensor.ofFn fun i => A0[i]
  let addrA := ptrAddrUnsafe A.data
  let rA := Host.Ops.gerByRows Host.gerCodes64 Host.codes64 a x row y row A amap hamap
  same p64 "gerByRows in place, a tensor of its own" rA wantA
  unless ptrAddrUnsafe rA.data == addrA do
    throw <| IO.userError "host backend test failed: gerByRows of a tensor that nothing else holds made a copy"
  let A' : Float64^[(h(m).prod h(m)).numel] := Tensor.ofFn fun i => A0[i] + 0
  let addrA' := ptrAddrUnsafe A'.data
  let rA' := Host.Ops.gerByRows Host.gerCodes64 Host.codes64 a x row y row A' amap hamap
  same p64 "gerByRows in place, a held tensor" rA' wantA
  if ptrAddrUnsafe rA'.data == addrA' then
    throw <| IO.userError "host backend test failed: gerByRows stored into a tensor that is still held"
  same p64 "gerByRows in place, the held tensor afterwards" A' A0
  IO.println "host backend: gerByRows stores into a tensor that nothing else holds, and copies one that is held"

/-- `axpySelf` and `gerByRows` at both precisions. -/
def runSelfGer : IO Unit := do
  let T ← Tally.new
  selfAll T p32 axpySelfN.host32
  selfAll T p64 axpySelfN.host64
  IO.println s!"host backend: {← T.launches.get} compiled launches of axpySelf agree with the interpreter (axpySelfRef) bit for bit"
  let T ← Tally.new
  gerAll T p32 Host.gerCodes32 Host.codes32
  gerAll T p64 Host.gerCodes64 Host.codes64
  -- the strided vectors gathered at every size, and never (`GerCodes.gatherFrom`)
  gerAll T p64 { Host.gerCodes64 with gatherFrom := 0 } Host.codes64
  gerAll T p64 { Host.gerCodes64 with gatherFrom := 2 ^ 62 } Host.codes64
  IO.println s!"host backend: {← T.launches.get} compiled launches of gerByRows agree with the interpreter (gerGathered) bit for bit"

end NumLean.Tests.KernelLang.Host
