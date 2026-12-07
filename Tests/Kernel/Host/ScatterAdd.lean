/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.CsimpSwaps
public import Tests.Kernel.Host.AxpySelfGerUtil
public import Tests.Util

/-!
# The ordered scatter-add of the host against NumLean's loop

`run`, at `Float32` and at `Float64`, every scalar bit for bit, on data whose sums round (so that a different
order of the additions into a destination would show):

* `Host.scatterAddAuto F 0` (the compiled launch `scatterRedN` wherever its plan applies, the threshold `0`) against
  NumLean's loop `ArrayType.tensorScatterAdd`, on: the sums of the rows and of the columns of row-major and
  column-major matrices (`fstMap`, `sndMap`), the sum of all entries (`const`), an injective destination, a
  destination with a nonzero offset and a stride, the middle axis of a shape of three axes summed (two axes along
  which the destination moves, nested descending), the same with a transposed destination (nested ascending),
  hierarchical shapes, shapes with an axis of extent `0` or `1`, and two axes along which the destination does not
  move that the normalisation cannot merge (the plan does not apply: NumLean's loop runs);
* for every call where the plan applies, the verdict of the test of the launch is not `semantics` (the compiled
  code runs) and, for a nonempty shape, the code without bounds tests is chosen;
* the instance (`TensorScatterAddOps.tensorScatterAdd` at `Buffer Float32`, `Buffer Float64`, whose code is the dispatch by
  `@[csimp]`) against NumLean's loop;
* at `Complex32` and `Complex64`: the dispatch on the parts (`Host.Cx.tensorScatterAddOpsAuto32`, `…64`) and the
  instance against NumLean's loop, by the bits of both parts.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.ScatterAdd

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Host.SelfGer NumLean.Tests.Util

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The test of a launch of the compiled code of `k`. -/
@[specialize] def testOf {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) : Host.Verdict :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => c.test params ins gdims o m

/-- The verdict of the compiled launch of a scatter-add whose plan applies, `none` without a compiled member. -/
@[specialize] def verdictOf (F : Host.Family (fun p => (scatterRedN p).toKernel) R) {m n : Nat} {q : Rank}
    {shape : Shape q} (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) :
    Option Host.Verdict :=
  let A := Layout.axes2 srcMap dstMap
  match F (Ops.scatterGrid A).dims.length with
  | none => none
  | some c => some (testOf c (Env.ints (fun j => (Ops.scatterInts A (Layout.offZ srcMap) (Layout.offZ dstMap)).getD j 0) _)
      (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) (Ops.scatterGrid A).dims 0 m)

/-- One case: the dispatch with the threshold `0` against NumLean's loop, bit for bit (`bits`), and the verdict of
the launch when the plan applies (`applies`, checked against `ScatterAdd.ok`). -/
@[specialize] def case {m n : Nat} {q : Rank} {shape : Shape q} (label prec : String) (bits : R → UInt64)
    (F : Host.Family (fun p => (scatterRedN p).toKernel) R) (applies : Bool)
    (src : R^[n]) (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) : IO Unit := do
  let got := Host.scatterAddAuto F 0 src srcMap dst dstMap
  let want := ArrayType.tensorScatterAdd src srcMap dst dstMap
  check s!"scatterAdd {label} {prec}: equal to NumLean's loop" <|
    got.toVector.toList.map bits == want.toVector.toList.map bits
  -- every call on the team of all the cores, and of 3 threads (the destinations on the pool): the same bits
  for tw in [0x10000, 3] do
    let gotP := Host.scatterAddAuto F 0 src srcMap dst dstMap (fun _ => tw)
    check s!"scatterAdd {label} {prec}: on the team {tw}, equal to NumLean's loop" <|
      gotP.toVector.toList.map bits == want.toVector.toList.map bits
  let A := Layout.axes2 srcMap dstMap
  check s!"scatterAdd {label} {prec}: the plan applies = {applies}" (ScatterAdd.ok A == applies)
  if applies then
    match verdictOf F src srcMap dst dstMap with
    | none => throw <| IO.userError s!"scatterAdd {label} {prec}: no compiled member"
    | some v =>
      check s!"scatterAdd {label} {prec}: the launch runs the compiled code without bounds tests (verdict {repr v})"
        (v != .semantics && (shape.numel == 0 || v.allIn))

/-- The cases at one precision. -/
@[specialize] def cases (prec : String) (ofFloat : Float → R) (bits : R → UInt64)
    (F : Host.Family (fun p => (scatterRedN p).toKernel) R) : IO Unit := do
  for (a, b) in [(3, 5), (17, 9), (1, 7), (7, 1), (64, 33), (0, 4), (4, 0)] do
    let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
    let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
    let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
    let l := s!"{a}x{b}"
    case s!"rowSums {l}" prec bits F true src rm (mk ofFloat a 5) (FinHTupleMap.fstMap h(a) h(b))
    case s!"colSums {l}" prec bits F true src rm (mk ofFloat b 5) (FinHTupleMap.sndMap h(a) h(b))
    case s!"rowSumsT {l}" prec bits F true src cm (mk ofFloat a 5) (FinHTupleMap.fstMap h(a) h(b))
    case s!"colSumsT {l}" prec bits F true src cm (mk ofFloat b 5) (FinHTupleMap.sndMap h(a) h(b))
    case s!"total {l}" prec bits F true src rm (mk ofFloat 3 5) (FinHTupleMap.const h(a, b) h(3) h(1) (by simp))
    case s!"inject {l}" prec bits F true src rm (mk ofFloat _ 5) rm
    case s!"injectT {l}" prec bits F true src rm (mk ofFloat _ 5) cm
  -- a destination with an offset and a stride: `dst[2 + 3 j] += src[i, j]`
  let src : R^[(h(6, 5)).numel] := mk ofFloat _ 7
  let dS : Layout h(6, 5) h(20) := (FinHTupleMap.strided1D (len := 5) (n := 20) 2 3 (by omega)).comp
    (FinHTupleMap.sndMap h(6) h(5))
  case "colSums strided dst" prec bits F true src (FinHTupleMap.rowMajorMap h(6, 5)) (mk ofFloat 20 1) dS
  -- three axes, the middle one summed: `dst[i, k] += src[i, j, k]`
  let s3 : R^[(h(4, 6, 5)).numel] := mk ofFloat _ 11
  let m3 : Layout h(4, 6, 5) h((h(4, 5)).numel) := (FinHTupleMap.rowMajorMap h(4, 5)).comp
    (((FinHTupleMap.fstMap h(4) h(6, 5))).prod ((FinHTupleMap.sndMap h(6) h(5)).comp (FinHTupleMap.sndMap h(4) h(6, 5))))
  case "middle axis" prec bits F true s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat _ 2) m3
  -- the same into a column-major destination: the destination strides ascend
  let m3T : Layout h(4, 6, 5) h((h(4, 5)).numel) := (FinHTupleMap.colMajorMap h(4, 5)).comp
    (((FinHTupleMap.fstMap h(4) h(6, 5))).prod ((FinHTupleMap.sndMap h(6) h(5)).comp (FinHTupleMap.sndMap h(4) h(6, 5))))
  case "middle axis, column-major dst" prec bits F true s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat _ 2) m3T
  -- the first and the last axis summed: `dst[j] += src[i, j, k]`; the two axes are not adjacent, so the plan
  -- does not apply
  let mJ : Layout h(4, 6, 5) h(6) := (FinHTupleMap.fstMap h(6) h(5)).comp (FinHTupleMap.sndMap h(4) h(6, 5))
  case "outer and inner axes" prec bits F false s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat 6 2) mJ
  -- the last two axes summed: they are adjacent and chained in the source, so they merge
  let mI : Layout h(4, 6, 5) h(4) := FinHTupleMap.fstMap h(4) h(6, 5)
  case "inner axes merged" prec bits F true s3 (FinHTupleMap.rowMajorMap h(4, 6, 5)) (mk ofFloat 4 2) mI
  -- the same, the source column-major: the two summed axes are not chained, so they do not merge
  case "inner axes, column-major src" prec bits F false s3 (FinHTupleMap.colMajorMap h(4, 6, 5)) (mk ofFloat 4 2) mI
  -- a rank-0 shape: one index
  let s0 : R^[3] := mk ofFloat 3 1
  case "rank 0" prec bits F true s0 (FinHTupleMap.const h() h(3) h(2) (by simp)) (mk ofFloat 4 2)
    (FinHTupleMap.const h() h(4) h(1) (by simp))

/-- The instance (`TensorScatterAddOps.tensorScatterAdd`, whose code is the dispatch) against NumLean's loop. -/
@[specialize] def instanceCase [TensorScatterAddOps Rs R] (prec : String) (ofFloat : Float → R) (bits : R → UInt64) :
    IO Unit := do
  for (a, b) in [(300, 40), (40, 300), (5, 3)] do
    let src : R^[(h(a, b)).numel] := mk ofFloat _ 3
    let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
    let dst : R^[b] := mk ofFloat b 5
    let got := TensorScatterAddOps.tensorScatterAdd (Ks := Rs) src rm dst (FinHTupleMap.sndMap h(a) h(b))
    let want := ArrayType.tensorScatterAdd src rm dst (FinHTupleMap.sndMap h(a) h(b))
    check s!"tensorScatterAdd {a}x{b} {prec}: equal to NumLean's loop" <|
      got.toVector.toList.map bits == want.toVector.toList.map bits

/-- Complex data in `[-2, 2]`. -/
def mkC64 (n seed : Nat) : Tensor Complex64 (Fin n) :=
  let re : Float^[n] := mk id n seed
  let im : Float^[n] := mk id n (seed + 17)
  Tensor.ofFn fun i => ⟨re[i], im[i]⟩

/-- `Complex32` data in `[-2, 2]`. -/
def mkC32 (n seed : Nat) : Tensor Complex32 (Fin n) :=
  let re : Float32^[n] := mk Float.toFloat32 n seed
  let im : Float32^[n] := mk Float.toFloat32 n (seed + 17)
  Tensor.ofFn fun i => ⟨re[i], im[i]⟩

/-- The bits of a `Complex64`. -/
def bitsC64 (z : Complex64) : UInt64 × UInt64 := (z.re.toBits, z.im.toBits)

/-- The bits of a `Complex32`. -/
def bitsC32 (z : Complex32) : UInt32 × UInt32 := (z.re.toBits, z.im.toBits)

/-- The complex dispatch (`Host.Cx.tensorScatterAddOpsAuto64`, `…32`, the real dispatch on the parts) and the
instance (`TensorScatterAddOps.tensorScatterAdd`) against NumLean's loop, bit for bit, above and below the threshold, on sums of rows
and of columns, the total and an injective destination. -/
def complexCases : IO Unit := do
  for (a, b) in [(300, 40), (40, 300), (5, 3), (64, 33)] do
    let rm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.rowMajorMap h(a, b)
    let cm : Layout h(a, b) h((h(a, b)).numel) := FinHTupleMap.colMajorMap h(a, b)
    let s64 := mkC64 (h(a, b)).numel 3
    let s32 := mkC32 (h(a, b)).numel 3
    let l := s!"{a}x{b}"
    let go64 {m : Nat} (name : String) (srcMap : Layout h(a, b) h((h(a, b)).numel)) (dst : Tensor Complex64 (Fin m))
        (dstMap : Layout h(a, b) h(m)) : IO Unit := do
      let want := (ArrayType.tensorScatterAdd s64 srcMap dst dstMap).toVector.toList.map bitsC64
      check s!"complex scatterAdd {name} {l} c64: the dispatch" <|
        (Host.Cx.tensorScatterAddOpsAuto64.tensorScatterAdd s64 srcMap dst dstMap).toVector.toList.map bitsC64 == want
      check s!"complex scatterAdd {name} {l} c64: the instance" <|
        (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Complex64) s64 srcMap dst dstMap).toVector.toList.map bitsC64 == want
    let go32 {m : Nat} (name : String) (srcMap : Layout h(a, b) h((h(a, b)).numel)) (dst : Tensor Complex32 (Fin m))
        (dstMap : Layout h(a, b) h(m)) : IO Unit := do
      let want := (ArrayType.tensorScatterAdd s32 srcMap dst dstMap).toVector.toList.map bitsC32
      check s!"complex scatterAdd {name} {l} c32: the dispatch" <|
        (Host.Cx.tensorScatterAddOpsAuto32.tensorScatterAdd s32 srcMap dst dstMap).toVector.toList.map bitsC32 == want
      check s!"complex scatterAdd {name} {l} c32: the instance" <|
        (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Complex32) s32 srcMap dst dstMap).toVector.toList.map bitsC32 == want
    go64 "rowSums" rm (mkC64 a 5) (FinHTupleMap.fstMap h(a) h(b))
    go64 "colSums" rm (mkC64 b 5) (FinHTupleMap.sndMap h(a) h(b))
    go64 "colSumsT" cm (mkC64 b 5) (FinHTupleMap.sndMap h(a) h(b))
    go64 "total" rm (mkC64 2 5) (FinHTupleMap.const h(a, b) h(2) h(1) (by simp))
    go64 "inject" rm (mkC64 _ 5) cm
    go32 "rowSums" rm (mkC32 a 5) (FinHTupleMap.fstMap h(a) h(b))
    go32 "colSums" rm (mkC32 b 5) (FinHTupleMap.sndMap h(a) h(b))
    go32 "total" rm (mkC32 2 5) (FinHTupleMap.const h(a, b) h(2) h(1) (by simp))

def run : IO Unit := do
  complexCases
  cases "f32" Float.toFloat32 (fun x => x.toBits.toUInt64) scatterRedN.host32
  cases "f64" id Float.toBits scatterRedN.host64
  instanceCase (Rs := Buffer Float32) "f32" Float.toFloat32 (fun x => x.toBits.toUInt64)
  instanceCase (Rs := Buffer Float64) "f64" id Float.toBits
  IO.println "scatterAdd: the compiled ordered scatter-add equals NumLean's loop bit for bit"

end NumLean.Tests.KernelLang.Host.ScatterAdd
