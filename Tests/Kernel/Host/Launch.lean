/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Host.Kernels
public import Tests.Kernel.Host.Util

/-!
# Compiled launches against the interpreter, bit for bit

`run` launches the compiled kernels of `Tests/Kernel/Host/Kernels.lean` at `Float32` and at `Float64` and
compares every scalar of every result with the reference semantics (`Tests/Kernel/Host/Util.lean`, `check`):
the launch as a user calls it, and every compiled code that is valid for it (32-bit and 64-bit integers, with
and without bounds tests). The launches are those of the compiled check of the code generator
(`Tests/Kernel/Codegen/HostCheck.lean`), which runs the same texts outside Lean, and:

* **both widths**: launches whose test chooses 32-bit integers, and one whose integers need 64 bits (an offset
  of `3 * 10 ^ 9`);
* **launches that must run the semantics**: an offset of `10 ^ 30` (no machine integer holds it), a grid with
  more axes than the nested loops of the host code, a buffer of integers stored in 64 bits, a member of a
  family beyond the compiled ones;
* **strides**: positive, larger than one, and negative (the code without bounds tests is then not chosen);
* **indices out of range with the tests on**: launches larger than their buffers, destinations outside the
  output; the test of such a launch must not choose the code without bounds tests;
* every output of a kernel with two outputs, one pass per output.

`lake test` runs it (`run`); under `#eval` the same launches run the compiled code too (`EvalCompiled.lean`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The compiled kernels of the tests at one precision. -/
structure Codes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  zooReal : Host.Code zooReal.toKernel R
  zooVec : Host.Code zooVec.toKernel R
  cosLitK : Host.Code cosLitK.toKernel R
  powK : Host.Code powK.toKernel R
  expVecK : Host.Code expVecK.toKernel R
  cosVecK : Host.Code cosVecK.toKernel R
  spmv : Host.Code spmv.toKernel R
  hashed : Host.Code hashed.toKernel R
  meshK : Host.Code meshK.toKernel R
  wangHash : Host.Code wangHash.toKernel R
  xorshift : Host.Code xorshift.toKernel R
  edges : Host.Code edges.toKernel R
  scramble : Host.Code scramble.toKernel R
  mix : Host.Code mix.toKernel R
  mixedAxes : Host.Code mixedAxes.toKernel R
  twoSteps : Host.Code twoSteps R
  sharedVecs : Host.Code sharedVecs R
  axpyK : Host.Code axpyK.toKernel R
  outerK : Host.Code outerK.toKernel R
  axpyS : Host.Code axpyS.toKernel R
  gemvS : Host.Code gemvS.toKernel R
  sumLanes2 : Host.Code sumLanes2 R
  gemmRegA : Host.Code gemmRegA R
  gemmRegC : Host.Code gemmRegC R
  gemmTiled2 : Host.Code gemmTiled2 R
  axpyFam : Host.Family (fun r => (axpyFam r).toKernel) R
  axpyWide : Host.Code axpyWide.toKernel R
  twoOuts : Host.Code twoOuts R

/-- **The launches**, at one precision. -/
def launches (T : Tally) (X : PrecOps R) (C : Codes R) : IO Unit := do
  let z (n : Nat) : Tensor R (Fin n) := vec n fun _ => X.ofFloat 0
  let a : R := X.ofFloat 0.7
  -- `axpyK`: a per-element kernel; inside, and with work items and loads beyond the buffers
  check T X "axpyK" C.axpyK (a, ()) (↑(vec 9 (g X 1)), ↑(vec 9 (g X 2)), ()) [9] (z 9) true (expect := some .i32In)
  check T X "axpyK_out" C.axpyK (a, ()) (↑(vec 9 (g X 1)), ↑(vec 7 (g X 2)), ()) [12] (vec 10 (g X 3)) false
    (expect := some .i32)
  check T X "axpyK_empty" C.axpyK (a, ()) (↑(vec 0 (g X 1)), ↑(vec 0 (g X 2)), ()) [0] (z 0) true
  check T X "axpyWide" C.axpyWide (a, ()) (↑(vec 67 (g X 1)), ↑(vec 67 (g X 2)), ()) [67] (z 67) true
    (expect := some .i32In)
  -- `axpyS`: a store kernel, with strides; destinations outside
  let y := vec 13 (g X 4)
  let sp (xo xs yo ys : Int) : Env R axpyS.toKernel.sig.params := (a, (xo, (xs, (yo, (ys, ())))))
  check T X "axpyS" C.axpyS (sp 1 2 0 3) (↑y, ↑(vec 12 (g X 5)), ()) [4] y true (expect := some .i32In)
  check T X "axpyS_out" C.axpyS (sp 1 2 0 3) (↑y, ↑(vec 12 (g X 5)), ()) [7] y false (expect := some .i32)
  -- a negative stride: every load is inside, and the conditions of the code without tests do not hold
  check T X "axpyS_neg" C.axpyS (sp 11 (-2) 12 (-3)) (↑y, ↑(vec 12 (g X 5)), ()) [4] y true (expect := some .i32)
  -- an offset that needs 64-bit integers: the loads are outside, the stores inside
  check T X "axpyS_i64" C.axpyS (sp 3000000000 1 0 1) (↑y, ↑(vec 12 (g X 5)), ()) [4] y false (expect := some .i64)
  -- an offset that no machine integer holds: the semantics runs
  check T X "axpyS_big" C.axpyS (sp (10 ^ 30) 1 0 1) (↑y, ↑(vec 12 (g X 5)), ()) [4] y false
    (expect := some .semantics)
  -- `gemvS`: a store kernel with a loop
  check T X "gemvS" C.gemvS
    (a, (X.ofFloat (-0.3), ((3 : Int), ((0 : Int), ((3 : Int), ((1 : Int), ((0 : Int), ((1 : Int), ((0 : Int), ((1 : Int), ()))))))))))
    (↑(vec 4 (g X 30)), ↑(vec 12 (g X 31)), ↑(vec 3 (g X 32)), ()) [4] (vec 4 (g X 30)) true
  -- a family: the member 2 is compiled, the member 5 is not
  let fp (r : Nat) (f : Nat → Int) : Env R (axpyFam r).toKernel.sig.params := (a, Env.ints f _)
  match C.axpyFam 2 with
  | some c =>
    let y2 := vec 30 (g X 40)
    -- `x` through the strides (5, 1) from 0, `y` through (1, 6) from 2: a transposed destination
    check T X "axpyFam_2" c (fp 2 fun j => [0, 5, 1, 2, 1, 6].getD j 0) (↑y2, ↑(vec 20 (g X 41)), ()) [4, 5] y2 true
      (expect := some .i32In)
    check T X "axpyFam_2_out" c (fp 2 fun j => [0, 5, 1, 2, 1, 7].getD j 0) (↑y2, ↑(vec 20 (g X 41)), ()) [4, 5] y2 false
      (expect := some .i32)
  | none => throw <| IO.userError "host backend test failed: the member 2 of axpyFam is not compiled"
  unless (C.axpyFam 5).isNone && (C.axpyFam 0).isSome && (C.axpyFam 3).isSome && (C.axpyFam 4).isNone do
    throw <| IO.userError "host backend test failed: the table of axpyFam has not the members 0 to 3"
  -- `sumLanes`: a reduction with a halving tree in shared memory
  check T X "sumLanes" C.sumLanes2 ((37 : Int), ((12 : Int), ())) (↑(vec 37 (g X 6)), ()) [3] (z 3) true
  -- `gemmReg`: vector loads (`K` even) and scalar loads (`K` odd), a partial last slice, groups of two items
  let gemm (name : String) {k : Kernel} (c : Host.Code k R) (hp : k.sig.params = [.int, .int, .int])
      (hb : k.sig.bufs = [.real, .real]) (bm bn I J K : Nat) : IO Unit :=
    check T X name c (hp ▸ ((I : Int), ((J : Int), ((K : Int), ()))))
      (hb ▸ (↑(vec (I * K) (g X 7)), ↑(vec (K * J) (g X 8)), ())) [(I + bm - 1) / bm, (J + bn - 1) / bn]
      (z (I * J)) true
  gemm "gemmReg_a" C.gemmRegA rfl rfl 2 4 5 6 7
  gemm "gemmReg_b" C.gemmRegA rfl rfl 2 4 4 8 8
  gemm "gemmReg_c" C.gemmRegC rfl rfl 2 4 3 5 4
  gemm "gemmTiled" C.gemmTiled2 rfl rfl 2 2 3 5 4
  -- the real operations, with loads outside, a NaN and a negative zero
  let xr := vec 8 fun i => if i == 3 then X.ofFloat (0.0 / 0.0) else if i == 5 then X.ofFloat (-0.0) else g X 9 i
  check T X "zooReal" C.zooReal (a, ((2 : Int), ())) (↑xr, ↑(vec 8 (g X 10)), ()) [8] (z 8) false
  -- elementary functions, of a constant and of neighbouring components: the values of the C library (that the compiler joins no
  -- calls under the flags of a vector library is checked by `Tests/Kernel/Codegen/HostCheck.lean`, which sets them)
  let x (i : Nat) : R := X.ofFloat (i.toFloat / 7.3 - 17.0)
  check T X "cosLitK" C.cosLitK () (↑(vec 256 x), ()) [256] (z 256) true (expect := some .i32In)
  check T X "powK" C.powK () (↑(vec 256 x), ()) [256] (z 256) true (expect := some .i32In)
  let xv := vecs 64 h(4) fun i c => x (4 * i + c)
  check T X "expVecK" C.expVecK () (AnyBuf.ofTensorArr xv, ()) [64] (z 256) true (expect := some .i32In)
  check T X "cosVecK" C.cosVecK () (AnyBuf.ofTensorArr xv, ()) [64] (z 256) true (expect := some .i32In)
  -- small arrays: a component set at a parameter that is inside, outside, negative
  let s3 : SmallTensor R h(3) := SmallTensor.ofFlat fun c => g X 12 c.val
  let pv := vecs 5 h(3) fun i c => g X 13 (3 * i + c)
  for j in [(1 : Int), 5, -1] do
    check T X s!"zooVec_{j.natAbs}" C.zooVec (s3, (j, ())) (AnyBuf.ofTensorArr pv, ()) [5] (z 15) true
  check T X "zooVec_out" C.zooVec (s3, ((0 : Int), ())) (AnyBuf.ofTensorArr pv, ()) [6] (z 16) false
  -- buffers of integers, stored in 32 bits; stored in 64 bits the semantics runs
  let rowptr : Array Nat := #[0, 2, 3, 3, 6, 7]
  let col : Array Nat := #[0, 3, 1, 0, 2, 4, 4]
  let rp32 : Tensor Int32 (Fin 6) := Tensor.ofFn fun i => Int32.ofNat rowptr[i.val]!
  let cl32 : Tensor Int32 (Fin 7) := Tensor.ofFn fun i => Int32.ofNat col[i.val]!
  let rp64 : Tensor Int64 (Fin 6) := Tensor.ofFn fun i => Int64.ofNat rowptr[i.val]!
  check T X "spmv32" C.spmv () (AnyBuf.ofInt32 rp32, AnyBuf.ofInt32 cl32, ↑(vec 7 (g X 14)), ↑(vec 5 (g X 15)), ())
    [5] (z 5) true
  check T X "spmv64" C.spmv () (AnyBuf.ofInt64 rp64, AnyBuf.ofInt32 cl32, ↑(vec 7 (g X 14)), ↑(vec 5 (g X 15)), ())
    [5] (z 5) true (expect := some .semantics)
  -- a buffer of `u32` and the unsigned primitives
  let tu : Tensor UInt32 (Fin 11) := Tensor.ofFn fun i => UInt32.ofNat (i.val * i.val * 7919 + 12345)
  check T X "hashed" C.hashed () (AnyBuf.ofUInt32 tu, ()) [11] (z 11) true
  -- unsigned integers and a `bool` as parameters and locals
  check T X "wangHash" C.wangHash ((2463534242 : UInt32), ()) () [10] (z 10) true
  check T X "xorshift" C.xorshift () () [10] (z 10) true
  check T X "edges" C.edges () () [10] (z 10) true
  check T X "scramble" C.scramble () (↑(vec 9 (g X 21)), ()) [14] (z 14) true
  for flip in [true, false] do
    check T X s!"mix_{flip}" C.mix (X.ofFloat (-0.5), (X.ofFloat 0.8, (flip, ()))) (↑(vec 12 (g X 22)), ())
      [12] (z 12) true
  -- a buffer and an output of small arrays, a buffer of integers with two axes, `inv`, `det`, `matmul`
  let nodes := vecs 4 h(2) fun i c => X.ofFloat (if c == 0 then Float.ofNat (i % 2) else Float.ofNat (i / 2)) + X.ofFloat 0.1 * g X 16 (2 * i + c)
  let tri : Tensor Int32 (Fin 2 × Fin 3) := Tensor.ofFn fun ta => Int32.ofNat (#[0, 1, 3, 0, 3, 2][3 * ta.1.val + ta.2.val]!)
  check T X "meshK" C.meshK () (AnyBuf.ofTensorArr nodes, AnyBuf.ofInt32 tri, ()) [2] (z 18) true
  -- the position on the axes of the launch: nested loops, a missing axis, and by divisions
  check T X "outerK" C.outerK () (↑(vec 3 (g X 17)), ↑(vec 4 (g X 18)), ()) [3, 4] (z 12) true
  check T X "outerK_1" C.outerK () (↑(vec 5 (g X 17)), ↑(vec 1 (g X 18)), ()) [5] (z 5) true
  -- more axes than the two nested loops of the host code: the semantics runs
  check T X "outerK_3" C.outerK () (↑(vec 6 (g X 17)), ↑(vec 4 (g X 18)), ()) [2, 3, 4] (z 24) true
    (expect := some .semantics)
  check T X "mixedAxes" C.mixedAxes () (↑(vec 31 (g X 19)), ()) [2, 3, 4] (z 24) true
  -- a shared array of vectors, with a store and a load outside it
  check T X "sharedVecs" C.sharedVecs () (↑(vec 6 (g X 23)), ()) [2] (z 6) false
  -- a work-group program with a loop of the group
  for rounds in [(3 : Int), 0] do
    check T X s!"twoSteps_{rounds}" C.twoSteps (rounds, ((2 : Int), ())) (↑(vec 24 (g X 20)), ()) [2, 2] (z 24) true
  -- two outputs: each in a pass of its own, in which the stores to the other output are outside (it is empty)
  check T X "twoOuts_0" C.twoOuts (a, ()) (↑(vec 9 (g X 50)), ()) [9] (z 9) false (o := 0)
  check T X "twoOuts_1" C.twoOuts (a, ()) (↑(vec 9 (g X 50)), ()) [9] (vec 12 (g X 51)) false (o := 1)

end

/-- The compiled kernels at `Float32`. -/
def codes32 : Codes Float32 where
  zooReal := zooReal.host32
  zooVec := zooVec.host32
  cosLitK := cosLitK.host32
  powK := powK.host32
  expVecK := expVecK.host32
  cosVecK := cosVecK.host32
  spmv := spmv.host32
  hashed := hashed.host32
  meshK := meshK.host32
  wangHash := wangHash.host32
  xorshift := xorshift.host32
  edges := edges.host32
  scramble := scramble.host32
  mix := mix.host32
  mixedAxes := mixedAxes.host32
  twoSteps := twoSteps.host32
  sharedVecs := sharedVecs.host32
  axpyK := axpyK.host32
  outerK := outerK.host32
  axpyS := axpyS.host32
  gemvS := gemvS.host32
  sumLanes2 := sumLanes2.host32
  gemmRegA := gemmRegA.host32
  gemmRegC := gemmRegC.host32
  gemmTiled2 := gemmTiled2.host32
  axpyFam := axpyFam.host32
  axpyWide := axpyWide.host32
  twoOuts := twoOuts.host32

/-- The compiled kernels at `Float64`. -/
def codes64 : Codes Float64 where
  zooReal := zooReal.host64
  zooVec := zooVec.host64
  cosLitK := cosLitK.host64
  powK := powK.host64
  expVecK := expVecK.host64
  cosVecK := cosVecK.host64
  spmv := spmv.host64
  hashed := hashed.host64
  meshK := meshK.host64
  wangHash := wangHash.host64
  xorshift := xorshift.host64
  edges := edges.host64
  scramble := scramble.host64
  mix := mix.host64
  mixedAxes := mixedAxes.host64
  twoSteps := twoSteps.host64
  sharedVecs := sharedVecs.host64
  axpyK := axpyK.host64
  outerK := outerK.host64
  axpyS := axpyS.host64
  gemvS := gemvS.host64
  sumLanes2 := sumLanes2.host64
  gemmRegA := gemmRegA.host64
  gemmRegC := gemmRegC.host64
  gemmTiled2 := gemmTiled2.host64
  axpyFam := axpyFam.host64
  axpyWide := axpyWide.host64
  twoOuts := twoOuts.host64

/-- The launches at both precisions. -/
def run : IO Unit := do
  let T ← Tally.new
  launches T p32 codes32
  launches T p64 codes64
  IO.println s!"host backend: {← T.launches.get} launches of compiled kernels and {← T.calls.get} direct calls of their C agree with the interpreter bit for bit ({← T.allIn.get} launches without bounds tests, {← T.fallbacks.get} ran the semantics)"

end NumLean.Tests.KernelLang.Host
