/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Host.Kernels
public import Tests.Kernel.Host.Util

/-!
# Launches of the JIT against the interpreter, bit for bit

`run` launches the kernels of `Tests/Kernel/Codegen/Kernels.lean` and of `Tests/Kernel/Host/Kernels.lean` by the JIT at
`Float32` and at `Float64` and compares every scalar of every result with the reference semantics
(`Tests/Kernel/Host/Util.lean`, `check`). The launches are those of the compiled check of the code generator
(`Tests/Kernel/Codegen/HostCheck.lean`), which runs the same bodies outside Lean, and:

* **launches that must run the semantics**: an offset of `10 ^ 30` (no machine integer holds it), a grid with more axes than
  the nested loops of the host code, a buffer of integers stored in 64 bits;
* **strides**: positive, larger than one, and negative (the code without bounds tests is then not chosen), and an offset that
  needs 64 bits;
* **indices out of range with the tests on**: launches larger than their buffers, destinations outside the output; the test of
  such a launch must not choose the code without bounds tests.

Several outputs: `Tests/Kernel/Host/JitLayout.lean` (`caseOutputs`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The launches**, at one precision. -/
def launches [HasHostScalar R Rs] (T : Tally) (X : PrecOps R) : IO Unit := do
  let z (n : Nat) : Tensor R (Fin n) := vec n fun _ => X.ofFloat 0
  let a : R := X.ofFloat 0.7
  -- `axpyK`: a per-element kernel; inside, and with work items and loads beyond the buffers
  check T X "axpyK" axpyK.toKernel (a, ()) (↑(vec 9 (g X 1)), ↑(vec 9 (g X 2)), ()) [9] (z 9) true (expect := some .i64In)
  check T X "axpyK_out" axpyK.toKernel (a, ()) (↑(vec 9 (g X 1)), ↑(vec 7 (g X 2)), ()) [12] (vec 10 (g X 3)) false
    (expect := some .i64)
  check T X "axpyK_empty" axpyK.toKernel (a, ()) (↑(vec 0 (g X 1)), ↑(vec 0 (g X 2)), ()) [0] (z 0) true
  -- `axpyS`: a store kernel, with strides; destinations outside
  let y := vec 13 (g X 4)
  let sp (xo xs yo ys : Int) : Env R axpyS.toKernel.sig.params := (a, (xo, (xs, (yo, (ys, ())))))
  check T X "axpyS" axpyS.toKernel (sp 1 2 0 3) (↑y, ↑(vec 12 (g X 5)), ()) [4] y true (expect := some .i64In)
  check T X "axpyS_out" axpyS.toKernel (sp 1 2 0 3) (↑y, ↑(vec 12 (g X 5)), ()) [7] y false (expect := some .i64)
  -- a negative stride: every load is inside, and the conditions of the code without tests do not hold
  check T X "axpyS_neg" axpyS.toKernel (sp 11 (-2) 12 (-3)) (↑y, ↑(vec 12 (g X 5)), ()) [4] y true (expect := some .i64)
  -- an offset that needs 64-bit integers: the loads are outside, the stores inside
  check T X "axpyS_i64" axpyS.toKernel (sp 3000000000 1 0 1) (↑y, ↑(vec 12 (g X 5)), ()) [4] y false (expect := some .i64)
  -- an offset that no machine integer holds: the semantics runs
  check T X "axpyS_big" axpyS.toKernel (sp (10 ^ 30) 1 0 1) (↑y, ↑(vec 12 (g X 5)), ()) [4] y false
    (expect := some .semantics)
  -- `gemvS`: a store kernel with a loop
  check T X "gemvS" gemvS.toKernel
    (a, (X.ofFloat (-0.3), ((3 : Int), ((0 : Int), ((3 : Int), ((1 : Int), ((0 : Int), ((1 : Int), ((0 : Int), ((1 : Int), ()))))))))))
    (↑(vec 4 (g X 30)), ↑(vec 12 (g X 31)), ↑(vec 3 (g X 32)), ()) [4] (vec 4 (g X 30)) true
  -- an update through layouts of two axes: `x` through the strides (5, 1) from 0, `y` through (1, 6) from 2, a transposed
  -- destination
  let fp (f : Nat → Int) : Env R (axpyFam 2).toKernel.sig.params := (a, Env.ints f _)
  let y2 := vec 30 (g X 40)
  check T X "axpyFam_2" (axpyFam 2).toKernel (fp fun j => [0, 5, 1, 2, 1, 6].getD j 0) (↑y2, ↑(vec 20 (g X 41)), ()) [4, 5]
    y2 true (expect := some .i64In)
  check T X "axpyFam_2_out" (axpyFam 2).toKernel (fp fun j => [0, 5, 1, 2, 1, 7].getD j 0) (↑y2, ↑(vec 20 (g X 41)), ())
    [4, 5] y2 false (expect := some .i64)
  -- `sumLanes`: a reduction with a halving tree in shared memory
  check T X "sumLanes" sumLanes2 ((37 : Int), ((12 : Int), ())) (↑(vec 37 (g X 6)), ()) [3] (z 3) true
  -- `gemmReg`: vector loads (`K` even) and scalar loads (`K` odd), a partial last slice, groups of two items
  let gemm (name : String) (k : Kernel) (hp : k.sig.params = [.int, .int, .int])
      (hb : k.sig.bufs = [.real, .real]) (bm bn I J K : Nat) : IO Unit :=
    check T X name k (hp ▸ ((I : Int), ((J : Int), ((K : Int), ()))))
      (hb ▸ (↑(vec (I * K) (g X 7)), ↑(vec (K * J) (g X 8)), ())) [(I + bm - 1) / bm, (J + bn - 1) / bn]
      (z (I * J)) true
  gemm "gemmReg_a" gemmRegA rfl rfl 2 4 5 6 7
  gemm "gemmReg_b" gemmRegA rfl rfl 2 4 4 8 8
  gemm "gemmReg_c" gemmRegC rfl rfl 2 4 3 5 4
  gemm "gemmTiled" gemmTiled2 rfl rfl 2 2 3 5 4
  -- the real operations, with loads outside, a NaN and a negative zero
  let xr := vec 8 fun i => if i == 3 then X.ofFloat (0.0 / 0.0) else if i == 5 then X.ofFloat (-0.0) else g X 9 i
  check T X "zooReal" zooReal.toKernel (a, ((2 : Int), ())) (↑xr, ↑(vec 8 (g X 10)), ()) [8] (z 8) false
  -- elementary functions, of a constant and of neighbouring components: the values of the C library (that the compiler joins no
  -- calls under the flags of a vector library is checked by `Tests/Kernel/Codegen/HostCheck.lean`, which sets them)
  let x (i : Nat) : R := X.ofFloat (i.toFloat / 7.3 - 17.0)
  check T X "cosLitK" cosLitK.toKernel () (↑(vec 256 x), ()) [256] (z 256) true (expect := some .i64In)
  check T X "powK" powK.toKernel () (↑(vec 256 x), ()) [256] (z 256) true (expect := some .i64In)
  let xv := vecs 64 h(4) fun i c => x (4 * i + c)
  check T X "expVecK" expVecK.toKernel () (AnyBuf.ofTensorArr xv, ()) [64] (z 256) true (expect := some .i64In)
  check T X "cosVecK" cosVecK.toKernel () (AnyBuf.ofTensorArr xv, ()) [64] (z 256) true (expect := some .i64In)
  -- small arrays: a component set at a parameter that is inside, outside, negative
  let s3 : SmallTensor R h(3) := SmallTensor.ofFlat fun c => g X 12 c.val
  let pv := vecs 5 h(3) fun i c => g X 13 (3 * i + c)
  for j in [(1 : Int), 5, -1] do
    check T X s!"zooVec_{j.natAbs}" zooVec.toKernel (s3, (j, ())) (AnyBuf.ofTensorArr pv, ()) [5] (z 15) true
  check T X "zooVec_out" zooVec.toKernel (s3, ((0 : Int), ())) (AnyBuf.ofTensorArr pv, ()) [6] (z 16) false
  -- buffers of integers, stored in 32 bits; stored in 64 bits the semantics runs
  let rowptr : Array Nat := #[0, 2, 3, 3, 6, 7]
  let col : Array Nat := #[0, 3, 1, 0, 2, 4, 4]
  let rp32 : Tensor Int32 (Fin 6) := Tensor.ofFn fun i => Int32.ofNat rowptr[i.val]!
  let cl32 : Tensor Int32 (Fin 7) := Tensor.ofFn fun i => Int32.ofNat col[i.val]!
  let rp64 : Tensor Int64 (Fin 6) := Tensor.ofFn fun i => Int64.ofNat rowptr[i.val]!
  check T X "spmv32" spmv.toKernel () (AnyBuf.ofInt32 rp32, AnyBuf.ofInt32 cl32, ↑(vec 7 (g X 14)), ↑(vec 5 (g X 15)), ())
    [5] (z 5) true
  check T X "spmv64" spmv.toKernel () (AnyBuf.ofInt64 rp64, AnyBuf.ofInt32 cl32, ↑(vec 7 (g X 14)), ↑(vec 5 (g X 15)), ())
    [5] (z 5) true (expect := some .semantics)
  -- a buffer of `u32` and the unsigned primitives
  let tu : Tensor UInt32 (Fin 11) := Tensor.ofFn fun i => UInt32.ofNat (i.val * i.val * 7919 + 12345)
  check T X "hashed" hashed.toKernel () (AnyBuf.ofUInt32 tu, ()) [11] (z 11) true
  -- unsigned integers and a `bool` as parameters and locals
  check T X "wangHash" wangHash.toKernel ((2463534242 : UInt32), ()) () [10] (z 10) true
  check T X "xorshift" xorshift.toKernel () () [10] (z 10) true
  check T X "edges" edges.toKernel () () [10] (z 10) true
  check T X "scramble" scramble.toKernel () (↑(vec 9 (g X 21)), ()) [14] (z 14) true
  for flip in [true, false] do
    check T X s!"mix_{flip}" mix.toKernel (X.ofFloat (-0.5), (X.ofFloat 0.8, (flip, ()))) (↑(vec 12 (g X 22)), ())
      [12] (z 12) true
  -- a buffer and an output of small arrays, a buffer of integers with two axes, `inv`, `det`, `matmul`
  let nodes := vecs 4 h(2) fun i c => X.ofFloat (if c == 0 then Float.ofNat (i % 2) else Float.ofNat (i / 2)) + X.ofFloat 0.1 * g X 16 (2 * i + c)
  let tri : Tensor Int32 (Fin 2 × Fin 3) := Tensor.ofFn fun ta => Int32.ofNat (#[0, 1, 3, 0, 3, 2][3 * ta.1.val + ta.2.val]!)
  check T X "meshK" meshK.toKernel () (AnyBuf.ofTensorArr nodes, AnyBuf.ofInt32 tri, ()) [2] (z 18) true
  -- the position on the axes of the launch: nested loops, a missing axis, and by divisions
  check T X "outerK" outerK.toKernel () (↑(vec 3 (g X 17)), ↑(vec 4 (g X 18)), ()) [3, 4] (z 12) true
  check T X "outerK_1" outerK.toKernel () (↑(vec 5 (g X 17)), ↑(vec 1 (g X 18)), ()) [5] (z 5) true
  -- more axes than the two nested loops of the host code: the semantics runs
  check T X "outerK_3" outerK.toKernel () (↑(vec 6 (g X 17)), ↑(vec 4 (g X 18)), ()) [2, 3, 4] (z 24) true
    (expect := some .semantics)
  check T X "mixedAxes" mixedAxes.toKernel () (↑(vec 31 (g X 19)), ()) [2, 3, 4] (z 24) true
  -- a shared array of vectors, with a store and a load outside it
  check T X "sharedVecs" sharedVecs () (↑(vec 6 (g X 23)), ()) [2] (z 6) false
  -- a work-group program with a loop of the group
  for rounds in [(3 : Int), 0] do
    check T X s!"twoSteps_{rounds}" twoSteps (rounds, ((2 : Int), ())) (↑(vec 24 (g X 20)), ()) [2, 2] (z 24) true

end

/-- The launches at both precisions. -/
def run : IO Unit := do
  let T ← Tally.new
  launches T p32
  launches T p64
  IO.println s!"host backend: {← T.launches.get} launches of kernels by the JIT agree with the interpreter bit for bit ({← T.allIn.get} without bounds tests, {← T.fallbacks.get} by the semantics)"

end NumLean.Tests.KernelLang.Host
