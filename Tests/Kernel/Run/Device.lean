/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public import Tests.Kernel.IR.Examples
public meta import Tests.Kernel.IR.Examples
public import Tests.Kernel.Lib.TensorFns
public meta import Tests.Kernel.Lib.TensorFns

/-!
# The example kernels on host tensors

Every kernel of `Tests/Kernel/IR/Examples.lean` launched on device tensors against host tensors, bit for bit, is
tested in NumLeanOpenCL, with the integer width of the launches, which is not in the library yet. This file tests
what needs no device:

* every example kernel runs in the interpreter and returns one element per work item, also for an output longer
  and shorter than the input, and for an empty output;
* `sumLoop` at a value where `sumLoop_real` is exact in floats: the theorem's value `m * x[i]`;
* the statements of `axpyT_getElem` and `laplace1DT_getElem` (`Tests/Kernel/Lib/TensorFns.lean`) on host tensors,
  bit for bit;
* index arithmetic far outside the buffer (`farIndex`, with an offset larger than any machine integer), and an
  `int` assigned in a loop (`counter`, `argmaxK`): the semantics runs on `Int`.

The helpers (`f32`, `mism32`, `v32`, …) are in `Tests/Kernel/Util.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang

open NumLean.KernelLang NumLean

def runHost : IO Unit := do
  let n := 60
  let x32 := Array.ofFn fun (i : Fin n) => f32 i.val
  let y32 := Array.ofFn fun (i : Fin n) => f32 (i.val + 101)
  -- `axpy`: the entries, also for an output longer and shorter than the input, and an empty output
  for m in [n, 80, 7, 0] do
    let h := host32 axpy ((1.7 : Float32), ()) (v32 x32, v32 y32, ()) m
    let ref : Array Float32 := Array.ofFn fun (i : Fin m) => (1.7 : Float32) * x32.getD i.val 0 + y32.getD i.val 0
    check (mism32 h ref == 0) s!"Device: axpy with {m} work items differs from a * x[i] + y[i]"
  -- the other kernels run and return one element per work item
  check ((host32 horner ((0.9 : Float32), ((7 : Int), ())) (v32 x32, v32 y32, ()) n).size == n) "Device: horner m=7"
  check ((host32 horner ((0.9 : Float32), ((0 : Int), ())) (v32 x32, v32 y32, ()) n).size == n) "Device: horner m=0"
  check ((host32 horner ((0.9 : Float32), ((-3 : Int), ())) (v32 x32, v32 y32, ()) n).size == n) "Device: horner m=-3"
  check ((host32 (window 3) () (v32 x32, ()) n).size == n && (host32 (window 5) () (v32 x32, ()) n).size == n)
    "Device: window"
  check ((host32 mix ((-1.5 : Float32), ((2.25 : Float32), (false, ()))) (v32 x32, ()) n).size == n
    && (host32 mix ((-1.5 : Float32), ((2.25 : Float32), (true, ()))) (v32 x32, ()) n).size == n) "Device: mix"
  check ((host32 transc () (v32 x32, ()) n).size == n) "Device: transc"
  for d in [(3 : Int), -3, 1, -1, 0] do
    check ((host32 divmod ((-2147483648 : Int), (d, ())) (v32 x32, ()) n).size == n) s!"Device: divmod d={d}"
  -- `horner` with no iteration is `|0| + 1 + y[i]` or `0 + 1 + y[i]`: `acc = 0` is not negative
  check (mism32 (host32 horner ((0.9 : Float32), ((0 : Int), ())) (v32 x32, v32 y32, ()) n)
    (y32.map fun y => (0 : Float32) + 1 + y) == 0) "Device: horner m=0 is not 1 + y[i]"
  -- the theorem's value where floats are exact: m * x[i] with x[i] a small dyadic number
  let xd := Array.ofFn fun (i : Fin n) => Float32.ofNat (i.val % 64) * 0.25
  check (mism32 (host32 sumLoop ((12 : Int), ()) (v32 xd, ()) n) (xd.map (12 * ·)) == 0)
    "Device: sumLoop: not m * x[i]"
  -- the tensor functions of `Tests/Kernel/Lib/TensorFns.lean`: the statements of `axpyT_getElem` and
  -- `laplace1DT_getElem`
  let xT : Float32^[n] := Tensor.ofFn fun i => x32[i.val]!
  let yT : Float32^[n] := Tensor.ofFn fun i => y32[i.val]!
  let rA := (axpyT (1.7 : Float32) xT yT).data.toArray
  let lA := (laplace1DT (axpyT (1.7 : Float32) xT yT)).data.toArray
  for i in [0:n] do
    check (rA[i]!.toBits == ((1.7 : Float32) * x32[i]! + y32[i]!).toBits) s!"Device: axpyT_getElem fails at {i}"
  for i in [1:n - 1] do
    check (lA[i]!.toBits == (rA[i - 1]! - 2.0 * rA[i]! + rA[i + 1]!).toBits)
      s!"Device: laplace1DT_getElem fails at {i}"
  -- indices beyond 2^31, beyond 2^63 and beyond any machine integer come back into the buffer
  for off in [(3000000000 : Int), -5000000000000000000, 10 ^ 30] do
    let h := host32 farIndex (off, ()) (v32 x32, ()) n
    let ref : Array Float32 := Array.ofFn fun (i : Fin n) =>
      x32[i.val]! + Float32.ofInt (Int.tmod (i.val : Int) 7) + Float32.ofInt (Int.tdiv ((i.val : Int) + off) off)
    check (mism32 h ref == 0) s!"Device: farIndex off={off} differs from the plain Lean reference"
  -- an `int` assigned in a loop: a counter, and an index remembered from the loop variable
  check (mism32 (host32 counter () (v32 x32, ()) n) (x32.map (· + 10)) == 0) "Device: counter is not x[i] + 10"
  let hA := host32 argmaxK ((10 : Int), ()) (v32 x32, ()) n
  let refA : Array Float32 := Array.ofFn fun (i : Fin n) => Id.run do
    let mut best := 0
    let mut bestVal := x32[i.val]!
    for k in [1:10] do
      if x32.getD (i.val + k) 0 > bestVal then
        best := k
        bestVal := x32.getD (i.val + k) 0
    return Float32.ofNat best
  check (mism32 hA refA == 0) "Device: argmaxK differs from the plain Lean reference"

#eval runHost

end NumLean.Tests.KernelLang
