/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Lib
public import Benchmarks.Kernel.Host.Common
public import NumLean.Kernel.Host.Jit.KernelOps

/-!
# The fixed cost of a launch of a compiled kernel

Not a test: `lake build hostLaunchBench && taskset -c CPU .lake/build/bin/hostLaunchBench [N [REPS]]` times, at `Float64`
on `N` scalars (default 4), the best of `REPS` (default 40) runs of each of

* `direct`: the launches on the operands that `@[kernel_extern]` writes (`scalS.launchIn64`,
  `updN.axpy.m1.launchIn64`, `dotChunkN4.m1.launch64`), with integers the compiler does not see;
* `ops64`: the methods `tensorScal`, `tensorAxpy`, `tensorDot`, `tensorGemv` (an `N × N` matrix) of the compiled
  kernels, `Host.tensorRingOps64`, written at the call;
* `spec`: the same methods as the operations of `Kernel/Ops/`, launches through `KernelOps` (`Host.tensorRingOpsSpec` with the
  instance of the host), written at the call;
* `value`: the same methods of the same structure received as a value (an argument of a function that is not
  specialised): what a caller runs that does not see the structure;
* `instance`: the instance `TensorRingOps (Buffer Float64) Float64` (`Host.tensorRingOpsAuto64`; below its
  thresholds it runs NumLean's loops), as a user writes it;
* `any`: the instance called from a function that does not know the shape (a shape of one axis at run time);
* `ivalue`: the instance received as a value;
* `loops`: NumLean's generic loops (`instTensorRingOpsOfArrayType`).

Every timed call is a function of its own (`@[noinline]`), so that the compiler compiles each as a user's call.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchBench

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Benchmarks.Host

/-- The generic loops. -/
@[instance_reducible] def loops : TensorRingOps (Buffer Float64) Float64 := instTensorRingOpsOfArrayType

/-- The operations of `Kernel/Ops/`, launches through the `KernelOps` of the host. -/
@[instance_reducible] def spec : TensorRingOps (Buffer Float64) Float64 := Host.tensorRingOpsSpec

/-! ### scal -/

/-- The cost of the timed loop itself: a call that returns its argument. -/
@[noinline] def noop {n : Nat} (y : Float^[n]) : Float^[n] := y

@[noinline] def scalDirect {n : Nat} (a : Float) (o s : Int) (y : Float^[n]) : Float^[n] := scalS.launchIn64 a o s y n
@[noinline] def scalOps {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (y : Float^[n]) : Float^[n] :=
  Host.tensorRingOps64.tensorScal a y l hl
@[noinline] def scalSpec {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (y : Float^[n]) : Float^[n] :=
  spec.tensorScal a y l hl
@[noinline] def scalValue (ops : @& TensorRingOps (Buffer Float64) Float64) {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (y : Float^[n]) :
    Float^[n] := ops.tensorScal a y l hl
@[noinline] def scalInst {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (y : Float^[n]) : Float^[n] := TensorRingOps.tensorScal a y l hl
@[noinline] def scalLoops {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (y : Float^[n]) : Float^[n] := loops.tensorScal a y l hl

/-! ### axpy -/

@[noinline] def axpyDirect {n : Nat} (a : Float) (o s : Int) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  updN.axpy.m1.launchIn64 a o s o s y x n
@[noinline] def axpyOps {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  Host.tensorRingOps64.tensorAxpy a x l y l hl
@[noinline] def axpySpec {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  spec.tensorAxpy a x l y l hl
@[noinline] def axpyValue (ops : @& TensorRingOps (Buffer Float64) Float64) {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n])
    (y : Float^[n]) : Float^[n] := ops.tensorAxpy a x l y l hl
@[noinline] def axpyInst {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  TensorRingOps.tensorAxpy a x l y l hl
@[noinline] def axpyLoops {n : Nat} (l : @& Layout h(n) h(n)) (hl : l.Injective) (a : Float) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  loops.tensorAxpy a x l y l hl

/-! ### dot -/

@[noinline] def dotDirect {n : Nat} (o s : Int) (x y : @& Float^[n]) : Float :=
  (dotChunkN4.m1.launch64 (n : Int) 1 (n : Int) o s o s x y 1 (Tensor.replicate 0 : Float^[1]))[(0 : Fin 1)]
@[noinline] def dotOps {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float^[n]) : Float := Host.tensorRingOps64.tensorDot x l y l
@[noinline] def dotSpec {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float^[n]) : Float := spec.tensorDot x l y l
@[noinline] def dotValue (ops : @& TensorRingOps (Buffer Float64) Float64) {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float^[n]) : Float :=
  ops.tensorDot x l y l
@[noinline] def dotInst {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float^[n]) : Float := TensorRingOps.tensorDot x l y l
@[noinline] def dotLoops {n : Nat} (l : @& Layout h(n) h(n)) (x y : @& Float^[n]) : Float := loops.tensorDot x l y l

/-! ### a shape the caller does not know -/

@[noinline] def scalAny {r : Rank} {shape : Shape r} {n : Nat} (l : @& Layout shape h(n)) (hl : l.Injective)
    (a : Float) (y : Float^[n]) : Float^[n] := TensorRingOps.tensorScal a y l hl
@[noinline] def axpyAny {r : Rank} {shape : Shape r} {n : Nat} (l : @& Layout shape h(n)) (hl : l.Injective)
    (a : Float) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] := TensorRingOps.tensorAxpy a x l y l hl

/-! ### gemv -/

@[noinline] def gemvOps {n : Nat} (m : @& Layout h(n, n) h(h(n, n).numel)) (l : @& Layout h(n) h(n)) (hl : l.Injective) (A : @& Float^[h(n, n).numel]) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  Host.tensorRingOps64.tensorGemv false 1.0001 (some 0.5) A m x l y l hl
@[noinline] def gemvSpec {n : Nat} (m : @& Layout h(n, n) h(h(n, n).numel)) (l : @& Layout h(n) h(n)) (hl : l.Injective) (A : @& Float^[h(n, n).numel]) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  spec.tensorGemv false 1.0001 (some 0.5) A m x l y l hl
@[noinline] def gemvValue (ops : @& TensorRingOps (Buffer Float64) Float64) {n : Nat} (m : @& Layout h(n, n) h(h(n, n).numel)) (l : @& Layout h(n) h(n)) (hl : l.Injective) (A : @& Float^[h(n, n).numel])
    (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  ops.tensorGemv false 1.0001 (some 0.5) A m x l y l hl
@[noinline] def gemvInst {n : Nat} (m : @& Layout h(n, n) h(h(n, n).numel)) (l : @& Layout h(n) h(n)) (hl : l.Injective) (A : @& Float^[h(n, n).numel]) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  TensorRingOps.tensorGemv false 1.0001 (some 0.5) A m x l y l hl
@[noinline] def gemvLoops {n : Nat} (m : @& Layout h(n, n) h(h(n, n).numel)) (l : @& Layout h(n) h(n)) (hl : l.Injective) (A : @& Float^[h(n, n).numel]) (x : @& Float^[n]) (y : Float^[n]) : Float^[n] :=
  loops.tensorGemv false 1.0001 (some 0.5) A m x l y l hl

end NumLean.Benchmarks.Host.LaunchBench

open NumLean.Benchmarks.Host NumLean.Benchmarks.Host.LaunchBench NumLean NumLean.Tensor NumLean.KernelLang in
/-- The timing program. -/
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 4 + (← IO.rand 0 0)
  let reps := ((args.drop 1).head?.bind String.toNat?).getD 40
  let iters := 2000000 / (n + 16) + 1
  let mk (s : Nat) : Float64^[n] := Tensor.ofFn fun i => (Float.ofNat ((i.val * 7 + s) % 13)) * 0.01
  let mkA (s : Nat) : Float64^[h(n, n).numel] := Tensor.ofFn fun i => (Float.ofNat ((i.val * 5 + s) % 11)) * 0.01
  let sink (y : Float64^[n]) : Float := if h : 0 < n then y[(⟨0, h⟩ : Fin n)] else 0
  let x := mk 3
  let l : Layout h(n) h(n) := Layout.rowMajor h(n)
  have hl : l.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let m : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let A := mkA 1
  let ref ← IO.mkRef Host.tensorRingOps64
  let V ← ref.get
  let refI ← IO.mkRef Host.tensorRingOpsAuto64
  let I ← refI.get
  let o : Int := (← IO.rand 0 0)
  let s : Int := 1 + (← IO.rand 0 0)
  let a : Float := 1.0001 + (← IO.rand 0 0).toFloat
  let only := (args.drop 2).head?
  let line (name : String) (r : IO (Float × Float)) : IO Unit := do
    if only.all (fun o => o == (name.splitOn "  ").head!) then
      let r ← r
      IO.println s!"{name} n = {n}: {fmt2 r.1} ns  ({r.2})"
  line "noop         " (timeLoop reps iters (mk 1) (fun y => noop y) sink)
  line "scal direct  " (timeLoop reps iters (mk 1) (fun y => scalDirect a o s y) sink)
  line "scal ops64   " (timeLoop reps iters (mk 1) (fun y => scalOps l hl a y) sink)
  line "scal spec    " (timeLoop reps iters (mk 1) (fun y => scalSpec l hl a y) sink)
  line "scal value   " (timeLoop reps iters (mk 1) (fun y => scalValue V l hl a y) sink)
  line "scal ivalue  " (timeLoop reps iters (mk 1) (fun y => scalValue I l hl a y) sink)
  line "scal instance" (timeLoop reps iters (mk 1) (fun y => scalInst l hl a y) sink)
  line "scal any     " (timeLoop reps iters (mk 1) (fun y => scalAny l hl a y) sink)
  line "scal loops   " (timeLoop reps iters (mk 1) (fun y => scalLoops l hl a y) sink)
  line "axpy direct  " (timeLoop reps iters (mk 1) (fun y => axpyDirect (a * 0.001) o s x y) sink)
  line "axpy ops64   " (timeLoop reps iters (mk 1) (fun y => axpyOps l hl (a * 0.001) x y) sink)
  line "axpy spec    " (timeLoop reps iters (mk 1) (fun y => axpySpec l hl (a * 0.001) x y) sink)
  line "axpy value   " (timeLoop reps iters (mk 1) (fun y => axpyValue V l hl (a * 0.001) x y) sink)
  line "axpy ivalue  " (timeLoop reps iters (mk 1) (fun y => axpyValue I l hl (a * 0.001) x y) sink)
  line "axpy instance" (timeLoop reps iters (mk 1) (fun y => axpyInst l hl (a * 0.001) x y) sink)
  line "axpy any     " (timeLoop reps iters (mk 1) (fun y => axpyAny l hl (a * 0.001) x y) sink)
  line "axpy loops   " (timeLoop reps iters (mk 1) (fun y => axpyLoops l hl (a * 0.001) x y) sink)
  line "dot direct   " (timeLoop reps iters (0 : Float) (fun acc => acc + dotDirect o s x x) id)
  line "dot ops64    " (timeLoop reps iters (0 : Float) (fun acc => acc + dotOps l x x) id)
  line "dot spec     " (timeLoop reps iters (0 : Float) (fun acc => acc + dotSpec l x x) id)
  line "dot value    " (timeLoop reps iters (0 : Float) (fun acc => acc + dotValue V l x x) id)
  line "dot instance " (timeLoop reps iters (0 : Float) (fun acc => acc + dotInst l x x) id)
  line "dot loops    " (timeLoop reps iters (0 : Float) (fun acc => acc + dotLoops l x x) id)
  line "gemv ops64   " (timeLoop reps iters (mk 1) (fun y => gemvOps m l hl A x y) sink)
  line "gemv spec    " (timeLoop reps iters (mk 1) (fun y => gemvSpec m l hl A x y) sink)
  line "gemv value   " (timeLoop reps iters (mk 1) (fun y => gemvValue V m l hl A x y) sink)
  line "gemv ivalue  " (timeLoop reps iters (mk 1) (fun y => gemvValue I m l hl A x y) sink)
  line "gemv instance" (timeLoop reps iters (mk 1) (fun y => gemvInst m l hl A x y) sink)
  line "gemv loops   " (timeLoop reps iters (mk 1) (fun y => gemvLoops m l hl A x y) sink)
