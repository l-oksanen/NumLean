/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# Code generic in the scalar launches on the backend of its model

`RealModelOps.toKernelOps` is the backend of a scalar, and code with the one binder `[RealModelOps R Rs]` must find it: the host's
instance (`Host.Jit.instKernelOpsHost`) applies to every scalar, and at a device scalar it runs a map entry by entry on the host,
without an error and with the right values. Checked here:

* **one instance per scalar**: at `Float64`, `Float32` and `ℝ` the backend of the model, the instance that a search finds and the host's
  instance are one, at the transparency of instance unification;
* **what a search finds in generic code**: the backend of the model, also under `[ComplexModelOps R K Ks]`;
* a model without a backend is an error;
* **the launches** (`run`, the group `Scalar.ModelKernelOps.run`): `countingModel` is NumLean's model of `Float64` with a backend that
  counts its launches and passes them on to the host's. Every map, reduction and `Tensor.ofFnK` of generic code is one launch of it (`softmax` three), with
  the values of the model of the host. If generic code found another instance than the model's, the count would be 0.
-/

@[expose] public section

namespace NumLean.Tests.Scalar.ModelKernelOps

open NumLean NumLean.Tensor NumLean.KernelLang

/-! ## One instance per scalar -/

example : (RealModelOps.toKernelOps : KernelOps Float64) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl
example : (RealModelOps.toKernelOps : KernelOps Float32) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl
example : (RealModelOps.toKernelOps : KernelOps ℝ) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl

example : (inferInstance : KernelOps Float64) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl
example : (inferInstance : KernelOps Float32) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl
example : (inferInstance : KernelOps ℝ) = Host.Jit.instKernelOpsHost := by with_reducible_and_instances rfl

/-! ## What generic code finds -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

set_option synthInstance.maxHeartbeats 2000 in
example : (inferInstance : KernelOps R) = RealModelOps.toKernelOps := by with_reducible_and_instances rfl

-- the complex model has no backend of its own: the tensors of `K` are launched by that of `R`
set_option synthInstance.maxHeartbeats 2000 in
example {K Ks : Type} [ComplexModelOps R K Ks] : (inferInstance : KernelOps R) = RealModelOps.toKernelOps := by
  with_reducible_and_instances rfl

end Generic

/-- error: Fields missing: `toKernelOps` -/
#guard_msgs in
example : RealModelOps Float64 (Buffer Float64) where
  toAxpy := inferInstance
  SmallRep := @SmallTensor.Float64.Rep
  toSmallTensorOps := SmallTensor.instSmallTensorOpsFloat64

/-! ## A backend that counts its launches -/

/-- The launches of `counting` so far in this process. -/
initialize launches : IO.Ref Nat ← IO.mkRef 0

/-- The run-time body of `tick`. -/
@[noinline] unsafe def tickImpl {α : Type} (f : Unit → α) : α :=
  unsafeBaseIO do
    launches.modify (· + 1)
    pure (f ())

/-- `f ()`, which counts one launch at run time. -/
@[implemented_by tickImpl] def tick {α : Type} (f : Unit → α) : α := f ()

/-- **The host as a backend that counts**: every launch is the host's and adds one to `launches`. `launchPre`, `launchNewPre` and
`launchOperands` are the defaults, which are one of the two launches. -/
@[instance_reducible] def counting : KernelOps Float64 where
  launch k params ins gdims ds inits h hs :=
    tick fun _ => KernelOps.launch (self := Host.Jit.instKernelOpsHost) k params ins gdims ds inits h hs
  launch_eq k params ins gdims ds inits h hs :=
    KernelOps.launch_eq (self := Host.Jit.instKernelOpsHost) k params ins gdims ds inits h hs
  launchNew k params ins gdims ms covered h hc :=
    tick fun _ => KernelOps.launchNew (self := Host.Jit.instKernelOpsHost) k params ins gdims ms covered h hc
  launchNew_eq k params ins gdims ms covered h hc :=
    KernelOps.launchNew_eq (self := Host.Jit.instKernelOpsHost) k params ins gdims ms covered h hc

/-- NumLean's model of `Float64` with the backend `counting`. -/
@[instance_reducible] def countingModel : RealModelOps Float64 (Buffer Float64) :=
  { (inferInstance : RealModelOps Float64 (Buffer Float64)) with toKernelOps := counting }

/-- The model of `Complex64` over `countingModel`. -/
@[instance_reducible] def countingComplex :
    @ComplexModelOps Float64 (Buffer Float64) countingModel Complex64 (Buffer Complex64) :=
  letI := countingModel
  {}

/-! ## The generic functions -/

section Generic

set_option linter.numlean.jitSites false

variable {R Rs : Type} [RealModelOps R Rs]

/-- A map. -/
@[noinline, nospecialize] def mapG {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * v + v

/-- A map of two tensors. -/
@[noinline, nospecialize] def zipG {n : Nat} (x y : R^[n]) : R^[n] := Tensor.zipWith (fun a b => a * b + a) x y

/-- A sum. -/
@[noinline, nospecialize] def sumG {n : Nat} (x : R^[n]) : R := x.mapSum fun v => v * v

/-- A maximum, of the library. -/
@[noinline, nospecialize] def maxG {n : Nat} (x : R^[n + 1]) : R := x.maxEntry

/-- A composed operation of the library: a maximum, a sum and a map. -/
@[noinline, nospecialize] def softmaxG {n : Nat} (x : R^[n + 1]) : R^[n + 1] := x.softmax

/-- A launch per entry. -/
@[noinline, nospecialize] def ofFnG {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] + x[i]

/-- A map of complex numbers. -/
@[noinline, nospecialize] def cmapG {K Ks : Type} [ComplexModelOps R K Ks] [PairStorage R K Rs Ks] [ComplexPairMapArith R K]
    {n : Nat} (z : K^[n]) : K^[n] := z.map fun v => v * v + v

end Generic

/-! ## The run -/

/-- Runs `f` and fails unless it launched `expected` times and its value has the bits `ref`. -/
def check (what : String) (expected : Nat) (f : Unit → Array UInt64) (ref : Array UInt64) : IO Unit := do
  let before ← launches.get
  let bits ← IO.lazyPure f
  let n := (← launches.get) - before
  IO.println s!"model backend: {what}: launches {n}"
  unless n == expected do throw <| IO.userError s!"model backend: {what}: {n} launches on the backend of the model, expected {expected}"
  unless bits == ref do throw <| IO.userError s!"model backend: {what}: not the bits of the model of the host"

/-- The bits of the entries. -/
def bitsOf {n : Nat} (x : Float64^[n]) : Array UInt64 := (Array.finRange n).map fun i => x[i].toBits

/-- The bits of the parts of the entries. -/
def bitsOfC {n : Nat} (z : Complex64^[n]) : Array UInt64 :=
  (Array.finRange n).flatMap fun i => #[(RCOps.re z[i]).toBits, (RCOps.im z[i]).toBits]

/-- Every generic function on `n + 1` entries is one launch of the backend of the model, `softmax` three. The length is an argument: a launch on constants
would be a constant, computed when the program of the tests starts, and its kernel compiled in every child process. -/
@[noinline, nospecialize] def cases (n : Nat) : IO Unit := do
  let x : Float64^[n + 1] := Tensor.ofFn fun i => Float.ofNat (i.val * 7919 % 4001) * 0.001 - 2.0
  let y : Float64^[n + 1] := Tensor.ofFn fun i => Float.ofNat (i.val * 104729 % 3001) * 0.001 - 1.5
  let z : Complex64^[n + 1] := Tensor.ofFn fun i => RCOps.make x[i] y[i]
  check "map" 1 (fun _ => bitsOf (@mapG _ _ countingModel _ x)) (bitsOf (mapG x))
  check "zipWith" 1 (fun _ => bitsOf (@zipG _ _ countingModel _ x y)) (bitsOf (zipG x y))
  check "mapSum" 1 (fun _ => #[(@sumG _ _ countingModel _ x).toBits]) #[(sumG x).toBits]
  check "maxEntry" 1 (fun _ => #[(@maxG _ _ countingModel _ x).toBits]) #[(maxG x).toBits]
  check "softmax" 3 (fun _ => bitsOf (@softmaxG _ _ countingModel _ x)) (bitsOf (softmaxG x))
  check "ofFnK" 1 (fun _ => bitsOf (@ofFnG _ _ countingModel _ x)) (bitsOf (ofFnG x))
  check "map of complex numbers" 1
    (fun _ => bitsOfC (@cmapG _ _ countingModel _ _ countingComplex inferInstance inferInstance _ z)) (bitsOfC (cmapG z))

/-- **The group**: the cases on `4096` entries, above `KernelOps.loopBelow` of the host, and on `3`, where the host runs its loop and a
backend whose `loopBelow` is `0` launches all the same. -/
def run : IO Unit := do
  for n in [4096, 3] do
    IO.println s!"model backend: {n} entries"
    cases (n - 1)

end NumLean.Tests.Scalar.ModelKernelOps
