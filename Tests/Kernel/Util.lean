/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Helpers of the kernel tests: deterministic data, inputs on host tensors, comparisons

Deterministic data (`f32`, `f64`, `Util.g64`, all from the one generator `Util.gen`), host tensors as inputs of a
launch (`v32`, `v64`), the scalars of the output of a per-element kernel run by the interpreter (`host32`,
`host64`), and bit-for-bit comparison (`mism32`, `mism64`). The helpers for device tensors (transfers, `both32`,
`exact32`: a kernel on device tensors against host tensors) are in NumLeanOpenCL's tests.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang

open NumLean.KernelLang NumLean

def check (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw (IO.userError s!"KernelTests: {msg}")

/-- **The one generator of deterministic data**: a number in `[0, 4000]` from a seed and a position. The data of the
tests (`f32`, `f64`, `Util.g64`) are affine images of it. -/
def Util.gen (seed i : Nat) : Nat := ((i + seed) * 7919 + 13) % 4001

/-- A deterministic value in `[-4, 4]`. -/
def f32 (i : Nat) : Float32 := (Float32.ofNat (Util.gen 0 i) - 2000.0) * 0.002
/-- A deterministic value in `[-4, 4]`. -/
def f64 (i : Nat) : Float64 := (Float.ofNat (Util.gen 0 i) - 2000.0) * 0.002

def mism32 (a b : Array Float32) : Nat :=
  if a.size != b.size then a.size + b.size + 1
  else (Array.zipWith (fun x y => if x.toBits == y.toBits then 0 else 1) a b).foldl (· + ·) 0

def mism64 (a b : Array Float64) : Nat :=
  if a.size != b.size then a.size + b.size + 1
  else (Array.zipWith (fun x y => if x.toBits == y.toBits then 0 else 1) a b).foldl (· + ·) 0

def v32 (a : Array Float32) : AnyBuf Float32 .real :=
  AnyBuf.ofTensor (Tensor.ofFn fun i : Fin a.size => a[i] : Float32^[a.size])
def v64 (a : Array Float64) : AnyBuf Float64 .real :=
  AnyBuf.ofTensor (Tensor.ofFn fun i : Fin a.size => a[i] : Float64^[a.size])

/-- The scalars of the output of a per-element kernel on host tensors (the interpreter), row-major, at
`Float32`: `n` work items. -/
def host32 {out : Ty} (k : ElemKernel out) (params : Env Float32 k.sig.params) (ins : Ins Float32 k.sig.bufs)
    (n : Nat) : Array Float32 :=
  (k.runFlat params ins [n]).data.toArray

/-- The scalars of the output of a per-element kernel on host tensors (the interpreter), row-major, at
`Float64`: `n` work items. -/
def host64 {out : Ty} (k : ElemKernel out) (params : Env Float64 k.sig.params) (ins : Ins Float64 k.sig.bufs)
    (n : Nat) : Array Float64 :=
  (k.runFlat params ins [n]).data.toArray

namespace Util

/-- A deterministic value in `[-1, 1]`. -/
def g64 (seed : Nat) (i : Nat) : Float64 := (Float.ofNat (gen seed i) - 2000.0) * 0.0005

def t64 (m : Nat) (f : Nat → Float64) : Float64^[m] := Tensor.ofFn fun i => f i.val

def zeros (m : Nat) : Float64^[m] := Tensor.replicate 0

end Util

end NumLean.Tests.KernelLang
