/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# A generic `Tensor.ofFnK` that captures a scalar, called at `Float32` and `Float64`

The generic declarations here have no `@[nospecialize]`: a caller at a float specializes them. The body of each captures
a value of the scalar: a variable (`a * x[i]`), a primitive of a literal (`ROps.cos 0.85`, `ROps.sqrt 2.0`), a literal
(`x[i] * 0.85`), a cast of a natural number (`(k : R)`); also through `@[inline]` and `@[specialize]`, and in the maps
`Tensor.map`, `Tensor.zipWith`. Each compiles (the module builds), and its value is that of `Tensor.ofFn`, bit for bit
(`run`, the group `OfFnScalarCapture.run`).
-/

@[expose] public section

open NumLean NumLean.KernelLang NumLean.Tensor

namespace NumLean.Tests.KernelLang.OfFnScalarCapture

variable {R Rs : Type} [RealModelOps R Rs]

def a1 {n : Nat} (a : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i]
def a2 {n : Nat} (a : R) (x : R^[n]) : R^[n] := x.map fun v => a * v
def a3 {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * ROps.cos 0.85
def a4 {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * 0.85
@[inline] def a5 {n : Nat} (a : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i]
def a7 {n : Nat} (a : R) (x : R^[n]) : R^[n] := x.zipWith (fun u v => a * u + v) x
@[specialize] def a8 {n : Nat} (a : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i]
def a9 {n : Nat} (k : Nat) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] + (k : R)
def a10 {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * ROps.sqrt 2.0
def withScalar {n : Nat} (s : R) (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] * s - 6.0

/-! ### The callers, at `Float32` and `Float64` -/

@[noinline] def a1f (a : Float32) (x : Float32^[40]) : Float32^[40] := a1 a x
@[noinline] def a1d (a : Float) (x : Float^[40]) : Float^[40] := a1 a x
@[noinline] def a2f (a : Float32) (x : Float32^[40]) : Float32^[40] := a2 a x
@[noinline] def a3f (x : Float32^[4096]) : Float32^[4096] := a3 x
@[noinline] def a3d (x : Float^[40]) : Float^[40] := a3 x
@[noinline] def a4d (x : Float^[40]) : Float^[40] := a4 x
@[noinline] def a5f (a : Float32) (x : Float32^[40]) : Float32^[40] := a5 a x
@[noinline] def a7f (a : Float32) (x : Float32^[40]) : Float32^[40] := a7 a x
@[noinline] def a8f (a : Float32) (x : Float32^[40]) : Float32^[40] := a8 a x
@[noinline] def a9f (k : Nat) (x : Float32^[40]) : Float32^[40] := a9 k x
@[noinline] def a10d (x : Float^[40]) : Float^[40] := a10 x
def wb (x : Float32^[7]) : Float32^[7] := withScalar 1.0 x
def wc (x : Float32^[7]) (s : Float32) : Float32^[7] := withScalar s x
@[noinline] def wd (x : Float32^[7]) (s : Float32) : Float32^[7] := withScalar s x

/-! ### The values -/

/-- The data. -/
def xs32 (n : Nat) : Float32^[n] := Tensor.ofFn fun i => (i.val.toFloat32 - 17) / 7
def xs64 (n : Nat) : Float^[n] := Tensor.ofFn fun i => (i.val.toFloat - 17) / 7

/-- Equal bits. -/
def same32 {n : Nat} (u v : Float32^[n]) : Bool := (List.finRange n).all fun i => u[i].toBits == v[i].toBits
def same64 {n : Nat} (u v : Float^[n]) : Bool := (List.finRange n).all fun i => u[i].toBits == v[i].toBits

-- not a closed term: the program would launch (and the JIT compile) these kernels when it starts, in every test group
set_option compiler.extract_closed false in
/-- Every caller against `Tensor.ofFn` of its body. -/
def agree (_ : Unit) : List (String × Bool) :=
  let x := xs32 40
  let y := xs64 40
  let a : Float32 := 1.75
  let b : Float := -2.5
  [("a1f", same32 (a1f a x) (Tensor.ofFn fun i => a * x[i])),
   ("a1d", same64 (a1d b y) (Tensor.ofFn fun i => b * y[i])),
   ("a2f", same32 (a2f a x) (Tensor.ofFn fun i => a * x[i])),
   ("a3f", same32 (a3f (xs32 4096)) (Tensor.ofFn fun i => (xs32 4096)[i] * Float32.cos 0.85)),
   ("a3d", same64 (a3d y) (Tensor.ofFn fun i => y[i] * Float.cos 0.85)),
   ("a4d", same64 (a4d y) (Tensor.ofFn fun i => y[i] * 0.85)),
   ("a5f", same32 (a5f a x) (Tensor.ofFn fun i => a * x[i])),
   ("a7f", same32 (a7f a x) (Tensor.ofFn fun i => a * x[i] + x[i])),
   ("a8f", same32 (a8f a x) (Tensor.ofFn fun i => a * x[i])),
   ("a9f", same32 (a9f 3 x) (Tensor.ofFn fun i => x[i] * x[i] + 3)),
   ("a10d", same64 (a10d y) (Tensor.ofFn fun i => y[i] * Float.sqrt 2.0)),
   ("wb", same32 (wb (xs32 7)) (Tensor.ofFn fun i => (xs32 7)[i] * (xs32 7)[i] * 1.0 - 6.0)),
   ("wc", same32 (wc (xs32 7) a) (Tensor.ofFn fun i => (xs32 7)[i] * (xs32 7)[i] * a - 6.0)),
   ("wd", same32 (wd (xs32 7) a) (Tensor.ofFn fun i => (xs32 7)[i] * (xs32 7)[i] * a - 6.0))]

/-- The test group. -/
public def run : IO Unit := do
  let results := agree ()
  for (name, ok) in results do
    unless ok do throw (IO.userError s!"OfFnScalarCapture: `{name}` differs from `Tensor.ofFn`")
  IO.println s!"OfFnScalarCapture: ok ({results.length} callers)"

end NumLean.Tests.KernelLang.OfFnScalarCapture
