/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# `Tensor.map`, `zipWith`, `mapSum`, `mapMax` as launches, as a user writes them

The functions below are written as a user writes them, in a module that is not part of the library: `compile_map` translates
each lambda to a per-element kernel at the call site, and a call on at least `KernelOps.loopBelow` entries launches it. Checked
**bit for bit against the Lean function** (`Tensor.ofFn` of the same lambda, `Fin.foldl` for the reductions; two `NaN`s count as
equal: the payload of a `NaN` is not specified), at sizes below and above the floor, for every real primitive, for zips, for
elements of three numbers, and for reductions, at `Float64` and `Float32`. A map of a tensor that nothing else holds stores into
it, a map of a shared tensor leaves it as it was (`checkOwn`).

`run` (called from the `main` of `Tests.lean`) checks the launches in the compiled program, and that they were launches: the
kernels compiled or loaded by the JIT are counted.
-/

namespace NumLean.Tests.MapCompile

open NumLean NumLean.Tensor

/-- Data in `[-3, 3]`, with zeros. -/
def data64 (n : Nat) (seed : Nat) : Float^[n] :=
  Tensor.ofFn fun i => (Float.ofNat (((i.val + seed) * 7919 + 13) % 601) - 300.0) * 0.01

/-- The same at `Float32`. -/
def data32 (n : Nat) (seed : Nat) : Float32^[n] :=
  Tensor.ofFn fun i => ((Float.ofNat (((i.val + seed) * 7919 + 13) % 601) - 300.0) * 0.01).toFloat32

/-- Equal bits, or both `NaN`. -/
def same64 {n : Nat} (a b : Float^[n]) : Bool :=
  (List.range n).all fun i =>
    let x := a.data.getD i 0
    let y := b.data.getD i 0
    x.toBits == y.toBits || (x.isNaN && y.isNaN)

/-- Equal bits, or both `NaN`. -/
def same32 {n : Nat} (a b : Float32^[n]) : Bool :=
  (List.range n).all fun i =>
    let x := a.data.getD i 0
    let y := b.data.getD i 0
    x.toBits == y.toBits || (x.isNaN && y.isNaN)

/-! ### `Float64` -/

/-- Every unary constructor, captured scalars `a`, `b` as parameters. -/
def allOps {n : Nat} (a b : Float) (x : Float^[n]) : Float^[n] :=
  x.map fun v => ROps.max (ROps.min (a * v + b) (ROps.sin v - ROps.cos v / 2.0))
    (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

/-- The same as a function of the index. -/
def allOpsRef {n : Nat} (a b : Float) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    ROps.max (ROps.min (a * v + b) (ROps.sin v - ROps.cos v / 2.0))
      (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

/-- `NaN`s from `log` and `sqrt` of negative entries. -/
def nans {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.log v + ROps.sqrt v

/-- The same as a function of the index. -/
def nansRef {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFn fun i => ROps.log x[i] + ROps.sqrt x[i]

/-- A zip with a captured scalar. -/
def zipOps {n : Nat} (c : Float) (x y : Float^[n]) : Float^[n] :=
  x.zipWith (fun u v => u * v + c * (u - v) / (v * v + 1.0)) y

/-- The same as a function of the index. -/
def zipOpsRef {n : Nat} (c : Float) (x y : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => x[i] * y[i] + c * (x[i] - y[i]) / (y[i] * y[i] + 1.0)

/-! ### `Float32` -/

/-- Every unary constructor at `Float32`. -/
def allOps32 {n : Nat} (a : Float32) (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => ROps.max (ROps.min (a * v + 1.5) (ROps.sin v - ROps.cos v / 2.0))
    (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

/-- The same as a function of the index. -/
def allOps32Ref {n : Nat} (a : Float32) (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    ROps.max (ROps.min (a * v + 1.5) (ROps.sin v - ROps.cos v / 2.0))
      (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

/-- A zip at `Float32`. -/
def zip32 {n : Nat} (x y : Float32^[n]) : Float32^[n] := x.zipWith (fun u v => ROps.max u v - ROps.min u v * 0.5) y

/-- The same as a function of the index. -/
def zip32Ref {n : Nat} (x y : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => ROps.max x[i] y[i] - ROps.min x[i] y[i] * 0.5

/-! ### Powers: `npow`, products for `n ≤ 3` and `pow` (`powf` at `Float32`) above -/

/-- Powers at `Float64`. -/
def pows {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v ^ 2 + (v + 1.0) ^ 3 - v ^ 5 + v ^ 0

/-- The same as a function of the index. -/
def powsRef {n : Nat} (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => x[i] ^ 2 + (x[i] + 1.0) ^ 3 - x[i] ^ 5 + x[i] ^ 0

/-- Powers at `Float32`. -/
def pows32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v ^ 2 + (v + 1.0) ^ 3 - v ^ 5 + v ^ 0

/-- The same as a function of the index. -/
def pows32Ref {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => x[i] ^ 2 + (x[i] + 1.0) ^ 3 - x[i] ^ 5 + x[i] ^ 0

/-! ### Elements of three numbers -/

/-- A map of points: the element is read and stored whole. -/
def points {n : Nat} (a : Float) (x : (Float^⟦3⟧)^[n]) : (Float^⟦3⟧)^[n] := x.map fun v => a • v + v

/-- The same as a function of the index. -/
def pointsRef {n : Nat} (a : Float) (x : (Float^⟦3⟧)^[n]) : (Float^⟦3⟧)^[n] := Tensor.ofFn fun i => a • x[i] + x[i]

/-- Points of data. -/
def pointData (n : Nat) : (Float^⟦3⟧)^[n] :=
  Tensor.ofFn fun i => SmallTensor.ofFn fun j => (Float.ofNat (((3 * i.val + j.val) * 7919 + 13) % 601) - 300.0) * 0.01

/-- Equal bits of the stored numbers, or both `NaN`. -/
def sameData {X I J : Type} {nX nI nJ : Nat} [HasDefaultFlatRepr X (Buffer Float)] [HasFlatRepr X (Buffer Float) nX]
    [IndexType I nI] [IndexType J nJ] (a : Tensor X I) (b : Tensor X J) : Bool :=
  nX * nI == nX * nJ && (List.range (nX * nI)).all fun i =>
    let x := a.data.getD i 0
    let y := b.data.getD i 0
    x.toBits == y.toBits || (x.isNaN && y.isNaN)

/-! ### The reductions -/

/-- A sum with a captured scalar. -/
def sumExp {n : Nat} (m : Float) (x : Float^[n]) : Float := x.mapSum fun v => ROps.exp (m - v)

/-- The same by the fold. -/
def sumExpRef {n : Nat} (m : Float) (x : Float^[n]) : Float := Fin.foldl n (fun s i => s + ROps.exp (m - x[i])) 0

/-- A maximum. -/
def maxSin {n : Nat} (x : Float^[n + 1]) : Float := x.mapMax fun v => ROps.sin v * v

/-- The same by the fold. -/
def maxSinRef {n : Nat} (x : Float^[n + 1]) : Float :=
  Fin.foldl n (fun m i => ROps.max m (ROps.sin x[i.succ] * x[i.succ])) (ROps.sin x[(0 : Fin (n + 1))] * x[(0 : Fin (n + 1))])

/-- A sum at `Float32`. -/
def sumSq32 {n : Nat} (x : Float32^[n]) : Float32 := x.mapSum fun v => v * v

/-- The same by the fold. -/
def sumSq32Ref {n : Nat} (x : Float32^[n]) : Float32 := Fin.foldl n (fun s i => s + x[i] * x[i]) 0

/-! ### The checks -/

/-- The checks at one size. -/
def checkAt (n : Nat) : Bool :=
  let x := data64 n 1
  let y := data64 n 7
  same64 (allOps 1.25 (-0.5) x) (allOpsRef 1.25 (-0.5) x) && same64 (nans x) (nansRef x) &&
    same64 (zipOps 0.75 x y) (zipOpsRef 0.75 x y) &&
    same32 (allOps32 1.25 (data32 n 1)) (allOps32Ref 1.25 (data32 n 1)) &&
    same64 (pows x) (powsRef x) && same32 (pows32 (data32 n 1)) (pows32Ref (data32 n 1)) &&
    same32 (zip32 (data32 n 1) (data32 n 7)) (zip32Ref (data32 n 1) (data32 n 7)) &&
    sameData (points 0.75 (pointData n)) (pointsRef 0.75 (pointData n)) &&
    (sumExp 0.5 x).toBits == (sumExpRef 0.5 x).toBits && (maxSin (data64 (n + 1) 3)).toBits == (maxSinRef (data64 (n + 1) 3)).toBits &&
    (sumSq32 (data32 n 5)).toBits == (sumSq32Ref (data32 n 5)).toBits

/-- The storage of a map's input: a tensor that is held elsewhere keeps its entries (`x`, also as both operands of a zip), and
maps of one tensor in turn, each the only holder of its input, are the maps one after the other. -/
def checkOwn (n : Nat) : Bool :=
  let x := data64 n 1
  let y := allOps 1.25 (-0.5) x
  let z := zipOps 0.75 x x
  let w := pows (allOps 1.25 (-0.5) (zipOps 0.75 (data64 n 1) y))
  same64 x (data64 n 1) && same64 z (zipOpsRef 0.75 x x) && same64 y (allOpsRef 1.25 (-0.5) x) &&
    same64 w (powsRef (allOpsRef 1.25 (-0.5) (zipOpsRef 0.75 x y)))

-- below the floor, under the interpreter
#guard [0, 1, 3, 100, 399].all fun n => checkAt n && checkOwn n

/-- The checks in the compiled program, below and above the floor. -/
public def run : IO Unit := do
  let counts : IO Nat := return (← KernelLang.Host.Jit.count 0).toNat + (← KernelLang.Host.Jit.count 1).toNat
  let base ← counts
  -- 100003 and 1000003 entries run on several threads
  for n in [0, 1, 3, 100, 399, 400, 5000, 100003, 1000003] do
    unless checkAt n do throw (IO.userError s!"MapCompile: a map of {n} entries differs from the Lean function")
    unless checkOwn n do throw (IO.userError s!"MapCompile: the storage of a map's input at {n} entries")
  let k := (← counts) - base
  IO.println s!"maps: the launches have the bits of the Lean functions, {k} kernels by the JIT"
  -- eleven call sites, each at one scalar; `NUMLEAN_JIT=off` runs the loops
  unless k == 11 || (← IO.getEnv "NUMLEAN_JIT") == some "off" do
    throw (IO.userError s!"MapCompile: {k} kernels launched by the JIT, expected 11")

end NumLean.Tests.MapCompile
