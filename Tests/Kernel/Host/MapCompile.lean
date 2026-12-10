/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# `Tensor.map` and `Tensor.zipWith` with compiled code, as a user writes them

The functions below are written as a user writes them, in a module that is not part of the library: at `Float64`
and `Float32` the default argument `map_code` compiles the kernel of the tree of each lambda at the call site
(`d.map_<i>`, `Kernel/Host/MapCode.lean`) and registers it; the call runs the compiled member from the floor of the
tuning key `map` (`zip`) on. Checked **bit for bit against the Lean function** (`Tensor.ofFn` of the same lambda; two
`NaN`s count as equal: the payload of a `NaN` is not specified), at sizes below and above the floor, for every
constructor of `MapExpr` (`var`, `param`, `lit`, `+ - * /`, unary `-`, `abs`, `sqrt`, `exp`, `log`, `sin`, `cos`,
`min`, `max`, `npow`) and for zips, at `Float64` and `Float32`; and that the compiled member exists (`d.map_<i>.host64 1`).

**Where it runs.** The C of a kernel compiled at a call site exists in the C of this module only, so the calls that
reach it run in the compiled program (`run`, called from the `main` of `Tests.lean`). Under the interpreter of this
module (`#guard`) the calls below the floor run (NumLean's loop); a call above it would need the C of this module,
which the interpreter does not have ("could not find native implementation"), as for `Tensor.ofFnK`.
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

/-! ### The checks -/

/-- The kernels were compiled at the call sites, the member of one axis only. -/
def compiled : Bool :=
  (allOps.map_1.host64 1).isSome && (allOps.map_1.host64 2).isNone && (nans.map_1.host64 1).isSome &&
    (zipOps.map_1.host64 1).isSome && (allOps32.map_1.host32 1).isSome && (zip32.map_1.host32 1).isSome &&
    (pows.map_1.host64 1).isSome && (pows32.map_1.host32 1).isSome

/-- The checks at one size. -/
def checkAt (n : Nat) : Bool :=
  let x := data64 n 1
  let y := data64 n 7
  same64 (allOps 1.25 (-0.5) x) (allOpsRef 1.25 (-0.5) x) && same64 (nans x) (nansRef x) &&
    same64 (zipOps 0.75 x y) (zipOpsRef 0.75 x y) &&
    same32 (allOps32 1.25 (data32 n 1)) (allOps32Ref 1.25 (data32 n 1)) &&
    same64 (pows x) (powsRef x) && same32 (pows32 (data32 n 1)) (pows32Ref (data32 n 1)) &&
    same32 (zip32 (data32 n 1) (data32 n 7)) (zip32Ref (data32 n 1) (data32 n 7))

-- below the floor, under the interpreter
#guard [0, 1, 3, 100, 4095].all checkAt

/-- The checks in the compiled program, below and above the floor. -/
public def run : IO Unit := do
  unless compiled do throw (IO.userError "MapCompile: a kernel was not compiled at its call site")
  -- 100003 and 1000003 entries run on several threads (3 and all the cores, `Host.elemTeam64`)
  unless [0, 1, 3, 100, 4095, 4096, 5000, 100003, 1000003].all checkAt do
    throw (IO.userError "MapCompile: a compiled map differs from the Lean function")

end NumLean.Tests.MapCompile
