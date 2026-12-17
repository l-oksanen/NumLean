/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# `Tensor.map`, `Tensor.zipWith` and the reductions of complex tensors as launches, and `maxEntry`, `minEntry`

**Complex maps.** The functions below are written as a user writes them, in a module that is not part of the library: at
`Complex64` and `Complex32` `compile_map` translates each lambda to a kernel on pairs of reals, and a call on at least
`KernelOps.loopBelow` entries launches it. Checked **bit for bit against the Lean function** (`Tensor.ofFn` of the same lambda;
two `NaN`s count as equal) at sizes below and above the floor, for every complex primitive (`+ - * /`, unary `-`, `star`, `make`,
literals, captured complex and real scalars, the parts exchanged) and the real ones under `make` with `re`, `im`, `cabs` (the scaled hypot of
`Complex64.abs`, on data with zeros, infinities and `NaN`s: every branch); for zips; and for a sum and a maximum of reals.

**`maxEntry`, `minEntry`** at `Float64` and `Float32`: checked bit for bit against the left fold of `ROps.max` (`Fin.foldl`), with
`NaN`s (by their bits: the last one wins), `±0` ties and infinities.

`run` (called from the `main` of `Tests.lean`) checks the launches in the compiled program; under the interpreter of this module
the calls below the floor run (the Lean loops).
-/

namespace NumLean.Tests.ComplexMapCompile

open NumLean NumLean.Tensor

/-- A great number. A constant: `Float.ofScientific` takes microseconds, and `val64` is called for every entry. -/
@[noinline] def great : Float := 1e300

/-- A denormal number, a constant likewise. -/
@[noinline] def denormal : Float := 1e-310

/-- Data with zeros, signed zeros, infinities and `NaN`s among ordinary values. -/
def val64 (i : Nat) : Float :=
  match i % 23 with
  | 0 => 0.0
  | 1 => -0.0
  | 2 => 1.0 / 0.0
  | 3 => -1.0 / 0.0
  | 4 => 0.0 / 0.0
  | 5 => great
  | 6 => denormal
  | _ => (Float.ofNat ((i * 7919 + 13) % 601) - 300.0) * 0.01

/-- Complex data. -/
def data64 (n seed : Nat) : Complex64^[n] :=
  Tensor.ofFn fun i => ⟨val64 (i.val + seed), val64 (3 * i.val + seed + 7)⟩

/-- The same at `Complex32`. -/
def data32 (n seed : Nat) : Complex32^[n] :=
  Tensor.ofFn fun i => ⟨(val64 (i.val + seed)).toFloat32, (val64 (3 * i.val + seed + 7)).toFloat32⟩

/-- Equal bits, or both `NaN`, part by part. -/
def same64 {n : Nat} (a b : Complex64^[n]) : Bool :=
  (List.finRange n).all fun i =>
    (a[i].re.toBits == b[i].re.toBits || (a[i].re.isNaN && b[i].re.isNaN)) &&
    (a[i].im.toBits == b[i].im.toBits || (a[i].im.isNaN && b[i].im.isNaN))

/-- Equal bits, or both `NaN`, part by part. -/
def same32 {n : Nat} (a b : Complex32^[n]) : Bool :=
  (List.finRange n).all fun i =>
    (a[i].re.toBits == b[i].re.toBits || (a[i].re.isNaN && b[i].re.isNaN)) &&
    (a[i].im.toBits == b[i].im.toBits || (a[i].im.isNaN && b[i].im.isNaN))

/-! ### `Complex64` -/

/-- The complex constructors: a captured complex `c` and real `s`, a literal, `+ - * /`, `-`, `star`. -/
def cops {n : Nat} (c : Complex64) (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  x.map fun z => (c * z - star z) / (z + (1.5 : Complex64)) + -(RCOps.make s 0 * z)

/-- The same as a function of the index. -/
def copsRef {n : Nat} (c : Complex64) (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => let z := x[i]
    (c * z - star z) / (z + (1.5 : Complex64)) + -(RCOps.make s 0 * z)

/-- The real constructors under `make`, and the modulus. -/
def rops {n : Nat} (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  x.map fun z => RCOps.make
    (ROps.max (ROps.min (RCOps.re z * s + 2.0) (ROps.sin (RCOps.im z) - ROps.cos (RCOps.re z) / 2.0))
      (-(ROps.abs (RCOps.im z)) + ROps.sqrt (ROps.abs (RCOps.re z)) * ROps.exp (RCOps.im z / 4.0)))
    (RCOps.cabs z - ROps.log (RCOps.cabs z + 1.0))

/-- The same as a function of the index. -/
def ropsRef {n : Nat} (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => let z := x[i]
    RCOps.make
      (ROps.max (ROps.min (RCOps.re z * s + 2.0) (ROps.sin (RCOps.im z) - ROps.cos (RCOps.re z) / 2.0))
        (-(ROps.abs (RCOps.im z)) + ROps.sqrt (ROps.abs (RCOps.re z)) * ROps.exp (RCOps.im z / 4.0)))
      (RCOps.cabs z - ROps.log (RCOps.cabs z + 1.0))

/-- Real powers: the squared modulus and a fifth power. -/
def rpows {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  x.map fun z => RCOps.make (RCOps.re z ^ 2 + RCOps.im z ^ 2) (RCOps.re z ^ 5 - (RCOps.im z + 1.0) ^ 3)

/-- The same as a function of the index. -/
def rpowsRef {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => let z := x[i]
    RCOps.make (RCOps.re z ^ 2 + RCOps.im z ^ 2) (RCOps.re z ^ 5 - (RCOps.im z + 1.0) ^ 3)

/-- A zip with a captured complex scalar. -/
def czip {n : Nat} (c : Complex64) (x y : Complex64^[n]) : Complex64^[n] :=
  x.zipWith (fun u v => u * star v + c * (u - v) / v) y

/-- The same as a function of the index. -/
def czipRef {n : Nat} (c : Complex64) (x y : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => x[i] * star y[i] + c * (x[i] - y[i]) / y[i]

/-- The parts exchanged: each part of the result is the other part of the entry it is stored over. -/
def swap64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => RCOps.make (RCOps.im z) (RCOps.re z)

/-- The same as a function of the index. -/
def swap64Ref {n : Nat} (x : Complex64^[n]) : Complex64^[n] := Tensor.ofFn fun i => RCOps.make (RCOps.im x[i]) (RCOps.re x[i])

/-- The modulus and the real part: the second part loads what the first one is stored over. -/
def modRe64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => RCOps.make (RCOps.cabs z) (RCOps.re z)

/-- The same as a function of the index. -/
def modRe64Ref {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => RCOps.make (RCOps.cabs x[i]) (RCOps.re x[i])

/-! ### `Complex32` -/

/-- The parts exchanged at `Complex32`. -/
def swap32 {n : Nat} (x : Complex32^[n]) : Complex32^[n] := x.map fun z => RCOps.make (RCOps.im z) (RCOps.re z)

/-- The same as a function of the index. -/
def swap32Ref {n : Nat} (x : Complex32^[n]) : Complex32^[n] := Tensor.ofFn fun i => RCOps.make (RCOps.im x[i]) (RCOps.re x[i])

/-- The modulus and a quotient at `Complex32`. -/
def ops32 {n : Nat} (c : Complex32) (x : Complex32^[n]) : Complex32^[n] :=
  x.map fun z => RCOps.make (RCOps.cabs z) (RCOps.im z) / (c * z + 1)

/-- The same as a function of the index. -/
def ops32Ref {n : Nat} (c : Complex32) (x : Complex32^[n]) : Complex32^[n] :=
  Tensor.ofFn fun i => RCOps.make (RCOps.cabs x[i]) (RCOps.im x[i]) / (c * x[i] + 1)

/-- A zip at `Complex32`. -/
def czip32 {n : Nat} (x y : Complex32^[n]) : Complex32^[n] := x.zipWith (fun u v => u * v - star u) y

/-- The same as a function of the index. -/
def czip32Ref {n : Nat} (x y : Complex32^[n]) : Complex32^[n] := Tensor.ofFn fun i => x[i] * y[i] - star x[i]

/-! ### `maxEntry`, `minEntry` -/

/-- A real entry: `NaN`s of distinct payloads, signed zeros and infinities among ordinary values. -/
def realVal (j : Nat) : Float :=
  match j % 97 with
  | 0 => Float.ofBits 0x7ff8000000000001
  | 50 => Float.ofBits 0xfff8000000000123
  | 1 => -0.0
  | 2 => 0.0
  | 3 => 1.0 / 0.0
  | _ => val64 j

/-- Real data. -/
def real64 (n seed : Nat) : Float^[n + 1] := Tensor.ofFn fun i => realVal (i.val + seed)

/-- The left fold of the maximum, by the raw bits. -/
def foldMax64 {n : Nat} (x : Float^[n + 1]) : Float := Fin.foldl n (fun a i => ROps.max a x[i.succ]) x[0]

/-- The left fold of the minimum (as `minEntry`: the maximum of the negated entries, negated). -/
def foldMin64 {n : Nat} (x : Float^[n + 1]) : Float := -(Fin.foldl n (fun a i => ROps.max a (-x[i.succ])) (-x[0]))

/-- The `Float32` data. -/
def real32 (n seed : Nat) : Float32^[n + 1] := Tensor.ofFn fun i => (realVal (i.val + seed)).toFloat32

/-- The left fold of the maximum at `Float32`. -/
def foldMax32 {n : Nat} (x : Float32^[n + 1]) : Float32 := Fin.foldl n (fun a i => ROps.max a x[i.succ]) x[0]

/-! ### The checks -/

/-- The sum of the squared moduli. -/
def normSq {n : Nat} (x : Complex64^[n]) : Float := x.mapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

/-- The same by the fold. -/
def normSqRef {n : Nat} (x : Complex64^[n]) : Float :=
  Fin.foldl n (fun s i => s + (RCOps.re x[i] * RCOps.re x[i] + RCOps.im x[i] * RCOps.im x[i])) 0

/-- The greatest modulus. -/
def maxAbs {n : Nat} (x : Complex64^[n + 1]) : Float := x.mapMax fun z => RCOps.cabs z

/-- The same by the fold. -/
def maxAbsRef {n : Nat} (x : Complex64^[n + 1]) : Float :=
  Fin.foldl n (fun m i => ROps.max m (RCOps.cabs x[i.succ])) (RCOps.cabs x[(0 : Fin (n + 1))])

/-- Equal bits, or both `NaN`. -/
def sameReal (a b : Float) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

/-- Complex data without infinities and `NaN`s, so that the reductions are numbers. -/
def finite64 (n : Nat) : Complex64^[n] :=
  Tensor.ofFn fun i => ⟨val64 (7 + i.val % 16), val64 (7 + (5 * i.val) % 16)⟩

/-- The checks of the complex maps at one size. -/
def checkAt (n : Nat) : Bool :=
  let x := data64 n 1
  let y := data64 n 5
  let c : Complex64 := ⟨0.75, -1.25⟩
  same64 (cops c 0.5 x) (copsRef c 0.5 x) && same64 (rops 1.5 x) (ropsRef 1.5 x) &&
    same64 (czip c x y) (czipRef c x y) && same64 (rpows x) (rpowsRef x) &&
    same64 (swap64 x) (swap64Ref x) && same64 (modRe64 x) (modRe64Ref x) &&
    same32 (swap32 (data32 n 1)) (swap32Ref (data32 n 1)) &&
    sameReal (normSq x) (normSqRef x) && sameReal (maxAbs (data64 (n + 1) 1)) (maxAbsRef (data64 (n + 1) 1)) &&
    sameReal (normSq (finite64 n)) (normSqRef (finite64 n)) &&
    sameReal (maxAbs (finite64 (n + 1))) (maxAbsRef (finite64 (n + 1))) &&
    same32 (ops32 ⟨0.75, -1.25⟩ (data32 n 1)) (ops32Ref ⟨0.75, -1.25⟩ (data32 n 1)) &&
    same32 (czip32 (data32 n 1) (data32 n 5)) (czip32Ref (data32 n 1) (data32 n 5))

/-- The checks of the folds of the maximum at one size, by the bits. -/
def checkMaxAt (n : Nat) : Bool :=
  [0, 3, 51].all fun seed =>
    let x := real64 n seed
    (x.maxEntry).toBits == (foldMax64 x).toBits && (x.minEntry).toBits == (foldMin64 x).toBits &&
      (real32 n seed).maxEntry.toBits == (foldMax32 (real32 n seed)).toBits

-- below the floor, under the interpreter
#guard [0, 1, 3, 100, 399].all checkAt
#guard [0, 1, 30, 200].all checkMaxAt

/-- The checks in the compiled program, below and above the floor. -/
public def run : IO Unit := do
  let counts : IO Nat := return (← KernelLang.Host.Jit.count 0).toNat + (← KernelLang.Host.Jit.count 1).toNat
  let base ← counts
  unless [0, 1, 3, 100, 399, 400, 999, 1000, 5000, 100003].all checkAt do
    throw (IO.userError "ComplexMapCompile: a compiled complex map differs from the Lean function")
  unless [0, 1, 30, 127, 128, 399, 400, 1000, 100003].all checkMaxAt do
    throw (IO.userError "ComplexMapCompile: a fold of the maximum differs from the left fold")
  let k := (← counts) - base
  IO.println s!"complex maps: the launches have the bits of the Lean functions, {k} kernels by the JIT"
  -- eleven call sites; `maxEntry` and `minEntry` are compiled with NumLean; `NUMLEAN_JIT=off` runs the loops
  unless k == 11 || (← IO.getEnv "NUMLEAN_JIT") == some "off" do
    throw (IO.userError s!"ComplexMapCompile: {k} kernels launched by the JIT, expected 11")

/-! ### Code generic in the complex scalar

It needs the storage of the pairs and the arithmetic of the parts besides the model (`Kernel/Model.lean`); a caller at `Complex64`
gives nothing. -/

section Generic

open NumLean.KernelLang

set_option linter.numlean.jitSites false

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks] [PairStorage R K Rs Ks] [ComplexPairMapArith R K]

/-- A map of complex scalars of a model. -/
def squares {n : Nat} (x : K^[n]) : K^[n] := x.map fun z => z * z

/-- A sum over them. -/
def sumRe {n : Nat} (x : K^[n]) : R := x.mapSum fun z => RCOps.re z

example {n : Nat} (x : Complex64^[n]) : Complex64^[n] := squares x
example {n : Nat} (x : Complex64^[n]) : Float := sumRe x

end Generic

end NumLean.Tests.ComplexMapCompile
