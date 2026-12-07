/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Double-double benchmark

`DoubleDouble.add`, `DoubleDouble.mulF` and `DoubleDouble.mul` for `DoubleDouble Float`
(`NumLean/Scalar/DoubleDouble.lean`), generic in `[ROps F] [IEEEBinary F]` and `@[inline]`, here
specialised at `Float`. Packed storage only: the `hi` and `lo` parts live in two `FloatArray`s,
the `Float` operand of `mulF` in a `FloatArray`, and the results are written to two `FloatArray`s;
no `DoubleDouble` value is stored. As in `FmaBenchmark`, each row times a baseline and a candidate
alternately, run by run (`timePair`), because the clock of a laptop core moves 1.6–3.6 GHz within one
execution. The element loops are tail recursive with the floats as parameters (no `for` over a
`MProd` state), so the pair `hi, lo` is not allocated; the generated C is checked for that.

Rows (per element):

* `add`, `mulF`, `mul` against one plain `+` / `*` of the high parts (written once).
* each of them, the library function against a hand-inlined copy of the same algorithm on `Float`
  (does the generic code lose to the inlined copy?).
* chains (latency): `acc = acc + x[i]` against the double-double accumulation, and the same for
  `acc * y[i]` with `mulF` and `mul`.

Data: `n` well-scaled normalized pairs, `|hi| ∈ [1/2, 3/2)` with random sign, `|lo| ≤ 2^-54 |hi|`;
no overflow, no subnormals. Chain operands are within `2^-10` of `1`.

Run with `lake exe doubleDoubleBenchmark [n] [runs] [order]`; `order` (0 or 1) selects which side
runs first in the first run. `Benchmarks/doubleDoubleBenchmark.sh` runs it pinned and gated.
-/

open NumLean

namespace Benchmarks.DoubleDoubleBenchmark

@[inline] def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- Pairs `(hi, lo)`, normalized, from the generator state; `hi` is `±[1/2, 3/2)` (or `1 + δ` with
`|δ| ≤ 2^-11` when `near1`), `|lo| ≤ 2^-54 |hi|`. -/
def makePairs (n : Nat) (seed : UInt64) (near1 : Bool) : FloatArray × FloatArray := Id.run do
  let mut s : UInt64 := seed
  let mut his : FloatArray := FloatArray.emptyWithCapacity n
  let mut los : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    s := nextRand s
    let u := s.toFloat / 18446744073709551616.0
    s := nextRand s
    let v := s.toFloat / 18446744073709551616.0
    s := nextRand s
    let w := s.toFloat / 18446744073709551616.0
    let h := if near1 then 1.0 + (u - 0.5) * 0.0009765625
      else (if v < 0.5 then -1.0 else 1.0) * (u + 0.5)
    let x := DoubleDouble.normalize (F := Float) ⟨h, (w - 0.5) * 1.1102230246251565e-16 * h⟩
    his := his.push x.hi
    los := los.push x.lo
  return (his, los)

/-- Floats in `[1/2, 3/2)`. -/
def makeFloats (n : Nat) (seed : UInt64) : FloatArray := Id.run do
  let mut s : UInt64 := seed
  let mut xs : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    s := nextRand s
    xs := xs.push (s.toFloat / 18446744073709551616.0 + 0.5)
  return xs

def zerosF64 (n : Nat) : FloatArray := Id.run do
  let mut xs : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    xs := xs.push 0.0
  return xs

@[inline] def getF64 (xs : FloatArray) (i : Nat) : Float := xs.get! i

/-! ## Element loops: tail recursive, floats as parameters, specialised at the call sites -/

/-- `out[i] = f a[i] b[i]`. -/
@[specialize] def map2to1 (f : Float → Float → Float) (ga gb : Nat → Float) (n i : Nat)
    (out : FloatArray) : FloatArray :=
  if i < n then map2to1 f ga gb n (i + 1) (out.set! i (f (ga i) (gb i))) else out
termination_by n - i

/-- `(out1[i], out2[i]) = f a[i] b[i] c[i]`. -/
@[specialize] def map3to2 (f : Float → Float → Float → Float × Float) (ga gb gc : Nat → Float)
    (n i : Nat) (out1 out2 : FloatArray) : FloatArray × FloatArray :=
  if i < n then
    let r := f (ga i) (gb i) (gc i)
    map3to2 f ga gb gc n (i + 1) (out1.set! i r.1) (out2.set! i r.2)
  else (out1, out2)
termination_by n - i

/-- `(out1[i], out2[i]) = f a[i] b[i] c[i] d[i]`. -/
@[specialize] def map4to2 (f : Float → Float → Float → Float → Float × Float)
    (ga gb gc gd : Nat → Float) (n i : Nat) (out1 out2 : FloatArray) : FloatArray × FloatArray :=
  if i < n then
    let r := f (ga i) (gb i) (gc i) (gd i)
    map4to2 f ga gb gc gd n (i + 1) (out1.set! i r.1) (out2.set! i r.2)
  else (out1, out2)
termination_by n - i

/-- `acc = f acc a[i]`. -/
@[specialize] def chain1 (f : Float → Float → Float) (ga : Nat → Float) (n i : Nat) (acc : Float) :
    Float :=
  if i < n then chain1 f ga n (i + 1) (f acc (ga i)) else acc
termination_by n - i

/-- `(ah, al) = f ah al a[i] b[i]`. -/
@[specialize] def chain2 (f : Float → Float → Float → Float → Float × Float) (ga gb : Nat → Float)
    (n i : Nat) (ah al : Float) : Float × Float :=
  if i < n then
    let r := f ah al (ga i) (gb i)
    chain2 f ga gb n (i + 1) r.1 r.2
  else (ah, al)
termination_by n - i

/-! ## The library operations, as functions of floats -/

@[inline] def addL (xh xl yh yl : Float) : Float × Float :=
  let r := DoubleDouble.add (⟨xh, xl⟩ : DoubleDouble Float) ⟨yh, yl⟩
  (r.hi, r.lo)

@[inline] def mulFL (xh xl y : Float) : Float × Float :=
  let r := DoubleDouble.mulF (⟨xh, xl⟩ : DoubleDouble Float) y
  (r.hi, r.lo)

@[inline] def mulL (xh xl yh yl : Float) : Float × Float :=
  let r := DoubleDouble.mul (⟨xh, xl⟩ : DoubleDouble Float) ⟨yh, yl⟩
  (r.hi, r.lo)

/-! ## Hand-inlined copies of the algorithms on `Float` -/

@[inline] def twoSumI (a b : Float) : Float × Float :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

@[inline] def fastTwoSumI (a b : Float) : Float × Float :=
  let s := a + b
  let z := s - a
  (s, b - z)

@[inline] def twoProdI (a b : Float) : Float × Float :=
  let p := a * b
  (p, Float.fma a b (-p))

/-- JMP 2017 Algorithm 6 (`AccurateDWPlusDW`). -/
@[inline] def addI (xh xl yh yl : Float) : Float × Float :=
  let s := twoSumI xh yh
  let t := twoSumI xl yl
  let c := s.2 + t.1
  let v := fastTwoSumI s.1 c
  let w := t.2 + v.2
  fastTwoSumI v.1 w

/-- JMP 2017 Algorithm 9 (`DWTimesFP3`). -/
@[inline] def mulFI (xh xl y : Float) : Float × Float :=
  let p := twoProdI xh y
  let cl3 := Float.fma xl y p.2
  fastTwoSumI p.1 cl3

/-- JMP 2017 Algorithm 12 (`DWTimesDW3`). -/
@[inline] def mulI (xh xl yh yl : Float) : Float × Float :=
  let p := twoProdI xh yh
  let tl0 := xl * yl
  let tl1 := Float.fma xh yl tl0
  let cl2 := Float.fma xl yh tl1
  let cl3 := p.2 + cl2
  fastTwoSumI p.1 cl3

/-! ## Timing -/

def median (a : Array Nat) : Nat :=
  let s := a.qsort (· < ·)
  s[s.size / 2]!

def minimum (a : Array Nat) : Nat := a.foldl min (a.getD 0 0)

/-- Time `base` and `new` alternately, run by run (the first run starts with `base` iff
`order = 0`), and print the minimum and the median over the runs in ns/element and the ratio
`new / base` of the medians and of the minima. Each side returns a checksum, printed so that
nothing is dead code. -/
def timePair (name : String) (n runs order : Nat) (base new : Nat → IO Float) : IO Unit := do
  let mut guardBase ← base 0
  let mut guardNew ← new 0
  let mut nsBase : Array Nat := #[]
  let mut nsNew : Array Nat := #[]
  for run in [0:runs] do
    if (run + order) % 2 == 0 then
      let t0 ← IO.monoNanosNow
      guardBase ← base (run + 1)
      let t1 ← IO.monoNanosNow
      guardNew ← new (run + 1)
      let t2 ← IO.monoNanosNow
      nsBase := nsBase.push (t1 - t0)
      nsNew := nsNew.push (t2 - t1)
    else
      let t0 ← IO.monoNanosNow
      guardNew ← new (run + 1)
      let t1 ← IO.monoNanosNow
      guardBase ← base (run + 1)
      let t2 ← IO.monoNanosNow
      nsNew := nsNew.push (t1 - t0)
      nsBase := nsBase.push (t2 - t1)
  let per (ns : Nat) : Float := Float.ofNat ns / Float.ofNat n
  let ratio (a b : Nat) : Float := Float.ofNat a / Float.ofNat b
  IO.println s!"{name} | base min {per (minimum nsBase)} med {per (median nsBase)} | new min {per (minimum nsNew)} med {per (median nsNew)} | new/base min {ratio (minimum nsNew) (minimum nsBase)} med {ratio (median nsNew) (median nsBase)} | guards {guardBase} {guardNew}"

/-- Checksum of an output array: a few entries, perturbed by the run token. -/
def csF64 (xs : FloatArray) (t : Nat) : Float :=
  xs.get! 0 + xs.get! (xs.size / 2) + xs.get! (xs.size - 1) + t.toFloat * 1e-9
def cs2 (xs : FloatArray × FloatArray) (t : Nat) : Float := csF64 xs.1 t + csF64 xs.2 0

/-- All rows. -/
def runAll (xh xl yh yl ys ch cl : FloatArray) (runs order : Nat) : IO Unit := do
  let n := xh.size
  let z := zerosF64 n
  let gxh := getF64 xh
  let gxl := getF64 xl
  let gyh := getF64 yh
  let gyl := getF64 yl
  let gys := getF64 ys
  let gch := getF64 ch
  let gcl := getF64 cl
  IO.println s!"--- n = {n}, runs = {runs}, order = {order} (ns/element; base is the first side)"
  -- against one plain operation
  timePair "add   (xh+yh vs DoubleDouble.add)" n runs order
    (fun t => pure (csF64 (map2to1 (· + ·) gxh gyh n 0 z) t))
    (fun t => pure (cs2 (map4to2 addL gxh gxl gyh gyl n 0 z z) t))
  timePair "mulF  (xh*y vs DoubleDouble.mulF)" n runs order
    (fun t => pure (csF64 (map2to1 (· * ·) gxh gys n 0 z) t))
    (fun t => pure (cs2 (map3to2 mulFL gxh gxl gys n 0 z z) t))
  timePair "mul   (xh*yh vs DoubleDouble.mul)" n runs order
    (fun t => pure (csF64 (map2to1 (· * ·) gxh gyh n 0 z) t))
    (fun t => pure (cs2 (map4to2 mulL gxh gxl gyh gyl n 0 z z) t))
  -- library against the hand-inlined copy
  timePair "add   (inlined copy vs library)" n runs order
    (fun t => pure (cs2 (map4to2 addI gxh gxl gyh gyl n 0 z z) t))
    (fun t => pure (cs2 (map4to2 addL gxh gxl gyh gyl n 0 z z) t))
  timePair "mulF  (inlined copy vs library)" n runs order
    (fun t => pure (cs2 (map3to2 mulFI gxh gxl gys n 0 z z) t))
    (fun t => pure (cs2 (map3to2 mulFL gxh gxl gys n 0 z z) t))
  timePair "mul   (inlined copy vs library)" n runs order
    (fun t => pure (cs2 (map4to2 mulI gxh gxl gyh gyl n 0 z z) t))
    (fun t => pure (cs2 (map4to2 mulL gxh gxl gyh gyl n 0 z z) t))
  -- dependent chains (latency)
  timePair "add   chain (acc+xh vs acc.add x)" n runs order
    (fun t => pure (chain1 (· + ·) gxh n 0 0.0 + t.toFloat * 1e-9))
    (fun t => let r := chain2 addL gxh gxl n 0 0.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))
  timePair "mulF  chain (acc*c vs acc.mulF c)" n runs order
    (fun t => pure (chain1 (· * ·) gch n 0 1.0 + t.toFloat * 1e-9))
    (fun t => let r := chain2 (fun ah al c _ => mulFL ah al c) gch gcl n 0 1.0 0.0
      pure (r.1 + r.2 + t.toFloat * 1e-9))
  timePair "mul   chain (acc*ch vs acc.mul c)" n runs order
    (fun t => pure (chain1 (· * ·) gch n 0 1.0 + t.toFloat * 1e-9))
    (fun t => let r := chain2 mulL gch gcl n 0 1.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))
  timePair "add   chain (inlined copy vs library)" n runs order
    (fun t => let r := chain2 addI gxh gxl n 0 0.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))
    (fun t => let r := chain2 addL gxh gxl n 0 0.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))
  timePair "mulF  chain (inlined copy vs library)" n runs order
    (fun t => let r := chain2 (fun ah al c _ => mulFI ah al c) gch gcl n 0 1.0 0.0
      pure (r.1 + r.2 + t.toFloat * 1e-9))
    (fun t => let r := chain2 (fun ah al c _ => mulFL ah al c) gch gcl n 0 1.0 0.0
      pure (r.1 + r.2 + t.toFloat * 1e-9))
  timePair "mul   chain (inlined copy vs library)" n runs order
    (fun t => let r := chain2 mulI gch gcl n 0 1.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))
    (fun t => let r := chain2 mulL gch gcl n 0 1.0 0.0; pure (r.1 + r.2 + t.toFloat * 1e-9))

def run (args : List String) : IO Unit := do
  let n := (args.getD 0 "1000000").toNat!
  let runs := (args.getD 1 "16").toNat!
  let order := (args.getD 2 "0").toNat!
  IO.println "double-double benchmark: packed FloatArray hi/lo parts"
  let (xh, xl) := makePairs n 88172645463325252 false
  let (yh, yl) := makePairs n 1234567890123456789 false
  let ys := makeFloats n 4242424242424242
  let (ch, cl) := makePairs n 3141592653589793238 true
  runAll xh xl yh yl ys ch cl runs order

end Benchmarks.DoubleDoubleBenchmark

def main (args : List String) : IO Unit :=
  Benchmarks.DoubleDoubleBenchmark.run args
