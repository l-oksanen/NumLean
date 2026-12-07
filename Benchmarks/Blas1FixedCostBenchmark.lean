/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Fixed cost of the BLAS-1 tensor operations, and the L-BFGS pattern

**(a) The four operations.** `x + y`, `a • x`, `Axpy.axpy a x y` and `inner Float x y` at
`Float^[n]` for run-time `n ∈ {2, 16, 4096, 10^6}` and at the literal type `Float^[2]`, each paired
with a hand-written reference that does the same arithmetic in the same order on the same data: a
tail-recursive `USize` loop over `Tensor.uget`/`Tensor.uset` with the upper bound as a parameter.
The reference measures the loop alone, so `operation - reference` is the per-call setup.

**(b) The L-BFGS pattern.** `lbfgsDirection` (the two-loop recursion of
`SciLean/Optimization/Internal/Impl/LBFGS.lean`, copied here) generic in the point type `X`, run at
`X = Float^[2]` with a ring of stored pairs, against the same recursion written with hand-written
flat loops on the `Float^[2]` data.

**Harness.** As in `TensorOpsBenchmark`: inputs are built outside the timed region; the output of
one repetition is the input of the next, so updates are in place; scalar constants come from
`runtimeOne` (a value the compiler cannot see); `reps` is chosen so that a trial takes at least
10 ms. As in `ForAllBenchmark.timePair`, the operation and its reference alternate run by run (the
P-core clock moves between 1.6 and 3.6 GHz within one execution, so two rows timed one after the
other differ by up to 1.7 on identical code); the best trial of each is reported.

Run pinned to an idle odd P-core thread at low load:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/blas1FixedCostBenchmark`.
-/

open NumLean

namespace Benchmarks.Blas1FixedCostBenchmark

/-! ### Harness -/

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

/-- A float equal to `1` that the compiler cannot see. -/
def runtimeOne : IO Float := do
  let t ← IO.monoNanosNow
  return t.toUInt64.toFloat * 0.0 + 1.0

/-- `x` with `d` decimals. -/
def fixed (d : Nat) (x : Float) : String :=
  let scale := (10 ^ d : Nat).toFloat
  let t := (x.abs * scale).round.toUInt64.toNat
  let digits := toString (t % 10 ^ d)
  (if x < 0.0 then "-" else "") ++ s!"{t / 10 ^ d}." ++ "".pushn '0' (d - digits.length) ++ digits

/-- Number of timed runs of each of the two bodies. -/
def runs : Nat := 15

/-- A trial must take at least this long (ns). -/
def minTrialNs : Nat := 10000000

/-- `reps` repetitions of `step`, threaded; the elapsed nanoseconds. -/
@[inline] def block {α : Type} (reps : Nat) (s : α) (step : α → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut s := s
  for _ in [0:reps] do
    s := step s
  let t1 ← IO.monoNanosNow
  return (s, t1 - t0)

/-- `reps` such that `reps` repetitions of `step` take at least `minTrialNs`; also returns the
state after the calibration and the number of repetitions it took. -/
@[inline] def calibrate {α : Type} (s : α) (step : α → α) : IO (α × Nat × Nat) := do
  let mut s := s
  let mut reps := 1
  let mut steps := 0
  let mut done := false
  while !done do
    let (s', ns) ← block reps s step
    s := s'
    steps := steps + reps
    if ns ≥ minTrialNs then
      done := true
    else
      reps := reps * (if ns * 8 < minTrialNs then 8 else 2)
  return (s, reps, steps)

/-- Times `op` and `ref` (each `runs` runs of `reps` repetitions on its own state, the output of a
repetition being the input of the next), alternating run by run with the order swapped every other
run; prints the best and the median trial in ns per repetition of each, the setup `op - ref`, the
ratio `op / ref` and the two checksums. `initOp` and `initRef` hold equal data and are used
linearly; both bodies make the same number of repetitions in all, so the checksums agree when the
reference does the arithmetic of the operation. -/
@[inline] def timePair {α : Type} (name : String) (n : String) (initOp initRef : α)
    (op ref : α → α) (check : α → Float) : IO Unit := do
  let (sOp0, reps, steps) ← calibrate initOp op
  let (sRef0, _) ← block steps initRef ref
  let mut sOp := sOp0
  let mut sRef := sRef0
  let mut opNs : Array Nat := #[]
  let mut refNs : Array Nat := #[]
  for run in [0:runs] do
    if run % 2 == 0 then
      let (a, tOp) ← block reps sOp op
      let (b, tRef) ← block reps sRef ref
      sOp := a; sRef := b
      opNs := opNs.push tOp; refNs := refNs.push tRef
    else
      let (b, tRef) ← block reps sRef ref
      let (a, tOp) ← block reps sOp op
      sOp := a; sRef := b
      opNs := opNs.push tOp; refNs := refNs.push tRef
  let per (xs : Array Nat) (k : Nat) : Float :=
    Float.ofNat (xs.qsort (· < ·))[k]! / Float.ofNat reps
  let bestOp := per opNs 0
  let bestRef := per refNs 0
  let medOp := per opNs (runs / 2)
  let medRef := per refNs (runs / 2)
  IO.println s!"{padRight 12 n}{padRight 26 name}{padRight 9 (toString reps)}{padRight 14 (fixed 1 bestOp)}{padRight 14 (fixed 1 bestRef)}{padRight 14 (fixed 1 (bestOp - bestRef))}{padRight 9 (fixed 2 (bestOp / bestRef))}{padRight 14 (fixed 1 medOp)}{padRight 14 (fixed 1 medRef)}{padRight 18 (toString (check sOp))}{check sRef}"

def printHeader : IO Unit :=
  IO.println s!"{padRight 12 "n"}{padRight 26 "operation"}{padRight 9 "reps"}{padRight 14 "op ns"}{padRight 14 "ref ns"}{padRight 14 "setup ns"}{padRight 9 "ratio"}{padRight 14 "op med ns"}{padRight 14 "ref med ns"}{padRight 18 "checksum op"}checksum ref"

/-! ### Data -/

/-- Cheap element values in `[-1, 1)`, `s` is a run-time scale. -/
def value (i : Nat) (s : Float) : Float :=
  (((i * 17 + 13) % 1024).toUInt64.toFloat / 512.0 - 1.0) * s

def mkFloat (n : Nat) (s : Float) : Float^[n] :=
  Tensor.ofFn fun i : Fin n => value i.val s

/-- The sum of the elements, the checksum of a tensor. -/
def sumFloat {n : Nat} (x : Float^[n]) : Float := Id.run do
  let mut s := 0.0
  for h : i in [0:n] do
    s := s + x[(⟨i, h.upper⟩ : Fin n)]
  return s

/-! ### Reference loops

Tail-recursive over a `USize` index with the upper bound as a parameter, reading and writing
the storage with `Tensor.uget`/`Tensor.uset`; the arithmetic and its order are those of the
operations (`tensorAxpy`, `tensorScal`, `tensorDot`: `y[i] + a * x[i]`, `a * x[i]`,
`acc + star x[i] * y[i]` from `acc = 0`, left to right). -/

/-- `z[i] := z[i] + a * y[i]` for `i < stop` (`x + y` is `tensorAxpy 1 y x`). -/
partial def refAxpyLoop {n : Nat} (a : Float) (x : Float^[n]) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : Float^[n]) : Float^[n] :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    refAxpyLoop a x stop hs (i + 1) (z.uset i (z.uget i hi + a * x.uget i hi) hi)
  else z

/-- `z[i] := a * z[i]` for `i < stop`. -/
partial def refScalLoop {n : Nat} (a : Float) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : Float^[n]) : Float^[n] :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    refScalLoop a stop hs (i + 1) (z.uset i (a * z.uget i hi) hi)
  else z

/-- `acc + x[i] * y[i] + …` for `i < stop`, left to right. -/
partial def refDotLoop {n : Nat} (x y : Float^[n]) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (acc : Float) : Float :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    refDotLoop x y stop hs (i + 1) (acc + x.uget i hi * y.uget i hi)
  else acc

/-- The `USize` bound `n` and its proof; the sizes of the benchmark are far below `2^64`. -/
def bound (n : Nat) : { stop : USize // stop.toNat ≤ n } :=
  ⟨n.toUSize, by
    simp only [Nat.toUSize]
    exact Nat.mod_le _ _⟩

@[inline] def refAxpy {n : Nat} (a : Float) (x z : Float^[n]) : Float^[n] :=
  let b := bound n
  refAxpyLoop a x b.1 b.2 0 z

@[inline] def refScal {n : Nat} (a : Float) (z : Float^[n]) : Float^[n] :=
  let b := bound n
  refScalLoop a b.1 b.2 0 z

@[inline] def refDot {n : Nat} (x y : Float^[n]) : Float :=
  let b := bound n
  refDotLoop x y b.1 b.2 0 0.0

/-! ### (a) The four operations

Each operation is a `@[noinline]` function of its own, once for a run-time `n` and once at the
literal type `Float^[2]`, so that the generated C of a call, as a user writes it, can be read
function by function (`addOp`, `smulOp`, `axpyOp`, `innerOp`, `addOp2`, …). -/

@[noinline] def addOp {n : Nat} (y z : Float^[n]) : Float^[n] := z + y
@[noinline] def smulOp {n : Nat} (a : Float) (z : Float^[n]) : Float^[n] := a • z
@[noinline] def axpyOp {n : Nat} (a : Float) (x z : Float^[n]) : Float^[n] := Axpy.axpy a x z
@[noinline] def innerOp {n : Nat} (x y : Float^[n]) : Float := inner Float x y

@[noinline] def addOp2 (y z : Float^[2]) : Float^[2] := z + y
@[noinline] def smulOp2 (a : Float) (z : Float^[2]) : Float^[2] := a • z
@[noinline] def axpyOp2 (a : Float) (x z : Float^[2]) : Float^[2] := Axpy.axpy a x z
@[noinline] def innerOp2 (x y : Float^[2]) : Float := inner Float x y

/-- The four pairs at `Float^[n]`, with the given operations. `one` is `1` at run time; the scale
factors are close to `1` so that the threaded results stay finite and normal. -/
@[inline] def benchOps (n : Nat) (label : String) (one : Float)
    (add : Float^[n] → Float^[n] → Float^[n]) (smul : Float → Float^[n] → Float^[n])
    (axpy : Float → Float^[n] → Float^[n] → Float^[n])
    (dot : Float^[n] → Float^[n] → Float) : IO Unit := do
  let a := one - 1e-9 * one
  let eps := 1e-9 * one
  let x := mkFloat n one
  let y := mkFloat n (2.0 * one)
  timePair "x + y" label (mkFloat n one) (mkFloat n one)
    (fun z => add y z) (fun z => refAxpy one y z) sumFloat
  timePair "a • x" label (mkFloat n one) (mkFloat n one)
    (fun z => smul a z) (fun z => refScal a z) sumFloat
  timePair "Axpy.axpy a x y" label (mkFloat n (2.0 * one)) (mkFloat n (2.0 * one))
    (fun z => axpy eps x z) (fun z => refAxpy eps x z) sumFloat
  timePair "inner Float x y" label 0.0 0.0
    (fun t => t * 0.0 + dot x y + one) (fun t => t * 0.0 + refDot x y + one) id

/-- Run-time `n`. -/
def benchRuntime (n : Nat) (one : Float) : IO Unit :=
  benchOps n s!"{n}" one addOp smulOp axpyOp innerOp

/-- The literal type `Float^[2]`. -/
def benchLiteral2 (one : Float) : IO Unit :=
  benchOps 2 "Float^[2]" one addOp2 smulOp2 axpyOp2 innerOp2

/-! ### (b) The L-BFGS pattern -/

/-- The history of L-BFGS with at most `memory` pairs: rings `S`, `Y`, `ρ`, as in SciLean
(`SciLean.Impl.Optim.LBFGSMem`). -/
structure LBFGSMem (R : Type) (X : Type) (memory : Nat) where
  S : Array X
  Y : Array X
  ρ : Array R
  head : Nat
  count : Nat
  γ : R

section Generic

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]

/-- The two-loop recursion (Nocedal–Wright Algorithm 7.4), `SciLean.Impl.Optim.lbfgsDirection`
verbatim. -/
def lbfgsDirection {memory : Nat} (m : LBFGSMem R X memory) (g : X) : X :=
  if 0 < memory then
    let p : X × Array R := Id.run do
      let mut q := g
      let mut αs : Array R := Array.mkEmpty m.count
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - 1 - k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]? with
        | some s, some y, some ρ =>
          let a : R := ρ * Inner.inner R s q
          αs := αs.push a
          q := Axpy.axpy (-a) y q
        | _, _, _ => pure ()
      return (q, αs)
    let r : X := Id.run do
      let mut r : X := m.γ • p.1
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - m.count + k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]?, p.2[m.count - 1 - k]? with
        | some s, some y, some ρ, some a =>
          let b : R := ρ * Inner.inner R y r
          r := Axpy.axpy (a - b) s r
        | _, _, _, _ => pure ()
      return r
    Neg.neg r
  else
    Neg.neg g

end Generic

/-- The same recursion on `Float^[2]` written with flat loops: `Tensor.uget`/`Tensor.uset` and
scalar arithmetic in the order of the operations (`ρ * ⟪s, q⟫` with `⟪s, q⟫ = 0 + s₀ q₀ + s₁ q₁`,
`q ← q + (-a) y`, `r ← γ r`, `r ← r + (a - b) s`, `d = -r`). The loops are those of the reference
rows of (a): `refDot`, `refAxpy`, `refScal`, and the negation as `refScal (-1)`. -/
def lbfgsDirectionFlat {memory : Nat} (m : LBFGSMem Float (Float^[2]) memory) (g : Float^[2]) :
    Float^[2] :=
  if 0 < memory then
    let p : Float^[2] × Array Float := Id.run do
      let mut q := g
      let mut αs : Array Float := Array.mkEmpty m.count
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - 1 - k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]? with
        | some s, some y, some ρ =>
          let a : Float := ρ * refDot s q
          αs := αs.push a
          q := refAxpy (-a) y q
        | _, _, _ => pure ()
      return (q, αs)
    let r : Float^[2] := Id.run do
      let mut r : Float^[2] := refScal m.γ p.1
      for_all_fast k in 0...m.count do
        let j := (m.head + memory - m.count + k) % memory
        match m.S[j]?, m.Y[j]?, m.ρ[j]?, p.2[m.count - 1 - k]? with
        | some s, some y, some ρ, some a =>
          let b : Float := ρ * refDot y r
          r := refAxpy (a - b) s r
        | _, _, _, _ => pure ()
      return r
    refScal (-1.0) r
  else
    refScal (-1.0) g

/-- A full ring of `memory` pairs (`head = 0`) with `⟪s, y⟫ > 0`; all values scale with the
run-time `one`. -/
def mkMem (memory : Nat) (one : Float) : LBFGSMem Float (Float^[2]) memory :=
  let c (i : Nat) : Float := (0.5 + 0.01 * i.toUInt64.toFloat) * one
  let s (i : Nat) : Float^[2] := Tensor.ofFn fun k : Fin 2 => value k.val one * c i
  let y (i : Nat) : Float^[2] :=
    Tensor.ofFn fun k : Fin 2 => 0.5 * value k.val one * c i + 0.01 * value (k.val + i + 3) one
  { S := Array.ofFn (n := memory) fun i => s i.val
    Y := Array.ofFn (n := memory) fun i => y i.val
    ρ := Array.ofFn (n := memory) fun i => 1.0 / Inner.inner Float (s i.val) (y i.val)
    head := 0, count := memory, γ := 0.5 * one }

/-- The first component: consumes a direction without a pass over it. -/
def first (d : Float^[2]) : Float := d[(0 : Fin 2)]

/-- Times `lbfgsDirection` (generic, at `Float^[2]`) against `lbfgsDirectionFlat` on the same
history and gradient. The gradient is shared with the closure, as the descent state shares it with
the direction: the first update of each direction copies it, the others work in place. The state
threaded from one repetition to the next is a float. -/
def benchLbfgs (memory : Nat) (one : Float) : IO Unit := do
  let m := mkMem memory one
  let g := mkFloat 2 one
  timePair s!"lbfgsDirection m={memory}" "Float^[2]" 0.0 0.0
    (fun t => t * 0.0 + first (lbfgsDirection m g) + one)
    (fun t => t * 0.0 + first (lbfgsDirectionFlat m g) + one) id

end Benchmarks.Blas1FixedCostBenchmark

open Benchmarks.Blas1FixedCostBenchmark in
def main : IO Unit := do
  let one ← runtimeOne
  IO.println "BLAS-1 fixed cost: operation vs hand-written USize loop (ns per call, best trial)"
  printHeader
  let sizes ← pure ([2, 16, 4096, 1000000] : List Nat)
  for n in sizes.map (· + (one - 1.0).toUInt64.toNat) do
    benchRuntime n one
  benchLiteral2 one
  IO.println ""
  IO.println "L-BFGS two-loop recursion at Float^[2] (ns per direction, best trial)"
  printHeader
  for memory in [5, 10] do
    benchLbfgs (memory + (one - 1.0).toUInt64.toNat) one
