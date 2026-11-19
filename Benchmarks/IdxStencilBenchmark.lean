import Benchmarks.SmallTensor.Common

/-!
Stencils in four indexing styles: the benchmark of Phase 3 of `ai/notes/int_index_plan.md`.

* 1D three-point stencil `y[i] = (x[i] - 2 * x[i + 1]) + x[i + 2]`, from `x : Float^[n + 2]` into
  `y : Float^[n]`, `n = 2^10, 2^14, 2^18, 2^24`;
* 2D five-point stencil, from `A : Float^[m + 2, n + 2]` into `B : Float^[m, n]`,
  `B[i, j] = ((((A[i, j+1] + A[i+2, j+1]) + A[i+1, j]) + A[i+1, j+2]) - 4 * A[i+1, j+1])`,
  `m = n = 32, 128, 512, 2048`.

* 1D reverse copy `y[i] = x[n - 1 - i]`, `x y : Float^[n]`, the same sizes as the 1D stencil, in three styles:
  `reverse1d_fin` (`x[i.rev]`), `reverse1d_int64` (`x[n.toInt64 - 1 - i]`) and `reverse1d_idx64` (`x[i.rev64]`).
  The reverse read of `Tests/IR/IdxIR.lean` (section `Reverse`); the reading of its numbers is the paragraph
  `Reverse access` of the phase record.

Every style has the same arithmetic in the same order, so the outputs agree bit for bit (the driver
checks it). Styles:

1. today's fastest NumLean indexing (the candidates below);
2. `int64`: raw `Int64` indices from the `Int64` loop (`Std.Rco Int64` of `IdxOf.rcoInt64`, the native step of
   Phase 3 s1), the bounds as hypotheses, in the `forwardInt64` form of `Tests/Index/RawIndex.lean`;
3. `idx64`: `for_all_fast (i : Idx64 0 n) in 0...n` (form 1; `n + 2 < 2 ^ 63` comes from a run-time `if` of the
   driver, outside the timed region);
4. `idx`: the `Int` loop with `i : Idx 0 n` (`for_all_fast h : j in (0 : Int)...n`, `let i : Idx 0 n := ⟨j, h.1, h.2⟩`).

Candidates for style 1 (`fin`, `nat`, `flat`):

* `fin`: `for_all_fast (i : Fin n) in 0...n` with `Fin` reads and writes;
* `nat`: the `Nat` loop `for_all_fast h : i in 0...n` with reads at `Fin` values built from `i` and the proof;
* `flat`: the `Nat` loop with the flat `USize` access `Tensor.uget`/`Tensor.uset` at `off.toUSize`
  (`NumLean/Tensor/Internal/Flat.lean`), the row-major offset computed in `Nat`.

**Style 1 is `fin`.** Timings of the candidates, ns per output point, `idxStencilBenchmark 7` pinned to core 11 with
load about 2.7 (ungated; the ties are within the noise of such a run):

| kernel | size | `fin` | `nat` | `flat` |
|---|---|---|---|---|
| 1D | 2^10 | 2.69 | 2.69 | 3.13 |
| 1D | 2^14 | 2.64 | 2.72 | 3.22 |
| 1D | 2^18 | 2.76 | 2.76 | 3.22 |
| 1D | 2^24 | 2.43 | 2.43 | 2.84 |
| 2D | 32 | 17.07 | 16.99 | 17.80 |
| 2D | 128 | 15.05 | 15.06 | 16.60 |
| 2D | 512 | 19.47 | 19.51 | 20.71 |
| 2D | 2048 | 18.34 | 18.35 | 19.07 |

`fin` and `nat` compile to the same loop (the `Fin` is erased) and tie; `flat` is 4 to 17 percent slower (the `Nat` to
`USize` conversion of the offset does not pay). `fin` is the one written in the usual `for_all (i : Fin n)` form, so it
is style 1. (An earlier version of the 2D candidates read through a local `fun`, which the compiler lifts to a lambda
called out of line five times per point; they were 40 to 45 percent slower than the raw `Int64` loop, which made
style 1 look worse than it is. The reads are `@[inline]` functions now.)

The output of every version is threaded through the repetitions (the state of the timing loop), so every
write is in place. Inputs are built outside the timed region. The time is the minimum over the trials of
`reps` repetitions, in ns per output point; `reps` is `max 1 (2^21 / points)`.

Run it pinned to an idle P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/idxStencilBenchmark [trials [seed]]`
(default: 7 trials, seed 1): a table of all six versions per size.

`idxStencilBenchmark --lines [trials [seed]]` is the machine-readable mode read by `scripts/c_baseline.sh`: it
times the styles 1 to 4 (the best of the candidates as style 1) and prints on stdout exactly the lines
`kernel n ns_per_op` (`kernel` is `stencil1d_<style>`, `stencil2d_<style>` or `reverse1d_<fin|int64|idx64>`, `n`
the size `n` or `m`, ns per output point) and nothing else there; the checksum of every output goes to stderr as `guard <kernel> <bits>`.
`Benchmarks/CBaseline/idx_stencil.c` has the same arguments and inputs and prints the same lines.
-/

open NumLean NumLean.Tensor Benchmarks.SmallTensor

namespace Benchmarks.IdxStencil

/-! ### Bounds -/

theorem off_lt {m n i j : Nat} (hi : i < m) (hj : j < n) : i * n + j < m * n := by
  have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
  have h2 : (i + 1) * n = i * n + n := Nat.succ_mul i n
  omega

theorem toUSize_toNat_lt {k N : Nat} (h : k < N) (hN : N < USize.size) : k.toUSize.toNat < N := by
  show (USize.ofNat k).toNat < N
  rw [USize.toNat_ofNat_of_lt' (by omega)]
  exact h

theorem mul_lt_usize {m n : Nat} (hA : (m + 2) * (n + 2) < USize.size) : m * n < USize.size :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_add_right m 2) (Nat.le_add_right n 2)) hA

/-! ### 1D kernels -/

namespace D1

def fin (n : Nat) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast (i : Fin n) in 0...n do
    y := setElem y i (x[(⟨i.val, by omega⟩ : Fin (n + 2))]
      - 2 * x[(⟨i.val + 1, by omega⟩ : Fin (n + 2))] + x[(⟨i.val + 2, by omega⟩ : Fin (n + 2))])
  return y

def nat (n : Nat) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast h : i in 0...n do
    have hi : i < n := h.2
    y := setElem y (⟨i, hi⟩ : Fin n) (x[(⟨i, by omega⟩ : Fin (n + 2))]
      - 2 * x[(⟨i + 1, by omega⟩ : Fin (n + 2))] + x[(⟨i + 2, by omega⟩ : Fin (n + 2))])
  return y

def flat (n : Nat) (hn : n + 2 < USize.size) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] :=
  Id.run do
    let mut y := y
    for_all_fast h : i in 0...n do
      have hi : i < n := h.2
      y := y.uset i.toUSize
        (x.uget i.toUSize (by simpa using toUSize_toNat_lt (by omega : i < n + 2) hn)
          - 2 * x.uget (i + 1).toUSize
            (by simpa using toUSize_toNat_lt (by omega : i + 1 < n + 2) hn)
          + x.uget (i + 2).toUSize (by simpa using toUSize_toNat_lt (by omega : i + 2 < n + 2) hn))
        (by simpa using toUSize_toNat_lt hi (by omega))
    return y

def int64 (n : Nat) (hn : n + 2 < 2 ^ 63) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] :=
  Id.run do
    let mut y := y
    for_all_fast h : i in IdxOf.rcoInt64 0 (n : Int) do
      have hb := IdxOf.Lemmas.mem_rcoInt64 (lo := 0) (hi := (n : Int)) (by omega) h
      have h0 : 0 ≤ i.toInt := hb.1
      have h1 : i.toInt < n := hb.2
      y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
    return y

def idx64 (n : Nat) (hn : n + 2 < 2 ^ 63) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] :=
  Id.run do
    let mut y := y
    for_all_fast (i : Idx64 0 n) in 0...n do
      y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
    return y

def idx (n : Nat) (x : Float^[n + 2]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast h : j in (0 : Int)...(n : Int) do
    let i : Idx 0 n := ⟨j, h.1, h.2⟩
    y := setElem y i (x[i] - 2 * x[i + 1] + x[i + 2])
  return y

end D1

/-! ### Reverse copy

`y[i] = x[n - 1 - i]`, from `x : Float^[n]` into `y : Float^[n]`: the reverse read of `Tests/IR/IdxIR.lean`,
section `Reverse`, in three styles. -/

namespace Rev

def fin (n : Nat) (x : Float^[n]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast (i : Fin n) in 0...n do
    y := setElem y i x[i.rev]
  return y

def int64 (n : Nat) (hn : n < 2 ^ 63) (x : Float^[n]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast h : i in IdxOf.rcoInt64 0 (n : Int) do
    have hb := IdxOf.Lemmas.mem_rcoInt64 (lo := 0) (hi := (n : Int)) (by omega) h
    have h0 : 0 ≤ i.toInt := hb.1
    have h1 : i.toInt < n := hb.2
    y := setElem y i x[n.toInt64 - 1 - i]
  return y

def idx64 (n : Nat) (hn : n < 2 ^ 63) (x : Float^[n]) (y : Float^[n]) : Float^[n] := Id.run do
  let mut y := y
  for_all_fast (i : Idx64 0 n) in 0...n do
    y := setElem y i x[i.rev64 (by omega)]
  return y

end Rev

/-! ### 2D kernels

The reads of the candidates of style 1 are `@[inline]` functions: a local `fun` for them is compiled to a lambda
that the loop calls out of line, five times per output point, which would charge style 1 for a call that styles
2 to 4 do not have. -/

namespace D2

/-- A read of `A` at `Fin` indices given by a `Nat` and its bound. -/
@[inline] def rdFin (m n : Nat) (A : Float^[m + 2, n + 2]) (a b : Nat) (ha : a < m + 2) (hb : b < n + 2) :
    Float :=
  A[((⟨a, ha⟩ : Fin (m + 2)), (⟨b, hb⟩ : Fin (n + 2)))]

/-- A flat read of `A` at the row-major offset `a * (n + 2) + b`, by a `USize` index. -/
@[inline] def rdFlat (m n : Nat) (hA : (m + 2) * (n + 2) < USize.size) (A : Float^[m + 2, n + 2])
    (a b : Nat) (ha : a < m + 2) (hb : b < n + 2) : Float :=
  A.uget (a * (n + 2) + b).toUSize (by simpa using toUSize_toNat_lt (off_lt ha hb) hA)

def fin (m n : Nat) (A : Float^[m + 2, n + 2]) (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast (i : Fin m) in 0...m do
    for_all_fast (j : Fin n) in 0...n do
      let rd := rdFin m n A
      B := setElem B (i, j)
        (rd i.val (j.val + 1) (by omega) (by omega) + rd (i.val + 2) (j.val + 1) (by omega) (by omega)
          + rd (i.val + 1) j.val (by omega) (by omega) + rd (i.val + 1) (j.val + 2) (by omega) (by omega)
          - 4 * rd (i.val + 1) (j.val + 1) (by omega) (by omega))
  return B

def nat (m n : Nat) (A : Float^[m + 2, n + 2]) (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast hi : i in 0...m do
    for_all_fast hj : j in 0...n do
      have hi' : i < m := hi.2
      have hj' : j < n := hj.2
      let rd := rdFin m n A
      B := setElem B ((⟨i, hi'⟩ : Fin m), (⟨j, hj'⟩ : Fin n))
        (rd i (j + 1) (by omega) (by omega) + rd (i + 2) (j + 1) (by omega) (by omega)
          + rd (i + 1) j (by omega) (by omega) + rd (i + 1) (j + 2) (by omega) (by omega)
          - 4 * rd (i + 1) (j + 1) (by omega) (by omega))
  return B

def flat (m n : Nat) (hA : (m + 2) * (n + 2) < USize.size) (A : Float^[m + 2, n + 2])
    (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast hi : i in 0...m do
    for_all_fast hj : j in 0...n do
      have hi' : i < m := hi.2
      have hj' : j < n := hj.2
      let rd := rdFlat m n hA A
      B := B.uset (i * n + j).toUSize
        (rd i (j + 1) (by omega) (by omega) + rd (i + 2) (j + 1) (by omega) (by omega)
          + rd (i + 1) j (by omega) (by omega) + rd (i + 1) (j + 2) (by omega) (by omega)
          - 4 * rd (i + 1) (j + 1) (by omega) (by omega))
        (by simpa using toUSize_toNat_lt (off_lt hi' hj') (mul_lt_usize hA))
  return B

def int64 (m n : Nat) (hm : m + 2 < 2 ^ 63) (hn : n + 2 < 2 ^ 63) (A : Float^[m + 2, n + 2])
    (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast hi : i in IdxOf.rcoInt64 0 (m : Int) do
    have hbi := IdxOf.Lemmas.mem_rcoInt64 (lo := 0) (hi := (m : Int)) (by omega) hi
    have hi0 : 0 ≤ i.toInt := hbi.1
    have hi1 : i.toInt < m := hbi.2
    for_all_fast hj : j in IdxOf.rcoInt64 0 (n : Int) do
      have hbj := IdxOf.Lemmas.mem_rcoInt64 (lo := 0) (hi := (n : Int)) (by omega) hj
      have hj0 : 0 ≤ j.toInt := hbj.1
      have hj1 : j.toInt < n := hbj.2
      B := setElem B (i, j)
        (A[i, j + 1] + A[i + 2, j + 1] + A[i + 1, j] + A[i + 1, j + 2] - 4 * A[i + 1, j + 1])
  return B

def idx64 (m n : Nat) (hm : m + 2 < 2 ^ 63) (hn : n + 2 < 2 ^ 63) (A : Float^[m + 2, n + 2])
    (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast (i : Idx64 0 m) in 0...m do
    for_all_fast (j : Idx64 0 n) in 0...n do
      B := setElem B (i, j)
        (A[i, j + 1] + A[i + 2, j + 1] + A[i + 1, j] + A[i + 1, j + 2] - 4 * A[i + 1, j + 1])
  return B

def idx (m n : Nat) (A : Float^[m + 2, n + 2]) (B : Float^[m, n]) : Float^[m, n] := Id.run do
  let mut B := B
  for_all_fast hi : i in (0 : Int)...(m : Int) do
    for_all_fast hj : j in (0 : Int)...(n : Int) do
      let i : Idx 0 m := ⟨i, hi.1, hi.2⟩
      let j : Idx 0 n := ⟨j, hj.1, hj.2⟩
      B := setElem B (i, j)
        (A[i, j + 1] + A[i + 2, j + 1] + A[i + 1, j] + A[i + 1, j + 2] - 4 * A[i + 1, j + 1])
  return B

end D2

/-! ### Inputs, timing, driver -/

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def unit (s : UInt64) : Float := Float.ofNat (s >>> 11).toNat / 9007199254740992.0

/-- `len` pseudo-random numbers in `[0, 1)` (64-bit LCG, the top 53 bits). -/
def mkBuf (len : Nat) (seed : UInt64) : Buffer Float := Id.run do
  let mut s := seed
  let mut a : Array Float := Array.mkEmpty len
  for _ in [0:len] do
    s := lcg s
    a := a.push (unit s)
  return Buffer.ofArray a

/-- A checksum that also sees permutations: `Σₖ out[k] · (1 + k mod 7)`, in flat order. -/
def checksum (out : Buffer Float) : Float := Id.run do
  let mut acc := 0.0
  for k in [0:out.size] do
    acc := acc + out.get! k * Float.ofNat (1 + k % 7)
  return acc

/-- Like `timeRotating`, but the state of a version is moved out of the array while it runs (the
array holds `default`), so that its buffer is unshared and every write is in place: with the state
still in the array, the first repetition of every trial would copy the output. Returns the ns per
repetition (minimum over the trials) and the final states. -/
def timeOwned {σ : Type} [Inhabited σ] (reps trials : Nat) (states : Array σ) (steps : Array (σ → σ)) :
    IO (Array Float × Array σ) := do
  let k := steps.size
  let mut st := states
  for v in [0:k] do
    let s := st[v]!
    st := st.set! v default
    st := st.set! v (steps[v]! s)
  let mut best : Array Nat := Array.replicate k 0
  for trial in [0:trials] do
    for o in [0:k] do
      let v := (trial + o) % k
      let mut s := st[v]!
      st := st.set! v default
      let step := steps[v]!
      let t0 ← IO.monoNanosNow
      for _ in [0:reps] do
        s := step s
      let t1 ← IO.monoNanosNow
      st := st.set! v s
      best := best.set! v (bestOf best[v]! (t1 - t0))
  return (best.map fun ns => Float.ofNat ns / Float.ofNat reps, st)

def reps (points : Nat) : Nat := max 1 (2 ^ 21 / points)

/-- The names of the six versions; the first three are the candidates of style 1. -/
def versions : Array String := #["fin", "nat", "flat", "int64", "idx64", "idx"]

/-- The version of style 1 (the fastest candidate, see the module docstring). -/
def best : Nat := 0

/-- Result of one size: ns per output point and checksum bits of every version. -/
structure Result where
  ns : Array Float
  bits : Array UInt64

def tensor1 (n : Nat) (seed : UInt64) : IO (Float^[n + 2]) := do
  let buf := mkBuf (n + 2) seed
  if h : ArrayType.size buf = (n + 2) * 1 then return ⟨buf, h⟩
  else throw <| IO.userError "bad input size"

def tensor2 (m n : Nat) (seed : UInt64) : IO (Float^[m + 2, n + 2]) := do
  let buf := mkBuf ((m + 2) * (n + 2)) seed
  if h : ArrayType.size buf = (m + 2) * (n + 2) * 1 then return ⟨buf, h⟩
  else throw <| IO.userError "bad input size"

def noFit : IO Unit := throw <| IO.userError "size does not fit 2^63 and USize.size"

def run1d (n trials : Nat) (seed : UInt64) : IO Result := do
  let x ← tensor1 n seed
  if h63 : n + 2 < 2 ^ 63 then
    if hU : n + 2 < USize.size then
      let y0 : Float^[n] := Tensor.replicate 0
      let steps : Array (Float^[n] → Float^[n]) :=
        #[D1.fin n x, D1.nat n x, D1.flat n hU x, D1.int64 n h63 x, D1.idx64 n h63 x, D1.idx n x]
      let (ns, outs) ← timeOwned (reps n) trials (Array.replicate 6 y0) steps
      return ⟨ns.map (· / Float.ofNat n), outs.map fun o => (checksum o.data).toBits⟩
  noFit
  throw <| IO.userError "unreachable"

def run2d (m n trials : Nat) (seed : UInt64) : IO Result := do
  let A ← tensor2 m n seed
  if h63m : m + 2 < 2 ^ 63 then
    if h63n : n + 2 < 2 ^ 63 then
      if hU : (m + 2) * (n + 2) < USize.size then
        let B0 : Float^[m, n] := Tensor.replicate 0
        let steps : Array (Float^[m, n] → Float^[m, n]) :=
          #[D2.fin m n A, D2.nat m n A, D2.flat m n hU A, D2.int64 m n h63m h63n A,
            D2.idx64 m n h63m h63n A, D2.idx m n A]
        let (ns, outs) ← timeOwned (reps (m * n)) trials (Array.replicate 6 B0) steps
        return ⟨ns.map (· / Float.ofNat (m * n)), outs.map fun o => (checksum o.data).toBits⟩
  noFit
  throw <| IO.userError "unreachable"

def tensor0 (n : Nat) (seed : UInt64) : IO (Float^[n]) := do
  let buf := mkBuf n seed
  if h : ArrayType.size buf = n * 1 then return ⟨buf, h⟩
  else throw <| IO.userError "bad input size"

/-- The names of the reverse-copy versions. -/
def revVersions : Array String := #["fin", "int64", "idx64"]

def runRev (n trials : Nat) (seed : UInt64) : IO Result := do
  let x ← tensor0 n seed
  if h63 : n < 2 ^ 63 then
    let y0 : Float^[n] := Tensor.replicate 0
    let steps : Array (Float^[n] → Float^[n]) := #[Rev.fin n x, Rev.int64 n h63 x, Rev.idx64 n h63 x]
    let (ns, outs) ← timeOwned (reps n) trials (Array.replicate 3 y0) steps
    return ⟨ns.map (· / Float.ofNat n), outs.map fun o => (checksum o.data).toBits⟩
  noFit
  throw <| IO.userError "unreachable"

def sizes1d : List Nat := [2 ^ 10, 2 ^ 14, 2 ^ 18, 2 ^ 24]

def sizes2d : List Nat := [32, 128, 512, 2048]

/-- The four styles of the lines mode: the best candidate, then `int64`, `idx64`, `idx`. -/
def styleOf (k : Nat) : Nat := if k == 0 then best else k + 2

def styleNames : Array String := #["best", "int64", "idx64", "idx"]

def checkEqual (what : String) (r : Result) : IO Unit := do
  unless r.bits.all (· == r.bits[0]!) do
    throw <| IO.userError s!"{what}: the versions disagree: {r.bits}"

def mainLines (args : List String) : IO Unit := do
  let trials := (args[0]? >>= String.toNat?).getD 7
  let seed := ((args[1]? >>= String.toNat?).getD 1).toUInt64
  for n in sizes1d do
    let r ← run1d n trials seed
    checkEqual s!"1d n = {n}" r
    for k in [0:4] do
      IO.println s!"stencil1d_{styleNames[k]!} {n} {r.ns[styleOf k]!}"
      IO.eprintln s!"guard stencil1d_{styleNames[k]!} {r.bits[styleOf k]!}"
  for n in sizes1d do
    let r ← runRev n trials seed
    checkEqual s!"reverse 1d n = {n}" r
    for k in [0:3] do
      IO.println s!"reverse1d_{revVersions[k]!} {n} {r.ns[k]!}"
      IO.eprintln s!"guard reverse1d_{revVersions[k]!} {r.bits[k]!}"
  for m in sizes2d do
    let r ← run2d m m trials seed
    checkEqual s!"2d m = {m}" r
    for k in [0:4] do
      IO.println s!"stencil2d_{styleNames[k]!} {m} {r.ns[styleOf k]!}"
      IO.eprintln s!"guard stencil2d_{styleNames[k]!} {r.bits[styleOf k]!}"

def table (title : String) (n : Nat) (r : Result) (names : Array String := versions) : IO Unit := do
  IO.println s!"{title}, size {n}: ns per output point (ratio to the fastest)"
  let mn := r.ns.foldl min r.ns[0]!
  for v in [0:names.size] do
    IO.println s!"  {padRight 8 names[v]!}{padRight 10 (fmt r.ns[v]!)}{fmt (r.ns[v]! / mn)}"
  IO.println s!"  checksums equal: {r.bits.all (· == r.bits[0]!)}"

def main (args : List String) : IO Unit := do
  if args.head? == some "--lines" then
    mainLines args.tail
    return
  let trials := (args[0]? >>= String.toNat?).getD 7
  let seed := ((args[1]? >>= String.toNat?).getD 1).toUInt64
  IO.println s!"idxStencilBenchmark: {trials} trials, load at start: {← loadavg}"
  for n in sizes1d do
    table "1D three-point" n (← run1d n trials seed)
  for n in sizes1d do
    table "1D reverse copy" n (← runRev n trials seed) revVersions
  for m in sizes2d do
    table "2D five-point" m (← run2d m m trials seed)
  IO.println s!"load at end: {← loadavg}"

end Benchmarks.IdxStencil

def main (args : List String) : IO Unit := Benchmarks.IdxStencil.main args
