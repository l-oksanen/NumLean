import Benchmarks.SmallTensor.Common

/-!
FMM-style P2P kernel (direct interaction), in four versions (Phase 3 benchmark of
the small-tensor v2 plan in `ai/notes/`, rebuilt from PR #11's P2P benchmark; versions 1–3
are PR #11's, version 4 is written on this plan's `SmallTensor` API).

`n` points, targets = sources, in leaves of `leaf = 32` consecutive points (the P2P rows of
`SciLeanFMM/PERFORMANCE.md`); the near list of the leaf `L` is the `NNear = 6` leaves
`(L + o) mod nLeaf`, `o = 0 … 5` (including its own, whose coincident point is skipped, as in the
FMM kernel). For every target `z` and every source `x` of its near leaves, with charge `qₖ`:

    d = z - x,  r2 = (dx² + dy²) + dz²,  if r2 ≠ 0:
    r = √r2,  tt = qₖ * (1 / r),  t3 = tt / r2,
    pot += tt,  g -= t3 * d   (componentwise: gx := gx - t3 * dx)

the Laplace potential `Σ q/r` and gradient `Σ q (x - y)/r³` (with `x - y` the target minus the
source and the sign of `g` as in the FMM kernel). The four results per target are written to a
packed output (`pot gx gy gz` at `4 t`).

**One "pair" of the ns-per-pair figure is one (target, source) pair of the near lists**:
`n * leaf * NNear` pairs per repetition (the skipped coincident point counts).

Versions, with the same arithmetic in the same order, so the output buffers agree bit for bit:
1. today's tensors: points `(Float^[3])^[n]`, charges `Float^[n]`, the gradient a `Float^[3]`
   accumulator updated with the tensor `-` and `•`, the difference `z - x` a `Float^[3]` built
   with `⊞`;
2. `F3` points (`Tensor F3 (Fin n)`), one `@[noinline]` kernel per target that returns a `PotGrad`
   structure by value; inside, the loop carries the `PotGrad`;
3. `Tensor F3 (Fin n)` read as `.x .y .z`, one tail-recursive function on the scalars
   `go o k e pot gx gy gz` (the `nearGo` form of SciLeanFMM's `Laplace3DStyles`);
4. the `SmallTensor` API: the points `P : Tensor (SmallTensor Float h(3)) (Fin n)` are version 1's
   `(Float^[3])^[n]` through `SmallTensor.ofTensors` (the same buffer, no copy; the driver asserts it);
   version 1's tail-recursive loop over the near leaves and their sources with `z - P[k]`,
   `d.dot d` and `g - t3 • d` on `SmallTensor Float h(3)`; the state is `pot : Float` and
   `g : SmallTensor Float h(3)` (the accumulator starts at `0`), the target `z` passed as its three
   coordinates and rebuilt as a `SmallTensor` in the body; the four results are written at `4 t` at the
   end of the loop, as in version 3.

Inputs are built outside the timed region; the output is threaded through the repetitions and
checksummed. The versions are timed alternately within each trial (`timeRotating`).

Run it pinned to an idle P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/smallTensorP2PBenchmark [trials [n [reps]]]`
(default: 11 trials, `n = 4096` points, 3 repetitions).

`smallTensorP2PBenchmark --lines [trials [n [reps [seed]]]]` is the machine-readable mode read by
`scripts/c_baseline.sh`: it times only version 4 (`V4.run`) and prints on stdout exactly one line
`small_tensor_p2p n ns_per_op` (ns per (target, source) pair, `n * leaf * NNear` pairs per repetition, the
minimum over the trials) and nothing else there; the checksum of the output goes to stderr as
`guard small_tensor_p2p <bits>`. The seed of the inputs is the argument `seed` (default 1), read at run
time, not the clock. The C baseline `Benchmarks/CBaseline/small_tensor_p2p.c` has the same arguments,
generates the same inputs, runs the same arithmetic and prints the same line and guard.
-/

open NumLean NumLean.Tensor

namespace Benchmarks.SmallTensor.P2P

def leaf : Nat := 32

/-- Number of near leaves of every leaf. -/
def NNear : Nat := 6

/-- The potential and gradient of one target. -/
structure PotGrad where
  pot : Float
  gx : Float
  gy : Float
  gz : Float

instance : Inhabited PotGrad := ⟨⟨0, 0, 0, 0⟩⟩

/-- The `o`-th near leaf of the leaf of target `t`. -/
@[inline] def nearLeaf (nLeaf t o : Nat) : Nat := (t / leaf + o) % nLeaf

/-- The end of the sources of leaf `j`. -/
@[inline] def leafEnd (n j : Nat) : Nat := min ((j + 1) * leaf) n

/-- Writes `pot gx gy gz` at `o … o + 3` (nothing if they do not fit). -/
@[inline] def write4 (out : Buffer Float) (o : Nat) (a b c d : Float) : Buffer Float :=
  if h : o + 4 ≤ ArrayType.size out then
    ArrayType.set (ArrayType.set (ArrayType.set (ArrayType.set out o a (by omega)) (o + 1) b
      (by simp; omega)) (o + 2) c (by simp; omega)) (o + 3) d (by simp; omega)
  else out

/-! ### Inputs -/

/-- A deterministic pseudo-random number in `[0, 1)` (64-bit LCG, the top 53 bits). -/
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def unit (s : UInt64) : Float := Float.ofNat (s >>> 11).toNat / 9007199254740992.0

/-- `3 n` coordinates in the cube `[0, 10)³`, point `k` at `3 k`; `n` charges in `[0.5, 1.5)`. -/
def mkInputs (n : Nat) (seed : UInt64) : Buffer Float × Buffer Float := Id.run do
  let mut s := seed
  let mut pts : Array Float := Array.mkEmpty (3 * n)
  let mut qs : Array Float := Array.mkEmpty n
  for _ in [0:n] do
    for _ in [0:3] do
      s := lcg s
      pts := pts.push (10 * unit s)
    s := lcg s
    qs := qs.push (0.5 + unit s)
  return (Buffer.ofArray pts, Buffer.ofArray qs)

/-- A checksum that also sees permutations: `Σₖ out[k] · (1 + k mod 7)`. -/
def checksum (out : Buffer Float) : Float := Id.run do
  let mut acc := 0.0
  for k in [0:out.size] do
    acc := acc + out.get! k * Float.ofNat (1 + k % 7)
  return acc

/-! ### Version 1: `(Float^[3])^[n]` -/

namespace V1

/-- The loop over the near leaves (`o`) and the sources `[k, e)` of the current one. -/
partial def near {n : Nat} (P : Tensor (Float^[3]) (Fin n)) (Q : Tensor Float (Fin n))
    (nLeaf : Nat) (z : Float^[3]) (t o k e : Nat) (pot : Float) (g : Float^[3]) :
    Float × Float^[3] :=
  if k < e then
    if hk : k < n then
      let x : Float^[3] := P[(⟨k, hk⟩ : Fin n)]
      let d : Float^[3] := ⊞ i => z[i] - x[i]
      let r2 := d[0] * d[0] + d[1] * d[1] + d[2] * d[2]
      if !(r2 == 0) then
        let qk := Q[(⟨k, hk⟩ : Fin n)]
        let r := Float.sqrt r2
        let inv := 1 / r
        let tt := qk * inv
        let t3 := tt / r2
        near P Q nLeaf z t o (k + 1) e (pot + tt) (g - t3 • d)
      else near P Q nLeaf z t o (k + 1) e pot g
    else (pot, g)
  else if o < NNear then
    let j := nearLeaf nLeaf t o
    near P Q nLeaf z t (o + 1) (j * leaf) (leafEnd n j) pot g
  else (pot, g)

/-- All targets; the output is rewritten. -/
partial def go {n : Nat} (P : Tensor (Float^[3]) (Fin n)) (Q : Tensor Float (Fin n))
    (nLeaf : Nat) (t : Nat) (out : Buffer Float) : Buffer Float :=
  if ht : t < n then
    let z : Float^[3] := P[(⟨t, ht⟩ : Fin n)]
    let zero : Float^[3] := ⊞ _ => 0
    let (pot, g) := near P Q nLeaf z t 0 0 0 0 zero
    go P Q nLeaf (t + 1) (write4 out (4 * t) pot g[0] g[1] g[2])
  else out

def run {n : Nat} (P : Tensor (Float^[3]) (Fin n)) (Q : Tensor Float (Fin n))
    (out : Buffer Float) : Buffer Float :=
  go P Q ((n + leaf - 1) / leaf) 0 out

end V1

/-! ### Version 2: `PotGrad` returned by value from a `@[noinline]` per-target kernel -/

namespace V2

/-- The loop over the near leaves and their sources; the loop state is the `PotGrad`. -/
partial def near {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (nLeaf : Nat)
    (z : F3) (t o k e : Nat) (g : PotGrad) : PotGrad :=
  if k < e then
    if hk : k < n then
      let x : F3 := P[(⟨k, hk⟩ : Fin n)]
      let dx := z.x - x.x
      let dy := z.y - x.y
      let dz := z.z - x.z
      let r2 := dx * dx + dy * dy + dz * dz
      if !(r2 == 0) then
        let qk := Q[(⟨k, hk⟩ : Fin n)]
        let r := Float.sqrt r2
        let inv := 1 / r
        let tt := qk * inv
        let t3 := tt / r2
        near P Q nLeaf z t o (k + 1) e ⟨g.pot + tt, g.gx - t3 * dx, g.gy - t3 * dy, g.gz - t3 * dz⟩
      else near P Q nLeaf z t o (k + 1) e g
    else g
  else if o < NNear then
    let j := nearLeaf nLeaf t o
    near P Q nLeaf z t (o + 1) (j * leaf) (leafEnd n j) g
  else g

/-- The potential and gradient at target `t`. -/
@[noinline] def target {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (nLeaf t : Nat) :
    PotGrad :=
  if ht : t < n then near P Q nLeaf P[(⟨t, ht⟩ : Fin n)] t 0 0 0 ⟨0, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

partial def go {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (nLeaf : Nat)
    (t : Nat) (out : Buffer Float) : Buffer Float :=
  if t < n then
    let g := target P Q nLeaf t
    go P Q nLeaf (t + 1) (write4 out (4 * t) g.pot g.gx g.gy g.gz)
  else out

def run {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (out : Buffer Float) :
    Buffer Float :=
  go P Q ((n + leaf - 1) / leaf) 0 out

end V2

/-! ### Version 3: `Tensor F3 (Fin n)` read as `.x .y .z`, scalar-state loop -/

namespace V3

/-- The loop over the near leaves and their sources of target `t` with the position `z0 z1 z2`;
the state is `o k e pot gx gy gz`; at the end the four results are written to `out`. -/
partial def near {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (nLeaf : Nat)
    (z0 z1 z2 : Float) (t o k e : Nat) (pot gx gy gz : Float) (out : Buffer Float) :
    Buffer Float :=
  if k < e then
    if hk : k < n then
      let x : F3 := P[(⟨k, hk⟩ : Fin n)]
      let dx := z0 - x.x
      let dy := z1 - x.y
      let dz := z2 - x.z
      let r2 := dx * dx + dy * dy + dz * dz
      if !(r2 == 0) then
        let qk := Q[(⟨k, hk⟩ : Fin n)]
        let r := Float.sqrt r2
        let inv := 1 / r
        let tt := qk * inv
        let t3 := tt / r2
        near P Q nLeaf z0 z1 z2 t o (k + 1) e (pot + tt) (gx - t3 * dx) (gy - t3 * dy)
          (gz - t3 * dz) out
      else near P Q nLeaf z0 z1 z2 t o (k + 1) e pot gx gy gz out
    else write4 out (4 * t) pot gx gy gz
  else if o < NNear then
    let j := nearLeaf nLeaf t o
    near P Q nLeaf z0 z1 z2 t (o + 1) (j * leaf) (leafEnd n j) pot gx gy gz out
  else write4 out (4 * t) pot gx gy gz

partial def go {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (nLeaf : Nat)
    (t : Nat) (out : Buffer Float) : Buffer Float :=
  if ht : t < n then
    let z : F3 := P[(⟨t, ht⟩ : Fin n)]
    go P Q nLeaf (t + 1) (near P Q nLeaf z.x z.y z.z t 0 0 0 0 0 0 0 out)
  else out

def run {n : Nat} (P : Tensor F3 (Fin n)) (Q : Tensor Float (Fin n)) (out : Buffer Float) :
    Buffer Float :=
  go P Q ((n + leaf - 1) / leaf) 0 out

end V3

/-! ### Version 4: the `SmallTensor` API -/

namespace V4

/-- Version 1's loop over the near leaves (`o`) and the sources `[k, e)` of the current one, on
`SmallTensor Float h(3)`: `d = z - P[k]`, `r2 = d.dot d` and `g - t3 • d`. The target is passed as its
three coordinates and rebuilt as a `SmallTensor` in the loop body (the compiler then keeps it in
registers; a `SmallTensor` argument of this non-inlined function would be one allocation per target).
At the end the four results are written to `out` at `4 t`. -/
partial def near {n : Nat} (P : Tensor (SmallTensor Float h(3)) (Fin n)) (q : Float^[n])
    (nLeaf : Nat) (z0 z1 z2 : Float) (t o k e : Nat) (pot : Float)
    (g : SmallTensor Float h(3)) (out : Buffer Float) : Buffer Float :=
  if k < e then
    if hk : k < n then
      let z : SmallTensor Float h(3) := ⊞ i => match i.val with | 0 => z0 | 1 => z1 | _ => z2
      let d := z - P[(⟨k, hk⟩ : Fin n)]
      let r2 := d.dot d
      if !(r2 == 0) then
        let r := Float.sqrt r2
        let inv := 1 / r
        let tt := q[(⟨k, hk⟩ : Fin n)] * inv
        let t3 := tt / r2
        near P q nLeaf z0 z1 z2 t o (k + 1) e (pot + tt) (g - t3 • d) out
      else near P q nLeaf z0 z1 z2 t o (k + 1) e pot g out
    else write4 out (4 * t) pot g[0] g[1] g[2]
  else if o < NNear then
    let j := nearLeaf nLeaf t o
    near P q nLeaf z0 z1 z2 t (o + 1) (j * leaf) (leafEnd n j) pot g out
  else write4 out (4 * t) pot g[0] g[1] g[2]

/-- All targets; the output is rewritten. -/
partial def go {n : Nat} (P : Tensor (SmallTensor Float h(3)) (Fin n)) (q : Float^[n]) (nLeaf : Nat)
    (t : Nat) (out : Buffer Float) : Buffer Float :=
  if ht : t < n then
    let z := P[(⟨t, ht⟩ : Fin n)]
    go P q nLeaf (t + 1) (near P q nLeaf z[0] z[1] z[2] t 0 0 0 0 0 out)
  else out

def run {n : Nat} (P : Tensor (SmallTensor Float h(3)) (Fin n)) (q : Float^[n])
    (out : Buffer Float) : Buffer Float :=
  go P q ((n + leaf - 1) / leaf) 0 out

end V4

/-! ### Driver -/

/-- Whether two buffers are the same object (the zero-copy assertion of the driver). -/
unsafe def sameBufferUnsafe (a b : Buffer Float) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by sameBufferUnsafe] opaque sameBuffer (a b : Buffer Float) : Bool

/-- The inputs of the timed region: the points as `F3` (versions 2, 3), as `Float^[3]` (version 1)
and as `SmallTensor Float h(3)` (version 4, version 1's buffer, asserted), and the charges. -/
structure Inputs (n : Nat) where
  P3 : Tensor F3 (Fin n)
  P1 : Tensor (Float^[3]) (Fin n)
  Q : Tensor Float (Fin n)
  P4 : Tensor (SmallTensor Float h(3)) (Fin n)

/-- The inputs for `n` points from `seed`. -/
def mkTensors (n : Nat) (seed : UInt64) : IO (Inputs n) := do
  let (pts, qs) := mkInputs n seed
  let some P3 := (if h : ArrayType.size pts = n * 3 then
      some (⟨pts, h⟩ : Tensor F3 (Fin n)) else none)
    | throw <| IO.userError "bad points"
  let some P1 := (if h : ArrayType.size pts = n * 3 then
      some (⟨pts, by simpa [Tensor.flatLength_one] using h⟩ : Tensor (Float^[3]) (Fin n)) else none)
    | throw <| IO.userError "bad points"
  let some Q := (if h : ArrayType.size qs = n * 1 then
      some (⟨qs, h⟩ : Tensor Float (Fin n)) else none)
    | throw <| IO.userError "bad charges"
  -- version 4: version 1's points as a tensor of small tensors, the same buffer
  let P4 : Tensor (SmallTensor Float h(3)) (Fin n) := SmallTensor.ofTensors P1
  unless sameBuffer P4.data P1.data do
    throw <| IO.userError "SmallTensor.ofTensors copied the point buffer"
  return { P3, P1, Q, P4 }

/-- `--lines [trials [n [reps [seed]]]]`: version 4 alone, one line on stdout. -/
def mainLines (args : List String) : IO Unit := do
  let trials := (args[0]? >>= String.toNat?).getD 11
  let n := (args[1]? >>= String.toNat?).getD 4096
  let reps := (args[2]? >>= String.toNat?).getD 3
  let seed := (args[3]? >>= String.toNat?).getD 1
  let inp ← mkTensors n seed.toUInt64
  let out0 : Buffer Float := Buffer.ofArray (Array.replicate (4 * n) 0)
  let (ns, outs) ← timeRotating reps trials #[out0] #[V4.run inp.P4 inp.Q]
  IO.println s!"small_tensor_p2p {n} {ns[0]! / Float.ofNat (n * leaf * NNear)}"
  IO.eprintln s!"guard small_tensor_p2p {(checksum outs[0]!).toBits}"

def main (args : List String) : IO Unit := do
  if args.head? == some "--lines" then
    mainLines args.tail
    return
  let trials := (args[0]? >>= String.toNat?).getD 11
  let n := (args[1]? >>= String.toNat?).getD 4096
  let reps := (args[2]? >>= String.toNat?).getD 3
  let loadStart ← loadavg
  IO.println s!"smallTensorP2PBenchmark: n = {n} points, leaf = {leaf}, {NNear} near leaves, {reps} \
    repetitions, {trials} trials"
  IO.println s!"load at start: {loadStart}"
  -- inputs (outside the timed region; the seed comes from the clock, so nothing is a constant)
  let seed := (← IO.monoNanosNow).toUInt64 % 1000 + 1
  let { P3, P1, Q, P4 } ← mkTensors n seed
  let out0 : Buffer Float := Buffer.ofArray (Array.replicate (4 * n) 0)
  let steps : Array (Buffer Float → Buffer Float) :=
    #[V1.run P1 Q, V2.run P3 Q, V3.run P3 Q, V4.run P4 Q]
  let (ns, outs) ← timeRotating reps trials #[out0, out0, out0, out0] steps
  let loadEnd ← loadavg
  let pairs := Float.ofNat (n * leaf * NNear)
  let names := #["1 (Float^[3])^[n], Float^[3] gradient", "2 F3 points, PotGrad by value",
    "3 packed F3, scalar state", "4 SmallTensor API (SmallTensor h(3) points)"]
  IO.println s!"{padRight 40 "version"}{padRight 14 "ns/pair"}{padRight 12 "vs 3"}checksum (bits)"
  for v in [0:4] do
    let c := checksum outs[v]!
    IO.println s!"{padRight 40 names[v]!}{padRight 14 (fmt (ns[v]! / pairs))}\
      {padRight 12 (fmt (ns[v]! / ns[2]!))}{c} ({c.toBits})"
  let same := (outs.map fun o => (checksum o).toBits).all (· == (checksum outs[0]!).toBits)
  IO.println s!"checksums equal: {same}"
  IO.println s!"load at end: {loadEnd}"

end Benchmarks.SmallTensor.P2P

def main (args : List String) : IO Unit := Benchmarks.SmallTensor.P2P.main args
