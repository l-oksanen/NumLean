/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# G2P with the cell of a point computed in the kernel: `floorIn` against a clamp and a host pass

Not a test: `lake build cellIndexBenchmark && taskset -c CPU .lake/build/bin/cellIndexBenchmark [REPS [N]]`
(defaults `5`, `2^20`). One thread, `Float64`, `d = 2, 3`, `B = 8, 16`; the work of SciLeanAMR's G2P
(`SciLeanAMR/ai/notes/m0_spike_g2p.md`) reduced to one padded tile grid: `N` points uniformly in `[0, B)^d` in the
coordinates of the tile, the tile of `(B + 1)^d` values, linear B-spline weights, `2^d` tile reads per point. A
point `x` has the local coordinate `ξ = (x − org) · hinv` (per axis), its cell `c = ⌊ξ⌋ ∈ [0, B)`, `f = ξ − c`.

The variants, the same kernel body except for the cell:

* **(a) `floorIn`** (`g2pA d B`): `c = floorIn[0, B](ξ)` computed in the kernel; launched with `KernelOps.launchPre` and the
  proof of the launch obligation from `g2pA_callsPre` (every `ξ` of the launch has its floor in `[0, B)`, decided
  once over the points: the worked example of `docs/design/kernels.md`, "Primitives with preconditions");
* **(b) clamped** (`g2pB d B`): `c = floorIn[0, B](max(0, min(ξ, B − ½)))`, the cost of a clamp;
* **(c) host pass**: today's path, the cells computed on the host into an `Int32` tensor (`AnyBuf.ofInt32Ranged`,
  one more pass for the range), and the kernel `g2pC d B` reading them; the time of the pass plus the launch;
* **(d)** the launch of `g2pC d B` alone (the lower bound: no conversion in the kernel).

One line per `(d, B)`: the times in ns per point (best of `REPS` loops), the ratios of the budgets of the plan
(a/d ≤ 1.15, a/c ≤ 0.25, a/b ≤ 1.02, the last reported, not gated), the verdicts of the launches and whether the
results of (a), (b), (c) are equal bit for bit. The numbers are in the plan note (Phase 4).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.CellIndexBenchmark

open NumLean NumLean.KernelLang NumLean.Tensor NumLean.Benchmarks.Host

/-! ## The kernels -/

/-- **(a)** G2P on one tile grid, linear weights, the cell by `floorIn[0, B]` of `ξ = (x − org) · hinv`. -/
def g2pA (d B : Nat) : ElemKernel .real :=
  kernel% (hinv : real) (org : real[d]) [x, tile] =>
    let mut lin := 0
    let mut W : real[d, 2] := 0
    for% a in [0:d] do
      let xi := (x[gid * ↑(d) + ↑(a)] - org[↑(a)]) * hinv
      let c := floorIn[0, (B : Int)](xi)
      let f := xi - real(c)
      lin := lin * ↑(B + 1) + c
      W[↑(a), 0] := 1.0 - f
      W[↑(a), 1] := f
    let mut acc : real := 0
    for% q in [0:2 ^ d] do
      let mut w : real := 1
      let mut off := 0
      for% a in [0:d] do
        off := off * ↑(B + 1) + ↑((q.val / 2 ^ a.val) % 2)
        w := w * W[↑(a), ↑((q.val / 2 ^ a.val) % 2)]
      acc := acc + w * tile[lin + off]
    return acc

/-- **(b)** `g2pA` with the argument of `floorIn` clamped to `[0, B − ½]`. -/
def g2pB (d B : Nat) : ElemKernel .real :=
  kernel% (hinv : real) (org : real[d]) [x, tile] =>
    let mut lin := 0
    let mut W : real[d, 2] := 0
    for% a in [0:d] do
      let xi := (x[gid * ↑(d) + ↑(a)] - org[↑(a)]) * hinv
      let c := floorIn[0, (B : Int)](max(0.0, min(xi, real(↑(B)) - 0.5)))
      let f := xi - real(c)
      lin := lin * ↑(B + 1) + c
      W[↑(a), 0] := 1.0 - f
      W[↑(a), 1] := f
    let mut acc : real := 0
    for% q in [0:2 ^ d] do
      let mut w : real := 1
      let mut off := 0
      for% a in [0:d] do
        off := off * ↑(B + 1) + ↑((q.val / 2 ^ a.val) % 2)
        w := w * W[↑(a), ↑((q.val / 2 ^ a.val) % 2)]
      acc := acc + w * tile[lin + off]
    return acc

/-- **(c), (d)** `g2pA` with the cells read from an integer buffer made on the host (`pc`, `d` per point). -/
def g2pC (d B : Nat) : ElemKernel .real :=
  kernel% (hinv : real) (org : real[d]) [x, pc : int, tile] =>
    let mut lin := 0
    let mut W : real[d, 2] := 0
    for% a in [0:d] do
      let xi := (x[gid * ↑(d) + ↑(a)] - org[↑(a)]) * hinv
      let c := pc[gid * ↑(d) + ↑(a)]
      let f := xi - real(c)
      lin := lin * ↑(B + 1) + c
      W[↑(a), 0] := 1.0 - f
      W[↑(a), 1] := f
    let mut acc : real := 0
    for% q in [0:2 ^ d] do
      let mut w : real := 1
      let mut off := 0
      for% a in [0:d] do
        off := off * ↑(B + 1) + ↑((q.val / 2 ^ a.val) % 2)
        w := w * W[↑(a), ↑((q.val / 2 ^ a.val) % 2)]
      acc := acc + w * tile[lin + off]
    return acc

/-! ## The launch obligations

The worked example of §6 of the plan: the argument of `floorIn` is computed in the kernel, the obligation is a
fact about the points (`xiOf`), and the proof unfolds the body once: the staged loops by
`Stmt.Lemmas.callsPre_seqOf`, the statements without a preconditioned call by `callsPre_of_prePrims`. -/

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The precondition of `floorIn lo hi` of one value. -/
abbrev PreIn (lo hi : Int) (x : R) : Prop :=
  ROps.IsFinite x ∧ lo ≤ ROps.floorInt x ∧ ROps.floorInt x < hi

/-- **The local coordinate of the point `g` on the axis `a`**, `(x[g d + a] − org[a]) · hinv`, as the kernels compute
it (`x` the buffer of the coordinates). -/
def xiOf (d : Nat) (x : BufView R .real) (org : SmallTensor R h(d)) (hinv : R) (g : Nat) (a : Fin d) : R :=
  (x.read ((g : Int) * d + a) - vcomp org (a : Int)) * hinv

/-- The argument of `floorIn` in (b): `max(0, min(ξ, B − ½))`, as the kernel computes it. -/
def clampXi (B : Nat) (ξ : R) : R :=
  ROps.max (litSciVal 0 true 1) (ROps.min ξ (intToReal (B : Int) - litSciVal 5 true 1))

/-- **The launch obligation of (a)**: every point of the launch has its local coordinates' floors in `[0, B)`. -/
theorem g2pA_callsPre (d B : Nat) (params : Env R (g2pA d B).toKernel.sig.params)
    (bufs : Bufs R (g2pA d B).toKernel.sig.bufs) (gdims : List Nat)
    (h : ∀ g < axesSize gdims, ∀ a : Fin d, PreIn 0 B (xiOf d (Bufs.get .here bufs) params.2.1 params.1 g a)) :
    (g2pA d B).toKernel.CallsPre params bufs gdims := by
  refine ElemKernel.Lemmas.callsPre_toKernel _ fun g hg => ?_
  refine ⟨trivial, trivial, Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _, trivial,
    Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _, trivial⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, ⟨fun ⟨0, _⟩ => trivial, h g hg a⟩,
      Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨trivial, trivial, Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _,
      Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _

/-- The launch obligation of (b): the clamped coordinates have their floors in `[0, B)`. -/
theorem g2pB_callsPre (d B : Nat) (params : Env R (g2pB d B).toKernel.sig.params)
    (bufs : Bufs R (g2pB d B).toKernel.sig.bufs) (gdims : List Nat)
    (h : ∀ g < axesSize gdims, ∀ a : Fin d,
      PreIn 0 B (clampXi B (xiOf d (Bufs.get .here bufs) params.2.1 params.1 g a))) :
    (g2pB d B).toKernel.CallsPre params bufs gdims := by
  refine ElemKernel.Lemmas.callsPre_toKernel _ fun g hg => ?_
  refine ⟨trivial, trivial, Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _, trivial,
    Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _, trivial⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl,
      ⟨fun ⟨0, _⟩ => Expr.Lemmas.callsPre_of_prePrims _ _ _ rfl, h g hg a⟩,
      Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
  · obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨trivial, trivial, Stmt.Lemmas.callsPre_seqOf _ _ (fun s hs ρ => ?_) _,
      Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hs
    exact Stmt.Lemmas.callsPre_of_prePrims _ _ rfl _

end

/-! ## The C text of (a): one conversion per axis, no clamp -/

/-- The host C of a kernel (`double`, 64-bit integers). -/
def hostText (k : Kernel) : String := k.toHostCFn .f64 .i64

/-- The number of occurrences of `pat` in `s`. -/
def count (s pat : String) : Nat := (s.splitOn pat).length - 1

/-- The copy of the body without bounds tests: the text before `} else {`. -/
def fastPart (s : String) : String := (s.splitOn "} else {").headD ""

/-- No clamp: no `min`/`max` of either dialect, no conditional. -/
def noClamp (s : String) : Bool :=
  ["rmin", "rmax", "imin", "imax", "k_min", "k_max", "fmin", "fmax", "?"].all fun p => count s p == 0

-- (a): one conversion per axis in each copy of the body (with and without bounds tests), no clamp in the copy
-- without bounds tests; (b) has the clamp
#guard [(2, 8), (2, 16), (3, 8), (3, 16)].all fun (d, B) =>
  count (hostText (g2pA d B).toKernel) "(int)" == 2 * d && noClamp (fastPart (hostText (g2pA d B).toKernel)) &&
    !noClamp (fastPart (hostText (g2pB d B).toKernel)) && count (hostText (g2pC d B).toKernel) "(int)" == 0
#guard [(2, 8), (2, 16), (3, 8), (3, 16)].all fun (d, B) =>
  (g2pA d B).toKernel.codegenIssues.isEmpty && (g2pB d B).toKernel.codegenIssues.isEmpty &&
    (g2pC d B).toKernel.codegenIssues.isEmpty

/-! ## The kernels, each built once, and their launch -/

def a2x8 : Kernel := (g2pA 2 8).toKernel
def b2x8 : Kernel := (g2pB 2 8).toKernel
def c2x8 : Kernel := (g2pC 2 8).toKernel
def a2x16 : Kernel := (g2pA 2 16).toKernel
def b2x16 : Kernel := (g2pB 2 16).toKernel
def c2x16 : Kernel := (g2pC 2 16).toKernel
def a3x8 : Kernel := (g2pA 3 8).toKernel
def b3x8 : Kernel := (g2pB 3 8).toKernel
def c3x8 : Kernel := (g2pC 3 8).toKernel
def a3x16 : Kernel := (g2pA 3 16).toKernel
def b3x16 : Kernel := (g2pB 3 16).toKernel
def c3x16 : Kernel := (g2pC 3 16).toKernel

/-- The launch of the per-element kernel `k` (the object `K`) into `out`, with the proof of its obligation
(`KernelOps.launchPre`). -/
@[inline] def launch (k : ElemKernel .real) (K : Kernel) (hK : K = k.toKernel) (params : Env Float k.toKernel.sig.params)
    (ins : Ins Float k.toKernel.sig.bufs) {n : Nat} (out : Float^[n]) (hp : k.toKernel.CallsPre params (Ins.views _ ins) [n]) :
    Float^[n] :=
  let y : Outs Float [n] := (KernelOps.launchPre (Kernel.built k.toKernel K hK) params ins [n] [.fresh n] (out, ())
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views _ ins) [n] n) ⟨trivial, List.nodup_nil⟩ hp).val
  y.1

/-! ## The data and the host pass -/

/-- A number in `[0, 1)` from the index `k` (a multiplicative hash, 24 bits). -/
def unit01 (k : Nat) : Float := ((k * 2654435761 + 12345) % 16777216).toFloat / 16777216

/-- The origin of the tile grid on the axis `a`. -/
def orgOf (a : Nat) : Float := 0.5 + 0.25 * a.toFloat

/-- `1 / h`: the grid has the spacing `h = 1/4`. -/
def hinv : Float := 4

/-- **`n` points uniformly in the tile grid**: the coordinates `x = org + ξ / hinv` of `ξ ∈ [0, B)^d`. -/
def points (d B n : Nat) : Float^[n, d] :=
  Tensor.ofFn fun ia => orgOf ia.2.val + B.toFloat * unit01 (ia.1.val * d + ia.2.val) / hinv

/-- **The host cell-index pass (c)**: `⌊(x − org) · hinv⌋` per point and axis, the kernels' float expression, as
`Int32`. `hinv'` is `hinv` (an argument, so that the timed loop runs the pass in every call). -/
@[noinline] def cellPass (d : Nat) {n : Nat} (x : @& Float^[n, d]) (hinv' : Float) : Int32^[n, d] :=
  Tensor.ofFn fun ia => ((x[ia.1, ia.2] - orgOf ia.2.val) * hinv').floor.toInt32

/-- The bits of a tensor. -/
def bits {m : Nat} (t : Float^[m]) : Array UInt64 := (Array.finRange m).map fun i => t[i].toBits

/-- The last entry of a tensor, for a checksum. -/
def lastOf {m : Nat} (y : Float^[m]) : Float := if h : 0 < m then y[(⟨m - 1, by omega⟩ : Fin m)] else 0

/-- **One configuration `(d, B)`**: the four variants on `n` points, the best of `reps` loops of `iters` launches. -/
def config (reps n d B : Nat) (KA KB KC : Kernel) (hKA : KA = (g2pA d B).toKernel) (hKB : KB = (g2pB d B).toKernel)
    (hKC : KC = (g2pC d B).toKernel) (hC : KC.hasPre = false) : IO Unit := do
  let n := n + (← IO.rand 0 0)
  let x := points d B n
  let tile : Float^[(B + 1) ^ d] := Tensor.ofFn fun i => (i.val % 7).toFloat * 0.25 - 0.5
  let org : SmallTensor Float h(d) := SmallTensor.ofFlat fun k => orgOf k.val
  let params : Env Float (g2pA d B).toKernel.sig.params := (hinv, (org, ()))
  let ins : Ins Float (g2pA d B).toKernel.sig.bufs := (AnyBuf.ofTensor x, (AnyBuf.ofTensor tile, ()))
  let gdims := [n]
  let iters := 3
  let init : Float^[n] := Tensor.ofFn fun _ => 0
  -- the proofs of the launch obligations: facts about the points, decided once (not timed)
  let t0 ← IO.monoNanosNow
  if hA : ∀ g < axesSize gdims, ∀ a : Fin d,
      PreIn 0 B (xiOf d (Bufs.get .here (Ins.views _ ins)) params.2.1 params.1 g a) then
  if hB : ∀ g < axesSize gdims, ∀ a : Fin d,
      PreIn 0 B (clampXi B (xiOf d (Bufs.get .here (Ins.views _ ins)) params.2.1 params.1 g a)) then
    let t1 ← IO.monoNanosNow
    let hpA := g2pA_callsPre d B params (Ins.views _ ins) gdims hA
    let hpB := g2pB_callsPre d B params (Ins.views _ ins) gdims hB
    let runA (out : Float^[n]) : Float^[n] :=
      launch (g2pA d B) KA hKA params ins out hpA
    let runB (out : Float^[n]) : Float^[n] :=
      launch (g2pB d B) KB hKB params ins out hpB
    let insC (pc : Int32^[n, d]) : Ins Float (g2pC d B).toKernel.sig.bufs :=
      (AnyBuf.ofTensor x, (AnyBuf.ofInt32Ranged pc, (AnyBuf.ofTensor tile, ())))
    let runC (insc : Ins Float (g2pC d B).toKernel.sig.bufs) (out : Float^[n]) : Float^[n] :=
      launch (g2pC d B) KC hKC params insc out (Kernel.Lemmas.callsPre_of_hasPre _ (hKC ▸ hC))
    let pc0 := cellPass d x hinv
    let insC0 := insC pc0
    let (ta, sa) ← timeLoop reps iters init runA lastOf
    let (tb, sb) ← timeLoop reps iters init runB lastOf
    let (tc, sc) ← timeLoop reps iters init (fun out => runC (insC (cellPass d x (hinv + 0 * lastOf out))) out) lastOf
    let (td, sd) ← timeLoop reps iters init (runC insC0) lastOf
    let (tp, _) ← timeLoop reps iters (0 : Float)
      (fun s => s * 0.5 + (ArrayType.size (cellPass d x (hinv + 0 * s)).data).toFloat) id
    let vA := Host.verdict (g2pA d B).toKernel params ins gdims [n] true
    let vB := Host.verdict (g2pB d B).toKernel params ins gdims [n] true
    let vC := Host.verdict (g2pC d B).toKernel params insC0 gdims [n] false
    let same := bits (runA init) == bits (runB init) && bits (runA init) == bits (runC insC0 init)
    let np := n.toFloat
    let (a, b, c, d') := (ta / np, tb / np, tc / np, td / np)
    IO.println s!"d={d} B={B} n={n}: (a) floorIn {fmt2 a} ns/pt, (b) clamped {fmt2 b}, (c) host pass + kernel {fmt2 c} (pass alone {fmt2 (tp / np)}), (d) kernel of (c) {fmt2 d'}; a/d {fmt2 (a / d')} (≤ 1.15), a/c {fmt2 (a / c)} (≤ 0.25), a/b {fmt2 (a / b)} (≤ 1.02); verdicts a {repr vA} b {repr vB} c {repr vC}; equal {same}; proof check {showNs (t1 - t0).toFloat}   ({sa} {sb} {sc} {sd})"
  else IO.println s!"d={d} B={B}: a clamped point is not in [0, B)"
  else IO.println s!"d={d} B={B}: a point is not in [0, B)"

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  let n := (args[1]? >>= String.toNat?).getD 1048576
  config reps n 2 8 a2x8 b2x8 c2x8 rfl rfl rfl (by decide)
  config reps n 2 16 a2x16 b2x16 c2x16 rfl rfl rfl (by decide)
  config reps n 3 8 a3x8 b3x8 c3x8 rfl rfl rfl (by decide)
  config reps n 3 16 a3x16 b3x16 c3x16 rfl rfl rfl (by decide)

end NumLean.Benchmarks.Host.CellIndexBenchmark

def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.CellIndexBenchmark.main args
