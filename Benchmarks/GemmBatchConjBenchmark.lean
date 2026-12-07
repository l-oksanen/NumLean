/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# Batched and conjugated GEMM at Sympert's shapes

Six kernels at `Float64` (`f64`: `Float`, `Buffer Float`, the generic instance) and at `Complex64`
(`c64`: the native instance), with nBand = 50, nG = 2000 and batch 64, in the machine-readable mode
read by `scripts/c_baseline.sh`. The script runs any command on its `--c` side, here this executable
again:

* `gemmBatchConjBenchmark --lines new`: the library side;
* `gemmBatchConjBenchmark --lines ref`: the reference side.

Each mode prints on stdout only lines `kernel n ns_per_op` (`n = 1`, `ns_per_op` is the ns of one
call: the minimum over the trials of the time of one call) and the checksums `guard <kernel> <n>
<bits>` on stderr; the two modes must print equal guards (the checksum of every entry of the result
of the call with `salt = 0`, both parts of a `Complex64`).

| kernel (`_f64`, `_c64`) | new                                              | ref                                                              | budget |
|-------------------------|--------------------------------------------------|------------------------------------------------------------------|--------|
| `bmm_small`             | `batchMatMul A B`, `[64, 50, 50]` each           | a loop of 64 single `tensorGemm false false 1 none`, slice layouts | 1.0    |
| `bmm_large`             | `batchMatMul A B`, `[64, 50, 2000] × [64, 2000, 50]` | the same loop                                                | 1.0    |
| `conj_tn`               | `conjTransposeMatMul R T`, `[2000, 50]` each     | `tensorGemmNew false false 1` on `star R`, same layouts          | 1.05   |
| `conj_nt`               | `matMulConjTranspose Y D`, `[2000, 50], [50, 50]`| `tensorGemmNew false false 1` on `star D`, same layouts          | 1.05   |
| `matmul`                | `A *ᵥ B`, `[50, 2000] × [2000, 50]`              | `Master.matMul`                                                  | 1.0    |
| `matmul_thin`           | `A *ᵥ B`, `[2000, 50] × [50, 50]`                | `Master.matMul`                                                  | 1.0    |

`Master.matMul` is the formula of `masterMatMulF64` (`Tests/Tensor/MatMulNoFill.lean`), the implementation
before the fresh-output GEMM: `tensorGemm false false 1 (some 0)` on `Tensor.replicate 0`, which
fills the destination with zeros first; here at a generic scalar, with the same body.

**Fairness.** The `bmm_*` ref is the loop of single GEMMs that `batchMatMul` replaces. It threads one
destination `C0`, which is allocated outside the timed region (with the inputs) and exclusive, so the
loop writes in place and allocates nothing, while the new side allocates its output in every call
(`tensorGemmNew`); the comparison is therefore in the reference's favour. The `conj_*` refs run the
plain product on a copy with `star` applied, prepared outside the timed region (the `star` pass is
not timed, so the ratio is of the conjugation flag against the plain kernel alone, as in the budget
1.05); the new side reads the transposed operand through a column-major layout. In the `bmm_*` and
`conj_*` kernels both sides allocate or reuse their destinations as described, and the results have
the same entries in the same row-major order, hence equal guards.

**Harness.** As in `KernelMapBenchmark`: every call gets fresh inputs, built outside the timed
region from a run-time `salt` (`@[noinline]` wrappers, sizes as arguments so that no constant is
hoisted); only the call is between the two clock reads. A trial makes `reps` calls, `reps` growing
until the timed part is at least `minTrialNs`; the kernel reports the minimum of `trials` trials
(few for `bmm_large`, which takes about a second per call at `c64`).

Run pinned to an idle core: `scripts/c_baseline.sh --bench gemm_batch_conj --lean 'env
LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/gemmBatchConjBenchmark --lines new' --c 'env
LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/gemmBatchConjBenchmark --lines ref' --budget
Benchmarks/CBaseline/gemm_batch_conj.budget`.
-/

open NumLean NumLean.Tensor

/-- A scalar type of the benchmark: the deterministic entries of the inputs and the mixing of a
scalar into a checksum (both parts of a `Complex64`). -/
structure Scalar (Ks K : Type) [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where
  val : (salt i : Nat) → K
  mix : UInt64 → K → UInt64

namespace Benchmarks.GemmBatchConjBenchmark

@[inline] def value (salt i : Nat) : Float :=
  ((i * 17 + salt * 7919 + 13) % 2048).toUInt64.toFloat / 1024.0 - 1.0

@[inline] def mixF (h : UInt64) (x : Float) : UInt64 := (h ^^^ x.toBits) * 1099511628211

def f64 : Scalar (Buffer Float) Float where
  val salt i := value salt i
  mix := mixF

def c64 : Scalar (Buffer Complex64) Complex64 where
  val salt i := ⟨value salt i, value (salt + 5) (i + 3)⟩
  mix h z := mixF (mixF h z.re) z.im

/-! ### The layout of a batch entry (`Tests/Interface/GemmBatchConj.lean`) -/

/-- The layout of batch entry `b`, seen through a rank-0 batch. -/
def slice {pb ps : Rank} {bs : Shape pb} {s : Shape ps} {n : Nat}
    (f : Layout (.prod bs s) h(n)) (b : FinHTuple bs) : Layout (.prod h() s) h(n) :=
  f.comp ((FinHTupleMap.const h() bs b.val b.isLt).pair (FinHTupleMap.id s))

theorem injective_slice {pb ps : Rank} {bs : Shape pb} {s : Shape ps} {n : Nat}
    {f : Layout (.prod bs s) h(n)} (hf : f.Injective) (b : FinHTuple bs) :
    (slice f b).Injective := by
  refine FinHTupleMap.Lemmas.injective_comp _ _ hf
    (FinHTupleMap.Lemmas.injective_of_pair ?_ (FinHTupleMap.Lemmas.injective_id _))
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

/-! ### `Master`: the formula of `masterMatMulF64` -/

namespace Master

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K]

/-- `A *ᵥ B` as before the fresh-output GEMM: `tensorGemm … (some 0)` on `Tensor.replicate 0`. -/
@[inline] def matMul (n k m : Nat) (A : Tensor K (Fin n × Fin k)) (B : Tensor K (Fin k × Fin m)) :
    Tensor K (Fin n × Fin m) :=
  let amap := ((Layout.rowMajor h(n, k)).cast h(n, k) _).unitBatch
  let bmap := ((Layout.rowMajor h(k, m)).cast h(k, m) _).unitBatch
  let cmap := ((Layout.rowMajor h(n, m)).cast h(n, m) _).unitBatch
  ofFlat (TensorRingOps.tensorGemm (Ks := Ks) false false (1 : K) (some 0)
    A.flat amap B.flat bmap (Tensor.replicate (I := Fin (n * m * 1)) (0 : K)) cmap
    (by grind))

end Master

section Kernels

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K]

/-- A matrix of `a × b` deterministic entries. -/
@[inline] def mk2 (S : Scalar Ks K) (salt a b : Nat) : Tensor K (Fin a × Fin b) :=
  Tensor.ofFn fun x : Fin a × Fin b => S.val salt (x.1.val * b + x.2.val)

/-- A tensor of `a × b × c` deterministic entries. -/
@[inline] def mk3 (S : Scalar Ks K) (salt a b c : Nat) : Tensor K (Fin a × Fin b × Fin c) :=
  Tensor.ofFn fun x : Fin a × Fin b × Fin c =>
    S.val salt ((x.1.val * b + x.2.1.val) * c + x.2.2.val)

/-- `x` with `star` applied to every entry. -/
@[inline] def starT {a b : Nat} (x : Tensor K (Fin a × Fin b)) : Tensor K (Fin a × Fin b) :=
  Tensor.ofFn fun i : Fin a × Fin b => star (x[i.1, i.2])

/-- The loop of single GEMMs that `batchMatMul` replaces: one `tensorGemm … none` per batch entry on
the slice layouts, threading the destination `C0`. -/
@[inline] def loopBmm (nS nI nJ nL : Nat) (A : Tensor K (Fin nS × Fin nI × Fin nJ))
    (B : Tensor K (Fin nS × Fin nJ × Fin nL)) (C0 : Tensor K (Fin (nS * (nI * nL) * 1))) :
    Tensor K (Fin (nS * (nI * nL) * 1)) :=
  let amap := (Layout.rowMajor h(nS, nI, nJ)).cast h(nS, nI, nJ) _
  let bmap := (Layout.rowMajor h(nS, nJ, nL)).cast h(nS, nJ, nL) _
  let cmap := (Layout.rowMajor h(nS, nI, nL)).cast h(nS, nI, nL) h(nS * (nI * nL) * 1) rfl
    (by simp [HTuple.numel])
  let hc : cmap.Injective :=
    FinHTupleMap.Lemmas.injective_of_cast rfl (by simp [HTuple.numel])
      (FinHTupleMap.Lemmas.injective_rowMajorMap _)
  (NumLean.entries ((0 : Shape _)...h(nS))).foldl (fun acc e =>
    let b : FinHTuple h(nS) := FinHTuple.ofEntry e
    TensorRingOps.tensorGemm (Ks := Ks) false false (1 : K) none A.flat (slice amap b)
      B.flat (slice bmap b) acc (slice cmap b) (injective_slice hc b)) C0

/-- `Aᵀ B` on the operands as given: the layouts of `conjTransposeMatMul`, no conjugation. -/
@[inline] def plainTN (nI nJ nL : Nat) (A : Tensor K (Fin nJ × Fin nI))
    (B : Tensor K (Fin nJ × Fin nL)) :=
  let amap := ((Layout.colMajor h(nI, nJ)).cast h(nI, nJ) h(nJ * nI * 1) rfl
    (by simp [HTuple.numel]; ring)).unitBatch
  let bmap := ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) _).unitBatch
  TensorRingOps.tensorGemmNew (Ks := Ks) false false (1 : K) A.flat amap B.flat bmap

/-- `A Bᵀ` on the operands as given: the layouts of `matMulConjTranspose`, no conjugation. -/
@[inline] def plainNT (nI nJ nL : Nat) (A : Tensor K (Fin nI × Fin nJ))
    (B : Tensor K (Fin nL × Fin nJ)) :=
  let amap := ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) _).unitBatch
  let bmap := ((Layout.colMajor h(nJ, nL)).cast h(nJ, nL) h(nL * nJ * 1) rfl
    (by simp [HTuple.numel]; ring)).unitBatch
  TensorRingOps.tensorGemmNew (Ks := Ks) false false (1 : K) A.flat amap B.flat bmap

/-! ### Checksums -/

/-- Entry `i` of the row-major flattening of `x`, `0` out of range. -/
@[inline] def entry {I : Type} {n : Nat} [IndexType I n] (x : Tensor K I) (i : Nat) : K :=
  if h : i < n then x[(IndexType.fromFin ⟨i, h⟩ : I)] else 0

/-- A cheap sample of a result (three entries): the sink of the timed calls. -/
@[inline] def sample {I : Type} {n : Nat} [IndexType I n] (S : Scalar Ks K) (x : Tensor K I) :
    UInt64 :=
  S.mix (S.mix (S.mix 14695981039346656037 (entry x 0)) (entry x (n / 2))) (entry x (n - 1))

/-- The checksum of every entry of a result. -/
@[inline] def checksum {I : Type} {n : Nat} [IndexType I n] (S : Scalar Ks K) (x : Tensor K I) :
    UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for i in [0:n] do
    h := S.mix h (entry x i)
  return h

end Kernels

/-! ### Harness -/

/-- A trial is at least this long (ns of the timed calls). -/
def minTrialNs : Nat := 30000000

/-- `fixed d x`: `x` with `d` decimals (`x ≥ 0`). -/
def fixed (d : Nat) (x : Float) : String :=
  let scale := (10 ^ d : Nat).toFloat
  let t := (x.abs * scale).round.toUInt64.toNat
  let digits := toString (t % 10 ^ d)
  s!"{t / 10 ^ d}." ++ "".pushn '0' (d - digits.length) ++ digits

/-- `reps` calls of `go` on fresh inputs `prep salt` (salts `s0, s0 + 1, …`), the timed part being
the calls only; returns the elapsed ns of the calls and the xor of the samples. -/
@[inline] def trial {α β : Type} (prep : Nat → α) (go : α → β) (smp : β → UInt64) (reps s0 : Nat) :
    IO (Nat × UInt64) := do
  let mut total := 0
  let mut sink : UInt64 := 0
  for r in [0:reps] do
    let a := prep (s0 + r)
    let t0 ← IO.monoNanosNow
    let b := go a
    let t1 ← IO.monoNanosNow
    total := total + (t1 - t0)
    sink := sink ^^^ smp b
  return (total, sink)

/-- Times the kernel `go`: prints `name 1 ns_per_call` on stdout, and the guard and the xor of the
samples (keeps the calls alive) on stderr. `guard` is the checksum of the result of the call with
`salt = 0`. -/
@[inline] def timeKernel {α β : Type} (name : String) (trials : Nat) (prep : Nat → α) (go : α → β)
    (smp : β → UInt64) (guard : β → UInt64) : IO Unit := do
  IO.eprintln s!"guard {name} 1 {guard (go (prep 0))}"
  let mut reps := 1
  let mut salt := 1
  let mut sink : UInt64 := 0
  let mut done := false
  while !done do
    let (ns, s) ← trial prep go smp reps salt
    salt := salt + reps
    sink := sink ^^^ s
    if ns ≥ minTrialNs then done := true
    else reps := reps * (if ns * 8 < minTrialNs then 8 else 2)
  let mut best : Nat := 0
  for k in [0:trials] do
    let (ns, s) ← trial prep go smp reps salt
    salt := salt + reps
    sink := sink ^^^ s
    if k == 0 || ns < best then best := ns
  let perOp := Float.ofNat best / Float.ofNat reps
  IO.eprintln s!"sink {name} 1 {sink}"
  IO.println s!"{name} 1 {fixed 1 perOp}"

/-! ### The suites

`new = true` is the library side, `new = false` the reference side. The sizes are arguments, so no
constant is hoisted out of a kernel. -/

section Suite

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K]

@[inline] def suite (S : Scalar Ks K) (sfx : String) (new : Bool) (nb ng bt : Nat) : IO Unit := do
  -- `bmm_small`, `bmm_large`: `[bt, nI, nJ] × [bt, nJ, nL]`
  for (name, nI, nJ, nL, trials) in
      [(s!"bmm_small_{sfx}", nb, nb, nb, 15), (s!"bmm_large_{sfx}", nb, ng, nb, 3)] do
    if new then
      timeKernel name trials
        (fun salt => (mk3 S (2 * salt) bt nI nJ, mk3 S (2 * salt + 1) bt nJ nL))
        (fun p => p.1.batchMatMul p.2) (sample S) (checksum S)
    else
      timeKernel name trials
        (fun salt => (mk3 S (2 * salt) bt nI nJ, mk3 S (2 * salt + 1) bt nJ nL,
          Tensor.replicate (I := Fin (bt * (nI * nL) * 1)) (0 : K)))
        (fun p => loopBmm bt nI nJ nL p.1 p.2.1 p.2.2) (sample S) (checksum S)
  -- `conj_tn`: `Rᴴ T` with `R T : [ng, nb]`
  if new then
    timeKernel s!"conj_tn_{sfx}" 15
      (fun salt => (mk2 S (2 * salt) ng nb, mk2 S (2 * salt + 1) ng nb))
      (fun p => p.1.conjTransposeMatMul p.2) (sample S) (checksum S)
  else
    timeKernel s!"conj_tn_{sfx}" 15
      (fun salt => (starT (mk2 S (2 * salt) ng nb), mk2 S (2 * salt + 1) ng nb))
      (fun p => plainTN nb ng nb p.1 p.2) (sample S) (checksum S)
  -- `conj_nt`: `Y Dᴴ` with `Y : [ng, nb]`, `D : [nb, nb]`
  if new then
    timeKernel s!"conj_nt_{sfx}" 15
      (fun salt => (mk2 S (2 * salt) ng nb, mk2 S (2 * salt + 1) nb nb))
      (fun p => p.1.matMulConjTranspose p.2) (sample S) (checksum S)
  else
    timeKernel s!"conj_nt_{sfx}" 15
      (fun salt => (mk2 S (2 * salt) ng nb, starT (mk2 S (2 * salt + 1) nb nb)))
      (fun p => plainNT ng nb nb p.1 p.2) (sample S) (checksum S)
  -- `matmul`: `[nb, ng] × [ng, nb]`; `matmul_thin`: `[ng, nb] × [nb, nb]`
  for (name, n, k, m) in [(s!"matmul_{sfx}", nb, ng, nb), (s!"matmul_thin_{sfx}", ng, nb, nb)] do
    if new then
      timeKernel name 15 (fun salt => (mk2 S (2 * salt) n k, mk2 S (2 * salt + 1) k m))
        (fun p => p.1 *ᵥ p.2 : _ → Tensor K (Fin n × Fin m)) (sample S) (checksum S)
    else
      timeKernel name 15 (fun salt => (mk2 S (2 * salt) n k, mk2 S (2 * salt + 1) k m))
        (fun p => Master.matMul n k m p.1 p.2) (sample S) (checksum S)

end Suite

@[noinline] def runF64 (new : Bool) (nb ng bt : Nat) : IO Unit := suite f64 "f64" new nb ng bt

@[noinline] def runC64 (new : Bool) (nb ng bt : Nat) : IO Unit := suite c64 "c64" new nb ng bt

/-- Sympert's shapes: nBand = 50, nG = 2000, batch 64. -/
def run (args : List String) : IO UInt32 := do
  let go (new : Bool) : IO UInt32 := do
    runF64 new 50 2000 64
    runC64 new 50 2000 64
    return 0
  match args with
  | ["--lines", "new"] => go true
  | ["--lines", "ref"] => go false
  | _ =>
    IO.eprintln "usage: gemmBatchConjBenchmark --lines (new|ref)"
    return 2

end Benchmarks.GemmBatchConjBenchmark

def main (args : List String) : IO UInt32 :=
  Benchmarks.GemmBatchConjBenchmark.run args
