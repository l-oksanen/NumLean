module

public import NumLean
public import NumLean.Kernel.Host.ComplexAuto

/-!
# Timings of the complex `TensorRingOps` on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.ComplexBench [REPS [vec | mat | all [MAXVEC [MAXMAT]]]]`
builds and runs it. One thread.

**Every method of `TensorRingOps`**, at `Complex32` and `Complex64`, through row-major layouts: vectors of
`n = 4, 64, 1000, 10^5, 10^7` entries (`tensorSum`, `tensorDot`, `tensorAxpy`, `tensorAxpySelf` on the two
halves, `tensorScal`, `tensorMul`), matrices `n x n` for `n = 16, 64, 288, 1000` (`tensorGemv` and
`tensorGemvNew`, `tensorGer`, `tensorGemm` and `tensorGemmNew`, without conjugation and without `beta`), for each
structure (the columns of `vecs32`, `vecs64`, `mats32`, `mats64`):

* `compiled`: `Host.Cx.tensorRingOps32`, `Host.Cx.tensorRingOps64` (the compiled complex kernels);
* `loops`: NumLean's generic loops, named (`instTensorRingOpsOfArrayType`);
* `instance`: the `TensorRingOps` instance of the scalar, found by instance search: what user code runs. Its code
  is `Host.Cx.tensorRingOpsAuto32`, `Host.Cx.tensorRingOpsAuto64` (the loops below the cutoffs of
  `Host/ComplexAuto.lean`, the compiled kernels from them on; `@[csimp]`, `Scalar/Model/Float.lean`).

Every number is the best of `REPS` measurements (default 5; at most 2 for a call of more than `10^8` complex
operations); a measurement of a small size is the time of a loop of calls divided by their number. An update in
place runs on a tensor that only the loop holds, built outside the measurement. **The timing functions take the
structure as an instance argument and are specialised to it**: this is the code of a program that has the
structure as its instance (a structure passed as a value runs its generic code, without specialisation, which is
several times slower for the operations that allocate). The structures compute the same
bits (`Host.Cx.Lemmas.tensorRingOps_eq_generic`), and the checksums printed are equal.

The same operations of OpenBLAS are timed by `Tests/Kernel/Host/ComplexOpenBLAS.c`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.ComplexBench

open NumLean.KernelLang NumLean NumLean.Tensor

/-- The time of `iters` runs of `f` from `init r`, in nanoseconds per run: the best of `reps` measurements. The
state of the measurement `r` is built before its clock starts. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : Nat → α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for r in [0:reps] do
    let mut x := init r
    let t0 ← IO.monoNanosNow
    for _ in [0:iters] do
      x := f x
    let t1 ← IO.monoNanosNow
    acc := sink x
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

/-- The number of calls of a measurement for a problem of `work` complex operations. -/
def itersFor (work : Nat) : Nat := max 1 (min 200000 (20000000 / max 1 work))

/-- The measurements of a problem of `work` complex operations: at most 2 when a call is long. -/
def repsFor (reps work : Nat) : Nat := if work > 100000000 then min reps 2 else reps

/-- A time in a readable unit. -/
def showNs (t : Float) : String :=
  let f (x : Float) : String :=
    let n := (x * 100).round.toUInt64.toNat
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else if t < 1e9 then s!"{f (t / 1e6)} ms"
  else s!"{f (t / 1e9)} s"

section

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks]

/-- A scalar of the timings: its name, its parts from floats and its real part as a float. -/
structure Sc (R K : Type) [ROps R] [RCOps R K] where
  name : String
  ofFloat : Float → R
  toFloat : R → Float

/-- Data with parts in `[-2, 2]`. -/
@[specialize] def mk (S : Sc R K) (n seed : Nat) : Tensor K (Fin n) :=
  Tensor.ofFn fun i => RCOps.make
    (S.ofFloat ((Float.ofNat (((2 * i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001))
    (S.ofFloat ((Float.ofNat (((2 * i.val + 1 + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001))

/-- Data of modulus one (for the entry-wise product, which a loop of calls repeats). -/
@[specialize] def mkUnit (S : Sc R K) (n : Nat) : Tensor K (Fin n) :=
  Tensor.ofFn fun i => if i.val % 2 == 0 then RCOps.make (S.ofFloat 0.6) (S.ofFloat 0.8)
    else RCOps.make (S.ofFloat 0.8) (S.ofFloat (-0.6))

/-- The real part of the first entry. -/
@[inline] def first (S : Sc R K) {n : Nat} (x : Tensor K (Fin n)) : Float :=
  if h : 0 < n then S.toFloat (RCOps.re x[(⟨0, h⟩ : Fin n)]) else 0

/-- One line of the table. -/
def line (S : Sc R K) (method : String) (n : Nat) (cols : List (String × Float × Float)) : IO Unit :=
  IO.println (s!"{method} {S.name} n = {n}: " ++ ", ".intercalate (cols.map fun (nm, t, _) => s!"{nm} {showNs t}") ++
    "   (checksums" ++ String.join (cols.map fun (_, _, c) => s!" {c}") ++ ")")

/-- A contiguous half of a vector and the other half do not meet. -/
theorem halves_disjoint (n : Nat) :
    Disjoint (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)).range
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega)).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < n := by simpa using i.isLt
  simp only [Layout.contiguous1D, FinHTupleMap.Lemmas.eval_contiguous1D] at h
  simp at h
  omega

/-- The names of the methods on vectors, in the order of `vecs`. -/
def vecNames : List String := ["sum", "dot", "axpy", "axpySelf", "scal", "mul"]

/-- The names of the methods on matrices, in the order of `mats`. -/
def matNames : List String := ["gemv", "gemvNew", "ger", "gemm", "gemmNew"]

/-- The methods of the structure `A` on vectors of `n` entries: the time and the checksum of each, in the order
of `vecNames`. The structure is an instance argument, so that the function is specialised to it as the code of a
program that uses it as its instance is. -/
@[specialize] def vecs (S : Sc R K) [A : TensorRingOps Ks K] (reps n : Nat) : IO (List (Float × Float)) := do
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  let x : Tensor K (Fin n) := mk S n 1
  let y : Tensor K (Fin n) := mk S n 2
  let u : Tensor K (Fin n) := mkUnit S n
  let a : K := RCOps.make (S.ofFloat 0.6) (S.ofFloat 0.8)
  let b : K := RCOps.make (S.ofFloat 0.001) (S.ofFloat (-0.002))
  let iters := itersFor n
  let reps := repsFor reps n
  let src : Layout h(n) h(2 * n) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(n) h(2 * n) := Layout.contiguous1D n (by omega)
  have hdst : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)
  let r0 ← timeLoop reps iters (fun _ => (0 : Float))
    (fun acc => acc + S.toFloat (RCOps.re (A.tensorSum x row))) id
  let r1 ← timeLoop reps iters (fun _ => (0 : Float))
    (fun acc => acc + S.toFloat (RCOps.re (A.tensorDot x row y row))) id
  let r2 ← timeLoop reps iters (fun r => mk S n (2 + r)) (fun y => A.tensorAxpy b x row y row hrow) (first S)
  let r3 ← timeLoop reps iters (fun r => mk S (2 * n) (3 + r))
    (fun d => A.tensorAxpySelf b d src dst hdst (halves_disjoint n)) (first S)
  let r4 ← timeLoop reps iters (fun r => mk S n (2 + r)) (fun y => A.tensorScal a y row hrow) (first S)
  let r5 ← timeLoop reps iters (fun r => mk S n (2 + r)) (fun y => A.tensorMul u row y row hrow) (first S)
  pure [r0, r1, r2, r3, r4, r5]

/-- The methods of the structure `A` on `n x n` matrices: the time and the checksum of each, in the order of
`matNames`. -/
@[specialize] def mats (S : Sc R K) [A : TensorRingOps Ks K] (reps n : Nat) : IO (List (Float × Float)) := do
  let rows : Shape _ := h(n)
  let cols : Shape _ := h(n)
  let amap : Layout (rows.prod cols) h((rows.prod cols).numel) := Layout.rowMajor _
  have ha : amap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let vmap : Layout h(n) h(n) := Layout.rowMajor _
  have hv : vmap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let M : Tensor K (Fin (rows.prod cols).numel) := mk S _ 3
  let x : Tensor K (Fin n) := mk S n 1
  let y : Tensor K (Fin n) := mk S n 2
  let alpha : K := RCOps.make (S.ofFloat 0.001) (S.ofFloat (-0.002))
  let (bs, is, js, ks) := (h(1), h(n), h(n), h(n))
  let gA : Tensor K (Fin (bs.prod (is.prod ks)).numel) := mk S _ 3
  let gB : Tensor K (Fin (bs.prod (ks.prod js)).numel) := mk S _ 4
  let gamap : Layout (bs.prod (is.prod ks)) h((bs.prod (is.prod ks)).numel) := Layout.rowMajor _
  let gbmap : Layout (bs.prod (ks.prod js)) h((bs.prod (ks.prod js)).numel) := Layout.rowMajor _
  let gcmap : Layout (bs.prod (is.prod js)) h((bs.prod (is.prod js)).numel) := Layout.rowMajor _
  have hc : gcmap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let i2 := itersFor (n * n)
  let i3 := itersFor (n * n * n)
  let r2 := repsFor reps (n * n)
  let r3 := repsFor reps (n * n * n)
  let t0 ← timeLoop r2 i2 (fun r => mk S n (2 + r)) (fun y => A.tensorGemv false alpha none M amap x vmap y vmap hv)
    (first S)
  let t1 ← timeLoop r2 i2 (fun _ => (0 : Float))
    (fun acc => acc + first S (A.tensorGemvNew false alpha M amap x vmap)) id
  let t2 ← timeLoop r2 i2 (fun r => mk S (rows.prod cols).numel (3 + r))
    (fun M => A.tensorGer alpha x vmap y vmap M amap ha) (first S)
  let t3 ← timeLoop r3 i3 (fun r => mk S (bs.prod (is.prod js)).numel (5 + r))
    (fun C => A.tensorGemm false false alpha none gA gamap gB gbmap C gcmap hc) (first S)
  let t4 ← timeLoop r3 i3 (fun _ => (0 : Float))
    (fun acc => acc + first S (A.tensorGemmNew false false alpha gA gamap gB gbmap)) id
  pure [t0, t1, t2, t3, t4]

/-- The lines of the table for the methods `names` at the size `n`: one column per structure. -/
def table (S : Sc R K) (names : List String) (n : Nat) (cols : List (String × List (Float × Float))) : IO Unit := do
  for (m, i) in names.zipIdx do
    line S m n (cols.map fun (nm, rs) => (nm, (rs.getD i (0, 0)).1, (rs.getD i (0, 0)).2))

end

/-- `Complex32`. -/
def sc32 : Sc Float32 Complex32 := { name := "Complex32", ofFloat := Float.toFloat32, toFloat := Float32.toFloat }

/-- `Complex64`. -/
def sc64 : Sc Float64 Complex64 := { name := "Complex64", ofFloat := id, toFloat := id }

/-- The methods on vectors at `Complex32`: one column per structure. -/
def vecs32 (reps n : Nat) : IO Unit := do
  let c ← vecs sc32 (A := Host.Cx.tensorRingOps32) reps n
  let i ← vecs sc32 (A := (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32)) reps n
  let a ← vecs sc32 (A := (inferInstance : TensorRingOps (Buffer Complex32) Complex32)) reps n
  table sc32 vecNames n [("compiled", c), ("loops", i), ("instance", a)]

/-- The methods on vectors at `Complex64`: one column per structure. -/
def vecs64 (reps n : Nat) : IO Unit := do
  let c ← vecs sc64 (A := Host.Cx.tensorRingOps64) reps n
  let i ← vecs sc64 (A := (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64)) reps n
  let a ← vecs sc64 (A := (inferInstance : TensorRingOps (Buffer Complex64) Complex64)) reps n
  table sc64 vecNames n [("compiled", c), ("loops", i), ("instance", a)]

/-- The methods on matrices at `Complex32`: one column per structure. -/
def mats32 (reps n : Nat) : IO Unit := do
  let c ← mats sc32 (A := Host.Cx.tensorRingOps32) reps n
  let i ← mats sc32 (A := (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32)) reps n
  let a ← mats sc32 (A := (inferInstance : TensorRingOps (Buffer Complex32) Complex32)) reps n
  table sc32 matNames n [("compiled", c), ("loops", i), ("instance", a)]

/-- The methods on matrices at `Complex64`: one column per structure. -/
def mats64 (reps n : Nat) : IO Unit := do
  let c ← mats sc64 (A := Host.Cx.tensorRingOps64) reps n
  let i ← mats sc64 (A := (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64)) reps n
  let a ← mats sc64 (A := (inferInstance : TensorRingOps (Buffer Complex64) Complex64)) reps n
  table sc64 matNames n [("compiled", c), ("loops", i), ("instance", a)]

end NumLean.Tests.KernelLang.Host.ComplexBench

open NumLean.Tests.KernelLang.Host.ComplexBench in
/-- The timings: `[REPS [vec | mat | all [MAXVEC [MAXMAT]]]]`. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  let what := args.getD 1 "all"
  let maxVec := ((args.getD 2 "").toNat?).getD 10000000
  let maxMat := ((args.getD 3 "").toNat?).getD 1000
  if what == "vec" || what == "all" then
    for n in [4, 64, 1000, 100000, 10000000] do
      if n ≤ maxVec then
        vecs32 reps n
        vecs64 reps n
  if what == "mat" || what == "all" then
    for n in [16, 64, 288, 1000] do
      if n ≤ maxMat then
        mats32 reps n
        mats64 reps n
