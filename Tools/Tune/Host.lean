module

public import NumLean
public import Tests.Kernel.Host.TableLayouts

/-!
# The tuner of the host

`Host.Tuning.tuner`: measures, on this machine, **NumLean's generic loops** (`instTensorRingOpsOfArrayType`) and
**the compiled kernels** (`Host.tensorRingOps32`, `Host.tensorRingOps64`) for every method of `TensorRingOps`, and
the exact dispatches of the scatter-add and of `copySlice` against NumLean's loops (`moveOps`, class `fast`), at
both precisions, through layouts of the classes of `Host.Tuning.Cls`, at sizes that grow by factors of `1.5` and
`4/3`, and writes the breakpoints of a tuning file (`Host/Tuning.lean`).

**The breakpoint of a method and a class** is the smallest measured work from which the compiled kernel is faster
at every larger measured size; no breakpoint (always the generic loop) when it is slower at the largest. The
layouts (from `Tests/Kernel/Host/TableLayouts.lean`):

| class | vectors | matrices | matrix products |
|---|---|---|---|
| `fast` | `Layout.rowMajor h(n)` | `Layout.rowMajor h(n, n)` | row-major, no batch |
| `strided` | `stride2 n` | `subMatrix n`, the vectors by `stride2 n` | `subMatrix n`, no batch |
| `many` | `Layout.rowMajor (colShape n)` | – | – |
| `other` | `Layout.colMajor (colShape n)` | – | – |

**The complex scalars** (`Complex32`, `Complex64`): the same methods of `TensorRingOps` through the contiguous
layouts (the class `fast`; the complex dispatch reads only the floor of every method, `Host.Cx.Cutoffs.ofTable`),
NumLean's generic loops against `Host.Cx.tensorRingOps32`, `Host.Cx.tensorRingOps64`; the lines `c32 …`, `c64 …`.
`gemmCols` and `gemvRows` are not measured.

The entries that are not measured (`many` and `other` of the matrix methods, a batch of products, `strided` of
`ger`) are not in the file and keep their default value. One thread; the time of a call is the best of three loops
of at least a millisecond. The whole run takes about a minute.
-/

@[expose] public section

namespace NumLean.Tools.Tune.Host

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host
open NumLean.Tests.KernelLang.Host.Table

/-- **The time of one call of `f`** in nanoseconds: the number of calls is doubled until a loop takes a
millisecond, then the best of three loops. The state goes through every call. -/
@[specialize] def time {α : Type} (init : α) (f : α → α) (sink : α → Float) : IO Float := do
  let mut x := init
  let mut iters := 1
  for _ in [0:30] do
    let t0 ← IO.monoNanosNow
    for _ in [0:iters] do
      x := f x
    let t1 ← IO.monoNanosNow
    if t1 - t0 ≥ 1000000 then break
    iters := iters * 2
  let mut best : Float := 1e30
  for _ in [0:3] do
    let t0 ← IO.monoNanosNow
    for _ in [0:iters] do
      x := f x
    let t1 ← IO.monoNanosNow
    best := min best ((t1 - t0).toFloat / iters.toFloat)
  -- keeps the result alive
  if sink x == 1.2345e300 then IO.eprintln "."
  return best

/-- One measurement: the method, the class, the work, the time. -/
abbrev Row := Tuning.Op × Tuning.Cls × Nat × Float

section

-- the methods of `TensorRingOps` need only a ring with a conjugation: the same code measures the complex scalars
variable {R Rs : Type} [RingOps R] [Star R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [inst : TensorRingOps Rs R]

/-- Data. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- The first entry of a tensor. -/
@[inline] def first (toFloat : R → Float) {m : Nat} (y : R^[m]) : Float :=
  if h : 0 < m then toFloat y[(⟨0, h⟩ : Fin m)] else 0

/-- **The methods on vectors at `n` entries of the class `cls`**, through the layout `L` of every operand, and from
`src` to `dst` for `tensorAxpySelf`. -/
@[inline] def vecOps (ofFloat : Float → R) (toFloat : R → Float) (cls : Tuning.Cls) (n : Nat)
    {r : Rank} (shape : Shape r) {N M : Nat} (L : Layout shape h(N)) (hL : L.Injective)
    (src dst : Layout shape h(M)) (hdst : dst.Injective) (hdis : Disjoint src.range dst.range) : IO (List Row) := do
  let a : R := ofFloat 0.001
  let one : R := ofFloat (1.0 + (← IO.rand 0 0).toFloat)
  let x : R^[N] := mk ofFloat N 1
  let y : R^[N] := mk ofFloat N 2
  let ones : R^[N] := Tensor.ofFn fun _ => one
  let tSum ← time (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum x L)) id
  let tDot ← time (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorDot x L y L)) id
  let tAxpy ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorAxpy a x L y L hL) (first toFloat)
  let tSelf ← time (mk ofFloat M 5) (fun d => TensorRingOps.tensorAxpySelf a d src dst hdst hdis) (first toFloat)
  let tScal ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorScal one y L hL) (first toFloat)
  let tMul ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorMul ones L y L hL) (first toFloat)
  return [(.sum, cls, n, tSum), (.dot, cls, n, tDot), (.axpy, cls, n, tAxpy), (.axpySelf, cls, n, tSelf),
    (.scal, cls, n, tScal), (.mul, cls, n, tMul)]

/-- The methods on vectors at `n` entries (a multiple of `4`) for every class. -/
@[specialize] def vecAll (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO (List Row) := do
  let n := n0 + (← IO.rand 0 0)
  let fast ← vecOps ofFloat toFloat .fast n0 h(n) (Layout.rowMajor h(n))
    (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))
    (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)) (Layout.contiguous1D n (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)) (halves_disjoint n)
  let strided ← vecOps ofFloat toFloat .strided n0 h(n) (stride2 n) (stride2_injective n) (stride2Lo n)
    (stride2Hi n) (stride2Hi_injective n) (stride2_disjoint n)
  let shape := colShape n
  let Lr : Layout shape h(shape.numel) := Layout.rowMajor shape
  let many ← vecOps ofFloat toFloat .many n0 shape Lr (FinHTupleMap.Lemmas.injective_rowMajorMap shape)
    (halfLo Lr) (halfHi Lr) (halfHi_injective (FinHTupleMap.Lemmas.injective_rowMajorMap shape)) (half_disjoint Lr)
  let Lc : Layout shape h(shape.numel) := Layout.colMajor shape
  let other ← vecOps ofFloat toFloat .other n0 shape Lc (colMajor_injective shape) (halfLo Lc) (halfHi Lc)
    (halfHi_injective (colMajor_injective shape)) (half_disjoint Lc)
  return fast ++ strided ++ many ++ other

/-- **The matrix methods on `n x n` matrices of the class `cls`**: every matrix through `amap`, every vector
through `vmap`; the products without a batch. `ger` only for the class `fast` (every matrix is of that class for
it). -/
@[inline] def matOps (ofFloat : Float → R) (toFloat : R → Float) (cls : Tuning.Cls) (n0 n : Nat) (products : Bool)
    {AN XN : Nat} (amap : Layout (h(n).prod h(n)) h(AN)) (hamap : amap.Injective)
    (vmap : Layout h(n) h(XN)) (hvmap : vmap.Injective) : IO (List Row) := do
  let a : R := ofFloat 0.001
  let half : R := ofFloat 0.5
  let A : R^[AN] := mk ofFloat AN 3
  let B : R^[AN] := mk ofFloat AN 4
  let x : R^[XN] := mk ofFloat XN 1
  let y : R^[XN] := mk ofFloat XN 2
  let w := n0 * n0
  let mut rows : List Row := []
  let tGemv ← time (mk ofFloat XN 2)
    (fun y => TensorRingOps.tensorGemv false a (some half) A amap x vmap y vmap hvmap) (first toFloat)
  let tNew ← time (0 : Float)
    (fun acc => acc + first toFloat (TensorRingOps.tensorGemvNew false a A amap x vmap)) id
  rows := rows ++ [(.gemv, cls, w, tGemv), (.gemvNew, cls, w, tNew)]
  if cls == .fast then
    let tGer ← time (mk ofFloat AN 3) (fun A => TensorRingOps.tensorGer a x vmap y vmap A amap hamap) (first toFloat)
    rows := rows ++ [(.ger, cls, w, tGer)]
  if products then
    let pmap := amap.unitBatch
    have hpmap : pmap.Injective := FinHTupleMap.Lemmas.injective_unitBatch hamap
    let tGemm ← time (mk ofFloat AN 6)
      (fun C => TensorRingOps.tensorGemm false false a (some half) A pmap B pmap C pmap hpmap) (first toFloat)
    let tGemmNew ← time (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemmNew false false a A pmap B pmap)) id
    rows := rows ++ [(.gemm, cls, w * n0, tGemm), (.gemmNew, cls, w * n0, tGemmNew)]
  return rows

/-- The matrix methods on `n x n` matrices, of the classes `fast` and `strided`. -/
@[specialize] def matAll (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) (products : Bool) :
    IO (List Row) := do
  let n := n0 + (← IO.rand 0 0)
  let fast ← matOps ofFloat toFloat .fast n0 n products (Layout.rowMajor (h(n).prod h(n)))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) (Layout.rowMajor h(n)) (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))
  let strided ← matOps ofFloat toFloat .strided n0 n products (subMatrix n) (subMatrix_injective n) (stride2 n)
    (stride2_injective n)
  return fast ++ strided

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The data movement at `n0` entries** (a multiple of `4`), the class `fast` of the keys `scatterAdd` and
`copySlice`: the scatter-add of the sums of the rows of a row-major `n0/4 x 4` matrix (`dst[i] += src[i, j]`), and
`copySlice` of a column-major `n0/4 x 4` matrix into a row-major one (a transpose); both are calls that the
compiled launches serve. `compiled`: the dispatches of the host from the threshold `0` (`Host.scatterAddAuto`,
`Host.copySliceAuto`, through the compiled members `Fs`, `Fc`); otherwise NumLean's loops. -/
@[specialize] def moveOps (ofFloat : Float → R) (toFloat : R → Float)
    (Fs : Host.Family (fun p => (scatterRedN p).toKernel) R) (Fc : Host.Family (fun r => (copyN r).toKernel) R)
    (compiled : Bool) (n0 : Nat) : IO (List Row) := do
  let a := n0 / 4 + (← IO.rand 0 0)
  let src : R^[(h(a, 4)).numel] := mk ofFloat _ 3
  let rm : Layout h(a, 4) h((h(a, 4)).numel) := FinHTupleMap.rowMajorMap h(a, 4)
  let cm : Layout h(a, 4) h((h(a, 4)).numel) := FinHTupleMap.colMajorMap h(a, 4)
  have hrm : rm.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let rows := FinHTupleMap.fstMap h(a) h(4)
  let tScatter ←
    if compiled then time (mk ofFloat a 5) (fun d => Host.scatterAddAuto Fs 0 src rm d rows) (first toFloat)
    else time (mk ofFloat a 5) (fun d => ArrayType.tensorScatterAdd src rm d rows) (first toFloat)
  let tCopy ←
    if compiled then time (mk ofFloat _ 6) (fun d => Host.copySliceAuto Fc 0 src cm d rm hrm) (first toFloat)
    else time (mk ofFloat _ 6) (fun d => ArrayType.copySlice src cm d rm hrm) (first toFloat)
  return [(.scatterAdd, .fast, n0, tScatter), (.copySlice, .fast, n0, tCopy)]

end

/-- The sizes of the vectors (multiples of `4`). -/
def vecSizes : List Nat :=
  [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 6144, 8192,
    12288, 16384, 24576, 32768, 65536, 131072]

/-- The sizes `n` of the matrices `n x n`; the products up to `128`. -/
def matSizes : List Nat := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]

/-- **The breakpoints of one method and class** from its measurements, `(work, generic, compiled)`: the smallest
work from which the compiled kernel is faster at every larger measured work. -/
def breaks (ms : List (Nat × Float × Float)) : Tuning.Breaks :=
  let ms := ms.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  -- from the largest size down: the last size at which the compiled kernel stops being faster
  let rec go : List (Nat × Float × Float) → Option Nat → Option Nat
    | [], acc => acc
    | (w, g, c) :: rest, acc => if c < g then go rest (some w) else acc
  match go ms.reverse none with
  | some w => #[(w, 1)]
  | none => #[]

/-- The measurements of one implementation of one precision, given its three families of measurements. -/
def measureWith (vec : Nat → IO (List Row)) (mat : Nat → Bool → IO (List Row)) (move : Nat → IO (List Row)) :
    IO (List Row) := do
  let mut rows : List Row := []
  for n in vecSizes do
    rows := rows ++ (← vec n) ++ (← move n)
  for n in matSizes do
    rows := rows ++ (← mat n (decide (n ≤ 128)))
  return rows

/-- The measurements of one precision (`f32` or not) by one implementation (`compiled` or the generic loops). -/
def measureAll (f32 : Bool) (compiled : Bool) : IO (List Row) :=
  match f32, compiled with
  | true, false =>
    measureWith (vecAll (R := Float32) (inst := instTensorRingOpsOfArrayType) Float.toFloat32 Float32.toFloat)
      (matAll (R := Float32) (inst := instTensorRingOpsOfArrayType) Float.toFloat32 Float32.toFloat)
      (moveOps (Rs := Buffer Float32) Float.toFloat32 Float32.toFloat scatterRedN.host32 copyN.host32 false)
  | true, true =>
    measureWith (vecAll (inst := Host.tensorRingOps32) Float.toFloat32 Float32.toFloat)
      (matAll (inst := Host.tensorRingOps32) Float.toFloat32 Float32.toFloat)
      (moveOps (Rs := Buffer Float32) Float.toFloat32 Float32.toFloat scatterRedN.host32 copyN.host32 true)
  | false, false =>
    measureWith (vecAll (R := Float64) (inst := instTensorRingOpsOfArrayType) id id)
      (matAll (R := Float64) (inst := instTensorRingOpsOfArrayType) id id)
      (moveOps (Rs := Buffer Float64) id id scatterRedN.host64 copyN.host64 false)
  | false, true =>
    measureWith (vecAll (inst := Host.tensorRingOps64) id id) (matAll (inst := Host.tensorRingOps64) id id)
      (moveOps (Rs := Buffer Float64) id id scatterRedN.host64 copyN.host64 true)

/-- A complex number from a float: the float, and half of it as the imaginary part. -/
def c32 (x : Float) : Complex32 := ⟨x.toFloat32, (0.5 * x).toFloat32⟩

/-- A complex number from a float (see `c32`). -/
def c64 (x : Float) : Complex64 := ⟨x, 0.5 * x⟩

/-- The measurements of a complex scalar (`c32` or not) by one implementation (`compiled`: `Host.Cx.tensorRingOps32`,
`Host.Cx.tensorRingOps64`; otherwise NumLean's generic loops): the methods of `TensorRingOps` only. -/
def measureComplex (is32 : Bool) (compiled : Bool) : IO (List Row) :=
  let none3 : Nat → IO (List Row) := fun _ => pure []
  match is32, compiled with
  | true, false =>
    measureWith (vecAll (R := Complex32) (inst := instTensorRingOpsOfArrayType) c32 (·.re.toFloat))
      (matAll (R := Complex32) (inst := instTensorRingOpsOfArrayType) c32 (·.re.toFloat)) none3
  | true, true =>
    measureWith (vecAll (inst := Host.Cx.tensorRingOps32) c32 (·.re.toFloat))
      (matAll (inst := Host.Cx.tensorRingOps32) c32 (·.re.toFloat)) none3
  | false, false =>
    measureWith (vecAll (R := Complex64) (inst := instTensorRingOpsOfArrayType) c64 (·.re))
      (matAll (R := Complex64) (inst := instTensorRingOpsOfArrayType) c64 (·.re)) none3
  | false, true =>
    measureWith (vecAll (inst := Host.Cx.tensorRingOps64) c64 (·.re)) (matAll (inst := Host.Cx.tensorRingOps64) c64 (·.re))
      none3

/-- The lines of one scalar `prec` of a tuning file from its measurements by the generic loops and by the compiled
kernels: every measured method and class of `classes`. -/
def lines (prec : String) (classes : List Tuning.Cls) (gen comp : List Row) : String := Id.run do
  let mut out := ""
  for op in Tuning.Op.all do
    for cls in classes do
      let g := gen.filter fun (o, c, _, _) => o == op && c == cls
      if g.isEmpty then continue
      let ms := g.filterMap fun (_, _, w, tg) =>
        (comp.find? fun (o, c, w', _) => o == op && c == cls && w' == w).map fun (_, _, _, tc) => (w, tg, tc)
      let b := breaks ms
      out := out ++ s!"{prec} {op.name} {cls.name}" ++ (if b.isEmpty then "" else " " ++ b.toText) ++ "\n"
  return out

/-- **The text of the tuning file of this machine**: the header, and a line for every measured method and class
of the real scalars, and for every measured method (class `fast`) of the complex scalars. -/
def tune (_device : String) : IO String := do
  let mut out := Tuning.header ++ "\n"
  for (prec, f32) in [("f32", true), ("f64", false)] do
    IO.eprintln s!"numleanTune: host {prec}: the generic loops"
    let gen ← measureAll f32 false
    IO.eprintln s!"numleanTune: host {prec}: the compiled kernels"
    let comp ← measureAll f32 true
    out := out ++ lines prec Tuning.Cls.all gen comp
  -- the complex scalars choose by size only: the class `fast` (contiguous operands); `gemmCols` and `gemvRows`
  -- are not measured and keep their defaults
  for (prec, is32) in [("c32", true), ("c64", false)] do
    IO.eprintln s!"numleanTune: host {prec}: the generic loops"
    let gen ← measureComplex is32 false
    IO.eprintln s!"numleanTune: host {prec}: the compiled kernels"
    let comp ← measureComplex is32 true
    out := out ++ lines prec [.fast] gen comp
  return out

/-- **The tuner of the host**: one device, this CPU (`Host.Tuning.device`). -/
def tuner : Tuning.Tuner where
  backend := Host.Tuning.spec.backend
  version := Host.Tuning.spec.version
  devices := do return [← Host.Tuning.device]
  tune := tune

end NumLean.Tools.Tune.Host
