/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean.Sparse
import NumLean

/-!
# Benchmark of the element access of the sparse formats, against C loops

`A[i, j]` of a `CsrMatrix` and `v[i]` of a `SparseVector` against the plain C loops of
`Benchmarks/CBaseline/sparse/access.c`, which builds the same matrices and the same queries with the same generators.
The budget is 1.5 times the C loop (`Benchmarks/CBaseline/sparse/access.budget`). Every kernel has the pointers
and the indices at both storage widths (forced with `SparseMatrix.ofBuffers` and `IndexArray.ofBuffer` at `UInt32` and
at `UInt64` buffers, since `IndexArray.ofFn` would choose 32 bits for both).

The generators are the xorshift64 of `SparseBenchmark.lean` (`nextRand`), and a draw `s` becomes
`(s >>> 11) / 2^53 ∈ [0, 1)`; the C side has the same constants and the same order of draws.

## Kernels

Each is measured as `<kernel>_i32` and `<kernel>_i64`. A pass is a `@[noinline]` function that computes a checksum
(it takes a token, so that nothing is shared between passes), and a timed run is `inner` passes. The line is
`kernel n ns_per_op` on stdout, `ns_per_op` the minimum over the runs of the time of a run, divided by
`inner * n` (six decimals); the checksum of the last run (the sum of the checksums of its passes) goes to stderr
as `guard <kernel> <bits>`, equal to the C side's. Everything else goes to stderr.

* `csr_get_random`: `n = 10^6` reads `A[i, j]` of the 5-point Laplacian of a `g × g` grid (`g = 1000`: `10^6` rows,
  `4 996 000` entries), at the positions of a list of queries made before the timing, in the index types that the
  access takes (`Fin` values, so the timed loop converts nothing). A query is a row `i` drawn
  from the stream of the queries and the column `i + d`, `d` one of `-g, -1, 0, 1, g` (stored) and `2, -2, 3` (not
  stored; the column is `i` if `i + d` leaves the matrix), drawn from the same stream. Each read is a binary search
  in its row; the sum of the read values is the checksum.
* `spvec_get_random`: `n = 10^6` reads `v[i]` of a sparse vector of length `10^7` that stores the positions `p` whose
  draw `(s >>> 11) % 10` is `0` (about `10^6` of them), the values `2 u - 1` of the stream of the values, at
  positions drawn uniformly from the stream of the queries; the sum of the read values is the checksum.
* `csr_elem_matvec`: the sum over all `i, j` of `A[i, j] * x[j]` by element access in a `for_all` loop, on the
  Laplacian of a `64 × 64` grid (`m = 4096` rows), the vector `x` the entries `2 u - 1` of its stream. `n` is the
  number of rows, so `ns_per_op` is the time of a row, `m` reads. The matrix is small enough for the full `i, j` loop.
* `csr_matvec`: the product `A *ᵥ x` (`SparseMatrix.matVecMul`) on the same matrix and `x`, `inner = 500` products per
  run, `n` the number of rows; the ratio of the two kernels is the cost of reading the entries one by one. The
  checksum is three entries of the product and the token, as in `SparseBenchmark.lean`.

Before the timing the two widths are checked to give the same sums, and the row sums of the element loop to be
bit-identical to the product (the element loop adds zeros for the positions that are not stored, which changes no bit).

## Usage

`sparseIndexBench --lines [--quick] [runs]`: `--quick` uses a `30 × 30` grid, `10^4` queries, a vector of length
`10^5` and an `8 × 8` grid for the element loop, to check the format; `runs` defaults to 10. Run only through
`scripts/bench_sparse.sh access`, on an idle machine.

The code is in this file, not in a module that it imports: Lake builds the root module of an executable and the
modules of the libraries of the lakefile, and the lakefile has no library for the benchmarks.
-/

open NumLean

namespace Benchmarks.SparseIndexBench

/-! ### The generators (those of `SparseBenchmark.lean`) -/

/-- The xorshift64 step of `FmaBenchmark`. -/
@[inline] def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- The draw `s` as a number in `[0, 1)`, exactly: `(s >>> 11) / 2^53`. -/
@[inline] def unit (s : UInt64) : Float := (s >>> 11).toFloat / 9007199254740992.0

/-- The seeds of the streams: the values, the vector, the positions of the sparse vector, the queries. -/
def seedValues : UInt64 := 0x9E3779B97F4A7C15
def seedVector : UInt64 := 0xD1B54A32D192ED03
def seedPositions : UInt64 := 88172645463325252
def seedQueries : UInt64 := 0xA24BAED4963EE407

/-- The arrays of a matrix at both widths, as the C side builds them, and its values and the vector. -/
structure Raw where
  n : Nat
  ptr32 : Buffer UInt32
  ptr64 : Buffer UInt64
  idx32 : Buffer UInt32
  idx64 : Buffer UInt64
  vals : FloatArray
  x : FloatArray

namespace Raw

/-- The empty arrays of a matrix with `n` rows and about `cap` entries, and the vector `x`. -/
def empty (n cap : Nat) : Raw :=
  let p32 := (Buffer.emptyWithCapacity (n + 1) : Buffer UInt32)
  let p64 := (Buffer.emptyWithCapacity (n + 1) : Buffer UInt64)
  let x := Id.run do
    let mut s := seedVector
    let mut x := FloatArray.emptyWithCapacity n
    for _ in [0:n] do
      s := nextRand s
      x := x.push (2.0 * unit s - 1.0)
    return x
  { n, ptr32 := p32.push 0, ptr64 := p64.push 0, idx32 := Buffer.emptyWithCapacity cap,
    idx64 := Buffer.emptyWithCapacity cap, vals := FloatArray.emptyWithCapacity cap, x }

/-- Store an entry of the current row. -/
@[inline] def addEntry (r : Raw) (c : Nat) (v : Float) : Raw :=
  { r with idx32 := r.idx32.push c.toUInt32, idx64 := r.idx64.push c.toUInt64, vals := r.vals.push v }

/-- Close the current row: the next pointer is the number of entries so far. -/
@[inline] def endRow (r : Raw) : Raw :=
  let k := r.vals.size
  { r with ptr32 := r.ptr32.push k.toUInt32, ptr64 := r.ptr64.push k.toUInt64 }

end Raw

/-- The 5-point Laplacian of the `g × g` grid, row by row, the columns of a row increasing:
`i - g`, `i - 1`, `i`, `i + 1`, `i + g` (those inside the grid). -/
def laplace5 (g : Nat) : Raw := Id.run do
  let n := g * g
  let mut r := Raw.empty n (5 * n)
  for row in [0:g] do
    for col in [0:g] do
      let i := row * g + col
      if row > 0 then r := r.addEntry (i - g) (-1.0)
      if col > 0 then r := r.addEntry (i - 1) (-1.0)
      r := r.addEntry i 4.0
      if col + 1 < g then r := r.addEntry (i + 1) (-1.0)
      if row + 1 < g then r := r.addEntry (i + g) (-1.0)
      r := r.endRow
  return r

/-- The matrix with the 32-bit arrays. -/
def matrix32 (r : Raw) : IO (CsrMatrix Float64 (Fin r.n) (Fin r.n)) := do
  if hp : r.ptr32.size = r.n + 1 then
    let vals : Tensor Float64 (Fin r.idx32.size) := Tensor.ofFn fun i => r.vals[i.1]!
    match SparseMatrix.ofBuffers (o := .rows) r.ptr32 hp r.idx32 rfl vals with
    | some A => pure A
    | none => throw (IO.userError "matrix32: the arrays do not satisfy the invariant")
  else throw (IO.userError "matrix32: wrong number of pointers")

/-- The matrix with the 64-bit arrays. -/
def matrix64 (r : Raw) : IO (CsrMatrix Float64 (Fin r.n) (Fin r.n)) := do
  if hp : r.ptr64.size = r.n + 1 then
    let vals : Tensor Float64 (Fin r.idx64.size) := Tensor.ofFn fun i => r.vals[i.1]!
    match SparseMatrix.ofBuffers (o := .rows) r.ptr64 hp r.idx64 rfl vals with
    | some A => pure A
    | none => throw (IO.userError "matrix64: the arrays do not satisfy the invariant")
  else throw (IO.userError "matrix64: wrong number of pointers")

/-- The queries of the matrix reads: `q` pairs `(i, j)`, in two tensors of `UInt32`. A query draws the row `i`
(`(s >>> 11) % n`), then the offset `d` of the column by `(s >>> 11) % 8` from `-g, -1, 0, 1, g, 2, -2, 3`;
the column is `i + d`, or `i` if that is outside `[0, n)`. -/
def csrQueries (g q : Nat) : Tensor UInt32 (Fin q) × Tensor UInt32 (Fin q) := Id.run do
  let n := g * g
  let offs : Array Int := #[-(g : Int), -1, 0, 1, g, 2, -2, 3]
  let mut s := seedQueries
  let mut qi : Array UInt32 := Array.mkEmpty q
  let mut qj : Array UInt32 := Array.mkEmpty q
  for _ in [0:q] do
    s := nextRand s
    let i := ((s >>> 11) % n.toUInt64).toNat
    s := nextRand s
    let d := offs[((s >>> 11) % 8).toNat]!
    let j : Int := i + d
    let j := if 0 ≤ j && j < n then j.toNat else i
    qi := qi.push i.toUInt32
    qj := qj.push j.toUInt32
  return (Tensor.ofFn fun k => qi[k.1]!, Tensor.ofFn fun k => qj[k.1]!)

/-- The sparse vector of length `n`: the position `p` is stored iff the draw `(s >>> 11) % 10` of the stream of the
positions is `0`; the value of the `k`-th stored entry is `2 u - 1` of the `k`-th draw of the stream of the
values. At both widths. -/
structure VecRaw where
  n : Nat
  idx32 : Buffer UInt32
  idx64 : Buffer UInt64
  vals : FloatArray

/-- The arrays of the sparse vector of length `n`. -/
def sparseVec (n : Nat) : VecRaw := Id.run do
  let mut s := seedPositions
  let mut sv := seedValues
  let mut idx32 : Buffer UInt32 := Buffer.emptyWithCapacity (n / 8)
  let mut idx64 : Buffer UInt64 := Buffer.emptyWithCapacity (n / 8)
  let mut vals := FloatArray.emptyWithCapacity (n / 8)
  for p in [0:n] do
    s := nextRand s
    if (s >>> 11) % 10 == 0 then
      sv := nextRand sv
      idx32 := idx32.push p.toUInt32
      idx64 := idx64.push p.toUInt64
      vals := vals.push (2.0 * unit sv - 1.0)
  return { n, idx32, idx64, vals }

/-- The vector with the 32-bit positions. -/
def vector32 (r : VecRaw) : IO (SparseVector Float64 (Fin r.n)) := do
  let vals : Tensor Float64 (Fin r.idx32.size) := Tensor.ofFn fun i => r.vals[i.1]!
  match SparseVector.mk? (I := Fin r.n) (IndexArray.ofBuffer r.idx32 rfl) vals with
  | some v => pure v
  | none => throw (IO.userError "vector32: the arrays do not satisfy the invariant")

/-- The vector with the 64-bit positions. -/
def vector64 (r : VecRaw) : IO (SparseVector Float64 (Fin r.n)) := do
  let vals : Tensor Float64 (Fin r.idx64.size) := Tensor.ofFn fun i => r.vals[i.1]!
  match SparseVector.mk? (I := Fin r.n) (IndexArray.ofBuffer r.idx64 rfl) vals with
  | some v => pure v
  | none => throw (IO.userError "vector64: the arrays do not satisfy the invariant")

/-- The `q` positions of the reads of the sparse vector: `(s >>> 11) % n` of the stream of the queries. -/
def vecQueries (n q : Nat) : Tensor UInt32 (Fin q) := Id.run do
  let mut s := seedQueries
  let mut qi : Array UInt32 := Array.mkEmpty q
  for _ in [0:q] do
    s := nextRand s
    qi := qi.push (((s >>> 11) % n.toUInt64).toNat.toUInt32)
  return Tensor.ofFn fun k => qi[k.1]!

/-! ### The passes -/

set_option backward.do.legacy false

/-- The queries in the index types the access takes: the entries of the draws of `qi` as elements of `Fin m`
(they are in range, so the reduction modulo `m` changes none), made before the timing, so that the timed loop
converts nothing. -/
def finQueries (m : Nat) (hm : 0 < m) {q : Nat} (qi : Tensor UInt32 (Fin q)) : Vector (Fin m) q :=
  Vector.ofFn fun k => ⟨qi[k].toNat % m, Nat.mod_lt _ hm⟩

/-- The sum of `A[i, j]` over the queries, and the token. -/
@[noinline] def csrGetPass {m n q : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin n))
    (qi : @& Vector (Fin m) q) (qj : @& Vector (Fin n) q) (t : Nat) : Float :=
  Id.run do
    let mut s : Float64 := 0
    for_all (k : Fin q) in 0...q do
      s := s + A[(qi[k], qj[k])]
    return s + t.toFloat * 1e-9

/-- The sum of `v[i]` over the queries, and the token. -/
@[noinline] def vecGetPass {n q : Nat} (v : @& SparseVector Float64 (Fin n)) (qi : @& Tensor UInt32 (Fin q))
    (t : Nat) : Float :=
  Id.run do
    let mut s : Float64 := 0
    for_all (k : Fin q) in 0...q do
      let i := qi[k].toNat
      if hi : i < n then
        s := s + v[(⟨i, hi⟩ : Fin n)]
    return s + t.toFloat * 1e-9

/-- The sum of `A[i, j] * x[j]` over all `i, j` by element access, and the token. -/
@[noinline] def elemPass {m : Nat} (A : @& CsrMatrix Float64 (Fin m) (Fin m)) (x : @& Float64^[m]) (t : Nat) :
    Float :=
  Id.run do
    let mut s : Float64 := 0
    for_all (i : Fin m) in 0...m do
      for_all (j : Fin m) in 0...m do
        s := s + A[(i, j)] * x[j]
    return s + t.toFloat * 1e-9

/-- The entry `i` of `y`, or `0` outside. -/
@[inline] def entry {n : Nat} (y : Tensor Float64 (Fin n)) (i : Nat) : Float :=
  if h : i < n then y[(⟨i, h⟩ : Fin n)] else 0.0

/-- The checksum of a product: three entries and the token. -/
@[inline] def checksum {n : Nat} (y : Tensor Float64 (Fin n)) (t : Nat) : Float :=
  entry y 0 + entry y (n / 2) + entry y (n - 1) + t.toFloat * 1e-9

/-- One whole product `A *ᵥ x` of a pass. -/
@[noinline] def matvecPass {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) (x : Tensor Float64 (Fin n))
    (t : Nat) : Float :=
  checksum (SparseMatrix.matVecMul A x) t

/-! ### Timing -/

/-- `ns / ops` as a decimal with six digits. -/
def fmtPerOp (ns ops : Nat) : String :=
  let micro := ns * 1000000 / ops
  let frac := toString (micro % 1000000)
  s!"{micro / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}"

/-- One untimed pass with the token `0`, then `runs` timed runs of `inner` passes each, with consecutive tokens.
Prints `name n ns` (`ns` the minimum over the runs of the time of a run divided by `inner * n`) on stdout and the
sum of the checksums of the last run on stderr. -/
def timeLine (name : String) (n inner runs : Nat) (pass : Nat → Float) : IO Unit := do
  let mut guard := pass 0
  let mut best : Nat := 0
  for run in [0:runs] do
    let t0 ← IO.monoNanosNow
    let mut g : Float := 0.0
    for k in [0:inner] do
      g := g + pass (run * inner + k + 1)
    let t1 ← IO.monoNanosNow
    guard := g
    best := if run == 0 then t1 - t0 else min best (t1 - t0)
  IO.println s!"{name} {n} {fmtPerOp best (inner * n)}"
  IO.eprintln s!"guard {name} {guard.toBits}"

/-! ### The measurements -/

/-- The two widths give bit-identical sums (checked once, outside the timing). -/
def checkSame (name : String) (a b : Float) : IO Unit :=
  unless a.toBits == b.toBits do
    throw (IO.userError s!"{name}: the two widths give different sums ({a} and {b})")

/-- `csr_get_random_<w>`. -/
def measureCsrGet (g q runs : Nat) : IO Unit := do
  let r := laplace5 g
  let A32 ← matrix32 r
  let A64 ← matrix64 r
  let (qi, qj) := csrQueries g q
  if hn : 0 < r.n then
    -- the queries in the index type of the access, before the timing
    let qi := finQueries r.n hn qi
    let qj := finQueries r.n hn qj
    IO.eprintln s!"csr_get_random: n = {r.n}, nnz = {A32.nnz}, queries = {q}"
    checkSame "csr_get_random" (csrGetPass A32 qi qj 0) (csrGetPass A64 qi qj 0)
    timeLine "csr_get_random_i32" q 1 runs (csrGetPass A32 qi qj)
    timeLine "csr_get_random_i64" q 1 runs (csrGetPass A64 qi qj)
  else throw (IO.userError "csr_get_random: the matrix is empty")

/-- `spvec_get_random_<w>`. -/
def measureVecGet (n q runs : Nat) : IO Unit := do
  let r := sparseVec n
  let v32 ← vector32 r
  let v64 ← vector64 r
  let qi := vecQueries n q
  IO.eprintln s!"spvec_get_random: n = {n}, nnz = {v32.nnz}, queries = {q}"
  checkSame "spvec_get_random" (vecGetPass v32 qi 0) (vecGetPass v64 qi 0)
  timeLine "spvec_get_random_i32" q 1 runs (vecGetPass v32 qi)
  timeLine "spvec_get_random_i64" q 1 runs (vecGetPass v64 qi)

/-- The sum of `A[i, j] * x[j]` over the row `i`, by element access. -/
def rowSum {m : Nat} (A : CsrMatrix Float64 (Fin m) (Fin m)) (x : Tensor Float64 (Fin m)) (i : Fin m) : Float :=
  Id.run do
    let mut s : Float64 := 0
    for_all (j : Fin m) in 0...m do
      s := s + A[(i, j)] * x[j]
    return s

/-- The row sums of the element loop are the entries of the product, bit for bit. -/
def checkElem {m : Nat} (A : CsrMatrix Float64 (Fin m) (Fin m)) (x : Tensor Float64 (Fin m)) : IO Unit := do
  let y := SparseMatrix.matVecMul A x
  for hi : i in [0:m] do
    let i' : Fin m := ⟨i, hi.upper⟩
    unless (rowSum A x i').toBits == y[i'].toBits do
      throw (IO.userError s!"csr_elem_matvec: the row {i} by element access differs from the product")

/-- `csr_elem_matvec_<w>` and `csr_matvec_<w>`. -/
def measureElem (g inner runs : Nat) : IO Unit := do
  let r := laplace5 g
  let m := r.n
  let x : Tensor Float64 (Fin m) := Tensor.ofFn fun i => r.x[i.1]!
  let A32 ← matrix32 r
  let A64 ← matrix64 r
  IO.eprintln s!"csr_elem_matvec: n = {m}, nnz = {A32.nnz}"
  checkElem A32 x
  checkElem A64 x
  checkSame "csr_elem_matvec" (elemPass A32 x 0) (elemPass A64 x 0)
  timeLine "csr_elem_matvec_i32" m 1 runs (elemPass A32 x)
  timeLine "csr_elem_matvec_i64" m 1 runs (elemPass A64 x)
  timeLine "csr_matvec_i32" m inner runs (matvecPass A32 x)
  timeLine "csr_matvec_i64" m inner runs (matvecPass A64 x)

/-- `--lines [--quick] [runs]`. -/
def run (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  let runs := ((args.filter fun a => a.all Char.isDigit && !a.isEmpty).head?.getD "10").toNat!
  if quick then
    measureCsrGet 30 10000 runs
    measureVecGet 100000 10000 runs
    measureElem 8 20 runs
  else
    measureCsrGet 1000 1000000 runs
    measureVecGet 10000000 1000000 runs
    measureElem 64 500 runs

end Benchmarks.SparseIndexBench

/-- Benchmark: `sparseIndexBench --lines [--quick] [runs]`, run by `scripts/bench_sparse.sh access`. -/
def main (args : List String) : IO Unit :=
  Benchmarks.SparseIndexBench.run args
