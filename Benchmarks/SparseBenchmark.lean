/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean.Sparse
import NumLean

/-!
# Benchmark of the products of a CSR matrix with a dense vector, against a C CSR loop

The budget is 1.5 times the C loop: `A *ᵥ x` (the row kernel) and `x *ᵥ A` (the scatter kernel) of a `CsrMatrix Float64`
against the plain C loops of `Benchmarks/CBaseline/sparse/spmv.c`, which builds the same matrices with the same
generators. Two matrices, each with the pointers and the indices at both storage widths (forced with
`SparseMatrix.ofBuffers` at `UInt32` and at `UInt64` buffers, since `IndexArray.ofFn` would choose 32 bits for both):

* `laplace5`: the 5-point Laplacian of a `g × g` grid, `n = g * g` (`g = 1000`: `n = 10^6`,
  `nnz = 4 996 000`), `4` on the diagonal and `-1` off it;
* `random10`: `n = 10^6` rows with 10 distinct sorted columns each, drawn by xorshift64 (rejection of
  repeated columns), the values in `[-1, 1)` from a second xorshift64 stream.

The vector `x` has the entries `2 u - 1` of a third stream. The generators are the xorshift64 of
`FmaBenchmark` (`nextRand`), and a draw `s` becomes `(s >>> 11) / 2^53 ∈ [0, 1)`; the C side has the same
constants and the same order of draws, so both sides time the same matrix.

## Measurements

Kernel names `csr_matvec_<matrix>_<width>` and `csr_vecmat_<matrix>_<width>` with the matrix `laplace5` or
`random10` and the width `i32` or `i64`. Each has one untimed pass (token 0), then `runs` timed passes of a
`@[noinline]` function that computes the whole product and returns a checksum (three entries of the result
and the token), so that nothing is hoisted out of the timing loop or shared between passes. The line is
`kernel n ns_per_op`, with `n` the number of rows and `ns_per_op` the minimum over the passes of the time of
one product (the line format of `scripts/c_baseline.sh`), on stdout; the checksum of the last pass
goes to stderr as `guard <kernel> <bits>`, equal to the C side's. Everything else goes to stderr.

Before the timing the 32-bit and 64-bit matrices are checked once to give bit-identical products.

## The block matrix (`--blocks`)

`sparseBenchmark --lines --blocks` measures the products of a block matrix
`CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin n) (Fin n)` with vectors `Tensor (SmallTensor Float64 h(3)) (Fin n)`
against the plain BSR loops of `Benchmarks/CBaseline/sparse/bsrmv.c`: `A *ᵥ x` (the fused row kernel) and
`x *ᵥ A` (the scatter kernel). The matrix is the pattern of the 5-point Laplacian of the `g × g` grid with a
`3 × 3` block at every stored position (`g = 1000`: `n = 10^6` block rows, `nnz = 4 996 000` blocks,
`44 964 000` scalars, 360 MB of values; the same pattern as `laplace5` above, the machine has the memory for
it). The values of the blocks are `2 u - 1` of the stream of the values, nine draws per block in the order of
the stored blocks and row-major in the block; `x` is `3 n` draws `2 u - 1` of the stream of the vector. Kernel
names `bsr3_matvec_laplace5_<width>` and `bsr3_vecmat_laplace5_<width>`, `width` being `i32` or `i64`, and
`n` the number of block rows. The checksum is that of the flat scalars of the product (`3 n` of them): three
entries and the token. The values and the vector are generated straight into `Buffer Float64`, the storage
of a `Tensor Float64`, and wrapped as `Tensor (SmallTensor Float64 h(3, 3)) (Fin nnz)` without a copy
(`Tensor.ofFlat`); the pointers and the indices are forced to both widths as above. The C side sums in the
order of the fold, so the guards agree bit for bit. Run through `scripts/bench_sparse.sh bsrmv`.

## The diagonal and the submatrices (`--select`)

`sparseBenchmark --lines --select` measures `SparseMatrix.diagonal` and `SparseMatrix.submatrix` of the `laplace5`
matrix above (`g = 1000`, `n = 10^6`; `--quick`: `g = 30`) against the plain C loops of
`Benchmarks/CBaseline/sparse/select.c`, with the pointers and the indices at both widths. The selections are the
elimination of the Dirichlet conditions of a finite element system: `free` is the interior nodes of the grid
(`0 < row < g - 1`, `0 < col < g - 1`: `996 004` of them) and `fixed` the boundary nodes (`3996`), as
`SparseVector.Pattern (g * g)`, built before the timing. Kernel names

* `csr_diagonal_laplace5_<width>`: `A.diagonal` (one bisection per row), `n` the number of rows;
* `csr_submatrix_ff_laplace5_<width>`: `A.submatrix free free`;
* `csr_submatrix_fc_laplace5_<width>`: `A.submatrix free fixed`;

`width` being `i32` or `i64`, and `n` the number of rows of the result. Each pass computes the whole result and
returns a checksum, as above; for the submatrix it is the number of stored entries plus the checksum of its
values (three of them and the token). The C side does the same in three steps: the table of the number of
selected columns below each column, a count per selected row with the prefix sum, a fill of the new column
indices and of the values; its tables and its output (32-bit pointers and indices, whatever the input width) are
allocated at every pass, as the Lean side's are. Before the timing the two widths are checked once to give
identical diagonals and submatrices. Run through `scripts/bench_sparse.sh select`.

## Usage

`sparseBenchmark --lines [--blocks | --select] [--quick] [runs]`: `--quick` uses a `30 × 30` grid and `n = 900` rows,
to check the format; `runs` defaults to 10. Run only through `scripts/bench_sparse.sh` (`spmv` for `--lines`,
`bsrmv` for `--lines --blocks`, `select` for `--lines --select`), on an idle machine.

The code is in this file, not in a module that it imports: Lake builds the root module of an executable
and the modules of the libraries of the lakefile, and the lakefile has no library for the benchmarks.
-/

open NumLean

namespace Benchmarks.SparseBenchmark.Product

/-- The xorshift64 step of `FmaBenchmark`. -/
@[inline] def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- The draw `s` as a number in `[0, 1)`, exactly: `(s >>> 11) / 2^53`. -/
@[inline] def unit (s : UInt64) : Float := (s >>> 11).toFloat / 9007199254740992.0

/-- The seeds of the three streams: the columns, the values, the vector. -/
def seedColumns : UInt64 := 88172645463325252
def seedValues : UInt64 := 0x9E3779B97F4A7C15
def seedVector : UInt64 := 0xD1B54A32D192ED03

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

/-- `n` rows with 10 distinct columns each: the draws `(s >>> 11) % n` of the stream of the columns,
a draw that repeats a column of the row is dropped, and the 10 columns are sorted. The value of the
`k`-th stored entry is `2 u - 1` of the `k`-th draw of the stream of the values. -/
def random10 (n : Nat) : Raw := Id.run do
  let mut r := Raw.empty n (10 * n)
  let mut s := seedColumns
  let mut sv := seedValues
  for _ in [0:n] do
    let mut cols : Array Nat := #[]
    while cols.size < 10 do
      s := nextRand s
      let c := ((s >>> 11) % n.toUInt64).toNat
      unless cols.contains c do cols := cols.push c
    cols := cols.insertionSort (· < ·)
    for c in cols do
      sv := nextRand sv
      r := r.addEntry c (2.0 * unit sv - 1.0)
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

/-- The entry `i` of `y`, or `0` outside. -/
@[inline] def entry {n : Nat} (y : Tensor Float64 (Fin n)) (i : Nat) : Float :=
  if h : i < n then y[(⟨i, h⟩ : Fin n)] else 0.0

/-- The checksum of a pass: three entries of the product and the token. -/
@[inline] def checksum {n : Nat} (y : Tensor Float64 (Fin n)) (t : Nat) : Float :=
  entry y 0 + entry y (n / 2) + entry y (n - 1) + t.toFloat * 1e-9

/-- One whole product `A *ᵥ x` of a pass. -/
@[noinline] def matvecPass {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) (x : Tensor Float64 (Fin n))
    (t : Nat) : Float :=
  checksum (SparseMatrix.matVecMul A x) t

/-- One whole product `x *ᵥ A` of a pass. -/
@[noinline] def vecmatPass {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) (x : Tensor Float64 (Fin n))
    (t : Nat) : Float :=
  checksum (SparseMatrix.vecMatMul x A) t

/-- `ns` as a decimal with six digits (an integer number of nanoseconds). -/
def fmtNs (ns : Nat) : String := s!"{ns}.000000"

/-- One untimed pass with the token `0`, then `runs` timed passes with the tokens `1 … runs`. Prints
`name n ns` (the minimum over the passes) on stdout and the checksum of the last pass on stderr. -/
def timeLine (name : String) (n runs : Nat) (pass : Nat → Float) : IO Unit := do
  let mut guard := pass 0
  let mut best : Nat := 0
  for run in [0:runs] do
    let t0 ← IO.monoNanosNow
    guard := pass (run + 1)
    let t1 ← IO.monoNanosNow
    best := if run == 0 then t1 - t0 else min best (t1 - t0)
  IO.println s!"{name} {n} {fmtNs best}"
  IO.eprintln s!"guard {name} {guard.toBits}"

/-- The two widths of a matrix give bit-identical products (checked once, outside the timing). -/
def checkWidths (name : String) {n : Nat} (A32 A64 : CsrMatrix Float64 (Fin n) (Fin n))
    (x : Tensor Float64 (Fin n)) : IO Unit := do
  let y32 := SparseMatrix.matVecMul A32 x
  let y64 := SparseMatrix.matVecMul A64 x
  let z32 := SparseMatrix.vecMatMul x A32
  let z64 := SparseMatrix.vecMatMul x A64
  for h : i in [0:n] do
    let j : Fin n := ⟨i, h.upper⟩
    unless y32[j].toBits == y64[j].toBits do
      throw (IO.userError s!"{name}: the products A *ᵥ x of the two widths differ at {i}")
    unless z32[j].toBits == z64[j].toBits do
      throw (IO.userError s!"{name}: the products x *ᵥ A of the two widths differ at {i}")

/-- The eight measurements of one matrix. -/
def measure (name : String) (r : Raw) (runs : Nat) : IO Unit := do
  let n := r.n
  let x : Tensor Float64 (Fin n) := Tensor.ofFn fun i => r.x[i.1]!
  let A32 ← matrix32 r
  let A64 ← matrix64 r
  IO.eprintln s!"{name}: n = {n}, nnz = {A32.nnz}"
  checkWidths name A32 A64 x
  timeLine s!"csr_matvec_{name}_i32" n runs (matvecPass A32 x)
  timeLine s!"csr_matvec_{name}_i64" n runs (matvecPass A64 x)
  timeLine s!"csr_vecmat_{name}_i32" n runs (vecmatPass A32 x)
  timeLine s!"csr_vecmat_{name}_i64" n runs (vecmatPass A64 x)

/-- `--lines [--quick] [runs]`. -/
def run (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  let runs := ((args.filter fun a => a.all Char.isDigit && !a.isEmpty).head?.getD "10").toNat!
  let g := if quick then 30 else 1000
  measure "laplace5" (laplace5 g) runs
  measure "random10" (random10 (g * g)) runs

end Benchmarks.SparseBenchmark.Product

namespace Benchmarks.SparseBenchmark.BlockProduct

open Benchmarks.SparseBenchmark.Product Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

/-- The arrays of a block matrix at both widths, as the C side builds them: the pointers and indices of
the blocks, the values of the blocks (`9` per block, row-major in the block) and the vector (`3` per row), the
last two generated into `Buffer Float64`, the storage of a `Tensor Float64`. -/
structure BlockRaw where
  n : Nat
  ptr32 : Buffer UInt32
  ptr64 : Buffer UInt64
  idx32 : Buffer UInt32
  idx64 : Buffer UInt64
  vals : Buffer Float64
  x : Buffer Float64

namespace BlockRaw

/-- The empty arrays of a matrix with `n` block rows and about `cap` blocks, and the vector `x`: `3 n`
draws `2 u - 1` of the stream of the vector. -/
def empty (n cap : Nat) : BlockRaw :=
  let p32 := (Buffer.emptyWithCapacity (n + 1) : Buffer UInt32)
  let p64 := (Buffer.emptyWithCapacity (n + 1) : Buffer UInt64)
  let x := Id.run do
    let mut s := seedVector
    let mut x : Buffer Float64 := Buffer.emptyWithCapacity (3 * n)
    for _ in [0:3 * n] do
      s := nextRand s
      x := x.push (2.0 * unit s - 1.0)
    return x
  { n, ptr32 := p32.push 0, ptr64 := p64.push 0, idx32 := Buffer.emptyWithCapacity cap,
    idx64 := Buffer.emptyWithCapacity cap, vals := Buffer.emptyWithCapacity (9 * cap), x }

/-- The value of a draw: `2 u - 1`. -/
@[inline] def draw (s : UInt64) : Float := 2.0 * unit s - 1.0

/-- Store the block at the column `c` of the current row: the nine values are the draws after `sv` of
the stream of the values, row-major. Gives the matrix and the state of the stream. -/
def addBlock (r : BlockRaw) (c : Nat) (sv : UInt64) : BlockRaw × UInt64 :=
  let s0 := nextRand sv
  let s1 := nextRand s0
  let s2 := nextRand s1
  let s3 := nextRand s2
  let s4 := nextRand s3
  let s5 := nextRand s4
  let s6 := nextRand s5
  let s7 := nextRand s6
  let s8 := nextRand s7
  ({ r with
      idx32 := r.idx32.push c.toUInt32, idx64 := r.idx64.push c.toUInt64,
      vals := ((((((((r.vals.push (draw s0)).push (draw s1)).push (draw s2)).push (draw s3)).push
        (draw s4)).push (draw s5)).push (draw s6)).push (draw s7)).push (draw s8) }, s8)

/-- Close the current row: the next pointer is the number of blocks so far. -/
@[inline] def endRow (r : BlockRaw) : BlockRaw :=
  let k := r.idx32.size
  { r with ptr32 := r.ptr32.push k.toUInt32, ptr64 := r.ptr64.push k.toUInt64 }

end BlockRaw

/-- The pattern of the 5-point Laplacian of the `g × g` grid, row by row, the columns of a row
increasing (`i - g`, `i - 1`, `i`, `i + 1`, `i + g`, those inside the grid), with a block at each. -/
def laplace5Blocks (g : Nat) : BlockRaw := Id.run do
  let n := g * g
  let mut r := BlockRaw.empty n (5 * n)
  let mut sv := seedValues
  for row in [0:g] do
    for col in [0:g] do
      let i := row * g + col
      if row > 0 then
        let p := r.addBlock (i - g) sv
        r := p.1
        sv := p.2
      if col > 0 then
        let p := r.addBlock (i - 1) sv
        r := p.1
        sv := p.2
      let p := r.addBlock i sv
      r := p.1
      sv := p.2
      if col + 1 < g then
        let p := r.addBlock (i + 1) sv
        r := p.1
        sv := p.2
      if row + 1 < g then
        let p := r.addBlock (i + g) sv
        r := p.1
        sv := p.2
      r := r.endRow
  return r

/-- The scalars of a buffer of `k * w` elements as a tensor of `k` small tensors of `w` components, without
a copy. -/
def smallTensors {r : Rank} {s : Shape r} {k : Nat} (b : Buffer Float64) (h : b.size = k * s.numel) :
    Tensor (SmallTensor Float64 s) (Fin k) :=
  Tensor.ofFlat (X := SmallTensor Float64 s) (I := Fin k) ⟨b, by simpa [ArrayType.size] using h⟩

/-- The block matrix with the 32-bit arrays. -/
def matrix32 (r : BlockRaw) : IO (CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin r.n) (Fin r.n)) := do
  if hp : r.ptr32.size = r.n + 1 then
    if hv : r.vals.size = r.idx32.size * (3 * 3) then
      match SparseMatrix.ofBuffers (o := .rows) r.ptr32 hp r.idx32 rfl (smallTensors (s := h(3, 3)) r.vals hv) with
      | some A => pure A
      | none => throw (IO.userError "matrix32: the arrays do not satisfy the invariant")
    else throw (IO.userError "matrix32: wrong number of values")
  else throw (IO.userError "matrix32: wrong number of pointers")

/-- The block matrix with the 64-bit arrays. -/
def matrix64 (r : BlockRaw) : IO (CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin r.n) (Fin r.n)) := do
  if hp : r.ptr64.size = r.n + 1 then
    if hv : r.vals.size = r.idx64.size * (3 * 3) then
      match SparseMatrix.ofBuffers (o := .rows) r.ptr64 hp r.idx64 rfl (smallTensors (s := h(3, 3)) r.vals hv) with
      | some A => pure A
      | none => throw (IO.userError "matrix64: the arrays do not satisfy the invariant")
    else throw (IO.userError "matrix64: wrong number of values")
  else throw (IO.userError "matrix64: wrong number of pointers")

/-- The vector `x` of the benchmark: `n` small vectors of 3 components, without a copy. -/
def vector (r : BlockRaw) : IO (Tensor (SmallTensor Float64 h(3)) (Fin r.n)) :=
  if hx : r.x.size = r.n * 3 then pure (smallTensors (s := h(3)) r.x hx)
  else throw (IO.userError "vector: wrong number of entries")

/-- One whole product `A *ᵥ x` of a pass, with the checksum of the flat scalars. -/
@[noinline] def matvecPass {n : Nat} (A : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin n) (Fin n))
    (x : Tensor (SmallTensor Float64 h(3)) (Fin n)) (t : Nat) : Float :=
  checksum (A *ᵥ x).flat t

/-- One whole product `x *ᵥ A` of a pass, with the checksum of the flat scalars. -/
@[noinline] def vecmatPass {n : Nat} (A : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin n) (Fin n))
    (x : Tensor (SmallTensor Float64 h(3)) (Fin n)) (t : Nat) : Float :=
  checksum (x *ᵥ A).flat t

/-- The two widths of a matrix give bit-identical products (checked once, outside the timing). -/
def checkWidths (name : String) {n : Nat} (A32 A64 : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin n) (Fin n))
    (x : Tensor (SmallTensor Float64 h(3)) (Fin n)) : IO Unit := do
  let y32 := (A32 *ᵥ x).flat
  let y64 := (A64 *ᵥ x).flat
  let z32 := (x *ᵥ A32).flat
  let z64 := (x *ᵥ A64).flat
  for h : i in [0:n * 3] do
    let j : Fin (n * 3) := ⟨i, h.upper⟩
    unless y32[j].toBits == y64[j].toBits do
      throw (IO.userError s!"{name}: the products A *ᵥ x of the two widths differ at {i}")
    unless z32[j].toBits == z64[j].toBits do
      throw (IO.userError s!"{name}: the products x *ᵥ A of the two widths differ at {i}")

/-- The four measurements of the Laplacian. -/
def measure (name : String) (r : BlockRaw) (runs : Nat) : IO Unit := do
  let n := r.n
  let x ← vector r
  let A32 ← matrix32 r
  let A64 ← matrix64 r
  IO.eprintln s!"{name}: n = {n}, nnz = {A32.nnz} blocks of 3 x 3"
  checkWidths name A32 A64 x
  timeLine s!"bsr3_matvec_{name}_i32" n runs (matvecPass A32 x)
  timeLine s!"bsr3_matvec_{name}_i64" n runs (matvecPass A64 x)
  timeLine s!"bsr3_vecmat_{name}_i32" n runs (vecmatPass A32 x)
  timeLine s!"bsr3_vecmat_{name}_i64" n runs (vecmatPass A64 x)

/-- `--lines --blocks [--quick] [runs]`. -/
def run (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  let runs := ((args.filter fun a => a.all Char.isDigit && !a.isEmpty).head?.getD "10").toNat!
  let g := if quick then 30 else 1000
  measure "laplace5" (laplace5Blocks g) runs

end Benchmarks.SparseBenchmark.BlockProduct

namespace Benchmarks.SparseBenchmark.Select

open Benchmarks.SparseBenchmark.Product

/-- The pattern of the positions `arr` (strictly increasing, below `n`), with the indices in the storage that
`IndexArray.ofFn` chooses from the bound `n`. -/
def mkPattern (n : Nat) (arr : Array Nat) : IO (SparseVector.Pattern n) :=
  if hn : 0 < n then
    let idx : IndexArray arr.size := IndexArray.ofFn n (fun k => arr[k.1]! % n) (fun _ => Nat.mod_lt _ hn)
    if hs : idx.Sorted 0 arr.size then
      if hb : idx.Bounded n then pure ⟨arr.size, ⟨idx, hb⟩, hs⟩
      else throw (IO.userError "mkPattern: a position is out of range")
    else throw (IO.userError "mkPattern: the positions are not increasing")
  else throw (IO.userError "mkPattern: n = 0")

/-- The interior nodes and the boundary nodes of the `g × g` grid, as patterns of its `r.n` nodes. -/
def selections (r : Raw) (g : Nat) : IO (SparseVector.Pattern r.n × SparseVector.Pattern r.n) := do
  let mut free : Array Nat := #[]
  let mut fixed : Array Nat := #[]
  for row in [0:g] do
    for col in [0:g] do
      let i := row * g + col
      if 0 < row && row + 1 < g && 0 < col && col + 1 < g then free := free.push i
      else fixed := fixed.push i
  return (← mkPattern r.n free, ← mkPattern r.n fixed)

/-- One whole diagonal of a pass, with the checksum of its entries. -/
@[noinline] def diagonalPass {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) (t : Nat) : Float :=
  checksum (SparseMatrix.diagonal A) t

/-- One whole submatrix of a pass: the number of its stored entries plus the checksum of its values. -/
@[noinline] def submatrixPass {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) (rows cols : SparseVector.Pattern n)
    (t : Nat) : Float :=
  let S := A.submatrix rows cols
  S.layout.pattern.nnz.toFloat + checksum S.layout.values t

/-- Two layouts have the same entries, pointers, indices and values (bit for bit). -/
def sameLayout (name : String) {a b : Nat} (L1 L2 : CompressedLayout Float64 a b) : IO Unit := do
  unless L1.pattern.nnz == L2.pattern.nnz do
    throw (IO.userError s!"{name}: the numbers of stored entries of the two widths differ")
  unless L1.pattern.pointers.table.toList == L2.pattern.pointers.table.toList do
    throw (IO.userError s!"{name}: the pointers of the two widths differ")
  for i in [0:L1.pattern.nnz] do
    if h1 : i < L1.pattern.nnz then
      if h2 : i < L2.pattern.nnz then
        unless L1.pattern.indices.table[(⟨i, h1⟩ : Fin _)] == L2.pattern.indices.table[(⟨i, h2⟩ : Fin _)] &&
            L1.values[(⟨i, h1⟩ : Fin _)].toBits == L2.values[(⟨i, h2⟩ : Fin _)].toBits do
          throw (IO.userError s!"{name}: the entry {i} of the two widths differs")

/-- The diagonals and the submatrices of the two widths are identical (checked once, outside the timing). -/
def checkWidths {n : Nat} (A32 A64 : CsrMatrix Float64 (Fin n) (Fin n)) (free fixed : SparseVector.Pattern n) :
    IO Unit := do
  let d32 := SparseMatrix.diagonal A32
  let d64 := SparseMatrix.diagonal A64
  for h : i in [0:n] do
    let j : Fin n := ⟨i, h.upper⟩
    unless d32[j].toBits == d64[j].toBits do
      throw (IO.userError s!"diagonal: the two widths differ at {i}")
  sameLayout "submatrix ff" (A32.submatrix free free).layout (A64.submatrix free free).layout
  sameLayout "submatrix fc" (A32.submatrix free fixed).layout (A64.submatrix free fixed).layout

/-- The six measurements of the Laplacian. -/
def measure (name : String) (r : Raw) (g runs : Nat) : IO Unit := do
  let n := r.n
  let A32 ← matrix32 r
  let A64 ← matrix64 r
  let (free, fixed) ← selections r g
  IO.eprintln s!"{name}: n = {n}, nnz = {A32.nnz}, free = {free.nnz}, fixed = {fixed.nnz}"
  checkWidths A32 A64 free fixed
  timeLine s!"csr_diagonal_{name}_i32" n runs (diagonalPass A32)
  timeLine s!"csr_diagonal_{name}_i64" n runs (diagonalPass A64)
  timeLine s!"csr_submatrix_ff_{name}_i32" free.nnz runs (submatrixPass A32 free free)
  timeLine s!"csr_submatrix_ff_{name}_i64" free.nnz runs (submatrixPass A64 free free)
  timeLine s!"csr_submatrix_fc_{name}_i32" free.nnz runs (submatrixPass A32 free fixed)
  timeLine s!"csr_submatrix_fc_{name}_i64" free.nnz runs (submatrixPass A64 free fixed)

/-- `--lines --select [--quick] [runs]`. -/
def run (args : List String) : IO Unit := do
  let quick := args.contains "--quick"
  let runs := ((args.filter fun a => a.all Char.isDigit && !a.isEmpty).head?.getD "10").toNat!
  let g := if quick then 30 else 1000
  measure "laplace5" (laplace5 g) g runs

end Benchmarks.SparseBenchmark.Select

/-- Benchmarks: `sparseBenchmark --lines [--blocks | --select] [--quick] [runs]`, run by
`scripts/bench_sparse.sh spmv`, `bsrmv` (`--blocks`) or `select` (`--select`). -/
def main (args : List String) : IO Unit :=
  if args.contains "--blocks" then Benchmarks.SparseBenchmark.BlockProduct.run args
  else if args.contains "--select" then Benchmarks.SparseBenchmark.Select.run args
  else Benchmarks.SparseBenchmark.Product.run args
