module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun

@[expose] public section

/-! Run-time tests of the kernels of the products, bit for bit (`Float64.toBits`, so
`-0.0`, the infinities and the payloads of NaN are distinguished):

* the row kernel (`Internal/SparseMatrixProduct/Kernels.lean`), the compiled code of `CsrMatrix.matVecMul`
  and `CscMatrix.vecMatMul` (`CompressedLayout.Internal.segmentProduct`), against its formula
  `CompressedLayout.Internal.segmentProductFormula`, and against a model that adds `v * x[j]` over the
  stored entries of each segment, in stored order, from `0`. `kernelRuns` runs `segmentProductKernel` on the
  storages of the layout and checks that it gives `some`, so the products are not the formula against itself;
* the scatter kernel (`Internal/SparseMatrixProduct/ScatterKernels.lean`), the compiled code of
  `CscMatrix.matVecMul` and `CsrMatrix.vecMatMul` (`CompressedLayout.Internal.scatterProduct`), against its
  formula `CompressedLayout.Internal.scatterProductFormula`, and against a model that adds
  `v * y[o]` over the stored entries of each inner index, in increasing stored position, from `0`
  (several segments store the same inner index, so an output entry receives several additions).
  `scatterKernelRuns` runs `scatterProductKernel` on the storages of the layout and checks that it gives
  `some`;

* the two kernels of the products with a dense matrix (`MatrixKernels.lean`, with `nL` in `{0, 1, 3}`
  columns), the compiled code of `CsrMatrix.matMul` (row kernel, `rowMatrix`) and `CscMatrix.matMul`
  (scatter, `scatterMatrix`), against the formulas `rowMatrixFormula` and `scatterMatrixFormula`, and
  against the models of the matrix-vector products at every column of `B`. `rowMatrixKernelRuns` and
  `scatterMatrixKernelRuns` run the kernels on the storages of the layout and check that they give `some`.

The patterns have empty segments, one full segment, `nnz = 0`, no segment (`nOuter = 0`) and no inner
index, and pseudo-random segments; the pointers and the indices are in each of the three storages
independently (`IndexArray.ofFn` at the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`, checked through
`unsafeStorage`), and the matrices are built with `CsrMatrix.ofValid` and `CscMatrix.ofValid`. The
values and the vectors mix small fractions with `-0.0`, `0.0`, `±inf`, NaN with payloads (quiet and
signalling) and huge numbers. The kernels must apply (`segmentProductKernel` through `kernelRuns`,
`scatterKernelRuns`, `rowMatrixKernelRuns` and `scatterMatrixKernelRuns` give `some`) on all of them (on a 64-bit platform), so
that the comparison is not the formula against itself. -/

namespace NumLean.Tests.SparseMatrixProductKernels

open NumLean NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern

/-- The special values: signed zeros, infinities, NaN with payloads, huge numbers. -/
def specials : Array Float64 :=
  #[-0.0, 0.0, Float.ofBits 0x7FF0000000000000, Float.ofBits 0xFFF0000000000000,
    Float.ofBits 0x7FF8000000000001, Float.ofBits 0xFFF8000000ABCDEF, Float.ofBits 0x7FF4000000000123,
    1.0e308, -1.0e308]

/-- A pseudo-random value: one of `specials` with probability about `1 / 9`, a small fraction
otherwise. -/
def valueAt (seed k : Nat) : Float64 :=
  let r := prng (seed + 7919 * k)
  if r / 2 ^ 20 % 9 == 0 then specials[r / 2 ^ 30 % specials.size]!
  else ((r / 2 ^ 11 % 2001).toFloat - 1000.0) / 8.0

/-- The stored inner indices of each segment, increasing: the segment `o` is empty if `o % 4 = 3`, full if
`full` and `o = 0`, a pseudo-random subset of `nInner` otherwise. -/
def randomSegments (nOuter nInner seed : Nat) (full : Bool) : List (List Nat) :=
  (List.range nOuter).map fun o =>
    if full && o == 0 then List.range nInner
    else if o % 4 == 3 then []
    else (List.range nInner).filter fun n => prng (seed + 104729 * o + 31 * n) / 2 ^ 17 % 3 == 0

/-- The pointers of the segments. -/
def pointersOf (segs : List (List Nat)) : List Nat :=
  segs.foldl (fun acc s => acc ++ [acc.getLast! + s.length]) [0]

/-- The model of the product: segment `o` adds `vals[k] * x[idx[k]]` over its stored positions, in
stored order, from `0`. -/
def modelProduct (ptrs inds : List Nat) (vals : Nat → Float64) (x : Nat → Float64) : List Float64 :=
  (List.range (ptrs.length - 1)).map fun o =>
    (List.range' ptrs[o]! (ptrs[o + 1]! - ptrs[o]!)).foldl (fun acc k => acc + vals k * x inds[k]!) 0

/-- The model of the scatter product: entry `n` adds `vals[k] * y[o]` over the stored positions `k` with
`idx[k] = n`, `o` the segment of `k`, in increasing stored position, from `0`. -/
def modelScatter (ptrs inds : List Nat) (nInner : Nat) (vals : Nat → Float64) (y : Nat → Float64) :
    List Float64 :=
  (List.range nInner).map fun n =>
    (List.range (ptrs.length - 1)).foldl (fun acc o =>
      (List.range' ptrs[o]! (ptrs[o + 1]! - ptrs[o]!)).foldl
        (fun acc k => if inds[k]! == n then acc + vals k * y o else acc) acc) 0

/-- The patterns: `(name, nOuter, nInner, full, density seed)`; `nnz = 0` from no inner index, and from
segments that are all empty. -/
def shapes : List (String × Nat × Nat × Bool × Nat) :=
  [("no segment", 0, 5, false, 1), ("no inner index", 4, 0, false, 2), ("one entry", 1, 1, true, 3),
    ("one full segment", 1, 9, true, 4), ("all empty", 3, 6, false, 5), ("full first", 7, 6, true, 6),
    ("random small", 9, 13, false, 7), ("random", 40, 25, false, 8), ("random wide", 25, 200, true, 9),
    ("one column", 17, 1, false, 10)]

/-- The row kernel on the storages of the pointers and of the indices of `L`, taken as they are
(`unsafeWithStorage`), with the bound of the indices assumed: it gives `some` where the sizes fit a
`USize`. The products dispatch to the kernel through `segmentProduct`, which falls back to the formula
where it gives `none`; this checks that the fall back is not what runs. -/
unsafe def kernelRuns {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (x : Tensor Float64 (Fin nInner)) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.segmentProductKernel sp hp sx hx lcProof L.values x).isSome

/-- The scatter kernel on the storages of the pointers and of the indices of `L`, as `kernelRuns`. -/
unsafe def scatterKernelRuns {nOuter nInner : Nat} (L : CompressedLayout Float64 nOuter nInner)
    (y : Tensor Float64 (Fin nOuter)) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.scatterProductKernel (nInner := nInner) sp hp sx hx lcProof L.values y).isSome

/-- The row kernel with a dense matrix on the storages of `L`, as `kernelRuns`. -/
unsafe def rowMatrixKernelRuns {nOuter nInner : Nat} (nL : Nat)
    (L : CompressedLayout Float64 nOuter nInner) (B : Tensor Float64 (Fin (nInner * nL))) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.rowMatrixKernel sp hp sx hx lcProof L.values B).isSome

/-- The scatter kernel with a dense matrix on the storages of `L`, as `kernelRuns`. -/
unsafe def scatterMatrixKernelRuns {nOuter nInner : Nat} (nL : Nat)
    (L : CompressedLayout Float64 nOuter nInner) (B : Tensor Float64 (Fin (nOuter * nL))) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.scatterMatrixKernel (nInner := nInner) sp hp sx hx lcProof L.values B).isSome

/-- The bits of the entries of a tensor. -/
def bitsOf {n : Nat} (t : Tensor Float64 (Fin n)) : List UInt64 :=
  (List.finRange n).map fun i => t[i].toBits

/-- The bits of the entries of a matrix tensor, row by row. -/
def bitsOf2 {a b : Nat} (t : Tensor Float64 (Fin a × Fin b)) : List UInt64 :=
  (List.finRange a).flatMap fun i => (List.finRange b).map fun l => t[(i, l)].toBits

/-- The four matrix-vector products of one pattern (read as CSR and as CSC) with the pointers in the
storage of bound `pb` and the indices in the storage of bound `ib`, against the formula and the
model. -/
unsafe def checkShape (name : String) (nOuter nInner : Nat) (full : Bool) (seed pb ib : Nat)
    (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let segs := if name == "all empty" then (List.range nOuter).map fun _ => []
    else randomSegments nOuter nInner seed full
  let ptrs := pointersOf segs
  let inds := segs.flatten
  let tag := s!"{name}, pointers {pb}, indices {ib}"
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray inds.length := IndexArray.ofFn ib (fun k => inds[k.1]! % ib)
    (fun _ => Nat.mod_lt _ hib)
  check (width ptr == expectedWidth pb && width ind == expectedWidth ib) s!"input widths ({tag})"
  let vals : Tensor Float64 (Fin inds.length) := Tensor.ofFn fun k => valueAt seed k.1
  let x : Tensor Float64 (Fin nInner) := Tensor.ofFn fun j => valueAt (seed + 5) j.1
  let want := (modelProduct ptrs inds (valueAt seed) (valueAt (seed + 5))).map (·.toBits)
  let y : Tensor Float64 (Fin nOuter) := Tensor.ofFn fun o => valueAt (seed + 11) o.1
  let wantScatter :=
    (modelScatter ptrs inds nInner (valueAt seed) (valueAt (seed + 11))).map (·.toBits)
  if h : CompressedPattern.Valid nInner ptr ind then
    -- CSR: the segments are the rows, `A *ᵥ x`
    let A : CsrMatrix Float64 (Fin nOuter) (Fin nInner) := CsrMatrix.ofValid ptr ind vals h
    check (width A.pointers == expectedWidth pb && width A.indices == expectedWidth ib)
      s!"CSR widths ({tag})"
    check (kernelRuns A.layout x) s!"CSR kernel applies ({tag})"
    let got := bitsOf (A *ᵥ x)
    let ref := bitsOf (CompressedLayout.Internal.segmentProductFormula A.layout x)
    check (got == ref) s!"CSR A *ᵥ x against the formula ({tag}): {got}, {ref}"
    check (got == want) s!"CSR A *ᵥ x against the model ({tag}): {got}, {want}"
    -- CSC: the segments are the columns, `x *ᵥ A`
    let B : CscMatrix Float64 (Fin nInner) (Fin nOuter) := CscMatrix.ofValid ptr ind vals h
    check (width B.pointers == expectedWidth pb && width B.indices == expectedWidth ib)
      s!"CSC widths ({tag})"
    check (kernelRuns B.layout x) s!"CSC kernel applies ({tag})"
    let got := bitsOf (x *ᵥ B)
    let ref := bitsOf (CompressedLayout.Internal.segmentProductFormula B.layout x)
    check (got == ref) s!"CSC x *ᵥ A against the formula ({tag}): {got}, {ref}"
    check (got == want) s!"CSC x *ᵥ A against the model ({tag}): {got}, {want}"
    -- the scatter kernel, CSR: `y *ᵥ A`, the rows scattered with the scales `y[o]`
    check (scatterKernelRuns A.layout y) s!"CSR scatter kernel applies ({tag})"
    let got := bitsOf (y *ᵥ A)
    let ref := bitsOf (CompressedLayout.Internal.scatterProductFormula A.layout y)
    check (got == ref) s!"CSR y *ᵥ A against the formula ({tag}): {got}, {ref}"
    check (got == wantScatter) s!"CSR y *ᵥ A against the model ({tag}): {got}, {wantScatter}"
    -- the scatter kernel, CSC: `B *ᵥ y`, the columns scattered with the scales `y[o]`
    check (scatterKernelRuns B.layout y) s!"CSC scatter kernel applies ({tag})"
    let got := bitsOf (B *ᵥ y)
    let ref := bitsOf (CompressedLayout.Internal.scatterProductFormula B.layout y)
    check (got == ref) s!"CSC B *ᵥ y against the formula ({tag}): {got}, {ref}"
    check (got == wantScatter) s!"CSC B *ᵥ y against the model ({tag}): {got}, {wantScatter}"
    -- the products with a dense matrix, `nL` columns: `A *ᵥ B` of CSR (row kernel) and of CSC (scatter)
    for nL in [0, 1, 3] do
      let tagL := s!"{tag}, nL {nL}"
      let bval (seed' j l : Nat) : Float64 := valueAt seed' (j * 5 + l)
      let Bin : Tensor Float64 (Fin nInner × Fin nL) :=
        Tensor.ofFn fun (j, l) => bval (seed + 17) j.1 l.1
      let Bout : Tensor Float64 (Fin nOuter × Fin nL) :=
        Tensor.ofFn fun (o, l) => bval (seed + 23) o.1 l.1
      let rows := (List.range nL).map fun l =>
        modelProduct ptrs inds (valueAt seed) (fun j => bval (seed + 17) j l)
      let wantRow := (List.range nOuter).flatMap fun o =>
        (List.range nL).map fun l => ((rows[l]!)[o]!).toBits
      let scatters := (List.range nL).map fun l =>
        modelScatter ptrs inds nInner (valueAt seed) (fun o => bval (seed + 23) o l)
      let wantScatterB := (List.range nInner).flatMap fun n =>
        (List.range nL).map fun l => ((scatters[l]!)[n]!).toBits
      let BinFlat : Tensor Float64 (Fin (nInner * nL)) := Bin.reindex rfl
      check (rowMatrixKernelRuns nL A.layout BinFlat) s!"CSR matrix kernel applies ({tagL})"
      let got := bitsOf2 (A *ᵥ Bin)
      let ref := bitsOf (CompressedLayout.Internal.rowMatrixFormula A.layout BinFlat)
      check (got == ref) s!"CSR A *ᵥ B against the formula ({tagL}): {got}, {ref}"
      check (got == wantRow) s!"CSR A *ᵥ B against the model ({tagL}): {got}, {wantRow}"
      let BoutFlat : Tensor Float64 (Fin (nOuter * nL)) := Bout.reindex rfl
      check (scatterMatrixKernelRuns nL B.layout BoutFlat) s!"CSC matrix kernel applies ({tagL})"
      let got := bitsOf2 (B *ᵥ Bout)
      let ref := bitsOf (CompressedLayout.Internal.scatterMatrixFormula B.layout BoutFlat)
      check (got == ref) s!"CSC A *ᵥ B against the formula ({tagL}): {got}, {ref}"
      check (got == wantScatterB) s!"CSC A *ᵥ B against the model ({tagL}): {got}, {wantScatterB}"
  else
    throw (IO.userError s!"SparseMatrixProductKernels test failed: invalid pattern ({tag})")

unsafe def run : IO Unit := do
  for (name, nOuter, nInner, full, seed) in shapes do
    for pb in bounds do
      for ib in bounds do
        if hpb : 0 < pb then
          if hib : 0 < ib then
            checkShape name nOuter nInner full seed pb ib hpb hib

end NumLean.Tests.SparseMatrixProductKernels
