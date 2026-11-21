module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.CsrMatrixRun

@[expose] public section

/-! Run-time tests of `CscMatrix`, also of `ofCoo` (the entries with duplicates, unsorted, positions stored
for the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`, against a column-major model that sums in stored order from
`0.0`, bit for bit) and `toCoo` (against the model `0.0 + v`): `mk?` against the invariant, `A[i, j]` against a model, `toDense`
(compiled: a scatter through the positions `positions 1 nJ`) against its definition spelled out with
`Tensor.ofFn` and against a dense model, bit for bit (`Float.toBits`, so `-0.0` and NaN are
distinguished), and `transpose` (a CSR matrix read as CSC, and a CSC matrix read as CSR) against the
transposed dense model. The matrices are the valid cases of `Tests/Tensor/CompressedPatternRun.lean` (empty columns,
full columns, `nnz = 0`, no column) and its random patterns, read with the segments as columns, with
`Float64` values that include `-0.0`, `0.0`, NaN and huge numbers, with the pointers and the row
indices in the 9 pairs of storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`): with 8 rows, where the dense
matrix is compared, and with `ib - 1` rows, where `A[i, j]` is compared at the stored rows and their
neighbours. -/

namespace NumLean.Tests.CscMatrix

open NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern NumLean.Tests.CsrMatrix

/-- The definition of `toDense`, spelled out: its compiled body is the scatter. -/
def referenceToDense {nI nJ : Nat} (A : CscMatrix Float64 (Fin nI) (Fin nJ)) :
    Tensor Float64 (Fin nI × Fin nJ) :=
  Tensor.ofFn fun ij => A[ij]

/-- The stored entries of the model as `(position j + nCols * i, value)`, `i` the row and `j` the
column, for a case read with the segments as columns. -/
def storedModel (c : Case) (inds : List Nat) (nCols seed : Nat) : List (Nat × Float64) :=
  (List.range inds.length).map fun k =>
    ((modelOuter c.ptrs k).getD 0 + nCols * inds[k]!, Tests.SparseVector.value seed k)

/-- `toCoo` against the model: `nnz`, the row-major positions and the values, and, with 8 rows, the
dense tensor of the COO tensor against `0.0 + v` at the stored positions and `0.0` elsewhere. -/
def checkToCoo {nRows nCols : Nat} (tag : String) (A : CscMatrix Float64 (Fin nRows) (Fin nCols))
    (stored : List (Nat × Float64)) (dense : Bool) : IO Unit := do
  let coo := A.toCoo
  check (coo.nnz == stored.length) s!"toCoo nnz ({tag})"
  check (coo.indices.table.toList == stored.map (·.1)) s!"toCoo positions ({tag})"
  for h : k in [0:coo.nnz] do
    if hk : k < coo.nnz then
      check ((coo.values[(⟨k, hk⟩ : Fin coo.nnz)]).toBits == (stored[k]!).2.toBits)
        s!"toCoo value {k} ({tag})"
  if dense then
    let d := CooTensor.toDense coo
    for i in List.finRange nRows do
      for j in List.finRange nCols do
        let want := match stored.find? (·.1 == j.1 + nCols * i.1) with
          | some (_, v) => 0.0 + v
          | none => 0.0
        check ((d[(i, j)]).toBits == want.toBits) s!"toCoo toDense [{i}, {j}] ({tag})"

/-- One case at one pair of storages, read with `c.ptrs` as the pointers of the columns, with 8 rows
(`small`) or `ib - 1` rows. -/
def checkCase (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
    IO Unit := do
  let nCols := c.ptrs.length - 1
  let nRows := if small then 8 else ib - 1
  let base := if small then 0 else nRows - 8
  let inds := c.offsets.map (base + ·)
  let ptr : IndexArray (nCols + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib
    (fun i => (base + c.offsets[i.1]!) % ib) (fun _ => Nat.mod_lt _ hib)
  let values : Tensor Float64 (Fin c.offsets.length) :=
    Tensor.ofFn fun k => Tests.SparseVector.value seed k.1
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, small {small}, seed {seed}"
  match (CscMatrix.mk? ptr ind values : Option (CscMatrix Float64 (Fin nRows) (Fin nCols))),
      (CsrMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nCols) (Fin nRows))) with
  | none, none => check (!c.valid) s!"mk? rejected a valid matrix ({tag})"
  | some A, some R =>
    check c.valid s!"mk? accepted an invalid matrix ({tag})"
    check (A.nnz == inds.length) s!"nnz ({tag})"
    check (width A.pointers.table == expectedWidth pb && width A.indices.table == expectedWidth ib)
      s!"widths ({tag})"
    -- `A[i, j]`: the row `i` stored in the column `j`
    for j in List.finRange nCols do
      for n in probes nRows inds do
        if h : n < nRows then
          let got := (A[((⟨n, h⟩ : Fin nRows), j)]).toBits
          let want := (modelAt c inds seed j.1 n).toBits
          check (got == want) s!"A[{n}, {j}] ({tag}): {got}, {want}"
          -- the transpose of the CSR matrix with the same arrays has the same entries
          check ((R.transpose[((⟨n, h⟩ : Fin nRows), j)]).toBits == want) s!"CSR transpose [{n}, {j}] ({tag})"
          check ((A.transpose[(j, (⟨n, h⟩ : Fin nRows))]).toBits == want) s!"CSC transpose [{j}, {n}] ({tag})"
    checkToCoo tag A (storedModel c inds nCols seed) small
    -- every column, empty ones included, as a sparse vector that keeps the storage of the indices
    for j in List.finRange nCols do
      checkSegment s!"column, {tag}" c inds seed j.1 nRows (width A.indices.table) (A.col j) small
      if small then
        let d := CscMatrix.toDense A
        let r := SparseVector.toDense (A.col j)
        for n in List.finRange nRows do
          check ((r[n]).toBits == (d[(n, j)]).toBits) s!"toDense of column {j} [{n}] ({tag})"
    if small then
      let d := CscMatrix.toDense A
      let ref := referenceToDense A
      let dt := CsrMatrix.toDense A.transpose
      let dr := CscMatrix.toDense R.transpose
      for j in List.finRange nCols do
        for n in List.finRange nRows do
          let want := (modelAt c inds seed j.1 n.1).toBits
          let got := (d[(n, j)]).toBits
          check (got == (ref[(n, j)]).toBits) s!"toDense reference [{n}, {j}] ({tag})"
          check (got == want) s!"toDense model [{n}, {j}] ({tag}): {got}, {want}"
          check ((dt[(j, n)]).toBits == want) s!"toDense of the CSC transpose [{j}, {n}] ({tag})"
          check ((dr[(n, j)]).toBits == want) s!"toDense of the CSR transpose [{n}, {j}] ({tag})"
      -- `toDense` of the transpose is the transpose of `toDense`
      let t := (CsrMatrix.toDense R).transpose
      let t' := CscMatrix.toDense R.transpose
      let u := (CscMatrix.toDense A).transpose
      let u' := CsrMatrix.toDense A.transpose
      for j in List.finRange nCols do
        for n in List.finRange nRows do
          check ((t[(n, j)]).toBits == (t'[(n, j)]).toBits) s!"CSR toDense_transpose [{n}, {j}] ({tag})"
          check ((u[(j, n)]).toBits == (u'[(j, n)]).toBits) s!"CSC toDense_transpose [{j}, {n}] ({tag})"
  | _, _ => throw (IO.userError s!"CscMatrix test failed: mk? disagree ({tag})")

/-- The arrays of the CSC matrix of the stored entries, given as `(row-major position, value)` sorted by
column-major position: the pointers count the entries per column, the indices are the rows. -/
def arraysOfCsc (nI nJ : Nat) (stored : List (Nat × Float64)) : List Nat × List Nat :=
  ((List.range (nJ + 1)).map fun c => (stored.filter (·.1 / nI < c)).length, stored.map (·.1 % nI))

/-- `ofCoo` of a COO tensor with the entries `entries` (row-major positions below `nI * nJ`, stored for
the bound `sb`) against the column-major model: the entries with the positions `i + nI * j` summed in
stored order from `0.0` and sorted; `nnz`, the arrays and their widths, the values, and `toDense` (with
`dense`, against the model and the COO tensor) or `A[i, j]` at the stored positions and their neighbours. -/
def checkOfCoo (nI nJ cnt seed sb : Nat) (hsb : 0 < sb) (dense : Bool) : IO Unit := do
  let entries := cooEntries nI nJ cnt seed
  let indices : IndexArray entries.length := IndexArray.ofFn sb (fun k => (entries[k.1]!).1 % sb)
    (fun _ => Nat.mod_lt _ hsb)
  let values : Tensor Float64 (Fin entries.length) := Tensor.ofFn fun k => (entries[k.1]!).2
  let tag := s!"CSC ofCoo {nI}×{nJ}, cnt {cnt}, seed {seed}, bound {sb}"
  match CooTensor.mk? (I := Fin nI × Fin nJ) indices values with
  | none => throw (IO.userError s!"CscMatrix test failed: CooTensor.mk? ({tag})")
  | some x =>
    let A := CscMatrix.ofCoo x
    -- column-major keys `i + nI * j` of the row-major positions `j + nJ * i`
    let swapped := entries.map fun (p, v) => (p / nJ + nI * (p % nJ), v)
    let stored := sumsModel swapped
    let (ptrs, rows) := arraysOfCsc nI nJ stored
    check (A.nnz == stored.length) s!"nnz ({tag}): {A.nnz}, {stored.length}"
    check (A.pointers.table.toList == ptrs) s!"pointers ({tag}): {A.pointers.table.toList}, {ptrs}"
    check (A.indices.table.toList == rows) s!"indices ({tag})"
    check (width A.pointers.table == expectedWidth (stored.length + 1)) s!"pointers width ({tag})"
    check (width A.indices.table == expectedWidth nI) s!"indices width ({tag})"
    for h : k in [0:A.nnz] do
      if hk : k < A.nnz then
        check ((A.values[(⟨k, hk⟩ : Fin A.nnz)]).toBits == (stored[k]!).2.toBits) s!"value {k} ({tag})"
    -- the model of the dense matrix, by row-major position
    let model := denseOf (nI * nJ) (sumsModel entries)
    if dense then
      let d := CscMatrix.toDense A
      let e := CooTensor.toDense x
      for i in List.finRange nI do
        for j in List.finRange nJ do
          let ij : Fin nI × Fin nJ := (i, j)
          check ((d[ij]).toBits == model[i.1 * nJ + j.1]!.toBits) s!"toDense [{i}, {j}] ({tag})"
          check ((d[ij]).toBits == (e[ij]).toBits) s!"toDense_ofCoo [{i}, {j}] ({tag})"
    else
      for (p, _) in sumsModel entries do
        for q in [p - 1, p, p + 1] do
          if h : q / nJ < nI then
            if hj : q % nJ < nJ then
              let want := match (sumsModel entries).find? (·.1 == q) with
                | some (_, v) => v
                | none => 0.0
              check ((A[((⟨q / nJ, h⟩ : Fin nI), (⟨q % nJ, hj⟩ : Fin nJ))]).toBits == want.toBits)
                s!"A[{q / nJ}, {q % nJ}] ({tag})"

def runOfCoo : IO Unit := do
  for (nI, nJ) in [(0, 3), (3, 0), (1, 1), (4, 5), (7, 3), (5, 8)] do
    for cnt in [0, 1, 7, 30] do
      for seed in [1, 2, 3] do
        for sb in bounds do
          if hsb : 0 < sb then
            checkOfCoo nI nJ cnt seed sb hsb true
  for sb in bounds do
    if hsb : 0 < sb then
      for (nI, nJ) in [(sb, 1), (sb / 3, 3), (sb / 4, 4), (sb / 2, 2)] do
        for cnt in [0, 1, 7, 30] do
          for seed in [1, 2, 3] do
            checkOfCoo nI nJ cnt seed sb hsb false

def run : IO Unit := do
  runOfCoo
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in cases ++ randomCases do
            for seed in [1, 2] do
              checkCase c pb ib seed hpb hib true
              checkCase c pb ib seed hpb hib false

end NumLean.Tests.CscMatrix
