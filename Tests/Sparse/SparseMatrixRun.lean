/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun

@[expose] public section

/-! Run-time tests of `SparseMatrix`, by rows (`CsrMatrix`, the first half) and by columns (`CscMatrix`, the second half, with the suffix `Csc`; the columns also run `ofCoo` and `transpose`):

**By rows.** `mk?` against the invariant, `A[i, j]` against a model, and `toDense`
(compiled: the scatter of the linear sparse vector) against its definition spelled out with `Tensor.ofFn` and
against a dense model, bit for bit (`Float.toBits`, so `-0.0` and NaN are distinguished). The matrices are
the valid cases of `Tests/Tensor/CompressedPatternRun.lean` (empty rows, full rows, `nnz = 0`, `nOuter = 0`) and its random
patterns, with `Float64` values that include `-0.0`, `0.0`, NaN and huge numbers, with the pointers and the
indices in the 9 pairs of storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`): with 8 columns, where the dense
matrix is compared, and with `ib - 1` columns, where `A[i, j]` is compared at the stored columns and
their neighbours.

`toCoo` is checked against the model `0.0 + v`: the stored entries as `(linear position, value)`, and the
dense tensor of the COO tensor, which adds every entry to `0.0`. `ofDense` and `ofCoo` are checked on
dense shapes (with duplicates, unsorted entries, empty rows, and `I = Fin a × Fin b`) and on shapes whose
linear positions are in the three storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`), against models of the
three arrays, bit for bit, with the storage widths of the arrays produced (pointers from `nnz + 1`,
indices from `nJ`). -/

namespace NumLean.Tests.SparseMatrix

open NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern

/-- The definition of `toDense`, spelled out (`referenceToDense`): its compiled body is the scatter. -/
def referenceToDense {nI nJ : Nat} (A : CsrMatrix Float64 (Fin nI) (Fin nJ)) :
    Tensor Float64 (Fin nI × Fin nJ) :=
  Tensor.ofFn fun ij => A[ij]

/-- The value of the model at the row `o` and the column `n`. -/
def modelAt (c : Case) (inds : List Nat) (seed o n : Nat) : Float64 :=
  match modelFind c.ptrs inds o n with
  | some k => Tests.SparseVector.value seed k
  | none => 0.0

/-- The stored entries of the model as `(linear position, value)`. -/
def storedModel (c : Case) (inds : List Nat) (nInner seed : Nat) : List (Nat × Float64) :=
  (List.range inds.length).map fun k =>
    ((modelOuter c.ptrs k).getD 0 * nInner + inds[k]!, Tests.SparseVector.value seed k)

/-- `toCoo` against the model: `nnz`, the linear positions and the values, and, with 8 columns, the
dense tensor of the COO tensor against `0.0 + v` at the stored positions and `0.0` elsewhere. -/
def checkToCoo {nOuter nInner : Nat} (tag : String) (A : CsrMatrix Float64 (Fin nOuter) (Fin nInner))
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
    for o in List.finRange nOuter do
      for n in List.finRange nInner do
        let want := match stored.find? (·.1 == o.1 * nInner + n.1) with
          | some (_, v) => 0.0 + v
          | none => 0.0
        check ((d[(o, n)]).toBits == want.toBits) s!"toCoo toDense [{o}, {n}] ({tag})"

/-- The segment `o` of the model against a sparse vector `v` (`A.row o` or `A.col o`): the number of
entries, the indices and their storage (kept from `width`), the values bit for bit, `v[n]` at the probes,
and, with a dense matrix (`dense`), the dense vector of `v` against the model. -/
def checkSegment (tag : String) (c : Case) (inds : List Nat) (seed o nInner : Nat) (width' : Nat)
    (v : SparseVector Float64 (Fin nInner)) (dense : Bool) : IO Unit := do
  let lo := c.ptrs[o]!
  let hi := c.ptrs[o + 1]!
  check (v.nnz == hi - lo) s!"segment {o} nnz ({tag}): {v.nnz}, {hi - lo}"
  check (v.indices.table.toList == (inds.drop lo).take (hi - lo)) s!"segment {o} indices ({tag})"
  check (width v.indices.table == width') s!"segment {o} width ({tag}): {width v.indices.table}, {width'}"
  for h : k in [0:v.nnz] do
    if hk : k < v.nnz then
      check ((v.values[(⟨k, hk⟩ : Fin v.nnz)]).toBits == (Tests.SparseVector.value seed (lo + k)).toBits)
        s!"segment {o} value {k} ({tag})"
  for n in probes nInner inds do
    if h : n < nInner then
      check ((v[(⟨n, h⟩ : Fin nInner)]).toBits == (modelAt c inds seed o n).toBits)
        s!"segment {o} entry {n} ({tag})"
  if dense then
    let d := SparseVector.toDense v
    for n in List.finRange nInner do
      check ((d[n]).toBits == (modelAt c inds seed o n.1).toBits) s!"segment {o} dense {n} ({tag})"

/-- One case at one pair of storages, with 8 columns (`small`) or `ib - 1` columns. -/
def checkCase (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
    IO Unit := do
  let nOuter := c.ptrs.length - 1
  let nInner := if small then 8 else ib - 1
  let base := if small then 0 else nInner - 8
  let inds := c.offsets.map (base + ·)
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib
    (fun i => (base + c.offsets[i.1]!) % ib) (fun _ => Nat.mod_lt _ hib)
  let values : Tensor Float64 (Fin c.offsets.length) :=
    Tensor.ofFn fun k => Tests.SparseVector.value seed k.1
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, small {small}, seed {seed}"
  match (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nOuter) (Fin nInner))) with
  | none => check (!c.valid) s!"mk? rejected a valid matrix ({tag})"
  | some A =>
    check c.valid s!"mk? accepted an invalid matrix ({tag})"
    check (A.nnz == inds.length) s!"nnz ({tag})"
    check (width A.pointers.table == expectedWidth pb && width A.indices.table == expectedWidth ib)
      s!"widths ({tag})"
    for o in List.finRange nOuter do
      for n in probes nInner inds do
        if h : n < nInner then
          let got := (A[(o, (⟨n, h⟩ : Fin nInner))]).toBits
          let want := (modelAt c inds seed o.1 n).toBits
          check (got == want) s!"A[{o}, {n}] ({tag}): {got}, {want}"
    checkToCoo tag A (storedModel c inds nInner seed) small
    -- every row, empty ones included, as a sparse vector that keeps the storage of the indices
    for o in List.finRange nOuter do
      checkSegment s!"row, {tag}" c inds seed o.1 nInner (width A.indices.table) (A.row o) small
      if small then
        let d := SparseMatrix.toDense A
        let r := SparseVector.toDense (A.row o)
        for n in List.finRange nInner do
          check ((r[n]).toBits == (d[(o, n)]).toBits) s!"toDense of row {o} [{n}] ({tag})"
    if small then
      let d := SparseMatrix.toDense A
      let ref := referenceToDense A
      for o in List.finRange nOuter do
        for n in List.finRange nInner do
          let got := (d[(o, n)]).toBits
          check (got == (ref[(o, n)]).toBits) s!"toDense reference [{o}, {n}] ({tag})"
          check (got == (modelAt c inds seed o.1 n.1).toBits)
            s!"toDense model [{o}, {n}] ({tag}): {got}, {(modelAt c inds seed o.1 n.1).toBits}"
      let dv := SparseVector.toDense A.toSparseVector
      for ij in List.finRange (nOuter * nInner) do
        let i : Fin nOuter × Fin nInner := fromFin ij
        check ((dv[i]).toBits == (d[i]).toBits) s!"toDense_toSparseVector [{ij}] ({tag})"

/-- The dense model: `0.0` at every position, then the stored entries. -/
def denseOf (n : Nat) (stored : List (Nat × Float64)) : Array Float64 :=
  stored.foldl (fun (a : Array Float64) (q, v) => a.set! q v) (Array.replicate n 0.0)

/-- The arrays of the matrix of the stored entries (sorted by position, each once) on `nI × nJ`: the
pointers count the entries per row, the indices are the columns. -/
def arraysOf (nI nJ : Nat) (stored : List (Nat × Float64)) : List Nat × List Nat :=
  ((List.range (nI + 1)).map fun r => (stored.filter (·.1 / nJ < r)).length,
    stored.map (·.1 % nJ))

/-- `A` against the stored entries: `nnz`, the arrays and their widths, the values bit for bit. With a
dense matrix (`dense`), every entry of `toDense A` against `denseOf`; otherwise `A[i, j]` at the stored
positions and their neighbours. -/
def checkStored {nI nJ : Nat} (tag : String) (A : CsrMatrix Float64 (Fin nI) (Fin nJ))
    (stored : List (Nat × Float64)) (dense : Bool) : IO Unit := do
  let (ptrs, cols) := arraysOf nI nJ stored
  check (A.nnz == stored.length) s!"nnz ({tag}): {A.nnz}, {stored.length}"
  check (A.pointers.table.toList == ptrs) s!"pointers ({tag}): {A.pointers.table.toList}, {ptrs}"
  check (A.indices.table.toList == cols) s!"indices ({tag})"
  check (width A.pointers.table == expectedWidth (stored.length + 1)) s!"pointers width ({tag}): {width A.pointers.table}"
  check (width A.indices.table == expectedWidth nJ) s!"indices width ({tag}): {width A.indices.table}"
  for h : k in [0:A.nnz] do
    if hk : k < A.nnz then
      check ((A.values[(⟨k, hk⟩ : Fin A.nnz)]).toBits == (stored[k]!).2.toBits) s!"value {k} ({tag})"
  if dense then
    let model := denseOf (nI * nJ) stored
    let d := SparseMatrix.toDense A
    for o in List.finRange nI do
      for n in List.finRange nJ do
        check ((d[(o, n)]).toBits == model[o.1 * nJ + n.1]!.toBits)
          s!"toDense [{o}, {n}] ({tag}): {d[(o, n)]}, {model[o.1 * nJ + n.1]!}"
  else
    for (p, _) in stored do
      for q in [p - 1, p, p + 1] do
        if h : q / nJ < nI then
          if hj : q % nJ < nJ then
            let want := match stored.find? (·.1 == q) with
              | some (_, v) => v
              | none => 0.0
            check ((A[((⟨q / nJ, h⟩ : Fin nI), (⟨q % nJ, hj⟩ : Fin nJ))]).toBits == want.toBits)
              s!"A[{q / nJ}, {q % nJ}] ({tag})"

/-- `ofDense` of the dense matrix `denseValue variant seed (row-major position)`: the entries that are
not `0` (`-0.0` dropped, NaN kept), in row-major order. -/
def checkOfDense (nI nJ variant seed : Nat) : IO Unit := do
  let x : Tensor Float64 (Fin nI × Fin nJ) :=
    Tensor.ofFn fun ij => Tests.SparseVector.denseValue variant seed (toFin ij).1
  let stored := Tests.SparseVector.keptModel (nI * nJ) variant seed
  checkStored s!"ofDense {nI}×{nJ}, variant {variant}, seed {seed}" (SparseMatrix.ofDense x) stored true

/-- The linear positions that a COO test uses: all of them if there are few, otherwise the first and the
last ones of each row and some around the middle (all below `nI * nJ`). -/
def palette (nI nJ : Nat) : List Nat :=
  let p := nI * nJ
  if p ≤ 40 then List.range p
  else ([0, 1, 2, nJ - 1, nJ, nJ + 1, p / 2, p / 2 + 1, p - nJ, p - 2, p - 1].filter (· < p)).eraseDups

/-- The entries of a COO test: `cnt` positions from the palette (so duplicates occur and the order is not
sorted) with the values of `Tests.SparseVector.value`. -/
def cooEntries (nI nJ cnt seed : Nat) : List (Nat × Float64) :=
  let pal := palette nI nJ
  if pal.isEmpty then []
  else (List.range cnt).map fun k =>
    (pal[prng (seed + 17 * k) / 2 ^ 9 % pal.length]!, Tests.SparseVector.value seed k)

/-- The sorted distinct positions of the entries with the sum of the entries at each, from `0.0` in
stored order. -/
def sumsModel (entries : List (Nat × Float64)) : List (Nat × Float64) :=
  let ps := ((entries.map (·.1)).eraseDups.toArray.qsort (· < ·)).toList
  ps.map fun p => (p, entries.foldl (fun acc (q, v) => if q == p then acc + v else acc) 0.0)

/-- `ofCoo` of a COO tensor with the entries `entries`, the positions stored for the bound `sb`: the
arrays against the model of the summed entries, `toDense` against the model and against `toDense` of the
COO tensor, if `dense`. -/
def checkOfCoo (nI nJ cnt seed sb : Nat) (hsb : 0 < sb) (dense : Bool) : IO Unit := do
  let entries := cooEntries nI nJ cnt seed
  let indices : IndexArray entries.length := IndexArray.ofFn sb (fun k => (entries[k.1]!).1 % sb)
    (fun _ => Nat.mod_lt _ hsb)
  let values : Tensor Float64 (Fin entries.length) := Tensor.ofFn fun k => (entries[k.1]!).2
  let tag := s!"ofCoo {nI}×{nJ}, cnt {cnt}, seed {seed}, bound {sb}"
  match CooTensor.mk? (I := Fin nI × Fin nJ) indices values with
  | none => throw (IO.userError s!"CsrMatrix test failed: CooTensor.mk? ({tag})")
  | some x =>
    let A : CsrMatrix Float64 (Fin nI) (Fin nJ) := SparseMatrix.ofCoo x
    let stored := sumsModel entries
    checkStored tag A stored dense
    if dense then
      let d := SparseMatrix.toDense A
      let e := CooTensor.toDense x
      for ij in List.finRange (nI * nJ) do
        let i : Fin nI × Fin nJ := fromFin ij
        check ((d[i]).toBits == (e[i]).toBits) s!"toDense_ofCoo [{ij}] ({tag})"

/-- `ofDense` and `ofCoo` on `I = Fin 2 × Fin 3` and `J = Fin 4`: the dense matrix against the model by
the row-major position `toFin`. -/
def checkProductIndex (variant seed : Nat) : IO Unit := do
  let x : Tensor Float64 ((Fin 2 × Fin 3) × Fin 4) :=
    Tensor.ofFn fun ij => Tests.SparseVector.denseValue variant seed (toFin ij).1
  let stored := Tests.SparseVector.keptModel 24 variant seed
  let model := denseOf 24 stored
  let d := SparseMatrix.toDense (SparseMatrix.ofDense x : CsrMatrix Float64 ((Fin 2 × Fin 3)) (Fin 4))
  for ij in List.finRange 24 do
    let i : (Fin 2 × Fin 3) × Fin 4 := fromFin ij
    check ((d[i]).toBits == model[ij.1]!.toBits) s!"product ofDense [{ij}] (variant {variant})"
  let entries := cooEntries 6 4 30 seed
  let coo : CooTensor Float64 ((Fin 2 × Fin 3) × Fin 4) :=
    CooTensor.ofFn (n := entries.length) fun k => (fromFin ⟨(entries[k.1]!).1 % 24, Nat.mod_lt _ (by decide)⟩,
      (entries[k.1]!).2)
  let dm := denseOf 24 (sumsModel (entries.map fun (p, v) => (p % 24, v)))
  let dc := SparseMatrix.toDense (SparseMatrix.ofCoo coo : CsrMatrix Float64 ((Fin 2 × Fin 3)) (Fin 4))
  for ij in List.finRange 24 do
    let i : (Fin 2 × Fin 3) × Fin 4 := fromFin ij
    check ((dc[i]).toBits == dm[ij.1]!.toBits) s!"product ofCoo [{ij}] (seed {seed})"

def runConstruct : IO Unit := do
  for (nI, nJ) in [(0, 3), (3, 0), (1, 1), (4, 5), (7, 3), (5, 8)] do
    for variant in [0, 1, 2] do
      for seed in [1, 2, 3] do
        checkOfDense nI nJ variant seed
    for cnt in [0, 1, 7, 30] do
      for seed in [1, 2, 3] do
        for sb in bounds do
          if hsb : 0 < sb then
            checkOfCoo nI nJ cnt seed sb hsb true
  for sb in bounds do
    if hsb : 0 < sb then
      for (nI, nJ) in [(1, sb), (3, sb / 3), (4, sb / 4), (2, sb / 2)] do
        for cnt in [0, 1, 7, 30] do
          for seed in [1, 2, 3] do
            checkOfCoo nI nJ cnt seed sb hsb false
  for variant in [0, 1, 2] do
    for seed in [1, 2, 3] do
      checkProductIndex variant seed

/-- `A[i, j]` and `v[i]` past `USize.size`: a matrix with `2 ^ 64 + 8` columns and a vector of that length, each
with one stored entry at `5`. The inner dimension fails the size test `fitsUSize`, so the reads run the `Nat`
search; a read that truncated the index to a `USize` would find the entry `5` at `2 ^ 64 + 5`. -/
def checkWideInner : IO Unit := do
  let n := 2 ^ 64 + 8
  let ptr : IndexArray 2 := IndexArray.ofFn 2 (fun i => i.1) (fun i => i.2)
  let ind : IndexArray 1 := IndexArray.ofFn n (fun _ => 5) (fun _ => by decide)
  let values : Tensor Float64 (Fin 1) := Tensor.ofFn fun _ => 7.0
  match (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin 1) (Fin n))) with
  | none => check false "mk? rejected the matrix with 2 ^ 64 + 8 columns"
  | some A =>
    check (A[((0 : Fin 1), (⟨5, by decide⟩ : Fin n))] == 7.0) "A[0, 5], 2 ^ 64 + 8 columns"
    check (A[((0 : Fin 1), (⟨2 ^ 64 + 5, by decide⟩ : Fin n))] == 0.0) "A[0, 2 ^ 64 + 5], 2 ^ 64 + 8 columns"
    check (A[((0 : Fin 1), (⟨2 ^ 64, by decide⟩ : Fin n))] == 0.0) "A[0, 2 ^ 64], 2 ^ 64 + 8 columns"
  match (SparseVector.mk? ind values : Option (SparseVector Float64 (Fin n))) with
  | none => check false "mk? rejected the vector of length 2 ^ 64 + 8"
  | some v =>
    check (v[(⟨5, by decide⟩ : Fin n)] == 7.0) "v[5], length 2 ^ 64 + 8"
    check (v[(⟨2 ^ 64 + 5, by decide⟩ : Fin n)] == 0.0) "v[2 ^ 64 + 5], length 2 ^ 64 + 8"

/-! ### By columns -/

/-- The definition of `toDense`, spelled out: its compiled body is the scatter. -/
def referenceToDenseCsc {nI nJ : Nat} (A : CscMatrix Float64 (Fin nI) (Fin nJ)) :
    Tensor Float64 (Fin nI × Fin nJ) :=
  Tensor.ofFn fun ij => A[ij]

/-- The stored entries of the model as `(position j + nCols * i, value)`, `i` the row and `j` the
column, for a case read with the segments as columns. -/
def storedModelCsc (c : Case) (inds : List Nat) (nCols seed : Nat) : List (Nat × Float64) :=
  (List.range inds.length).map fun k =>
    ((modelOuter c.ptrs k).getD 0 + nCols * inds[k]!, Tests.SparseVector.value seed k)

/-- `toCoo` against the model: `nnz`, the row-major positions and the values, and, with 8 rows, the
dense tensor of the COO tensor against `0.0 + v` at the stored positions and `0.0` elsewhere. -/
def checkToCooCsc {nRows nCols : Nat} (tag : String) (A : CscMatrix Float64 (Fin nRows) (Fin nCols))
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
def checkCaseCsc (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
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
  match (SparseMatrix.mk? ptr ind values : Option (CscMatrix Float64 (Fin nRows) (Fin nCols))),
      (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nCols) (Fin nRows))) with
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
    checkToCooCsc tag A (storedModelCsc c inds nCols seed) small
    -- every column, empty ones included, as a sparse vector that keeps the storage of the indices
    for j in List.finRange nCols do
      checkSegment s!"column, {tag}" c inds seed j.1 nRows (width A.indices.table) (A.col j) small
      if small then
        let d := SparseMatrix.toDense A
        let r := SparseVector.toDense (A.col j)
        for n in List.finRange nRows do
          check ((r[n]).toBits == (d[(n, j)]).toBits) s!"toDense of column {j} [{n}] ({tag})"
    if small then
      let d := SparseMatrix.toDense A
      let ref := referenceToDenseCsc A
      let dt := SparseMatrix.toDense A.transpose
      let dr := SparseMatrix.toDense R.transpose
      for j in List.finRange nCols do
        for n in List.finRange nRows do
          let want := (modelAt c inds seed j.1 n.1).toBits
          let got := (d[(n, j)]).toBits
          check (got == (ref[(n, j)]).toBits) s!"toDense reference [{n}, {j}] ({tag})"
          check (got == want) s!"toDense model [{n}, {j}] ({tag}): {got}, {want}"
          check ((dt[(j, n)]).toBits == want) s!"toDense of the CSC transpose [{j}, {n}] ({tag})"
          check ((dr[(n, j)]).toBits == want) s!"toDense of the CSR transpose [{n}, {j}] ({tag})"
      -- `toDense` of the transpose is the transpose of `toDense`
      let t := (SparseMatrix.toDense R).transpose
      let t' := SparseMatrix.toDense R.transpose
      let u := (SparseMatrix.toDense A).transpose
      let u' := SparseMatrix.toDense A.transpose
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
def checkOfCooCsc (nI nJ cnt seed sb : Nat) (hsb : 0 < sb) (dense : Bool) : IO Unit := do
  let entries := cooEntries nI nJ cnt seed
  let indices : IndexArray entries.length := IndexArray.ofFn sb (fun k => (entries[k.1]!).1 % sb)
    (fun _ => Nat.mod_lt _ hsb)
  let values : Tensor Float64 (Fin entries.length) := Tensor.ofFn fun k => (entries[k.1]!).2
  let tag := s!"CSC ofCoo {nI}×{nJ}, cnt {cnt}, seed {seed}, bound {sb}"
  match CooTensor.mk? (I := Fin nI × Fin nJ) indices values with
  | none => throw (IO.userError s!"CscMatrix test failed: CooTensor.mk? ({tag})")
  | some x =>
    let A : CscMatrix Float64 (Fin nI) (Fin nJ) := SparseMatrix.ofCoo x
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
      let d := SparseMatrix.toDense A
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

def runOfCooCsc : IO Unit := do
  for (nI, nJ) in [(0, 3), (3, 0), (1, 1), (4, 5), (7, 3), (5, 8)] do
    for cnt in [0, 1, 7, 30] do
      for seed in [1, 2, 3] do
        for sb in bounds do
          if hsb : 0 < sb then
            checkOfCooCsc nI nJ cnt seed sb hsb true
  for sb in bounds do
    if hsb : 0 < sb then
      for (nI, nJ) in [(sb, 1), (sb / 3, 3), (sb / 4, 4), (sb / 2, 2)] do
        for cnt in [0, 1, 7, 30] do
          for seed in [1, 2, 3] do
            checkOfCooCsc nI nJ cnt seed sb hsb false

def run : IO Unit := do
  runConstruct
  checkWideInner
  runOfCooCsc
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in cases ++ randomCases do
            for seed in [1, 2] do
              checkCase c pb ib seed hpb hib true
              checkCase c pb ib seed hpb hib false
              checkCaseCsc c pb ib seed hpb hib true
              checkCaseCsc c pb ib seed hpb hib false

end NumLean.Tests.SparseMatrix
