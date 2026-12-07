/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.SparseMatrixRun

@[expose] public section

/-! Run-time tests of the CSR ↔ CSC conversion (`SparseMatrix.toCsc`, `SparseMatrix.toCsr`, both the kernel and the formula
of `CompressedLayout.compressByInner`) and of `SparseMatrix.ofDense`, bit for bit (`Float.toBits`, so `-0.0`
and NaN are distinguished). The matrices are the valid cases of `Tests/Tensor/CompressedPatternRun.lean` (empty segments,
full segments, `nnz = 0`, no segment) and its random patterns, with 8 inner indices (the formula
searches every position of the matrix), with the pointers and the indices in the 9 pairs of storages
(bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`) and `Float64` values that include `-0.0`, `0.0` and NaN; empty rows
and empty columns occur in both directions. `toCsc` is checked against a column-major model of the
stored entries (the column pointers, the row indices, the values moved and never added, the widths),
`toCsr` against a row-major model, and each against the dense model; the two round trips give back the
arrays. The compiled conversion (a counting sort, `Internal.compressByInner`) is checked against the
formula `CompressedLayout.Internal.compressByInnerFormula` (the same arrays, storages and value bits),
and its kernel is checked to apply (`kernelApplies`); the round trips give back the pattern and the
values, and at `2 ^ 20` columns (the sort takes LSD radix passes) the conversion is checked against the
column-major model, every column pointer included. `SparseMatrix.ofDense` is checked against the
column-major model of the kept entries (`-0.0` dropped, NaN kept). -/

namespace NumLean.Tests.CompressedConversion

open NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern

/-- The compressed arrays of the entries `(o, n, v)` (outer index, inner index, value) with `nOuter`
segments: sorted by `(o, n)`, the pointers count the entries per segment, the indices are the inner
indices, the values follow. -/
def compressedModel (nOuter : Nat) (es : List (Nat × Nat × Float64)) :
    List Nat × List Nat × List Float64 :=
  let s := es.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)
  ((List.range (nOuter + 1)).map fun o => (s.filter (·.1 < o)).length, s.map (·.2.1),
    s.map (·.2.2))

/-- The value at `(o, n)` of the entries `(o, n, v)`, `0.0` where there is none. -/
def entryAt (es : List (Nat × Nat × Float64)) (o n : Nat) : Float64 :=
  match es.find? fun e => e.1 == o && e.2.1 == n with
  | some (_, _, v) => v
  | none => 0.0

/-- A CSC matrix against the entries `(row, column, value)`: `nnz`, the column pointers, the row indices,
the values bit for bit, the widths of a computed matrix (`widths`: pointers from `nnz + 1`, indices from
`nI`), and `A[i, j]` and `toDense A` at every position. -/
def checkCsc {nI nJ : Nat} (tag : String) (A : CscMatrix Float64 (Fin nI) (Fin nJ))
    (es : List (Nat × Nat × Float64)) (widths : Bool := true) : IO Unit := do
  let (ptrs, rows, vals) := compressedModel nJ (es.map fun (i, j, v) => (j, i, v))
  check (A.nnz == es.length) s!"CSC nnz ({tag}): {A.nnz}, {es.length}"
  check (A.pointers.table.toList == ptrs) s!"CSC pointers ({tag}): {A.pointers.table.toList}, {ptrs}"
  check (A.indices.table.toList == rows) s!"CSC indices ({tag}): {A.indices.table.toList}, {rows}"
  if widths then
    check (width A.pointers.table == expectedWidth (es.length + 1)) s!"CSC pointers width ({tag})"
    check (width A.indices.table == expectedWidth nI) s!"CSC indices width ({tag})"
  for h : k in [0:A.nnz] do
    if hk : k < A.nnz then
      check ((A.values[(⟨k, hk⟩ : Fin A.nnz)]).toBits == (vals[k]!).toBits) s!"CSC value {k} ({tag})"
  let d := SparseMatrix.toDense A
  for i in List.finRange nI do
    for j in List.finRange nJ do
      let want := (entryAt es i.1 j.1).toBits
      check ((A[(i, j)]).toBits == want) s!"CSC A[{i}, {j}] ({tag})"
      check ((d[(i, j)]).toBits == want) s!"CSC toDense [{i}, {j}] ({tag})"

/-- A CSR matrix against the entries `(row, column, value)`, as `checkCsc`. -/
def checkCsr {nI nJ : Nat} (tag : String) (A : CsrMatrix Float64 (Fin nI) (Fin nJ))
    (es : List (Nat × Nat × Float64)) (widths : Bool := true) : IO Unit := do
  let (ptrs, cols, vals) := compressedModel nI es
  check (A.nnz == es.length) s!"CSR nnz ({tag}): {A.nnz}, {es.length}"
  check (A.pointers.table.toList == ptrs) s!"CSR pointers ({tag}): {A.pointers.table.toList}, {ptrs}"
  check (A.indices.table.toList == cols) s!"CSR indices ({tag}): {A.indices.table.toList}, {cols}"
  if widths then
    check (width A.pointers.table == expectedWidth (es.length + 1)) s!"CSR pointers width ({tag})"
    check (width A.indices.table == expectedWidth nJ) s!"CSR indices width ({tag})"
  for h : k in [0:A.nnz] do
    if hk : k < A.nnz then
      check ((A.values[(⟨k, hk⟩ : Fin A.nnz)]).toBits == (vals[k]!).toBits) s!"CSR value {k} ({tag})"
  let d := SparseMatrix.toDense A
  for i in List.finRange nI do
    for j in List.finRange nJ do
      let want := (entryAt es i.1 j.1).toBits
      check ((A[(i, j)]).toBits == want) s!"CSR A[{i}, {j}] ({tag})"
      check ((d[(i, j)]).toBits == want) s!"CSR toDense [{i}, {j}] ({tag})"

/-- The kernel of `compressByInner` applies to `L`: on the store of its inner indices (read through
`unsafeStorage`, at the width of their storage), `compressByInnerKernel` gives `some`, so the formula is
not the branch that ran in the checks. The link of the store to the indices is the view itself (`lcProof`
in this unsafe test). -/
unsafe def kernelApplies {o i : Nat} (L : CompressedLayout Float64 o i) : Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices.table fun s h =>
    if hn : L.pattern.nnz < USize.size then
      (CompressedLayout.Internal.compressByInnerKernel L s h hn lcProof).isSome
    else false

/-- Two layouts have the same arrays, the same storages and the same value bits: the compiled conversion
against the formula `CompressedLayout.Internal.compressByInnerFormula`. -/
def checkSameLayout {o i : Nat} (tag : String) (L M : CompressedLayout Float64 o i) : IO Unit := do
  check (L.pattern.nnz == M.pattern.nnz) s!"kernel nnz ({tag})"
  check (L.pattern.pointers.table.toList == M.pattern.pointers.table.toList) s!"kernel pointers ({tag})"
  check (L.pattern.indices.table.toList == M.pattern.indices.table.toList) s!"kernel indices ({tag})"
  check (width L.pattern.pointers.table == width M.pattern.pointers.table) s!"kernel pointers width ({tag})"
  check (width L.pattern.indices.table == width M.pattern.indices.table) s!"kernel indices width ({tag})"
  let lv := (List.finRange L.pattern.nnz).map fun k => (L.values[k]).toBits
  let mv := (List.finRange M.pattern.nnz).map fun k => (M.values[k]).toBits
  check (lv == mv) s!"kernel values ({tag})"

/-- The round trip gives back the matrix: the same pattern (decided on the entries, whatever the
storages) and the same value bits. -/
def checkRoundTrip {o i : Nat} (tag : String) (L M : CompressedLayout Float64 o i) : IO Unit := do
  check (decide (L.pattern = M.pattern)) s!"round trip pattern ({tag})"
  if h : L.pattern.nnz = M.pattern.nnz then
    let lv := (List.finRange L.pattern.nnz).map fun k => (L.values[k]).toBits
    let mv := (List.finRange L.pattern.nnz).map fun k => (M.values[(h ▸ k : Fin M.pattern.nnz)]).toBits
    check (lv == mv) s!"round trip values ({tag})"

/-- One case at one pair of storages: the segments read as the rows of a CSR matrix with 8 columns
(converted by `toCsc`) and as the columns of a CSC matrix with 8 rows (converted by `toCsr`). -/
def checkCase (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let nOuter := c.ptrs.length - 1
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib (fun i => c.offsets[i.1]! % ib)
    (fun _ => Nat.mod_lt _ hib)
  let values : Tensor Float64 (Fin c.offsets.length) :=
    Tensor.ofFn fun k => Tests.SparseVector.value seed k.1
  -- the stored entries `(outer, inner, value)`
  let stored := (List.range c.offsets.length).map fun k =>
    ((modelOuter c.ptrs k).getD 0, c.offsets[k]!, Tests.SparseVector.value seed k)
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, seed {seed}"
  match (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nOuter) (Fin 8))),
      (SparseMatrix.mk? ptr ind values : Option (CscMatrix Float64 (Fin 8) (Fin nOuter))) with
  | some A, some B =>
    check (width A.pointers.table == expectedWidth pb && width A.indices.table == expectedWidth ib)
      s!"input widths ({tag})"
    checkCsr s!"CSR input, {tag}" A stored (widths := false)
    checkCsc s!"toCsc, {tag}" A.toCsc stored
    checkSameLayout s!"toCsc, {tag}" A.toCsc.layout
      (CompressedLayout.Internal.compressByInnerFormula A.layout)
    check (unsafe kernelApplies A.layout)
      s!"kernel applies, toCsc ({tag})"
    checkCsr s!"toCsc.toCsr, {tag}" A.toCsc.toCsr stored
    checkRoundTrip s!"toCsc.toCsr, {tag}" A.toCsc.toCsr.layout A.layout
    let swapped := stored.map fun (o, n, v) => (n, o, v)
    checkCsc s!"CSC input, {tag}" B swapped (widths := false)
    checkCsr s!"toCsr, {tag}" B.toCsr swapped
    checkSameLayout s!"toCsr, {tag}" B.toCsr.layout
      (CompressedLayout.Internal.compressByInnerFormula B.layout)
    check (unsafe kernelApplies B.layout)
      s!"kernel applies, toCsr ({tag})"
    checkCsc s!"toCsr.toCsc, {tag}" B.toCsr.toCsc swapped
    checkRoundTrip s!"toCsr.toCsc, {tag}" B.toCsr.toCsc.layout B.layout
  | _, _ => throw (IO.userError s!"CompressedConversion test failed: mk? ({tag})")

/-- `SparseMatrix.ofDense` of the dense matrix `denseValue variant seed (row-major position)`: the entries
that are not `0` (`-0.0` dropped, NaN kept) in column-major order, and the dense matrix back. -/
def checkOfDense (nI nJ variant seed : Nat) : IO Unit := do
  let x : Tensor Float64 (Fin nI × Fin nJ) :=
    Tensor.ofFn fun ij => Tests.SparseVector.denseValue variant seed (toFin ij).1
  let kept := Tests.SparseVector.keptModel (nI * nJ) variant seed
  let es := kept.map fun (p, v) => (p / nJ, p % nJ, v)
  let tag := s!"ofDense {nI}×{nJ}, variant {variant}, seed {seed}"
  let A := SparseMatrix.ofDense x
  checkCsc tag A es
  let d := SparseMatrix.toDense A
  for i in List.finRange nI do
    for j in List.finRange nJ do
      let v := x[(i, j)]
      let want := if v == 0 then (0.0 : Float64) else v
      check ((d[(i, j)]).toBits == want.toBits) s!"ofDense toDense [{i}, {j}] ({tag})"

/-- The column indices of the row `o` of a matrix with `nCols` columns: a random subset of the first,
the last and some middle columns (the row empty with probability `1 / 4`), sorted. -/
def bigRow (nCols seed o : Nat) : List Nat :=
  let rnd (s : Nat) : Nat := prng (prng s) >>> 32
  let r := rnd (seed + 13 * o)
  let cands := ([0, 1, 2, nCols / 3, nCols / 2, nCols / 2 + 1, nCols - 2, nCols - 1] ++
    (List.range 6).map fun t => rnd (seed + 100 * o + t) % nCols).mergeSort.eraseDups
  if r % 4 == 0 then [] else cands.zipIdx.filterMap fun (c, d) =>
    if (r >>> (d + 2)) % 2 == 1 then some c else none

/-- `toCsc` of a CSR matrix with `nRows` rows and `nCols = 2 ^ 20` columns: the sort of the column indices
takes LSD radix passes (`nCols > max (2 * nnz) (2 ^ 16)`). Against the column-major model: `nnz`, every
column pointer (from the counts per column), the row indices and the value bits, the widths; and the
round trip. The pointers and the column indices of the input are in the storages of bounds `pb` and `ib`.
-/
def checkRadix (nRows pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let nCols := 2 ^ 20
  let rows := (List.range nRows).map (bigRow nCols seed)
  let ptrs := rows.foldl (fun acc r => acc ++ [acc.getLast! + r.length]) [0]
  let cols := rows.flatten
  let nnz := cols.length
  let tag := s!"radix, {nRows} rows, pointers {pb}, indices {ib}, seed {seed}, nnz {nnz}"
  check ((Tensor.Internal.sortPlan nnz nCols).2 > 1) s!"radix passes ({tag})"
  let ptr : IndexArray (nRows + 1) := IndexArray.ofFn pb (fun i => ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray nnz := IndexArray.ofFn ib (fun i => cols[i.1]! % ib) (fun _ => Nat.mod_lt _ hib)
  let values : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => Tests.SparseVector.value seed k.1
  match (SparseMatrix.mk? ptr ind values : Option (CsrMatrix Float64 (Fin nRows) (Fin nCols))) with
  | none => throw (IO.userError s!"CompressedConversion test failed: mk? ({tag})")
  | some A =>
    let stored := (List.range nnz).map fun k =>
      ((modelOuter ptrs k).getD 0, cols[k]!, Tests.SparseVector.value seed k)
    let sorted := stored.mergeSort fun a b => a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.1 ≤ b.1)
    check (unsafe kernelApplies A.layout)
      s!"kernel applies ({tag})"
    let C := A.toCsc
    check (C.nnz == nnz) s!"nnz ({tag})"
    check (C.indices.table.toList == sorted.map (·.1)) s!"row indices ({tag})"
    check (width C.pointers.table == expectedWidth (nnz + 1)) s!"pointers width ({tag})"
    check (width C.indices.table == expectedWidth nRows) s!"indices width ({tag})"
    for h : k in [0:C.nnz] do
      if hk : k < C.nnz then
        check ((C.values[(⟨k, hk⟩ : Fin C.nnz)]).toBits == (sorted[k]!).2.2.toBits) s!"value {k} ({tag})"
    -- the column pointers: the counts per column, summed
    let counts := stored.foldl (fun (a : Array Nat) e => a.modify (e.2.1 + 1) (· + 1))
      (Array.replicate (nCols + 1) 0)
    let mut acc := 0
    for c in [0:nCols + 1] do
      acc := acc + counts[c]!
      if hc : c < nCols + 1 then
        if C.pointers.table[c] != acc then
          throw (IO.userError s!"CompressedConversion test failed: pointer {c} ({tag})")
    checkRoundTrip s!"radix round trip, {tag}" A.toCsc.toCsr.layout A.layout

def run : IO Unit := do
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in (cases ++ randomCases).filter (·.valid) do
            for seed in [1, 2] do
              checkCase c pb ib seed hpb hib
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for nRows in [0, 1, 6] do
            checkRadix nRows pb ib (17 * nRows + pb % 7) hpb hib
  for (nI, nJ) in [(0, 3), (3, 0), (1, 1), (4, 5), (7, 3), (5, 8)] do
    for variant in [0, 1, 2] do
      for seed in [3, 4] do
        checkOfDense nI nJ variant seed

end NumLean.Tests.CompressedConversion

namespace NumLean.Tests.CompressedConversionLaws

open NumLean

/-- `compressByInner` is its counting sort, and `toLinear` its expansion kernel (the `@[csimp]` lemmas). -/
example (L : CompressedLayout Float64 3 4) : L.compressByInner = L.compressByInnerImpl :=
  CompressedLayout.Lemmas.compressByInner_eq_impl L

example (p : CompressedPattern 3 4) : p.toLinear = p.toLinearImpl :=
  congrFun (congrFun (congrFun CompressedPattern.Lemmas.toLinear_eq_toLinearImpl 3) 4) p

/-- The entries of the converted layout, of a segment as a sparse vector, and of the layout of a linear pattern. -/
example (L : CompressedLayout Float64 3 4) (o : Fin 3) (n : Fin 4) :
    L.compressByInner.get n o = L.get o n :=
  CompressedLayout.Lemmas.get_compressByInner L o n

example (L : CompressedLayout Float64 3 4) (o : Fin 3) (j : Fin 4) :
    (L.segment o : SparseVector Float64 (Fin 4))[j] = L.get o j :=
  CompressedLayout.Lemmas.getElem_segment L o j

example (q : SparseVector.Pattern (3 * 4)) : q.nnz = (CompressedPattern.ofLinear (nOuter := 3) (nInner := 4) q).nnz :=
  (CompressedPattern.Lemmas.nnz_ofLinear q).symm

example (q : SparseVector.Pattern (3 * 4)) :
    (CompressedPattern.ofLinear (nOuter := 3) (nInner := 4) q).toLinear = q :=
  CompressedPattern.Lemmas.toLinear_ofLinear q

end NumLean.Tests.CompressedConversionLaws
