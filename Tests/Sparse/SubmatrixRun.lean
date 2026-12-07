/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.UnsafeStorage
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.ProductKernelsRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseMatrixRun
public import Tests.Sparse.DiagonalRun

@[expose] public section

/-! Run-time test of `SparseMatrix.submatrix` by rows and by columns (`NumLean/Sparse/Operations.lean`).
The matrices are rectangular (`nI ≠ nJ`, also with `nI = 0` or `nJ = 0`), with empty segments, a full segment,
`nnz = 0`, and the pointers and the indices in each of the three storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`),
so the nine kernel copies of the dispatch run. The selections are patterns of each of the three storages: empty,
all, a single index (the middle and the last), every other index, and a random one. The entries are `Float64`
and `SmallTensor Float64 h(2, 3)` blocks, compared bit for bit (`Float64.toBits`: a stored `-0.0` stays `-0.0`).

For both formats the submatrix is checked against

* the matrix: `S[(i, j)]` is `A[(rows[i], cols[j])]` and the entry of `toDense A` and of `toDense S`;
* a list model: the stored entries of the selected segments in the selected inner indices, in stored order, the
  new inner index being the position of the old one in the selection (the rank). Its number of stored entries,
  its pointers, its inner indices and its values are those of the result;
* the kernel: a test-local `unsafe` `kernelRuns` runs `submatrixKernel` on the storages of the layout and
  checks that it gives `some`, so the dispatch does not fall back to the formula. -/

namespace NumLean.Tests.Submatrix

open NumLean NumLean.Tests.IndexArray NumLean.Tests.ProductKernels NumLean.Tests.CompressedPattern
  NumLean.Tests.SparseMatrix NumLean.Tests.Diagonal IndexType

/-- The model of the result: the pointers, the inner indices and the source positions (the stored position of
the original that each stored entry of the result is) of the submatrix of the layout with the pointers `ptrs`
and the inner indices `inds` by the selections `outerSel` of its segments and `innerSel` of its inner indices. -/
structure Model where
  ptrs : List Nat
  inds : List Nat
  srcs : List Nat

/-- The segment `o'` of the result: the stored positions `k` of the segment `outerSel[o']` whose inner index is
selected, with the position of the inner index in `innerSel`. -/
def modelSubmatrix (ptrs inds outerSel innerSel : List Nat) : Model :=
  let segs : List (List (Nat × Nat)) := outerSel.map fun o =>
    (List.range' ptrs[o]! (ptrs[o + 1]! - ptrs[o]!)).filterMap fun k =>
      (innerSel.findIdx? (· == inds[k]!)).map fun r => (r, k)
  ⟨pointersOf (segs.map (·.map (·.1))), (segs.flatten.map (·.1)), (segs.flatten.map (·.2))⟩

/-- The pattern of the positions `l` (strictly increasing, below `n`) with the indices in the storage of the
bound `sb`, if it is one. -/
def mkPattern (n sb : Nat) (l : List Nat) (hsb : 0 < sb) : Option (SparseVector.Pattern n) :=
  let idx : IndexArray l.length := IndexArray.ofFn sb (fun k => l[k.1]! % sb) (fun _ => Nat.mod_lt _ hsb)
  if hs : idx.Sorted 0 l.length then
    if hb : idx.Bounded n then some ⟨l.length, ⟨idx, hb⟩, hs⟩ else none
  else none

/-- The selections of the positions below `n`: empty, all, the middle one, the last one, every other one, a
random one. -/
def selections (n seed : Nat) : List (String × List Nat) :=
  [("empty", []), ("all", List.range n), ("middle", if n = 0 then [] else [n / 2]),
   ("last", if n = 0 then [] else [n - 1]), ("alternate", (List.range n).filter (· % 2 == 0)),
   ("random", (List.range n).filter fun i => prng (seed + 977 * i) / 2 ^ 13 % 2 == 0)]

/-- The pointers and the indices of the segments `segs` in the storages of the bounds `pb` and `ib`. -/
def stores (nOuter : Nat) (segs : List (List Nat)) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) :
    List Nat × List Nat × IndexArray (nOuter + 1) × IndexArray segs.flatten.toArray.size :=
  let ptrs := pointersOf segs
  let inds := segs.flatten
  (ptrs, inds, IndexArray.ofFn pb (fun i => ptrs.toArray[i.1]! % pb) (fun _ => Nat.mod_lt _ hpb),
    IndexArray.ofFn ib (fun k => inds.toArray[k.1]! % ib) (fun _ => Nat.mod_lt _ hib))

/-- Fails with the message if `ok` is false. The message is a thunk: the checks are in the innermost loops, and
building every message would dominate the run time. -/
def check (ok : Bool) (msg : Unit → String) : IO Unit :=
  unless ok do throw (IO.userError s!"Submatrix test failed: {msg ()}")

/-- The submatrix kernel on the storages of `L`, taken as they are (`unsafeWithStorage`): it gives `some` where
the sizes fit a `USize`. `submatrix` dispatches to the kernel and falls back to the formula where it gives
`none`; this checks that the fall back is not what runs. -/
unsafe def kernelRuns {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [Zero X] {nOuter nInner : Nat} (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) : Bool :=
  if h1 : CompressedLayout.Internal.submatrixBound L innerSel + 1 ≤ 2 ^ 31 then
    (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers.table fun sp hp =>
      NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices.table fun sx hx =>
        CompressedLayout.Internal.submatrixKernel UInt32 L outerSel innerSel sp hp sx hx lcProof lcProof
          (CompressedPattern.Internal.selectionTable outerSel) (CompressedPattern.Internal.selectionTable innerSel)
          rfl rfl
          (fun v hv => IndexInteger.toNat_ofNatUSize_uint32 h1 v (by
            unfold CompressedLayout.Internal.submatrixBound; omega))
          (fun v hv => IndexInteger.toNat_ofNatUSize_uint32 h1 v (by
            unfold CompressedLayout.Internal.submatrixBound; omega))).isSome
  else false

/-- The number of stored entries, the pointers, the inner indices and the values of `L'` against the model. -/
def checkLayout {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] {nOuter nInner : Nat} (tag : String) (L' : CompressedLayout X nOuter nInner)
    (m : Model) (bitsOf : X → List UInt64) (want : Nat → List UInt64) : IO Unit := do
  check (L'.pattern.nnz == m.srcs.length) (fun _ => s!"the number of stored entries ({tag})")
  check (L'.pattern.pointers.table.toList == m.ptrs) (fun _ => s!"the pointers ({tag})")
  check (L'.pattern.indices.table.toList == m.inds) (fun _ => s!"the inner indices ({tag})")
  for t in List.finRange L'.pattern.nnz do
    check (bitsOf L'.values[t] == want m.srcs[t.1]!) (fun _ => s!"the value {t} ({tag})")

/-- The submatrix of the CSR matrix `R` (segments `ptrs`, `inds`) by `rows` and `cols`, against the matrix, the
dense matrices `DR` of `R`, and the model. -/
def checkCsr {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [Zero X] (tag : String) {nI nJ : Nat} (R : CsrMatrix X (Fin nI) (Fin nJ))
    (DR : Tensor X (Fin nI × Fin nJ)) (ptrs inds : List Nat) (bitsOf : X → List UInt64)
    (want : Nat → List UInt64) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ) : IO Unit := do
  let S := R.submatrix rows cols
  let DS := SparseMatrix.toDense S
  check (unsafe kernelRuns R.layout rows cols) (fun _ => s!"the kernel does not apply to the CSR layout ({tag})")
  checkLayout s!"CSR, {tag}" S.layout (modelSubmatrix ptrs inds rows.indices.table.toList cols.indices.table.toList)
    bitsOf want
  for i in List.finRange rows.nnz do
    for j in List.finRange cols.nnz do
      let a := bitsOf R[((fromFin rows[i] : Fin nI), (fromFin cols[j] : Fin nJ))]
      check (bitsOf S[(i, j)] == a) (fun _ => s!"CsrMatrix.submatrix [{i}, {j}] against the matrix ({tag})")
      check (bitsOf DS[(i, j)] == a) (fun _ => s!"CsrMatrix.submatrix [{i}, {j}] against toDense of the submatrix ({tag})")
      check (bitsOf DR[(rows[i], cols[j])] == a) (fun _ => s!"CsrMatrix.submatrix [{i}, {j}] against toDense ({tag})")

/-- The submatrix of the CSC matrix `C` (segments `ptrs`, `inds` are the columns) by `rows` and `cols`. -/
def checkCsc {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [Zero X] (tag : String) {nI nJ : Nat} (C : CscMatrix X (Fin nI) (Fin nJ))
    (DC : Tensor X (Fin nI × Fin nJ)) (ptrs inds : List Nat) (bitsOf : X → List UInt64)
    (want : Nat → List UInt64) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ) : IO Unit := do
  let S := C.submatrix rows cols
  let DS := SparseMatrix.toDense S
  check (unsafe kernelRuns C.layout cols rows) (fun _ => s!"the kernel does not apply to the CSC layout ({tag})")
  checkLayout s!"CSC, {tag}" S.layout (modelSubmatrix ptrs inds cols.indices.table.toList rows.indices.table.toList)
    bitsOf want
  for i in List.finRange rows.nnz do
    for j in List.finRange cols.nnz do
      let a := bitsOf C[((fromFin rows[i] : Fin nI), (fromFin cols[j] : Fin nJ))]
      check (bitsOf S[(i, j)] == a) (fun _ => s!"CscMatrix.submatrix [{i}, {j}] against the matrix ({tag})")
      check (bitsOf DS[(i, j)] == a) (fun _ => s!"CscMatrix.submatrix [{i}, {j}] against toDense of the submatrix ({tag})")
      check (bitsOf DC[(rows[i], cols[j])] == a) (fun _ => s!"CscMatrix.submatrix [{i}, {j}] against toDense ({tag})")

/-- One pair of matrices, a CSR one with the segments `segsR` (`nI` rows over `nJ` columns) and a CSC one with
`segsC` (`nJ` columns over `nI` rows), in the storages `pb`, `ib`, with the entries `mk`, against every pair of
the selections. The storages of the selections are rotated with the pair of selections. -/
def checkPair {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [Zero X] (tag : String) (nI nJ seed : Nat) (segsR segsC : List (List Nat))
    (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) (mk : Nat → X) (bitsOf : X → List UInt64) : IO Unit := do
  let (ptrsR, indsR, ptrR, indR) := stores nI segsR pb ib hpb hib
  let (ptrsC, indsC, ptrC, indC) := stores nJ segsC pb ib hpb hib
  let want : Nat → List UInt64 := fun k => bitsOf (mk k)
  let valsR : Tensor X (Fin _) := Tensor.ofFn fun k => mk k.1
  let valsC : Tensor X (Fin _) := Tensor.ofFn fun k => mk k.1
  match (SparseMatrix.mk? ptrR indR valsR : Option (CsrMatrix X (Fin nI) (Fin nJ))),
      (SparseMatrix.mk? ptrC indC valsC : Option (CscMatrix X (Fin nI) (Fin nJ))) with
  | some R, some C =>
    let DR := SparseMatrix.toDense R
    let DC := SparseMatrix.toDense C
    let rowSels := selections nI seed
    let colSels := selections nJ (seed + 5)
    for (a, (rn, rl)) in rowSels.zipIdx.map fun (x, i) => (i, x) do
      for (b, (cn, cl)) in colSels.zipIdx.map fun (x, i) => (i, x) do
        let rb := bounds[(a + b) % 3]!
        let cb := bounds[(a + 2 * b) % 3]!
        if hrb : 0 < rb then
          if hcb : 0 < cb then
            match mkPattern nI rb rl hrb, mkPattern nJ cb cl hcb with
            | some rows, some cols =>
              let t := s!"{tag}, rows {rn} ({rb}), cols {cn} ({cb})"
              checkCsr t R DR ptrsR indsR bitsOf want rows cols
              checkCsc t C DC ptrsC indsC bitsOf want rows cols
            | _, _ => throw (IO.userError s!"Submatrix test failed: the selection is not a pattern ({tag}, {rn}, {cn})")
  | _, _ => throw (IO.userError s!"Submatrix test failed: the pattern is not valid ({tag})")

/-- The bits of a block value (a list of its components). -/
def bits6 (t : SmallTensor Float64 h(2, 3)) : List UInt64 := Tests.Diagonal.bits t

/-- The matrices of the shape `nI × nJ`: random segments (an empty segment every fourth, a full first one if
`full`) and the matrices without a stored entry, at all nine storage pairs, at `Float64` and at blocks. -/
def checkShape (nI nJ seed : Nat) (full : Bool) : IO Unit := do
  for (name, segsR, segsC) in
      [(s!"random, full {full}", randomSegments nI nJ seed full, randomSegments nJ nI (seed + 3) full),
       ("nnz = 0", List.replicate nI [], List.replicate nJ [])] do
    for pb in bounds do
      for ib in bounds do
        if hpb : 0 < pb then
          if hib : 0 < ib then
            let tag := s!"{nI} x {nJ}, seed {seed}, {name}, pointers {pb}, indices {ib}"
            checkPair s!"Float64, {tag}" nI nJ seed segsR segsC pb ib hpb hib (fun k => value seed k 0 0)
              (fun x => [x.toBits])
            checkPair s!"blocks h(2, 3), {tag}" nI nJ seed segsR segsC pb ib hpb hib
              (fun k => SmallTensor.ofFn2 fun a b => value seed k a.1 b.1) bits6

def shapes : List (Nat × Nat) :=
  [(0, 0), (0, 3), (3, 0), (1, 1), (1, 5), (5, 1), (4, 7), (7, 4), (9, 6), (13, 17), (17, 13)]

/-- The checked form `submatrix?`, at both formats: `some` of the submatrix where the arrays are patterns (and the
entries are those of the submatrix of the patterns), `none` where the rows are not sorted or a column is out of
range. -/
def checkChecked : IO Unit := do
  let rowsIdx : IndexArray 2 := IndexArray.ofArray #[1, 3]
  let colsIdx : IndexArray 2 := IndexArray.ofArray #[0, 2]
  let unsorted : IndexArray 2 := IndexArray.ofArray #[3, 1]
  let outOfRange : IndexArray 2 := IndexArray.ofArray #[0, 7]
  let ptrs : IndexArray 5 := IndexArray.ofArray #[0, 1, 3, 4, 5]
  let inds : IndexArray 5 := IndexArray.ofArray #[0, 1, 3, 0, 2]
  let vals : Tensor Float64 (Fin 5) := Tensor.ofFn fun k => k.1.toFloat + 1.0
  match (SparseMatrix.mk? ptrs inds vals : Option (CsrMatrix Float64 (Fin 4) (Fin 4))),
      (SparseMatrix.mk? ptrs inds vals : Option (CscMatrix Float64 (Fin 4) (Fin 4))) with
  | some A, some C =>
    check (A.submatrix? rowsIdx colsIdx).isSome (fun _ => "CsrMatrix.submatrix? of patterns is some")
    check (A.submatrix? unsorted colsIdx).isNone (fun _ => "CsrMatrix.submatrix? of unsorted rows is none")
    check (A.submatrix? rowsIdx outOfRange).isNone (fun _ => "CsrMatrix.submatrix? of out-of-range columns is none")
    check (C.submatrix? rowsIdx colsIdx).isSome (fun _ => "CscMatrix.submatrix? of patterns is some")
    check (C.submatrix? unsorted colsIdx).isNone (fun _ => "CscMatrix.submatrix? of unsorted rows is none")
    check (C.submatrix? rowsIdx outOfRange).isNone (fun _ => "CscMatrix.submatrix? of out-of-range columns is none")
    if let some S := A.submatrix? rowsIdx colsIdx then
      for (i, ri) in [(0, 1), (1, 3)] do
        for (j, cj) in [(0, 0), (1, 2)] do
          check (S[(Fin.ofNat 2 i, Fin.ofNat 2 j)].toBits == A[(Fin.ofNat 4 ri, Fin.ofNat 4 cj)].toBits)
            (fun _ => s!"CsrMatrix.submatrix? [{i}, {j}]")
    if let some S := C.submatrix? rowsIdx colsIdx then
      for (i, ri) in [(0, 1), (1, 3)] do
        for (j, cj) in [(0, 0), (1, 2)] do
          check (S[(Fin.ofNat 2 i, Fin.ofNat 2 j)].toBits == C[(Fin.ofNat 4 ri, Fin.ofNat 4 cj)].toBits)
            (fun _ => s!"CscMatrix.submatrix? [{i}, {j}]")
  | _, _ => throw (IO.userError "submatrix?: the test matrices are not valid")

def run : IO Unit := do
  checkChecked
  for (nI, nJ) in shapes do
    for seed in [1, 2] do
      for full in [false, true] do
        checkShape nI nJ seed full

end NumLean.Tests.Submatrix
