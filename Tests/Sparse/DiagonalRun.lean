/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.ProductKernelsRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.SparseMatrixRun

@[expose] public section

/-! Run-time test of `SparseMatrix.diagonal` by rows and by columns (`NumLean/Sparse/Operations.lean`):
entry `i` of the diagonal is `A[i, i]` and the entry `(i, i)` of `toDense A`, and the stored value of the
segment `i` at the inner index `i` (`0` if there is none), compared bit for bit (`Float64.toBits`; a stored
`-0.0` is returned as `-0.0`). The matrices are square, with `Float64` entries and with
`SmallTensor Float64 h(2, 3)` entries (six components per value, so that the block base `r * 6` is exercised),
and the patterns have empty segments, a full segment, rows without a diagonal entry, `nnz = 0` and `n = 0`.
The pointers and the indices are in each of the three storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`), so the
nine kernel copies of the dispatch run for each format. -/

namespace NumLean.Tests.Diagonal

open NumLean NumLean.Tests.IndexArray NumLean.Tests.ProductKernels NumLean.Tests.CompressedPattern
  NumLean.Tests.SparseMatrix

-- the diagonal is the formula, and compiled code runs the kernel
example : @SparseMatrix.diagonal = @SparseMatrix.diagonalImpl := SparseMatrix.Lemmas.diagonal_eq_diagonalImpl
example : @SparseMatrix.diagonal = @SparseMatrix.diagonalImpl := SparseMatrix.Lemmas.diagonal_eq_diagonalImpl
example (A : CsrMatrix Float64 (Fin 3) (Fin 3)) (i : Fin 3) : A.diagonal[i] = A[i, i] :=
  SparseMatrix.Lemmas.getElem_diagonal A i
example (A : CscMatrix Float64 (Fin 3) (Fin 3)) (i : Fin 3) : A.diagonal[i] = (SparseMatrix.toDense A)[i, i] :=
  SparseMatrix.Lemmas.getElem_diagonal_eq_toDense A i

/-- Component `(a, b)` of the value `k`: a small fraction; `-0.0` at every fifth value, component `(0, 0)`. -/
def value (seed k a b : Nat) : Float64 :=
  if k % 5 == 0 && a == 0 && b == 0 then -0.0
  else ((prng (seed + 7919 * k + 131 * a + 17 * b) / 2 ^ 11 % 2001 : Nat).toFloat - 1000.0) / 8.0

/-- The segments of the test: `n` segments over `n` inner indices; the segment `o` is empty if `o % 4 = 3`, the
first one is full if `full`. -/
def segments (n seed : Nat) (full : Bool) : List (List Nat) := randomSegments n n seed full

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"Diagonal test failed: {msg}")

/-- The stored position of `(i, i)` in the segments `segs` (pointers `ptrs`), if any: the model. -/
def storedPosition (ptrs : List Nat) (inds : List Nat) (i : Nat) : Option Nat :=
  (List.range' ptrs[i]! (ptrs[i + 1]! - ptrs[i]!)).find? fun k => inds[k]! == i

/-- The bits of a block value (a list of its components). -/
def bits {m n : Nat} (t : SmallTensor Float64 h(m, n)) : List UInt64 :=
  (List.finRange m).flatMap fun a => (List.finRange n).map fun b => t[a.1, b.1].toBits

/-- The pointers and the indices of the pattern in the storages of the bounds `pb` and `ib`. -/
def stores (n seed : Nat) (full : Bool) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) :
    List Nat × List Nat × IndexArray (n + 1) × IndexArray (segments n seed full).flatten.toArray.size :=
  let segs := segments n seed full
  let ptrs := pointersOf segs
  let inds := segs.flatten
  (ptrs, inds, IndexArray.ofFn pb (fun i => ptrs.toArray[i.1]! % pb) (fun _ => Nat.mod_lt _ hpb),
    IndexArray.ofFn ib (fun k => inds.toArray[k.1]! % ib) (fun _ => Nat.mod_lt _ hib))

/-- The diagonal of the scalar matrix of one pattern in both formats, against the model. -/
def checkScalar (n seed : Nat) (full : Bool) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let (ptrs, inds, ptr, ind) := stores n seed full pb ib hpb hib
  let tag := s!"scalar, n = {n}, seed {seed}, full {full}, pointers {pb}, indices {ib}"
  let vals : Tensor Float64 (Fin _) := Tensor.ofFn fun k => value seed k.1 0 0
  match (SparseMatrix.mk? ptr ind vals : Option (CsrMatrix Float64 (Fin n) (Fin n))),
      (SparseMatrix.mk? ptr ind vals : Option (CscMatrix Float64 (Fin n) (Fin n))) with
  | some R, some C =>
    let dR := R.diagonal
    let dC := C.diagonal
    let DR := SparseMatrix.toDense R
    let DC := SparseMatrix.toDense C
    for i in List.finRange n do
      let want := match storedPosition ptrs inds i.1 with
        | some k => value seed k 0 0
        | none => 0.0
      check (dR[i].toBits == want.toBits) s!"CsrMatrix.diagonal [{i}] ({tag})"
      check (dC[i].toBits == want.toBits) s!"CscMatrix.diagonal [{i}] ({tag})"
      check (dR[i].toBits == R[(i, i)].toBits && dR[i].toBits == DR[(i, i)].toBits)
        s!"CsrMatrix.diagonal against the matrix [{i}] ({tag})"
      check (dC[i].toBits == C[(i, i)].toBits && dC[i].toBits == DC[(i, i)].toBits)
        s!"CscMatrix.diagonal against the matrix [{i}] ({tag})"
  | _, _ => throw (IO.userError s!"the pattern is not valid ({tag})")

/-- The diagonal of the block matrix (blocks of shape `h(2, 3)`) of one pattern in both formats. -/
def checkBlocks (n seed : Nat) (full : Bool) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let (ptrs, inds, ptr, ind) := stores n seed full pb ib hpb hib
  let tag := s!"blocks h(2, 3), n = {n}, seed {seed}, full {full}, pointers {pb}, indices {ib}"
  let vals : Tensor (SmallTensor Float64 h(2, 3)) (Fin _) :=
    Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => value seed k.1 a.1 b.1
  match (SparseMatrix.mk? ptr ind vals : Option (CsrMatrix (SmallTensor Float64 h(2, 3)) (Fin n) (Fin n))),
      (SparseMatrix.mk? ptr ind vals : Option (CscMatrix (SmallTensor Float64 h(2, 3)) (Fin n) (Fin n))) with
  | some R, some C =>
    let dR := R.diagonal
    let dC := C.diagonal
    let DR := SparseMatrix.toDense R
    let DC := SparseMatrix.toDense C
    for i in List.finRange n do
      let want : List UInt64 := match storedPosition ptrs inds i.1 with
        | some k => (List.range 2).flatMap fun a => (List.range 3).map fun b => (value seed k a b).toBits
        | none => List.replicate 6 (0.0 : Float64).toBits
      check (bits dR[i] == want) s!"CsrMatrix.diagonal [{i}] ({tag})"
      check (bits dC[i] == want) s!"CscMatrix.diagonal [{i}] ({tag})"
      check (bits dR[i] == bits DR[(i, i)]) s!"CsrMatrix.diagonal against toDense [{i}] ({tag})"
      check (bits dC[i] == bits DC[(i, i)]) s!"CscMatrix.diagonal against toDense [{i}] ({tag})"
  | _, _ => throw (IO.userError s!"the pattern is not valid ({tag})")

/-- The diagonal kernel on the storages of the pointers and the indices of `L`, taken as they are
(`unsafeWithStorage`): it gives `some` where the sizes fit a `USize`. `diagonal` dispatches to the kernel
and falls back to the formula where it gives `none`; this checks that the fall back is not what runs. -/
unsafe def kernelRuns {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [Zero X] {n : Nat} (L : CompressedLayout X n n) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers.table fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices.table fun sx hx =>
      CompressedLayout.Internal.diagonalKernel sp hp sx hx L.values).isSome

/-- The value of the diagonal entry `i` of the model of `entries` (positions `i * n + j`, summed from
`0.0`), `0.0` if there is none. -/
def modelDiagonal (n : Nat) (entries : List (Nat × Float64)) (i : Nat) : Float64 :=
  match (sumsModel entries).find? (·.1 == i * n + i) with
  | some (_, v) => v
  | none => 0.0

/-- The diagonal of the matrix `A`, its conversion to CSC and the matrix `C`, against `want`
(bit for bit), against `A[(i, i)]` and against `toDense`; the kernel applies to both layouts. -/
def checkDiagonal (tag : String) (n : Nat) (A : CsrMatrix Float64 (Fin n) (Fin n))
    (C : CscMatrix Float64 (Fin n) (Fin n)) (want : Nat → Float64) : IO Unit := do
  let dA := A.diagonal
  let dB := A.toCsc.diagonal
  let dC := C.diagonal
  let DA := SparseMatrix.toDense A
  let DC := SparseMatrix.toDense C
  check (unsafe kernelRuns A.layout) s!"the kernel does not apply to the CSR layout ({tag})"
  check (unsafe kernelRuns C.layout) s!"the kernel does not apply to the CSC layout ({tag})"
  for i in List.finRange n do
    check (dA[i].toBits == (want i.1).toBits) s!"CsrMatrix.diagonal [{i}] ({tag})"
    check (dB[i].toBits == (want i.1).toBits) s!"CsrMatrix.toCsc.diagonal [{i}] ({tag})"
    check (dC[i].toBits == (want i.1).toBits) s!"CscMatrix.diagonal [{i}] ({tag})"
    check (dA[i].toBits == DA[(i, i)].toBits && dA[i].toBits == A[(i, i)].toBits)
      s!"CsrMatrix.diagonal against the matrix [{i}] ({tag})"
    check (dC[i].toBits == DC[(i, i)].toBits && dC[i].toBits == C[(i, i)].toBits)
      s!"CscMatrix.diagonal against the matrix [{i}] ({tag})"

/-- The matrices of the COO entries `entries` (positions `i * n + j`) in the three storages of the
indices, checked by `checkDiagonal`. -/
def checkCoo (tag : String) (n : Nat) (entries : List (Nat × Float64)) : IO Unit := do
  for sb in bounds do
    if hsb : 0 < sb then
      let indices : IndexArray entries.length := IndexArray.ofFn sb (fun k => (entries[k.1]!).1 % sb)
        (fun _ => Nat.mod_lt _ hsb)
      let values : Tensor Float64 (Fin entries.length) := Tensor.ofFn fun k => (entries[k.1]!).2
      match CooTensor.mk? (I := Fin n × Fin n) indices values with
      | none => throw (IO.userError s!"Diagonal test failed: CooTensor.mk? ({tag}, bound {sb})")
      | some x =>
        checkDiagonal s!"{tag}, bound {sb}" n (SparseMatrix.ofCoo x) (SparseMatrix.ofCoo x)
          (modelDiagonal n entries)

/-- Entries at `(i, j)` with the value `v`. -/
def at' (n i j : Nat) (v : Float64) : Nat × Float64 := (i * n + j, v)

/-- The named patterns: the cases that the random ones may miss. -/
def named : List (String × Nat × List (Nat × Float64)) :=
  [("n = 0", 0, []), ("nnz = 0", 5, []),
   ("empty rows", 6, [at' 6 1 1 2.5, at' 6 4 2 (-1.5), at' 6 4 4 7.0]),
   ("missing diagonal, others stored", 4, [at' 4 0 1 1.0, at' 4 0 2 2.0, at' 4 2 0 3.0, at' 4 3 1 4.0]),
   ("only the diagonal", 4, [at' 4 0 0 1.0, at' 4 1 1 2.0, at' 4 2 2 3.0, at' 4 3 3 4.0]),
   ("diagonal first and last in its row", 5,
    [at' 5 0 0 1.5, at' 5 0 3 2.5, at' 5 0 4 3.5, at' 5 4 0 4.5, at' 5 4 2 5.5, at' 5 4 4 6.5,
     at' 5 2 1 7.5, at' 5 2 2 8.5, at' 5 2 4 9.5]),
   ("stored zero on the diagonal", 3, [at' 3 0 0 0.0, at' 3 1 1 (-0.0), at' 3 2 2 5.0, at' 3 2 0 1.0]),
   ("duplicates summed", 3, [at' 3 1 1 1.0, at' 3 1 1 2.0, at' 3 0 2 4.0, at' 3 1 1 0.5])]

/-- Random square matrices through `ofCoo`: about a quarter of the off-diagonal positions and half of the
diagonal ones, in a scrambled order. -/
def randomEntries (n seed : Nat) : List (Nat × Float64) :=
  ((List.range (n * n)).filterMap fun p =>
    let diag := p / n == p % n
    if prng (seed + 977 * p) / 2 ^ 13 % (if diag then 2 else 4) == 0
    then some (p, Tests.SparseVector.value seed p) else none).reverse

/-- Random matrices through `SparseMatrix.mk?` (`CsrMatrix` and `CscMatrix`) on the random patterns of `segments`, with
the pointers in each storage, against the model of the segments. -/
def checkMk (n seed : Nat) (full : Bool) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let (ptrs, inds, ptr, ind) := stores n seed full pb ib hpb hib
  let tag := s!"mk?, n = {n}, seed {seed}, full {full}, pointers {pb}, indices {ib}"
  let vals : Tensor Float64 (Fin _) := Tensor.ofFn fun k => value seed k.1 0 0
  match (SparseMatrix.mk? ptr ind vals : Option (CsrMatrix Float64 (Fin n) (Fin n))),
      (SparseMatrix.mk? ptr ind vals : Option (CscMatrix Float64 (Fin n) (Fin n))) with
  | some A, some C =>
    checkDiagonal tag n A C fun i =>
      match storedPosition ptrs inds i with
      | some k => value seed k 0 0
      | none => 0.0
  | _, _ => throw (IO.userError s!"Diagonal test failed: mk? ({tag})")

/-- A block matrix (`SmallTensor Float64 h(2, 2)`, so `nX = 4`) through `ofCoo`: the diagonal against
`toDense` and against the stored value (`ofCoo` sums from `0.0`, so a stored `-0.0` becomes `0.0`; zeros
where there is none). -/
def checkBlockCoo (n seed : Nat) : IO Unit := do
  let entries := randomEntries n seed
  let tag := s!"blocks h(2, 2) ofCoo, n = {n}, seed {seed}"
  let indices : IndexArray entries.length := IndexArray.ofFn (2 ^ 40) (fun k => (entries[k.1]!).1 % 2 ^ 40)
    (fun _ => Nat.mod_lt _ (by decide))
  let values : Tensor (SmallTensor Float64 h(2, 2)) (Fin entries.length) :=
    Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => value seed (entries[k.1]!).1 a.1 b.1
  match CooTensor.mk? (I := Fin n × Fin n) indices values with
  | none => throw (IO.userError s!"Diagonal test failed: CooTensor.mk? ({tag})")
  | some x =>
    let A : CsrMatrix (SmallTensor Float64 h(2, 2)) (Fin n) (Fin n) := SparseMatrix.ofCoo x
    let C : CscMatrix (SmallTensor Float64 h(2, 2)) (Fin n) (Fin n) := SparseMatrix.ofCoo x
    let dA := A.diagonal
    let dC := C.diagonal
    let DA := SparseMatrix.toDense A
    let DC := SparseMatrix.toDense C
    check (unsafe kernelRuns A.layout) s!"the kernel does not apply to the CSR block layout ({tag})"
    check (unsafe kernelRuns C.layout) s!"the kernel does not apply to the CSC block layout ({tag})"
    for i in List.finRange n do
      let want : List UInt64 := match entries.find? (·.1 == i.1 * n + i.1) with
        | some _ => (List.range 2).flatMap fun a => (List.range 2).map fun b =>
            (0.0 + value seed (i.1 * n + i.1) a b).toBits
        | none => List.replicate 4 (0.0 : Float64).toBits
      check (bits dA[i] == want) s!"CsrMatrix.diagonal [{i}] ({tag})"
      check (bits dC[i] == want) s!"CscMatrix.diagonal [{i}] ({tag})"
      check (bits dA[i] == bits DA[(i, i)]) s!"CsrMatrix.diagonal against toDense [{i}] ({tag})"
      check (bits dC[i] == bits DC[(i, i)]) s!"CscMatrix.diagonal against toDense [{i}] ({tag})"

def sizes : List Nat := [0, 1, 2, 3, 4, 5, 8, 13, 30]

def run : IO Unit := do
  for n in sizes do
    for seed in [1, 2, 3, 4] do
      for full in [false, true] do
        for pb in bounds do
          for ib in bounds do
            if hpb : 0 < pb then
              if hib : 0 < ib then
                checkScalar n seed full pb ib hpb hib
                checkBlocks n seed full pb ib hpb hib
                checkMk n seed full pb ib hpb hib
  for (name, n, entries) in named do
    checkCoo name n entries
  for n in sizes do
    for seed in [1, 2, 3, 4, 5] do
      checkCoo s!"random ofCoo, n = {n}, seed {seed}" n (randomEntries n seed)
      checkBlockCoo n seed

end NumLean.Tests.Diagonal
