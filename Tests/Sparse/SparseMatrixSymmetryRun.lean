module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.SparseMatrixProductKernelsRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.CsrMatrixRun
public import Tests.Sparse.SparseMatrixDiagonalRun

@[expose] public section

/-! Run-time test of `isSymmetric` and `symmetryDefect` (`NumLean/Sparse/SparseMatrixSymmetry.lean`) for
`CsrMatrix` and `CscMatrix` at `Float64`, against references computed from `toDense`:
`isSymmetric` is `∀ i j, d[(i, j)] == d[(j, i)]`, `symmetryDefect` is the largest `|d[(i, j)] - d[(j, i)]|`
over the stored positions, from `0.0` (the maximum of non-negative finite floats does not depend on the
order, so the bits are compared). The matrices come from `ofCoo` (random, mirrored, near-symmetric, and named
cases: `n = 0`, `nnz = 0`, empty rows, a missing diagonal entry, an explicit `0.0` whose mirror is not
stored) with the indices in each of the three storages, from `mk?` at all nine storages of the pointers and
the indices, and from `toCsc`. The kernel applies (`isSome`) on every layout. -/

namespace NumLean.Tests.SparseMatrixSymmetry

-- the definitions are the folds, and compiled code runs the kernels
example : @CsrMatrix.isSymmetric = @CsrMatrix.isSymmetricImpl := CsrMatrix.Lemmas.isSymmetric_eq_isSymmetricImpl
example : @CscMatrix.isSymmetric = @CscMatrix.isSymmetricImpl := CscMatrix.Lemmas.isSymmetric_eq_isSymmetricImpl
example : @CsrMatrix.symmetryDefect = @CsrMatrix.symmetryDefectImpl :=
  CsrMatrix.Lemmas.symmetryDefect_eq_symmetryDefectImpl
example : @CscMatrix.symmetryDefect = @CscMatrix.symmetryDefectImpl :=
  CscMatrix.Lemmas.symmetryDefect_eq_symmetryDefectImpl

-- the textbook laws: the check decides `IsSymmetric`, the defect is the sup norm of `A[i, j] - A[j, i]` over `ℝ`
example (A : CsrMatrix ℝ (Fin 3) (Fin 3)) : A.isSymmetric = true ↔ A.IsSymmetric :=
  CsrMatrix.Lemmas.isSymmetric_eq_true_iff A
example (A : CscMatrix ℝ (Fin 3) (Fin 3)) : A.isSymmetric = true ↔ A.IsSymmetric :=
  CscMatrix.Lemmas.isSymmetric_eq_true_iff A
example (A : CsrMatrix ℝ (Fin 3) (Fin 3)) :
    toReal A.symmetryDefect = ‖fun ij : Fin 3 × Fin 3 => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])‖ :=
  CsrMatrix.Lemmas.symmetryDefect_eq_norm A
example (A : CscMatrix ℝ (Fin 3) (Fin 3)) :
    toReal A.symmetryDefect = ‖fun ij : Fin 3 × Fin 3 => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])‖ :=
  CscMatrix.Lemmas.symmetryDefect_eq_norm A

-- the folds, the evaluation at floats
example (A : CsrMatrix Float64 (Fin 3) (Fin 3)) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc i j v =>
      ROps.max acc (ROps.abs (v - A[(fromFin j : Fin 3), (fromFin i : Fin 3)])) :=
  CsrMatrix.Lemmas.symmetryDefect_eq_foldStored A

open NumLean NumLean.Tests.IndexArray NumLean.Tests.SparseMatrixProductKernels NumLean.Tests.CompressedPattern
  NumLean.Tests.CsrMatrix NumLean.Tests.SparseMatrixDiagonal

/-- The mirrored fold kernel on the storages of `L`, taken as they are (`unsafeWithStorage`): `some` where the
sizes fit a `USize`. The checks dispatch to it and fall back to the formula on `none`. -/
unsafe def kernelRuns {n : Nat} (L : CompressedLayout Float64 n n) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.mirrorFoldKernel sp hp sx hx lcProof L.values true
        (fun (acc : Bool) (v w : Float64) => acc && v == w)).isSome

/-- One matrix: its checks against the references of the dense tensor `D` and the stored positions `stored`
(row, column); `expect` is the known answer of `isSymmetric`, if the case has one. -/
def checkOne (tag : String) (n : Nat) (D : Tensor Float64 (Fin n × Fin n)) (stored : List (Nat × Nat))
    (isSym : Bool) (defect : Float64) (expect : Option Bool) : IO Unit := do
  let refSym := (List.finRange n).all fun i => (List.finRange n).all fun j => D[(i, j)] == D[(j, i)]
  let refDefect := stored.foldl (fun acc (i, j) =>
    if hi : i < n then if hj : j < n then
      let x := ROps.abs (D[((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin n))] - D[((⟨j, hj⟩ : Fin n), (⟨i, hi⟩ : Fin n))])
      if acc < x then x else acc
    else acc else acc) (0.0 : Float64)
  Tests.SparseMatrixDiagonal.check (isSym == refSym) s!"isSymmetric {isSym}, reference {refSym} ({tag})"
  Tests.SparseMatrixDiagonal.check (defect.toBits == refDefect.toBits) s!"symmetryDefect {defect}, reference {refDefect} ({tag})"
  if let some e := expect then
    Tests.SparseMatrixDiagonal.check (isSym == e) s!"isSymmetric {isSym}, expected {e} ({tag})"

/-- Both formats of one matrix: `A` (CSR), its conversion and the CSC matrix `C`, with `stored` the stored
positions of `A` (those of `C` are the transposed ones if `C` is `A.toCsc`, hence `storedC`). -/
def checkMatrix (tag : String) (n : Nat) (A : CsrMatrix Float64 (Fin n) (Fin n))
    (C : CscMatrix Float64 (Fin n) (Fin n)) (stored storedC : List (Nat × Nat)) (expect : Option Bool) :
    IO Unit := do
  Tests.SparseMatrixDiagonal.check (unsafe kernelRuns A.layout) s!"the kernel does not apply to the CSR layout ({tag})"
  Tests.SparseMatrixDiagonal.check (unsafe kernelRuns C.layout) s!"the kernel does not apply to the CSC layout ({tag})"
  let B := A.toCsc
  Tests.SparseMatrixDiagonal.check (unsafe kernelRuns B.layout) s!"the kernel does not apply to the converted CSC layout ({tag})"
  checkOne s!"CSR, {tag}" n (CsrMatrix.toDense A) stored A.isSymmetric A.symmetryDefect expect
  checkOne s!"CSR toCsc, {tag}" n (CscMatrix.toDense B) stored B.isSymmetric B.symmetryDefect expect
  checkOne s!"CSC, {tag}" n (CscMatrix.toDense C) storedC C.isSymmetric C.symmetryDefect expect

/-- Matrices of the COO entries `entries` (positions `i * n + j`) in the three storages of the indices. -/
def checkCoo (tag : String) (n : Nat) (entries : List (Nat × Float64)) (expect : Option Bool) : IO Unit := do
  let stored := entries.map fun (p, _) => (p / n, p % n)
  for sb in bounds do
    if hsb : 0 < sb then
      let indices : IndexArray entries.length := IndexArray.ofFn sb (fun k => (entries[k.1]!).1 % sb)
        (fun _ => Nat.mod_lt _ hsb)
      let values : Tensor Float64 (Fin entries.length) := Tensor.ofFn fun k => (entries[k.1]!).2
      match CooTensor.mk? (I := Fin n × Fin n) indices values with
      | none => throw (IO.userError s!"SparseMatrixSymmetry test failed: CooTensor.mk? ({tag}, bound {sb})")
      | some x =>
        checkMatrix s!"{tag}, bound {sb}" n (CsrMatrix.ofCoo x) (CscMatrix.ofCoo x) stored stored expect

def at' (n i j : Nat) (v : Float64) : Nat × Float64 := (i * n + j, v)

/-- The named cases with the known answer of `isSymmetric`. -/
def named : List (String × Nat × List (Nat × Float64) × Bool) :=
  [("n = 0", 0, [], true), ("nnz = 0", 5, [], true),
   ("empty rows, symmetric", 6, [at' 6 1 1 2.5, at' 6 4 2 (-1.5), at' 6 2 4 (-1.5)], true),
   ("missing diagonal, symmetric", 4,
    [at' 4 0 1 1.0, at' 4 1 0 1.0, at' 4 2 3 2.0, at' 4 3 2 2.0], true),
   ("values differ", 3, [at' 3 0 1 1.0, at' 3 1 0 2.0], false),
   ("mirror not stored", 3, [at' 3 0 1 1.0, at' 3 2 2 3.0], false),
   ("explicit 0.0, mirror not stored", 3, [at' 3 0 1 0.0, at' 3 2 2 1.0], true),
   ("explicit 0.0 and -0.0 on the diagonal", 3, [at' 3 0 0 0.0, at' 3 1 1 (-0.0), at' 3 0 2 1.5, at' 3 2 0 1.5],
    true),
   ("full symmetric", 3, (List.range 9).map fun p => (p, Tests.SparseMatrixDiagonal.value 1 (min (p / 3) (p % 3) * 3 + max (p / 3) (p % 3)) 0 0),
    true)]

/-- Random entries: about a third of the positions, in a scrambled order. -/
def randomEntries (n seed : Nat) : List (Nat × Float64) :=
  ((List.range (n * n)).filterMap fun p =>
    if prng (seed + 977 * p) / 2 ^ 13 % 3 == 0 then some (p, Tests.SparseMatrixDiagonal.value seed p 0 0) else none).reverse

/-- Mirrored entries: a position `(i, j)` with `i ≤ j` kept (about half), stored with its mirror and the same
value. -/
def mirroredEntries (n seed : Nat) : List (Nat × Float64) :=
  ((List.range (n * n)).filter (fun p => p / n ≤ p % n && prng (seed + 613 * p) / 2 ^ 11 % 2 == 0)).flatMap
    (fun p =>
      let v := Tests.SparseMatrixDiagonal.value seed p 0 0
      if p / n == p % n then [(p, v)] else [(p, v), ((p % n) * n + p / n, v)]) |>.reverse

/-- A near-symmetric variant: the first off-diagonal entry is perturbed (`1`), or its mirror is dropped (`2`). -/
def nearEntries (variant : Nat) (n : Nat) (entries : List (Nat × Float64)) : List (Nat × Float64) :=
  match entries.find? (fun (p, _) => p / n != p % n) with
  | none => entries
  | some (q, _) =>
    if variant == 1 then entries.map fun (p, v) => if p == q then (p, v + 1.0) else (p, v)
    else entries.filter fun (p, _) => p != (q % n) * n + q / n

/-- Matrices through `mk?` on the random segments, with the pointers and the indices in each storage. -/
def checkMk (n seed : Nat) (full : Bool) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let (ptrs, inds, ptr, ind) := stores n seed full pb ib hpb hib
  let tag := s!"mk?, n = {n}, seed {seed}, full {full}, pointers {pb}, indices {ib}"
  let vals : Tensor Float64 (Fin _) := Tensor.ofFn fun k => Tests.SparseMatrixDiagonal.value seed k.1 0 0
  let stored : List (Nat × Nat) := (List.range n).flatMap fun o =>
    (List.range' ptrs[o]! (ptrs[o + 1]! - ptrs[o]!)).map fun k => (o, inds[k]!)
  match (CsrMatrix.mk? ptr ind vals : Option (CsrMatrix Float64 (Fin n) (Fin n))),
      (CscMatrix.mk? ptr ind vals : Option (CscMatrix Float64 (Fin n) (Fin n))) with
  | some A, some C => checkMatrix tag n A C stored (stored.map fun (i, j) => (j, i)) none
  | _, _ => throw (IO.userError s!"SparseMatrixSymmetry test failed: mk? ({tag})")

def run : IO Unit := do
  for (name, n, entries, e) in named do
    checkCoo name n entries (some e)
  for n in sizes do
    for seed in [1, 2, 3, 4, 5] do
      checkCoo s!"random, n = {n}, seed {seed}" n (randomEntries n seed) none
      let m := mirroredEntries n seed
      checkCoo s!"mirrored, n = {n}, seed {seed}" n m (some true)
      checkCoo s!"perturbed, n = {n}, seed {seed}" n (nearEntries 1 n m) none
      checkCoo s!"mirror dropped, n = {n}, seed {seed}" n (nearEntries 2 n m) none
  for n in sizes do
    for seed in [1, 2, 3] do
      for full in [false, true] do
        for pb in bounds do
          for ib in bounds do
            if hpb : 0 < pb then
              if hib : 0 < ib then
                checkMk n seed full pb ib hpb hib

end NumLean.Tests.SparseMatrixSymmetry
