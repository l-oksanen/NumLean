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
public import Tests.Sparse.SparseMatrixRun

@[expose] public section

/-! Run-time tests of the operations on the values of a fixed pattern: `0`, `c • A`, `-A` and
`addSamePattern A B h` of `CsrMatrix` and `CscMatrix`, at `Float64`, on the valid cases of
`Tests/Tensor/CompressedPatternRun.lean` (empty segments, `nnz = 0`, no segment) and its random patterns, with the pointers and
the indices in the 9 pairs of storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`), with 8 inner indices (where the
dense matrix is compared) and with `ib - 1`. The values of the result are compared bit for bit with the
tensor operations on the values (`c • A.values`, `-A.values`, `A.values + B.values`) and with the model
(`c * v`, `-v`, `v + w`), the pattern is the pattern of `A`, and `toDense` is compared with the dense model that
has these values at the stored positions and `0.0` elsewhere (a stored `-0.0` or NaN is kept, and `-3 • 0.0`
is not formed at an entry that is not stored). -/

namespace NumLean.Tests.CompressedOps

open NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern NumLean.Tests.SparseMatrix

/-- The bits of the entries of a tensor over `Fin n`. -/
def bitsOf {n : Nat} (t : Tensor Float64 (Fin n)) : List UInt64 :=
  (List.finRange n).map fun k => (t[k]).toBits

/-- What a matrix shows to the checks: the bits of its values, its dense matrix by (segment, inner index), and
`nnz`. -/
structure Access where
  nnz : Nat
  values : List UInt64
  dense : Nat → Nat → UInt64

/-- The access to a CSR matrix with `nSeg` rows and `nInner` columns. -/
def accessCsr {nSeg nInner : Nat} (A : CsrMatrix Float64 (Fin nSeg) (Fin nInner)) (small : Bool) : Access :=
  let d := if small then some (SparseMatrix.toDense A) else none
  ⟨A.nnz, bitsOf A.values, fun o n =>
    match d with
    | some d => if ho : o < nSeg then (if hn : n < nInner then (d[((⟨o, ho⟩ : Fin nSeg), (⟨n, hn⟩ : Fin nInner))]).toBits else 0) else 0
    | none => 0⟩

/-- The access to a CSC matrix with `nInner` rows and `nSeg` columns. -/
def accessCsc {nSeg nInner : Nat} (A : CscMatrix Float64 (Fin nInner) (Fin nSeg)) (small : Bool) : Access :=
  let d := if small then some (SparseMatrix.toDense A) else none
  ⟨A.nnz, bitsOf A.values, fun o n =>
    match d with
    | some d => if ho : o < nSeg then (if hn : n < nInner then (d[((⟨n, hn⟩ : Fin nInner), (⟨o, ho⟩ : Fin nSeg))]).toBits else 0) else 0
    | none => 0⟩

/-- The access against the model: the values `g k` at the stored positions `k` of the case, and the dense
matrix with `g k` at the stored entries and `0.0` elsewhere. -/
def checkAccess (tag : String) (c : Case) (inds : List Nat) (nSeg nInner : Nat) (g : Nat → Float64)
    (acc : Access) (small : Bool) : IO Unit := do
  check (acc.nnz == inds.length) s!"nnz ({tag})"
  check (acc.values == (List.range inds.length).map fun k => (g k).toBits) s!"values ({tag})"
  if small then
    for o in [0:nSeg] do
      for n in [0:nInner] do
        let want := match modelFind c.ptrs inds o n with
          | some k => (g k).toBits
          | none => (0.0 : Float64).toBits
        check (acc.dense o n == want) s!"dense [{o}, {n}] ({tag}): {acc.dense o n}, {want}"

/-- The scalars to multiply with. -/
def scalars : List Float64 := [2.5, -3.0, 0.0, -0.0, 1e300, 1e-300]

/-- The operations on one matrix `A` of the reading `M` (given through `access`): `S` is `addSamePattern`
of `A` and its twin with the same pattern and the values `w`, `sumValues` the bits of the sum of the two
tensors of values, `smulValues a` those of `a • A.values`. The model values are `v` and `w`. -/
def checkOps {M : Type} [Zero M] [SMul Float64 M] [Neg M] (tag : String) (c : Case) (inds : List Nat)
    (nSeg nInner : Nat) (seed : Nat) (small : Bool) (A S : M)
    (access : M → Access) (valuesOf : M → List UInt64)
    (smulValues : Float64 → List UInt64) (sumValues : List UInt64) : IO Unit := do
  let v := fun k => Tests.SparseVector.value seed k
  let w := fun k => Tests.SparseVector.value (seed + 7) k
  checkAccess s!"zero, {tag}" ⟨"zero", List.replicate (nSeg + 1) 0, [], true⟩ [] nSeg nInner
    (fun _ => 0.0) (access 0) small
  for a in scalars do
    checkAccess s!"{a} • A, {tag}" c inds nSeg nInner (fun k => a * v k) (access (a • A)) small
    check (valuesOf (a • A) == smulValues a) s!"{a} • A.values ({tag})"
  checkAccess s!"-A, {tag}" c inds nSeg nInner (fun k => -v k) (access (-A)) small
  checkAccess s!"A + B, {tag}" c inds nSeg nInner (fun k => v k + w k) (access S) small
  check (valuesOf S == sumValues) s!"A.values + B.values ({tag})"

/-- One case at one pair of storages, with 8 inner indices (`small`) or `ib - 1`. -/
def checkCase (c : Case) (pb ib seed : Nat) (hpb : 0 < pb) (hib : 0 < ib) (small : Bool) :
    IO Unit := do
  let nSeg := c.ptrs.length - 1
  let nInner := if small then 8 else ib - 1
  let base := if small then 0 else nInner - 8
  let inds := c.offsets.map (base + ·)
  let ptr : IndexArray (nSeg + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib
    (fun i => (base + c.offsets[i.1]!) % ib) (fun _ => Nat.mod_lt _ hib)
  let values1 : Tensor Float64 (Fin c.offsets.length) :=
    Tensor.ofFn fun k => Tests.SparseVector.value seed k.1
  let values2 : Tensor Float64 (Fin c.offsets.length) :=
    Tensor.ofFn fun k => Tests.SparseVector.value (seed + 7) k.1
  let tag := s!"{c.name}, pointers {pb}, indices {ib}, small {small}, seed {seed}"
  match (SparseMatrix.mk? ptr ind values1 : Option (CsrMatrix Float64 (Fin nSeg) (Fin nInner))),
      (SparseMatrix.mk? ptr ind values2 : Option (CsrMatrix Float64 (Fin nSeg) (Fin nInner))),
      (SparseMatrix.mk? ptr ind values1 : Option (CscMatrix Float64 (Fin nInner) (Fin nSeg))),
      (SparseMatrix.mk? ptr ind values2 : Option (CscMatrix Float64 (Fin nInner) (Fin nSeg))) with
  | some A, some B, some A', some B' =>
    check c.valid s!"mk? accepted an invalid matrix ({tag})"
    -- the pattern is kept by the operations and the twin has the same pattern
    check (decide (A.pattern = B.pattern)) s!"same pattern ({tag})"
    check (decide (((2.5 : Float64) • A).pattern = A.pattern)) s!"smul keeps the pattern ({tag})"
    check (decide ((-A).pattern = A.pattern)) s!"neg keeps the pattern ({tag})"
    check (decide ((0 : CsrMatrix Float64 (Fin nSeg) (Fin nInner)).pattern =
      CompressedPattern.empty nSeg nInner)) s!"zero pattern ({tag})"
    match decEq A.pattern B.pattern, decEq A'.pattern B'.pattern with
    | isTrue h, isTrue h' =>
      checkOps (M := CsrMatrix Float64 (Fin nSeg) (Fin nInner)) s!"CSR, {tag}" c inds nSeg nInner seed small
        A (A.addSamePattern B h) (accessCsr · small) (bitsOf ·.values) (fun a => bitsOf (a • A.values))
        (bitsOf (A.values + B.values.reindex (J := Fin A.pattern.nnz) (congrArg CompressedPattern.nnz h).symm))
      checkOps (M := CscMatrix Float64 (Fin nInner) (Fin nSeg)) s!"CSC, {tag}" c inds nSeg nInner seed small
        A' (A'.addSamePattern B' h') (accessCsc · small) (bitsOf ·.values) (fun a => bitsOf (a • A'.values))
        (bitsOf (A'.values + B'.values.reindex (J := Fin A'.pattern.nnz) (congrArg CompressedPattern.nnz h').symm))
    | _, _ => throw (IO.userError s!"CompressedOps test failed: patterns differ ({tag})")
  | none, none, none, none => check (!c.valid) s!"mk? rejected a valid matrix ({tag})"
  | _, _, _, _ => throw (IO.userError s!"CompressedOps test failed: mk? disagree ({tag})")

def run : IO Unit := do
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in cases ++ randomCases do
            for seed in [1, 2] do
              checkCase c pb ib seed hpb hib true
              checkCase c pb ib seed hpb hib false

end NumLean.Tests.CompressedOps
