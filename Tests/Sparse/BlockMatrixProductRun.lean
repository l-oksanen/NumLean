module

public import NumLean.Sparse
public import NumLean
public import Tests.Sparse.IndexArrayRun
public import Tests.Sparse.SparseMatrixProductKernelsRun
public import Tests.Sparse.CompressedPatternRun

@[expose] public section

/-! Run-time test of `CsrMatrix.expandBlocks` (`NumLean/Sparse/BlockMatrixProduct.lean`): for block matrices
`CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nI) (Fin nJ)` with blocks of shape `h(2, 3)`, `h(3, 3)` and
`h(5, 2)`, `toDense A.expandBlocks` is the expansion of `toDense A`: the entry `((i, a), (j, b))` is
`(toDense A)[(i, j)][a, b]`, and also the stored value of the block (a model on lists, `0` where nothing is
stored). The patterns are those of the kernel tests: empty rows, one full row, `nnz = 0`, no row and no
column, pseudo-random; the pointers and the indices are in each of the three storages (`IndexArray.ofFn` at
the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`). The values are never `-0.0`, so the sum with `0` that `ofCoo`
takes does not change a bit. The scalar matrix has `nnz * m * n` stored entries.

The products `A *ᵥ x` and `x *ᵥ A` (`blockMatVecMul`, `blockVecMatMul`) are compared, bit for bit
(`Float64.toBits`), with a model computed from the rows of `A`: the blocks in stored order (in increasing
stored position for the transposed product) added to `0.0`, each block product the left-associated sum of
`v[a, b] * x[j][b]` (of `v[a, b] * x[i][a]`). They are also compared with the scalar products of
`A.expandBlocks` and the flattened vectors `(SmallTensor.toTensors x).uncurry`, on the integer-valued data (every
sum is exact, so the order of the additions does not matter). -/

namespace NumLean.BlockMatrixProductTests

open NumLean NumLean.IndexArrayTests NumLean.SparseMatrixProductKernelsTests  NumLean.CompressedPatternTests

/-- Component `(a, b)` of the block `k`: a small fraction, never `-0.0`. -/
def blockValue (seed k a b : Nat) : Float64 :=
  ((prng (seed + 7919 * k + 131 * a + 17 * b) / 2 ^ 11 % 2001 : Nat).toFloat - 1000.0) / 8.0

/-- A small integer, `-3 ≤ v ≤ 3`, never `-0.0`. -/
def intValue (seed k a b : Nat) : Float64 :=
  ((prng (seed + 7919 * k + 131 * a + 17 * b) / 2 ^ 9 % 7 : Nat).toFloat) - 3.0

/-- The data of the test: fractions, or (if `integral`) small integers. -/
def dataValue (integral : Bool) (seed k a b : Nat) : Float64 :=
  if integral then intValue seed k a b else blockValue seed k a b

/-- The left-associated sum `f 0 + f 1 + …` of `n` terms, without a `0 +` (`SmallTensor.unrolledSum`, for
`n ≤ 15`); `0` for `n = 0`. -/
def leftSum (n : Nat) (f : Nat → Float64) : Float64 :=
  if n = 0 then 0.0 else (List.range (n - 1)).foldl (fun acc b => acc + f (b + 1)) (f 0)

/-- The bits of the entries of a vector of small vectors, as a list per entry. -/
def smallBits {m nI : Nat} (t : Tensor (SmallTensor Float64 h(m)) (Fin nI)) : List (List UInt64) :=
  (List.finRange nI).map fun i => (List.finRange m).map fun a => t[i][a.1].toBits

/-- `A *ᵥ x` at the shape `h(m, n)`, for every number of rows and columns. -/
abbrev BlockMatVec (m n : Nat) : Type :=
  (nO nI : Nat) → CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) →
    Tensor (SmallTensor Float64 h(n)) (Fin nI) → Tensor (SmallTensor Float64 h(m)) (Fin nO)

/-- `x *ᵥ A` at the shape `h(m, n)`, for every number of rows and columns. -/
abbrev BlockVecMat (m n : Nat) : Type :=
  (nO nI : Nat) → Tensor (SmallTensor Float64 h(m)) (Fin nO) →
    CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) → Tensor (SmallTensor Float64 h(n)) (Fin nI)

/-- The block matrix of the pattern `ptrs`, `inds` (valid, in the storages of bounds `pb` and `ib`), checked
at the shape `h(m, n)` of the blocks. `mv` is `A *ᵥ x` and `vm` is `x *ᵥ A`, given by the caller at a literal
shape: their bodies are inlined into the caller, so that the block step of the kernel is built at the literal shape, and at the
variable shape of `checkShape` the code generator does not finish (`ai/notes/sparse_merge_gaps.md`, "Code generation of `SmallTensor.matVecMul` at a concrete scalar", not done). -/
unsafe def checkShape (name : String) (nOuter nInner : Nat) (full : Bool) (seed pb ib m n : Nat)
    (integral : Bool) (hpb : 0 < pb) (hib : 0 < ib) (mv : BlockMatVec m n) (vm : BlockVecMat m n) :
    IO Unit := do
  let segs := if name == "all empty" then (List.range nOuter).map fun _ => []
    else randomSegments nOuter nInner seed full
  let ptrs := (pointersOf segs).toArray
  let inds := segs.flatten.toArray
  let tag := s!"{name}, pointers {pb}, indices {ib}, blocks ({m}, {n}), integral {integral}"
  let bv := dataValue integral seed
  let xv := dataValue integral (seed + 5)
  let yv := dataValue integral (seed + 11)
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray inds.size := IndexArray.ofFn ib (fun k => inds[k.1]! % ib)
    (fun _ => Nat.mod_lt _ hib)
  check (width ptr == expectedWidth pb && width ind == expectedWidth ib) s!"input widths ({tag})"
  let vals : Tensor (SmallTensor Float64 h(m, n)) (Fin inds.size) :=
    Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => bv k.1 a.1 b.1
  if h : CompressedPattern.Valid nInner ptr ind then
    let A : CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nOuter) (Fin nInner) := CsrMatrix.ofValid ptr ind vals h
    let E := A.expandBlocks
    let D := CsrMatrix.toDense A
    let DE := CsrMatrix.toDense E
    check (A.nnz == inds.size && E.nnz == inds.size * (m * n)) s!"nnz ({tag})"
    check ((Internal.expandedCoo A).nnz == inds.size * (m * n)) s!"expandedCoo nnz ({tag})"
    for i in List.finRange nOuter do
      for j in List.finRange nInner do
        -- the stored position of `(i, j)`, if any: the model
        let k? := (List.range' ptrs[i.1]! (ptrs[i.1.succ]! - ptrs[i.1]!)).find? fun k => inds[k]! == j.1
        for a in List.finRange m do
          for b in List.finRange n do
            let want := match k? with
              | some k => bv k a.1 b.1
              | none => 0.0
            check (DE[((i, a), (j, b))] == D[(i, j)][a.1, b.1]) s!"expansion of toDense [{i}, {j}][{a}, {b}] ({tag})"
            check (DE[((i, a), (j, b))] == want) s!"model [{i}, {j}][{a}, {b}] ({tag})"
    -- the products
    let x : Tensor (SmallTensor Float64 h(n)) (Fin nInner) :=
      Tensor.ofFn fun j => SmallTensor.ofFn fun b => xv j.1 b.1 0
    let y : Tensor (SmallTensor Float64 h(m)) (Fin nOuter) :=
      Tensor.ofFn fun i => SmallTensor.ofFn fun a => yv i.1 a.1 0
    let Ax := mv nOuter nInner A x
    let yA := vm nOuter nInner y A
    -- the model of `A *ᵥ x`: row `i`, component `a`, the blocks of the row in stored order from `0.0`
    let wantAx : List (List UInt64) := (List.range nOuter).map fun i => (List.range m).map fun a =>
      ((List.range' ptrs[i]! (ptrs[i + 1]! - ptrs[i]!)).foldl
        (fun acc k => acc + leftSum n fun b => bv k a b * xv inds[k]! b 0) 0.0).toBits
    -- the model of `x *ᵥ A`: column `j`, component `b`, the blocks of the column in increasing stored position
    let wantyA : List (List UInt64) := (List.range nInner).map fun j => (List.range n).map fun b =>
      ((List.range nOuter).foldl (fun acc i =>
        (List.range' ptrs[i]! (ptrs[i + 1]! - ptrs[i]!)).foldl
          (fun acc k => if inds[k]! == j then acc + leftSum m fun a => bv k a b * yv i a 0 else acc) acc)
        0.0).toBits
    check (smallBits Ax == wantAx) s!"A *ᵥ x against the model ({tag})"
    check (smallBits yA == wantyA) s!"x *ᵥ A against the model ({tag})"
    -- the scalar products of the expanded matrix, on the flattened vectors
    if integral then
      let xf : Tensor Float64 (Fin nInner × Fin n) := (SmallTensor.toTensors (J := Fin n) x).uncurry
      let yf : Tensor Float64 (Fin nOuter × Fin m) := (SmallTensor.toTensors (J := Fin m) y).uncurry
      let Ex := E *ᵥ xf
      let yE := yf *ᵥ E
      for i in List.finRange nOuter do
        for a in List.finRange m do
          check (Ex[(i, a)] == Ax[i][a.1]) s!"A *ᵥ x against the expansion [{i}, {a}] ({tag})"
      for j in List.finRange nInner do
        for b in List.finRange n do
          check (yE[(j, b)] == yA[j][b.1]) s!"x *ᵥ A against the expansion [{j}, {b}] ({tag})"
  else
    throw (IO.userError s!"the pattern is not valid ({tag})")

unsafe def run : IO Unit := do
  for (name, nOuter, nInner, full, seed) in shapes do
    for pb in bounds do
      for ib in bounds do
        if hpb : 0 < pb then
          if hib : 0 < ib then
            for integral in [false, true] do
              checkShape name nOuter nInner full seed pb ib 2 3 integral hpb hib
                (fun _ _ A x => A *ᵥ x) (fun _ _ y A => y *ᵥ A)
              checkShape name nOuter nInner full seed pb ib 3 3 integral hpb hib
                (fun _ _ A x => A *ᵥ x) (fun _ _ y A => y *ᵥ A)
              checkShape name nOuter nInner full seed pb ib 5 2 integral hpb hib
                (fun _ _ A x => A *ᵥ x) (fun _ _ y A => y *ᵥ A)
  IO.println "BlockMatrixProductTests: passed"

end NumLean.BlockMatrixProductTests
