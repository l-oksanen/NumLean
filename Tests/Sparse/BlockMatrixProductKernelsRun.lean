module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.SparseMatrixProductKernelsRun
public import Tests.Sparse.BlockMatrixProductRun

@[expose] public section

/-! Run-time test of the kernels of the block products, bit for bit (`Float64.toBits`, so `-0.0`, the
infinities and the payloads of NaN are distinguished):

* the row kernel (`Internal/BlockMatrixProduct/Kernels.lean`), the compiled code of
  `CsrMatrix.blockMatVecMul` (`CompressedLayout.Internal.blockProduct`): `blockKernelRuns` runs
  `blockProductKernel` on the storages of the layout and checks that it gives `some`, so the product is not
  the formula against itself; `A *ᵥ x` must agree with the formula `blockProductFormula` and with the model
  of `BlockMatrixProductRun.lean` (the blocks of the row in stored order from `0.0`, each block product the
  left-associated sum of `v[a, b] * x[j][b]`);
* the scatter kernel (`Internal/BlockMatrixProduct/ScatterKernels.lean`), the compiled code of
  `CsrMatrix.blockVecMatMul` (`CompressedLayout.Internal.blockScatter`): `blockScatterKernelRuns` runs
  `blockScatterKernel` on the storages of the layout and checks that it gives `some`; `y *ᵥ A` must agree
  with the formula `blockScatterFormula` and with the model of the transposed product (column `j`: the blocks
  stored at `j` in increasing stored position from `0.0`, each the left-associated sum of
  `v[a, b] * y[i][a]`). Several rows store the same column (checked on the
  pattern `random`), so an output block receives several additions.

The block shapes are `h(3, 3)` and `h(2, 3)`, which small tensors store as structures (generated
code), and `h(5, 2)`, which they store packed (no generated code). The patterns are those of the kernel
tests of the products with scalar entries: empty rows, one full row, `nnz = 0`, no row and no column,
pseudo-random rows; the pointers and the indices are in each of the three storages independently
(`IndexArray.ofFn` at the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`, nine pairs, the widths checked through
`unsafeStorage`). The values of the blocks and of `x` mix small fractions with `-0.0`, `0.0`, `±inf`, NaN
with payloads (quiet and signalling) and huge numbers (`Tests.SparseMatrixProductKernels.valueAt`).

The kernels and the products are given by the caller at a literal shape (`BlockRuns`, `BlockScatterRuns`, `BlockMatVec`):
their bodies are inlined, so that the block step is built at the literal shape. -/

namespace NumLean.Tests.BlockMatrixProductKernels

open NumLean NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern NumLean.Tests.SparseMatrixProductKernels
open NumLean.Tests.BlockMatrixProduct (BlockMatVec BlockVecMat leftSum smallBits)

/-- Whether the block row kernel gives `some` on the storages of the layout of `A`, at the shape `h(m, n)`,
for every number of rows and columns. -/
abbrev BlockRuns (m n : Nat) : Type :=
  (nO nI : Nat) → CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) → Tensor (SmallTensor Float64 h(n)) (Fin nI) →
    Bool

/-- `blockProductKernel` on the storages of the pointers and the indices of `L` (`unsafeWithStorage`), with
the bound of the indices assumed, and the block step at the shape of the caller (`@[inline]`, so that it is
built at the literal shape): whether it gives `some`. The product dispatches to the kernel through
`blockProduct`, which falls back to the formula where it gives `none`; this checks that the fall back is not
what runs. -/
@[inline] unsafe def blockKernelRuns {m n nO nI : Nat} (L : CompressedLayout (SmallTensor Float64 h(m, n)) nO nI)
    (x : Tensor (SmallTensor Float64 h(n)) (Fin nI)) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.blockProductKernel (nInner := nI) m n sp hp sx hx lcProof
        (CompressedLayout.Internal.blockStep m n L.values.data x.data L.values.size_data x.size_data)).isSome

/-- Whether the block scatter kernel gives `some` on the storages of the layout of `A`, at the shape
`h(m, n)`, for every number of rows and columns. -/
abbrev BlockScatterRuns (m n : Nat) : Type :=
  (nO nI : Nat) → CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) → Tensor (SmallTensor Float64 h(m)) (Fin nO) →
    Bool

/-- `blockScatterKernel` on the storages of the pointers and the indices of `L`, as `blockKernelRuns`, with
the load and the step at the shape of the caller. -/
@[inline] unsafe def blockScatterKernelRuns {m n nO nI : Nat}
    (L : CompressedLayout (SmallTensor Float64 h(m, n)) nO nI) (y : Tensor (SmallTensor Float64 h(m)) (Fin nO)) :
    Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices fun sx hx =>
      CompressedLayout.Internal.blockScatterKernel (nInner := nI) m n sp hp sx hx lcProof
        (CompressedLayout.Internal.blockScatterLoad m n (nInner := nI) (nnz := L.pattern.nnz) y.data
          y.size_data)
        (CompressedLayout.Internal.blockScatterStep m n (nOuter := nO) (nInner := nI) L.values.data
          L.values.size_data)).isSome

/-- Component `(a, b)` of the block `k`: a fraction, sometimes a special value. -/
def blockAt (seed m n k a b : Nat) : Float64 := valueAt seed (k * (m * n) + a * n + b)

/-- One pattern, with the pointers in the storage of bound `pb` and the indices in the storage of bound
`ib`, at the block shape `h(m, n)`: the row kernel applies (`runs`), and `A *ᵥ x` (`mv`) against the
formula and the model; the scatter kernel applies (`scatterRuns`), and `y *ᵥ A` (`vm`) against the formula and
the model of the transposed product. -/
unsafe def checkShape (name : String) (nOuter nInner : Nat) (full : Bool) (seed pb ib m n : Nat)
    (hpb : 0 < pb) (hib : 0 < ib) (runs : BlockRuns m n) (mv : BlockMatVec m n) (scatterRuns : BlockScatterRuns m n)
    (vm : BlockVecMat m n) : IO Unit := do
  let segs := if name == "all empty" then (List.range nOuter).map fun _ => []
    else randomSegments nOuter nInner seed full
  let ptrs := pointersOf segs
  let inds := segs.flatten
  let tag := s!"{name}, pointers {pb}, indices {ib}, blocks ({m}, {n})"
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray inds.length := IndexArray.ofFn ib (fun k => inds[k.1]! % ib)
    (fun _ => Nat.mod_lt _ hib)
  check (width ptr == expectedWidth pb && width ind == expectedWidth ib) s!"input widths ({tag})"
  let vals : Tensor (SmallTensor Float64 h(m, n)) (Fin inds.length) :=
    Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => blockAt seed m n k.1 a.1 b.1
  let x : Tensor (SmallTensor Float64 h(n)) (Fin nInner) :=
    Tensor.ofFn fun j => SmallTensor.ofFn fun b => valueAt (seed + 5) (j.1 * n + b.1)
  -- the model: row `i`, component `a`, the blocks of the row in stored order from `0.0`
  let want : List (List UInt64) := (List.range nOuter).map fun i => (List.range m).map fun a =>
    ((List.range' ptrs[i]! (ptrs[i + 1]! - ptrs[i]!)).foldl
      (fun acc k => acc + leftSum n fun b => blockAt seed m n k a b * valueAt (seed + 5) (inds[k]! * n + b))
      0.0).toBits
  let y : Tensor (SmallTensor Float64 h(m)) (Fin nOuter) :=
    Tensor.ofFn fun i => SmallTensor.ofFn fun a => valueAt (seed + 11) (i.1 * m + a.1)
  -- the model of `y *ᵥ A`: column `j`, component `b`, the blocks stored at `j` in increasing stored position
  let wantT : List (List UInt64) := (List.range nInner).map fun j => (List.range n).map fun b =>
    ((List.range nOuter).foldl (fun acc i =>
      (List.range' ptrs[i]! (ptrs[i + 1]! - ptrs[i]!)).foldl (fun acc k =>
        if inds[k]! == j then acc + leftSum m fun a => blockAt seed m n k a b * valueAt (seed + 11) (i * m + a)
        else acc) acc) 0.0).toBits
  if name == "random" then
    check (inds.length != inds.eraseDups.length) s!"some column is stored by several rows ({tag})"
  if h : CompressedPattern.Valid nInner ptr ind then
    let A : CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nOuter) (Fin nInner) := CsrMatrix.ofValid ptr ind vals h
    check (width A.pointers == expectedWidth pb && width A.indices == expectedWidth ib) s!"widths ({tag})"
    unless runs nOuter nInner A x do
      throw (IO.userError s!"BlockMatrixProductKernels test failed: the kernel does not apply ({tag})")
    let got := smallBits (mv nOuter nInner A x)
    let ref := smallBits (CompressedLayout.Internal.blockProductFormula A.layout x)
    check (got == ref) s!"BlockMatrixProductKernels: A *ᵥ x against the formula ({tag}): {got}, {ref}"
    check (got == want) s!"BlockMatrixProductKernels: A *ᵥ x against the model ({tag}): {got}, {want}"
    unless scatterRuns nOuter nInner A y do
      throw (IO.userError s!"BlockMatrixProductKernels test failed: the scatter kernel does not apply ({tag})")
    let got := smallBits (vm nOuter nInner y A)
    let ref := smallBits (CompressedLayout.Internal.blockScatterFormula A.layout y)
    check (got == ref) s!"BlockMatrixProductKernels: y *ᵥ A against the formula ({tag}): {got}, {ref}"
    check (got == wantT) s!"BlockMatrixProductKernels: y *ᵥ A against the model ({tag}): {got}, {wantT}"
  else
    throw (IO.userError s!"BlockMatrixProductKernels test failed: invalid pattern ({tag})")

unsafe def run : IO Unit := do
  for (name, nOuter, nInner, full, seed) in shapes do
    for pb in bounds do
      for ib in bounds do
        if hpb : 0 < pb then
          if hib : 0 < ib then
            checkShape name nOuter nInner full seed pb ib 3 3 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A y => blockScatterKernelRuns A.layout y)
              (fun _ _ y A => y *ᵥ A)
            checkShape name nOuter nInner full seed pb ib 2 3 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A y => blockScatterKernelRuns A.layout y)
              (fun _ _ y A => y *ᵥ A)
            checkShape name nOuter nInner full seed pb ib 5 2 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A y => blockScatterKernelRuns A.layout y)
              (fun _ _ y A => y *ᵥ A)
  IO.println "BlockMatrixProductKernelsTests: passed"

end NumLean.Tests.BlockMatrixProductKernels
