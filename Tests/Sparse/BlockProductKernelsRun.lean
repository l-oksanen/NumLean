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
public import Tests.Sparse.ProductKernelsRun
public import Tests.Sparse.BlockProductRun

@[expose] public section

/-! Run-time test of the kernels of the block products, bit for bit (`Float64.toBits`, so `-0.0`, the
infinities and the payloads of NaN are distinguished):

* the segmented block product (`SmallTensor/Internal/Ragged/BlockKernels.lean`), the compiled code of
  `SparseMatrix.blockMatVecMul` (`Tensor.Ragged.segmentGatherBlockMatVec`): `blockKernelRuns` runs
  `segmentGatherBlockMatVecKernel` on the storages of the layout and checks that it gives `some`, so the product is
  not the formula against itself; `A *ᵥ x` must agree with the formula `segmentGatherBlockMatVecFormula` and with the model
  of `BlockProductRun.lean` (the blocks of the row in stored order from `0.0`, each block product the
  left-associated sum of `v[a, b] * x[j][b]`);
* the block scatter (`SmallTensor/Internal/Ragged/BlockScatterKernels.lean`), the compiled code of
  `SparseMatrix.blockVecMatMul` (`Tensor.Ragged.scatterAddBlockMatVec` into a zero tensor): the kernel has no `none`,
  the dispatch runs it when `SegmentBlockFit` holds, and `blockScatterKernelRuns` checks that it holds; `y *ᵥ A`
  must agree with the formula `scatterAddBlockMatVecFormula` and with the model of the transposed product (column `j`: the blocks
  stored at `j` in increasing stored position from `0.0`, each the left-associated sum of
  `v[a, b] * y[i][a]`). Several rows store the same column (checked on the
  pattern `random`), so an output block receives several additions.

The block shapes are `h(3, 3)` and `h(2, 3)`, which small tensors store as structures (generated
code), and `h(5, 2)`, which they store packed (no generated code). The patterns are those of the kernel
tests of the products with scalar entries: empty rows, one full row, `nnz = 0`, no row and no column,
pseudo-random rows; the pointers and the indices are in each of the three storages independently
(`IndexArray.ofFn` at the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`, nine pairs, the widths checked through
`unsafeStorage`). The values of the blocks and of `x` mix small fractions with `-0.0`, `0.0`, `±inf`, NaN
with payloads (quiet and signalling) and huge numbers (`Tests.ProductKernels.valueAt`).

The kernels and the products are given by the caller at a literal shape (`BlockRuns`, `BlockScatterRuns`, `BlockMatVec`):
their bodies are inlined, so that the block step is built at the literal shape. -/

namespace NumLean.Tests.BlockProductKernels

open NumLean NumLean.Tests.IndexArray NumLean.Tests.CompressedPattern NumLean.Tests.ProductKernels
open NumLean.Tests.BlockProduct (BlockMatVec BlockVecMat leftSum smallBits)

/-- Whether the block row kernel gives `some` on the storages of the layout of `A`, at the shape `h(m, n)`,
for every number of rows and columns. -/
abbrev BlockRuns (m n : Nat) : Type :=
  (nO nI : Nat) → CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) → Tensor (SmallTensor Float64 h(n)) (Fin nI) →
    Bool

/-- `segmentGatherBlockMatVecKernel` on the storages of the pointers and the indices of `L`
(`unsafeWithStorage`), with the bound of the indices assumed, and the block step at the shape of the caller
(`@[inline]`, so that it is built at the literal shape): whether it gives `some`. The product dispatches to the
kernel through `Tensor.Ragged.segmentGatherBlockMatVec`, which falls back to the formula where it gives `none`;
this checks that the fall back is not what runs. -/
@[inline] unsafe def blockKernelRuns {m n nO nI : Nat} (L : CompressedLayout (SmallTensor Float64 h(m, n)) nO nI)
    (x : Tensor (SmallTensor Float64 h(n)) (Fin nI)) : Bool :=
  (NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.pointers.table fun sp hp =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage L.pattern.indices.table fun sx hx =>
      Tensor.Ragged.Internal.segmentGatherBlockMatVecKernel (nx := nI) m n sp hp sx hx lcProof
        (Tensor.Ragged.Internal.blockStep m n (nSegments := nO) (nx := nI) L.values.data x.data
          L.values.size_data x.size_data)).isSome

/-- Whether the block scatter kernel applies to the layout of `A`, at the shape `h(m, n)`, for every number of
rows and columns. -/
abbrev BlockScatterRuns (m n : Nat) : Type :=
  (nO nI : Nat) → CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nO) (Fin nI) → Bool

/-- The block scatter kernel applies to the layout: its size test `SegmentBlockFit` holds, which is what the
dispatch of `Tensor.Ragged.scatterAddBlockMatVec` tests before it runs the kernel (the kernel has no `none`, so
that it can update its destination in place). -/
def blockScatterKernelRuns {m n nO nI : Nat}
    (L : CompressedLayout (SmallTensor Float64 h(m, n)) nO nI) : Bool :=
  decide (Tensor.Ragged.Internal.SegmentBlockFit nO nI L.pattern.nnz m n)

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
  match (SparseMatrix.mk? ptr ind vals : Option (CsrMatrix (SmallTensor Float64 h(m, n)) (Fin nOuter) (Fin nInner))) with
  | some A =>
    check (width A.pointers.table == expectedWidth pb && width A.indices.table == expectedWidth ib) s!"widths ({tag})"
    unless runs nOuter nInner A x do
      throw (IO.userError s!"BlockProductKernels test failed: the kernel does not apply ({tag})")
    let got := smallBits (mv nOuter nInner A x)
    let ref := smallBits (Tensor.Ragged.Internal.segmentGatherBlockMatVecFormula A.layout.toRagged A.indices x)
    check (got == ref) s!"BlockProductKernels: A *ᵥ x against the formula ({tag}): {got}, {ref}"
    check (got == want) s!"BlockProductKernels: A *ᵥ x against the model ({tag}): {got}, {want}"
    unless scatterRuns nOuter nInner A do
      throw (IO.userError s!"BlockProductKernels test failed: the scatter kernel does not apply ({tag})")
    let got := smallBits (vm nOuter nInner y A)
    let ref := smallBits (Tensor.Ragged.Internal.scatterAddBlockMatVecFormula A.layout.toRagged A.indices y
      (Tensor.replicate 0))
    check (got == ref) s!"BlockProductKernels: y *ᵥ A against the formula ({tag}): {got}, {ref}"
    check (got == wantT) s!"BlockProductKernels: y *ᵥ A against the model ({tag}): {got}, {wantT}"
  | _ => throw (IO.userError s!"BlockProductKernels test failed: invalid pattern ({tag})")

unsafe def run : IO Unit := do
  for (name, nOuter, nInner, full, seed) in shapes do
    for pb in bounds do
      for ib in bounds do
        if hpb : 0 < pb then
          if hib : 0 < ib then
            checkShape name nOuter nInner full seed pb ib 3 3 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A => blockScatterKernelRuns A.layout)
              (fun _ _ y A => y *ᵥ A)
            checkShape name nOuter nInner full seed pb ib 2 3 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A => blockScatterKernelRuns A.layout)
              (fun _ _ y A => y *ᵥ A)
            checkShape name nOuter nInner full seed pb ib 5 2 hpb hib
              (fun _ _ A x => blockKernelRuns A.layout x)
              (fun _ _ A x => A *ᵥ x)
              (fun _ _ A => blockScatterKernelRuns A.layout)
              (fun _ _ y A => y *ᵥ A)
  IO.println "BlockProductKernelsTests: passed"

end NumLean.Tests.BlockProductKernels
