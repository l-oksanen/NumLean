module

public import NumLean.Sparse
public import Tests.Sparse.IndexArrayRun
public import Tests.Sparse.IndexArrayKernelsRun
public import Tests.Sparse.IndexArrayPredicatesRun
public import Tests.Sparse.IndexArraySearchRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.SparseVectorOpsRun
public import Tests.Sparse.GatherRun
public import Tests.Sparse.SparseVectorAddRun
public import Tests.Sparse.IndexIntegerRun
public import Tests.Sparse.CooTensorRun
public import Tests.Sparse.CooTensorSortRun
public import Tests.Sparse.CooTensorCompressRun
public import Tests.Sparse.CompressedPatternRun
public import Tests.Sparse.CsrMatrixRun
public import Tests.Sparse.CompressedOpsRun
public import Tests.Sparse.CompressedRawRun
public import Tests.Sparse.CscMatrixRun
public import Tests.Sparse.CompressedConversionRun
public import Tests.Sparse.CompressedKernelsRun
public import Tests.Sparse.SparseMatrixProductRun
public import Tests.Sparse.SparseMatrixProductKernelsRun
public import Tests.Sparse.BlockLayoutRun
public import Tests.Sparse.BlockMatrixProductRun
public import Tests.Sparse.BlockMatrixProductKernelsRun
public import Tests.Sparse.SparseMatrixDiagonalRun
public import Tests.Sparse.SparseMatrixSymmetryRun
public import Tests.Sparse.SparseMatrixSubmatrixRun

@[expose] public section

namespace NumLean.Tests.Sparse

/-- Run-time tests of the sparse package. -/
def run : IO Unit := do
  NumLean.IndexArrayTests.run
  NumLean.IndexArrayKernelsTests.run
  NumLean.IndexArrayPredicatesTests.run
  NumLean.IndexArraySearchTests.run
  NumLean.SparseVectorTests.run
  NumLean.SparseVectorOpsTests.run
  unsafe NumLean.GatherTests.run
  NumLean.SparseVectorAddTests.run
  NumLean.CooTensorTests.run
  NumLean.CooTensorCompressTests.run
  unsafe NumLean.CooTensorCompressTests.runKernelApplies
  NumLean.CompressedPatternTests.run
  NumLean.CsrMatrixTests.run
  NumLean.CompressedOpsTests.run
  NumLean.CompressedRawTests.run
  NumLean.CscMatrixTests.run
  NumLean.CompressedConversionTests.run
  NumLean.SparseMatrixProductTests.run
  unsafe NumLean.IndexIntegerTests.run
  unsafe NumLean.CooTensorSortTests.run
  unsafe NumLean.CompressedKernelsTests.run
  unsafe NumLean.SparseMatrixProductKernelsTests.run
  unsafe NumLean.BlockLayoutTests.run
  unsafe NumLean.BlockMatrixProductTests.run
  unsafe NumLean.BlockMatrixProductKernelsTests.run
  NumLean.SparseMatrixDiagonalTests.run
  NumLean.SparseMatrixSymmetryTests.run
  NumLean.SparseMatrixSubmatrixTests.run
  IO.println "sparse tests: all passed"

end NumLean.Tests.Sparse
