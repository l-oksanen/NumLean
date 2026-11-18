module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun
public import Tests.Storage.IndexArrayKernelsRun
public import Tests.Storage.IndexArrayPredicatesRun
public import Tests.Storage.IndexArraySearchRun
public import Tests.Sparse.SparseVectorRun
public import Tests.Sparse.SparseVectorOpsRun
public import Tests.Tensor.GatherRun
public import Tests.Sparse.SparseVectorAddRun
public import Tests.Storage.IndexIntegerRun
public import Tests.Sparse.CooTensorRun
public import Tests.Tensor.RadixSortRun
public import Tests.Sparse.CooTensorCompressRun
public import Tests.Tensor.CompressedPatternRun
public import Tests.Sparse.CsrMatrixRun
public import Tests.Sparse.CompressedOpsRun
public import Tests.Sparse.CompressedRawRun
public import Tests.Sparse.CscMatrixRun
public import Tests.Sparse.CompressedConversionRun
public import Tests.Tensor.CompressedKernelsRun
public import Tests.Sparse.SparseMatrixProductRun
public import Tests.Sparse.SparseMatrixProductKernelsRun
public import Tests.SmallTensor.BlockLayoutRun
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
