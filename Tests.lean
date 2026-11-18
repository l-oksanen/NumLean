module

public import Tests.Mathlib.AdjointSpace
public import Tests.Meta.AlgebraDeriving
public import Tests.Audit
public import Tests.ReadmeExample
public import Tests.Interface.ArrayType
public import Tests.Tensor.Axpy
public import Tests.BatteriesCompat
public import Tests.Tensor.Bucket
public import Tests.Storage.ByteRepr
public import Tests.Tensor.BucketScatter
public import Tests.Storage.Buffer
public import Tests.Storage.BufferPushAt
public import Tests.SmallTensor.Basic
public import Tests.SmallTensor.Convert
public import Tests.IR.CodegenCheck
public import Tests.SmallTensor.Cross
public import Tests.SmallTensor.Det
public import Tests.SmallTensor.Family
public import Tests.SmallTensor.FlatRepr
public import Tests.SmallTensor.LinAlg
public import Tests.SmallTensor.LinAlgExit
public import Tests.SmallTensor.Elementwise
public import Tests.SmallTensor.Equiv
public import Tests.SmallTensor.Exact
public import Tests.SmallTensor.Notation
public import Tests.SmallTensor.Exit
public import Tests.SmallTensor.Ops
public import Tests.SmallTensor.Perm
public import Tests.SmallTensor.Packed
public import Tests.SmallTensor.Real
public import Tests.SmallTensor.Axioms
public import Tests.SmallTensor.FmmMigration
public import Tests.SmallTensor.Set
public import Tests.SmallTensor.SimpNF
public import Tests.SmallTensor.Sum
public import Tests.Scalar.ComplexFunctions
public import Tests.Kernel.ComplexKernelExpr
public import Tests.Interface.ComplexTensorKernelCoherence
public import Tests.IR.ComplexTensorKernelIR
public import Tests.Tensor.ComplexTensorMapEval
public import Tests.Tensor.ComplexTensorMap
public import Tests.Interface.ComplexTensorKernelLayouts
public import Tests.Storage.Complex64Buffer
public import Tests.Tensor.Complex32Tensor
public import Tests.Scalar.ComplexPow
public import Tests.Interface.Complex64TensorAlgebraEval
public import Tests.Interface.Complex64NativeKernels
public import Tests.Interface.GemmBatchConj
public import Tests.Tensor.BatchConjMatMul
public import Tests.Interface.CopySliceContiguous
public import Tests.Rounding.CodyWaite
public import Tests.Index.ElementwiseOrderPreorder
public import Tests.Scalar.AdaptiveFloat
public import Tests.Scalar.AdaptiveFloatDet
public import Tests.IR.AdaptiveFloatIR
public import Tests.Scalar.DoubleDouble
public import Tests.Scalar.ExactFloor
public import Tests.Rounding.ExactnessAxioms
public import Tests.Tensor.TensorEquivAxioms
public import Tests.Scalar.Fma
public import Tests.Rounding.IEEEErrorFree
public import Tests.Rounding.IEEEExact
public import Tests.Storage.Float32BufferEval
public import Tests.Interface.Float64TensorAlgebraEval
public import Tests.Interface.Float64TensorAlgebraFailures
public import Tests.Scalar.FastLiterals
public import Tests.Scalar.FloatLiterals
public import Tests.Storage.FlatLength
public import Tests.Index.LayoutCast
public import Tests.Index.Idx
public import Tests.Index.IdxTrial
public import Tests.Index.RawIndex
public import Tests.Tensor.FloatTensor
public import Tests.Loop.FoldEmbedding
public import Tests.Loop.FoldFin
public import Tests.Loop.ForAllNotation
public import Tests.Loop.IdxForAll
public import Tests.Tensor.Gather
public import Tests.Index.HTupleCoercions
public import Tests.Tactic.HTupleGetElemTactic
public import Tests.Index.HTupleProfileRefines
public import Tests.Loop.HTupleRangeIterators
public import Tests.Storage.CopyInto
public import Tests.Storage.HasFlatReprDeriving
public import Tests.Storage.HasFlatReprOfFlatFn
public import Tests.Meta.HierarchyGraph
public import Tests.Algebra.InstanceSearchBoundary
public import Tests.Tensor.IntegerTensors
public import Tests.Index.OrderInstances
public import Tests.Tensor.NDArray
public import Tests.Tensor.NestedTensorElaboration
public import Tests.Scalar.InverseTrig
public import Tests.Kernel.KernelCompileImport
public import Tests.Kernel.KernelExpr
public import Tests.Tensor.LawfulRNorm
public import Tests.Interface.LayoutWalkKernels
public import Tests.Interface.SliceRangeOps
public import Tests.Scalar.ScalarOf
public import Tests.Algorithms.LogSumExp
public import Tests.Algorithms.LinearInterp
public import Tests.Tensor.Lookup
public import Tests.Scalar.MachinePrec
public import Tests.Rounding.MatrixRounding
public import Tests.Interface.RankZeroKernels
public import Tests.Tensor.RankZeroTensor
public import Tests.Scalar.RealFunctions
public import Tests.Scalar.RealModel
public import Tests.Scalar.ComplexModel
public import Tests.Scalar.ComplexModelDiamonds
public import Tests.Tensor.Ragged
public import Tests.Algebra.BridgeRoundTrip
public import Tests.Algebra.RNormBridge
public import Tests.IR.AxpyCompiler
public import Tests.IR.ScalarCompareCompiler
public import Tests.Rounding.ScalarRoundingEval
public import Tests.Tactic.TBounds
public import Tests.Scalar.ToReal
public import Tests.Interface.TensorKernelBuffer
public import Tests.Tensor.TensorAlgebraLemmas
public import Tests.Interface.TensorKernelCoherence
public import Tests.IR.TensorKernelIR
public import Tests.IR.IdxIR
public import Tests.Interface.TensorKernelLayouts
public import Tests.Tensor.TensorMap
public import Tests.Tensor.TensorMapEval
public import Tests.Tensor.TensorMapImport
public import Tests.Tensor.TensorNormedInstances
public import Tests.Tensor.TensorNotation
public import Tests.Tensor.TensorSliceFallback
public import Tests.Tensor.TensorAccess
public import Tests.Tensor.TensorOuterTranspose
public import Tests.Tensor.TransposeBlocks
public import Tests.Tensor.TensorReductions
public import Tests.Tensor.TensorReshape
public import Tests.Index.TupleOrderNotation
public import Tests.Algebra.TypeclassPerformance
public import Tests.Loop.HTupleRangeRank3
public import Tests.Scalar.RealOnComplexEval
public import Tests.Scalar.ComplexOf
public import Tests.Rounding.Instances
public import Tests.Rounding.TensorRounding
public import Tests.Algebra.VectorSpaceDiamonds
public import Tests.Tensor.MatMulNoFill
public import Tests.Tensor.ViewMatMul
public import Tests.Tensor.ViewEntries
public import Tests.Meta.Visualize
public import Tests.Scalar.ComplexRepr
public import Tests.Util
public import Tests.Sparse.IndexArray
public import Tests.Sparse.DispatchCheck
public import Tests.Sparse.IndexArrayIR
public import Tests.Sparse.SparseVector
public import Tests.Sparse.SparseVectorIR
public import Tests.Sparse.GatherIR
public import Tests.Sparse.CooTensor
public import Tests.Sparse.CooTensorIR
public import Tests.Sparse.CsrMatrix
public import Tests.Sparse.CscMatrix
public import Tests.Sparse.SparseMatrixProduct
public import Tests.Sparse.CompressedIR
public import Tests.Sparse.SegmentLoop
public import Tests.Sparse.SparseMatrixProductIR
public import Tests.Sparse.SparseMatrixDiagonalIR
public import Tests.Sparse.SparseMatrixSymmetryIR
public import Tests.Sparse.SparseMatrixSubmatrix
public import Tests.Sparse.SparseMatrixSubmatrixIR
public import Tests.Sparse.SparseMatrixMathlib
public import Tests.Sparse.BlockMatrixProductIR
public import Tests.Sparse.BlockLayout
public import Tests.Sparse.BlockMatrixProduct
public import Tests.Sparse.UnsafeStorage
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
public import Tests.Sparse.Main

@[expose] public section

def main : IO Unit := do
  NumLean.Tests.Complex64Buffer.run
  NumLean.Tests.Complex64TensorAlgebraEval.run
  NumLean.Tests.Complex64NativeKernels.run
  NumLean.Tests.GemmBatchConj.run
  NumLean.Tests.BatchConjMatMul.run
  NumLean.Tests.RankZeroKernels.run
  NumLean.Tests.LayoutWalkKernels.run
  NumLean.Tests.SliceRangeOps.run
  NumLean.Tests.CopySliceContiguous.run
  NumLean.Tests.Float64TensorAlgebraEval.run
  NumLean.Tests.MatMulNoFill.run
  NumLean.Tests.ViewMatMul.run
  NumLean.Tests.Axpy.run
  NumLean.Tests.IntegerTensors.run
  NumLean.Tests.Complex32Tensor.run
  NumLean.Tests.RealOnComplexEval.run
  NumLean.Tests.FloatLiterals.run
  NumLean.Tests.InverseTrig.run
  NumLean.Tests.RealFunctions.run
  NumLean.Tests.ComplexFunctions.run
  NumLean.Tests.ComplexPow.run
  NumLean.Tests.MachinePrec.run
  NumLean.Tests.ScalarRoundingEval.run
  NumLean.Tests.Lookup.run
  NumLean.Tests.Bucket.run
  NumLean.Tests.BucketScatter.run
  NumLean.Tests.Buffer.run
  NumLean.Tests.Sparse.run
  IO.println "tests done!"
