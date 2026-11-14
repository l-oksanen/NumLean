module

public import Tests.AdjointSpace
public import Tests.AlgebraDeriving
public import Tests.Audit
public import Tests.ArrayType
public import Tests.Axpy
public import Tests.BatteriesCompat
public import Tests.Bucket
public import Tests.ByteRepr
public import Tests.BucketScatter
public import Tests.Buffer
public import Tests.SmallTensorBasic
public import Tests.SmallTensorConvert
public import Tests.CodegenCheck
public import Tests.SmallTensorCross
public import Tests.SmallTensorDet
public import Tests.SmallTensorFamily
public import Tests.SmallTensorFlatRepr
public import Tests.SmallTensorLinAlg
public import Tests.SmallTensorLinAlgExit
public import Tests.SmallTensorElementwise
public import Tests.SmallTensorEquiv
public import Tests.SmallTensorExact
public import Tests.SmallTensorNotation
public import Tests.SmallTensorExit
public import Tests.SmallTensorOps
public import Tests.SmallTensorPerm
public import Tests.SmallTensorPacked
public import Tests.SmallTensorReal
public import Tests.SmallTensorAxioms
public import Tests.SmallTensorFmmMigration
public import Tests.SmallTensorSet
public import Tests.SmallTensorSimpNF
public import Tests.SmallTensorSum
public import Tests.ComplexFunctions
public import Tests.ComplexKernelExpr
public import Tests.ComplexTensorKernelCoherence
public import Tests.ComplexTensorKernelIR
public import Tests.ComplexTensorMapEval
public import Tests.ComplexTensorMap
public import Tests.ComplexTensorKernelLayouts
public import Tests.Complex64Buffer
public import Tests.Complex32Tensor
public import Tests.ComplexPow
public import Tests.Complex64TensorAlgebraEval
public import Tests.Complex64NativeKernels
public import Tests.GemmBatchConj
public import Tests.BatchConjMatMul
public import Tests.CopySliceContiguous
public import Tests.CodyWaite
public import Tests.ElementwiseOrderPreorder
public import Tests.AdaptiveFloat
public import Tests.AdaptiveFloatDet
public import Tests.AdaptiveFloatIR
public import Tests.DoubleDouble
public import Tests.ExactFloor
public import Tests.ExactnessAxioms
public import Tests.TensorEquivAxioms
public import Tests.Fma
public import Tests.IEEEErrorFree
public import Tests.IEEEExact
public import Tests.Float32BufferEval
public import Tests.Float64TensorAlgebraEval
public import Tests.Float64TensorAlgebraFailures
public import Tests.FastLiterals
public import Tests.FloatLiterals
public import Tests.FlatLength
public import Tests.LayoutCast
public import Tests.FloatTensor
public import Tests.FoldEmbedding
public import Tests.FoldFin
public import Tests.ForAllNotation
public import Tests.Gather
public import Tests.HTupleCoercions
public import Tests.HTupleGetElemTactic
public import Tests.HTupleProfileRefines
public import Tests.HTupleRangeIterators
public import Tests.CopyInto
public import Tests.HasFlatReprDeriving
public import Tests.HasFlatReprOfFlatFn
public import Tests.HierarchyGraph
public import Tests.InstanceSearchBoundary
public import Tests.IntegerTensors
public import Tests.OrderInstances
public import Tests.NDArray
public import Tests.NestedTensorElaboration
public import Tests.InverseTrig
public import Tests.KernelCompileImport
public import Tests.KernelExpr
public import Tests.LawfulRNorm
public import Tests.LayoutWalkKernels
public import Tests.SliceRangeOps
public import Tests.ScalarOf
public import Tests.LogSumExp
public import Tests.LinearInterp
public import Tests.Lookup
public import Tests.MachinePrec
public import Tests.MatrixRounding
public import Tests.RankZeroKernels
public import Tests.RankZeroTensor
public import Tests.RealFunctions
public import Tests.RealModel
public import Tests.ComplexModel
public import Tests.ComplexModelDiamonds
public import Tests.Ragged
public import Tests.BridgeRoundTrip
public import Tests.RNormBridge
public import Tests.AxpyCompiler
public import Tests.ScalarCompareCompiler
public import Tests.ScalarRoundingEval
public import Tests.TBounds
public import Tests.ToReal
public import Tests.TensorKernelBuffer
public import Tests.TensorAlgebraLemmas
public import Tests.TensorKernelCoherence
public import Tests.TensorKernelIR
public import Tests.TensorKernelLayouts
public import Tests.TensorMap
public import Tests.TensorMapEval
public import Tests.TensorMapImport
public import Tests.TensorNormedInstances
public import Tests.TensorNotation
public import Tests.TensorSliceFallback
public import Tests.TensorAccess
public import Tests.TensorOuterTranspose
public import Tests.TensorReductions
public import Tests.TensorReshape
public import Tests.TupleOrderNotation
public import Tests.TypeclassPerformance
public import Tests.HTupleRangeRank3
public import Tests.RealOnComplexEval
public import Tests.ComplexOf
public import Tests.Rounding
public import Tests.TensorRounding
public import Tests.VectorSpaceDiamonds
public import Tests.MatMulNoFill
public import Tests.ViewMatMul
public import Tests.ViewEntries
public import Tests.Visualize
public import Tests.ComplexRepr
public import Tests.Util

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
  IO.println "tests done!"
