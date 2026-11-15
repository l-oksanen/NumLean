module

public import Tests.AdjointSpace
public import Tests.AlgebraDeriving
public import Tests.Audit
public import Tests.ArrayType
public import Tests.Tensor.Axpy
public import Tests.BatteriesCompat
public import Tests.Tensor.Bucket
public import Tests.ByteRepr
public import Tests.Tensor.BucketScatter
public import Tests.Buffer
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
public import Tests.ComplexFunctions
public import Tests.Kernel.ComplexKernelExpr
public import Tests.ComplexTensorKernelCoherence
public import Tests.IR.ComplexTensorKernelIR
public import Tests.Tensor.ComplexTensorMapEval
public import Tests.Tensor.ComplexTensorMap
public import Tests.ComplexTensorKernelLayouts
public import Tests.Complex64Buffer
public import Tests.Tensor.Complex32Tensor
public import Tests.ComplexPow
public import Tests.Complex64TensorAlgebraEval
public import Tests.Complex64NativeKernels
public import Tests.GemmBatchConj
public import Tests.Tensor.BatchConjMatMul
public import Tests.CopySliceContiguous
public import Tests.CodyWaite
public import Tests.ElementwiseOrderPreorder
public import Tests.AdaptiveFloat
public import Tests.AdaptiveFloatDet
public import Tests.IR.AdaptiveFloatIR
public import Tests.DoubleDouble
public import Tests.ExactFloor
public import Tests.ExactnessAxioms
public import Tests.Tensor.TensorEquivAxioms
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
public import Tests.Tensor.FloatTensor
public import Tests.FoldEmbedding
public import Tests.FoldFin
public import Tests.ForAllNotation
public import Tests.Tensor.Gather
public import Tests.HTupleCoercions
public import Tests.HTupleGetElemTactic
public import Tests.HTupleProfileRefines
public import Tests.HTupleRangeIterators
public import Tests.CopyInto
public import Tests.HasFlatReprDeriving
public import Tests.HasFlatReprOfFlatFn
public import Tests.HierarchyGraph
public import Tests.InstanceSearchBoundary
public import Tests.Tensor.IntegerTensors
public import Tests.OrderInstances
public import Tests.Tensor.NDArray
public import Tests.Tensor.NestedTensorElaboration
public import Tests.InverseTrig
public import Tests.Kernel.KernelCompileImport
public import Tests.Kernel.KernelExpr
public import Tests.Tensor.LawfulRNorm
public import Tests.LayoutWalkKernels
public import Tests.SliceRangeOps
public import Tests.ScalarOf
public import Tests.LogSumExp
public import Tests.LinearInterp
public import Tests.Tensor.Lookup
public import Tests.MachinePrec
public import Tests.MatrixRounding
public import Tests.RankZeroKernels
public import Tests.Tensor.RankZeroTensor
public import Tests.RealFunctions
public import Tests.RealModel
public import Tests.ComplexModel
public import Tests.ComplexModelDiamonds
public import Tests.Tensor.Ragged
public import Tests.BridgeRoundTrip
public import Tests.RNormBridge
public import Tests.IR.AxpyCompiler
public import Tests.IR.ScalarCompareCompiler
public import Tests.ScalarRoundingEval
public import Tests.TBounds
public import Tests.ToReal
public import Tests.TensorKernelBuffer
public import Tests.Tensor.TensorAlgebraLemmas
public import Tests.TensorKernelCoherence
public import Tests.IR.TensorKernelIR
public import Tests.TensorKernelLayouts
public import Tests.Tensor.TensorMap
public import Tests.Tensor.TensorMapEval
public import Tests.Tensor.TensorMapImport
public import Tests.Tensor.TensorNormedInstances
public import Tests.Tensor.TensorNotation
public import Tests.Tensor.TensorSliceFallback
public import Tests.Tensor.TensorAccess
public import Tests.Tensor.TensorOuterTranspose
public import Tests.Tensor.TensorReductions
public import Tests.Tensor.TensorReshape
public import Tests.TupleOrderNotation
public import Tests.TypeclassPerformance
public import Tests.HTupleRangeRank3
public import Tests.RealOnComplexEval
public import Tests.ComplexOf
public import Tests.Rounding
public import Tests.TensorRounding
public import Tests.VectorSpaceDiamonds
public import Tests.Tensor.MatMulNoFill
public import Tests.Tensor.ViewMatMul
public import Tests.Tensor.ViewEntries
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
