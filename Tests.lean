module

public import Tests.AdjointSpace
public import Tests.AlgebraDeriving
public import Tests.Axpy
public import Tests.BTupleFold
public import Tests.Bucket
public import Tests.ByteRepr
public import Tests.BucketScatter
public import Tests.Buffer
public import Tests.CCompiler
public import Tests.CCompilerIRSemantics
public import Tests.ComplexFunctions
public import Tests.Complex64Vector
public import Tests.Complex64TensorAlgebraEval
public import Tests.Complex64NativeKernels
public import Tests.DyadicInterval
public import Tests.ExternIn
public import Tests.Float32ArrayEval
public import Tests.Float64TensorAlgebraEval
public import Tests.Float64TensorAlgebraFailures
public import Tests.FloatLiterals
public import Tests.FloatTensor
public import Tests.FoldEmbedding
public import Tests.FoldFin
public import Tests.ForAllNotation
public import Tests.Gather
public import Tests.GaussianPivotEval
public import Tests.HTupleCoercions
public import Tests.HTupleGetElemTactic
public import Tests.HTupleProfileRefines
public import Tests.HTupleRangeIterators
public import Tests.HVector
public import Tests.HasFlatReprDeriving
public import Tests.HierarchyGraph
public import Tests.InstanceSearchBoundary
public import Tests.OrderInstances
public import Tests.NDArray
public import Tests.NestedTensorElaboration
public import Tests.InverseTrig
public import Tests.Lookup
public import Tests.MachinePrec
public import Tests.RankZeroKernels
public import Tests.RankZeroTensor
public import Tests.RealFunctions
public import Tests.RealModel
public import Tests.Ragged
public import Tests.RNormBridge
public import Tests.ScalarArrays
public import Tests.ScalarCompareCompiler
public import Tests.ScalarRoundingEval
public import Tests.TBounds
public import Tests.TensorNormedInstances
public import Tests.TensorNotation
public import Tests.TupleOrderNotation
public import Tests.TypeclassPerformance
public import Tests.VectorRangeIterators
public import Tests.RealOnComplexEval
public import Tests.VectorSpaceDiamonds
public import Tests.Visualize

@[expose] public section

def main : IO Unit := do
  NumLean.Tests.Complex64Vector.run
  NumLean.Tests.Complex64TensorAlgebraEval.run
  NumLean.Tests.Complex64NativeKernels.run
  NumLean.Tests.RankZeroKernels.run
  NumLean.Tests.Float64TensorAlgebraEval.run
  NumLean.Tests.Axpy.run
  NumLean.Tests.RealOnComplexEval.run
  NumLean.Tests.FloatLiterals.run
  NumLean.Tests.InverseTrig.run
  NumLean.Tests.RealFunctions.run
  NumLean.Tests.ComplexFunctions.run
  NumLean.Tests.MachinePrec.run
  NumLean.Tests.ScalarRoundingEval.run
  NumLean.Tests.ScalarArrays.run
  NumLean.Tests.Lookup.run
  NumLean.Tests.Bucket.run
  NumLean.Tests.BucketScatter.run
  NumLean.Tests.Buffer.run
  IO.println "tests done!"
