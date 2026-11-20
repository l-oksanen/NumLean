module

public import NumLean.Sparse.Bridge.Matrix
public import NumLean.Sparse.Bridge.PosDef
public import NumLean.Sparse.Compressed
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.CooTensor
public import NumLean.Sparse.CooTensorLemmas
public import NumLean.Sparse.CscMatrix
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Sparse.CsrMatrix
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.Internal.BlockMatrixProduct.Expand
public import NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Kernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.KernelsSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernelsSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.Spec
public import NumLean.Sparse.Internal.BlockMatrixProduct.StepSpec
public import NumLean.Sparse.Internal.Compressed.CompressByInner
public import NumLean.Sparse.Internal.Compressed.CompressByInnerFormula
public import NumLean.Sparse.Internal.Compressed.CompressByInnerSpec
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.Compressed.Segment
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.Internal.CooTensor.CompressDispatch
public import NumLean.Sparse.Internal.CooTensor.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.ToDenseFormula
public import NumLean.Sparse.Internal.CooTensor.ToDenseDispatch
public import NumLean.Sparse.Internal.CscMatrix.ToDense
public import NumLean.Sparse.Internal.CsrMatrix.Construct
public import NumLean.Sparse.Internal.CsrMatrix.ToDense
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.Kernel
public import NumLean.Sparse.Internal.SparseMatrixDiagonal.KernelSpec
public import NumLean.Sparse.Internal.SparseMatrixProduct.Kernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernelsSpec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernelsSpec
public import NumLean.Sparse.Internal.SparseMatrixProduct.Spec
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Assembly
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Formula
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Kernel
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.KernelSpec
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Rank
public import NumLean.Sparse.Internal.SparseMatrixSubmatrix.Segments
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Dispatch
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Kernels
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.KernelsSpec
public import NumLean.Sparse.Internal.SparseMatrixSymmetry.Spec
public import NumLean.Sparse.Internal.SparseVector.MergeFormula
public import NumLean.Sparse.Internal.SparseVector.AxpyDispatch
public import NumLean.Sparse.Internal.SparseVector.Dot
public import NumLean.Sparse.Internal.SparseVector.Get
public import NumLean.Sparse.Internal.SparseVector.GetEntry
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.MergeKernels
public import NumLean.Sparse.Internal.SparseVector.MergeDispatch
public import NumLean.Sparse.Internal.SparseVector.MergeKernelsSpec
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
public import NumLean.Sparse.Internal.SparseVector.OfDenseDispatch
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.Sparse.Internal.SparseVector.Sorted
public import NumLean.Sparse.Internal.SparseVector.ToDenseDispatch
public import NumLean.Sparse.LinAlg
public import NumLean.Sparse.LinAlgLemmas
public import NumLean.Sparse.Operations
public import NumLean.Sparse.OperationsLemmas
public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Sparse.SparseVectorLemmas

/-!
# Sparse: sparse vectors, tensors and matrices

Sparse formats over packed storage, each with a `toDense` into the corresponding `Tensor` that is its
specification.

* `SparseVector/Pattern.lean`, `SparseVector.lean`: the positions of the stored entries of a sparse vector, and
  `SparseVector X I`.
* `CooTensor.lean`: `CooTensor X I`, a list of entries (index, value), duplicates allowed.
* `Compressed.lean`: the compressed layout read as sparse vectors (`toLinear`, `ofLinear`, `segment`, `compressByInner`).
* `CsrMatrix.lean`, `CscMatrix.lean`: matrices in compressed sparse row and column layout.
* `Operations.lean`: operations on sparse matrices: the conversions between CSR and CSC (`transpose`, `toCsc`,
  `toCsr`), the diagonal, the submatrix by selections of rows and columns, and symmetry of a square matrix.
* `LinAlg.lean`: products of a sparse matrix with a dense tensor, with scalar entries and with small-tensor blocks.
* `Bridge/Matrix.lean`, `Bridge/PosDef.lean`: a sparse matrix as a Mathlib matrix.

Each file `X.lean` has its theorems in `XLemmas.lean` (namespace `<Type>.Lemmas`); the API files keep the definition as a
formula and attach the kernel by `@[csimp]` to its `…Impl`. `Internal/` has the kernels behind the operations, their dispatch on
the index storage and their specifications.

Shared pieces live in other topics: `Storage/IndexArray.lean` and `Storage/IndexInteger.lean` (the index
arrays and their entry class), `Tensor/Compressed.lean` (the layout of CSR and CSC), `Tensor/RadixSort.lean`,
`Tensor/Indirect.lean` (`Tensor.gatherAt`) and `Storage/Scatter.lean` (the scatter of blocks).
-/
