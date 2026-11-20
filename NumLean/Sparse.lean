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
public import NumLean.Sparse.Internal.BlockProduct.Expand
public import NumLean.Sparse.Internal.BlockProduct.Expand
public import NumLean.Sparse.Internal.BlockProduct.RowKernels
public import NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec
public import NumLean.Sparse.Internal.BlockProduct.RowDispatch
public import NumLean.Sparse.Internal.BlockProduct.ScatterDispatch
public import NumLean.Sparse.Internal.BlockProduct.ScatterKernels
public import NumLean.Sparse.Internal.BlockProduct.ScatterKernelsSpec
public import NumLean.Sparse.Internal.BlockProduct.FoldLaws
public import NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec
public import NumLean.Sparse.Internal.Compressed.Dispatch
public import NumLean.Sparse.Internal.Compressed.Formula
public import NumLean.Sparse.Internal.Compressed.Kernels
public import NumLean.Sparse.Internal.Compressed.KernelsSpec
public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.Internal.Compressed.Segment
public import NumLean.Sparse.Internal.CooTensor.CompressDispatch
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.Internal.CooTensor.Kernels
public import NumLean.Sparse.Internal.CooTensor.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.ToDenseDispatch
public import NumLean.Sparse.Internal.CooTensor.ToDenseFormula
public import NumLean.Sparse.Internal.CscMatrix.Dispatch
public import NumLean.Sparse.Internal.CsrMatrix.Linear
public import NumLean.Sparse.Internal.Diagonal.Dispatch
public import NumLean.Sparse.Internal.Diagonal.Kernels
public import NumLean.Sparse.Internal.Diagonal.KernelsSpec
public import NumLean.Sparse.Internal.Product.RowKernels
public import NumLean.Sparse.Internal.Product.RowKernelsSpec
public import NumLean.Sparse.Internal.Product.MatrixDispatch
public import NumLean.Sparse.Internal.Product.MatrixKernels
public import NumLean.Sparse.Internal.Product.MatrixKernelsSpec
public import NumLean.Sparse.Internal.Product.RowDispatch
public import NumLean.Sparse.Internal.Product.ScatterDispatch
public import NumLean.Sparse.Internal.Product.ScatterKernels
public import NumLean.Sparse.Internal.Product.ScatterKernelsSpec
public import NumLean.Sparse.Internal.Product.FoldLaws
public import NumLean.Sparse.Internal.Submatrix.Assembly
public import NumLean.Sparse.Internal.Submatrix.Dispatch
public import NumLean.Sparse.Internal.Submatrix.Formula
public import NumLean.Sparse.Internal.Submatrix.Kernels
public import NumLean.Sparse.Internal.Submatrix.KernelsSpec
public import NumLean.Sparse.Internal.Submatrix.Rank
public import NumLean.Sparse.Internal.Submatrix.Segments
public import NumLean.Sparse.Internal.Symmetry.Dispatch
public import NumLean.Sparse.Internal.Symmetry.Kernels
public import NumLean.Sparse.Internal.Symmetry.KernelsSpec
public import NumLean.Sparse.Internal.Symmetry.FoldLaws
public import NumLean.Sparse.Internal.SparseVector.AxpyDispatch
public import NumLean.Sparse.Internal.SparseVector.Dot
public import NumLean.Sparse.Internal.SparseVector.Get
public import NumLean.Sparse.Internal.SparseVector.GetEntry
public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.Sparse.Internal.SparseVector.MergeDispatch
public import NumLean.Sparse.Internal.SparseVector.MergeFormula
public import NumLean.Sparse.Internal.SparseVector.MergeKernels
public import NumLean.Sparse.Internal.SparseVector.MergeKernelsSpec
public import NumLean.Sparse.Internal.SparseVector.OfDenseDispatch
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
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
formula and attach the kernel by `@[csimp]` to its `…Impl`. `Internal/` has a folder for each file or family (`Product/`,
`BlockProduct/`, `Diagonal/`, `Submatrix/`, `Symmetry/`, `SparseVector/`, `CooTensor/`, `Compressed/`, `CsrMatrix/`,
`CscMatrix/`), whose files are named by role: `Kernels` (the loops), `KernelsSpec` (what they compute), `Dispatch` (the
dispatch on the index storage and the equation), `Formula` (the logical definition, if not in tier 1), with the family as a
prefix where a folder has several (`RowKernels`, `ScatterDispatch`, `MergeFormula`).

Shared pieces live in other topics: `Storage/IndexArray.lean` and `Storage/IndexInteger.lean` (the index
arrays and their entry class), `Tensor/Compressed.lean` (the layout of CSR and CSC), `Tensor/RadixSort.lean` (the stable
sort, whose permutation is a `LookupMap`), `Tensor/Lookup.lean` (the index tables `LookupMap m n` on an `IndexArray`, and
their composition `LookupMap.comp`, a kernel), the gather through a `LookupMap` (`Tensor.gather`, `Tensor/Indirect.lean`;
the kernels without a `TensorType` in their signatures call its dispatch `Tensor.Internal.gatherBlocks` or
`gatherTensor`, `Tensor/Internal/Gather/`) and `Storage/Scatter.lean` (the scatter of blocks). The compression of a
`CooTensor` reads the sort permutation from the store of its table, at the width of that store
(`Internal/CooTensor/KernelsSpec.lean`, `compressKernel`).
-/
