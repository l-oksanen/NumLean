module

public import NumLean.Kernel.Lib.Internal.Blas

/-!
# Vector and matrix kernels with one work item per entry: what they compute

The theorems about the kernels of `Lib/Blas.lean`, in the namespace `Blas.Lemmas`. They are proved in
`Lib/Internal/Blas.lean`; each says what the work item `gid` of a kernel computes (`ElemKernel.evalAt`), in every
model:

* `vecMat_evalAt`: the work item `j` of `vecMat` computes the fold of the `K` terms `x[k] * A[k, j]` in the order
  of `k`, from `0` (`accSum`);
* `outerK_evalAt`: the work item at the position `gid` of the grid computes `u[row] * v[column]`;
* `axpyK_evalAt`: `a * x[i] + y[i]`;
* `addK_evalAt`, `subK_evalAt`, `negK_evalAt`, `scalK_evalAt`: `x[i] + y[i]`, `x[i] - y[i]`, `-x[i]`, `a * x[i]`.

With `ElemKernel.Lemmas.getElem_run` (`Run/ElemKernelLemmas.lean`) they give the entries of a launch.
-/

@[expose] public section

namespace NumLean.KernelLang

end NumLean.KernelLang
