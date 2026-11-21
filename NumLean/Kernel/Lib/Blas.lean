module

public import NumLean.Kernel.Notation.Kernel

/-!
# Vector and matrix kernels with one work item per entry of the result

* `vecMat`: `y = x A` for a vector `x` of `K` and a `K x J` matrix `A` (row-major, flat); the work item `j`
  computes the terms `x[k] * A[k, j]` added in the order of `k`, from `0`.
* `outerK`: the outer product, launched over the grid `I x J`: the work item `(i, j)` computes `u[i] * v[j]`.
* `axpyK`: `a x + y`, entry by entry; `addK`, `subK`, `negK`, `scalK`: the operations of the module.

What each computes, in every model: the theorems `Blas.Lemmas.…_evalAt`, listed in `Lib/BlasLemmas.lean` and
proved in `Lib/Internal/Blas.lean`. A launch is `ElemKernel.run` (`Run/ElemKernel.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The vector-matrix product: the work item `gid` is the column; `K` and `J` are the extents of `A`. -/
def vecMat : ElemKernel .real := kernel% (K J : int) [x, A] =>
  let mut acc : real := 0
  for k in [0:K] do
    acc := acc + x[k] * A[k * J + gid]
  return acc

/-- The outer product `u vᵀ`, launched over the grid of its entries. -/
def outerK : ElemKernel .real := kernel% [u, v] @[i < _I, j < _J] =>
  return u[i] * v[j]

/-- `a x + y`. -/
def axpyK : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid]

/-- `x + y`. -/
def addK : ElemKernel .real := kernel% [x, y] => return x[gid] + y[gid]

/-- `x - y`. -/
def subK : ElemKernel .real := kernel% [x, y] => return x[gid] - y[gid]

/-- `-x`. -/
def negK : ElemKernel .real := kernel% [x] => return -x[gid]

/-- `a x`. -/
def scalK : ElemKernel .real := kernel% (a : real) [x] => return a * x[gid]

end NumLean.KernelLang
