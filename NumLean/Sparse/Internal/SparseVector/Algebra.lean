module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor

/-!
# `SparseVector`: the entries that the pattern-preserving operations fix

The positions that are not stored hold `0`, so an operation on the values gives the operation on the
dense vector only if it fixes `0`: `a • 0 = 0`, `-0 = 0`, `0 + 0 = 0`. They hold for any `X` with the
laws of its flat representation, through the tensor on a one-point index type, where the operations
act on the flat data.
-/

@[expose] public section

namespace NumLean

universe u

namespace SparseVector.Internal

end SparseVector.Internal

end NumLean
