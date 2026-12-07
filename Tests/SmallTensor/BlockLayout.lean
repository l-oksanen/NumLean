/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of the layout of a tensor of small matrices: the entry `(a, b)` of block `i` is the
flat scalar at `toFin i * (m * n) + a * n + b`. -/

namespace NumLean.Tests.BlockLayout

variable {nnz : Nat} (t : Tensor (SmallTensor Float64 h(3, 3)) (Fin nnz)) (i : Fin nnz) (a b : Nat)

example (ha : a < 3) (hb : b < 3) :
    t[i][a, b] = t.flat[(toFin i).1 * (3 * 3) + a * 3 + b]'(SmallTensor.Lemmas.blockIndex_lt (toFin i).2 ha hb) :=
  SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat t i a b ha hb

example : ArrayType.size t.flat.data = nnz * (3 * 3) := SmallTensor.Lemmas.size_flat_blocks t

-- a non-square block
example (u : Tensor (SmallTensor Float64 h(2, 3)) (Fin nnz)) (ha : a < 2) (hb : b < 3) :
    u[i][a, b] = u.flat[(toFin i).1 * (2 * 3) + a * 3 + b]'(SmallTensor.Lemmas.blockIndex_lt (toFin i).2 ha hb) :=
  SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat u i a b ha hb

end NumLean.Tests.BlockLayout
