/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-! `Tensor.transposeBlocks` (`NumLean/Tensor/Operations.lean`): the transpose of a matrix whose entries
have a flat representation, one `Tensor.ofFn`. Entry `(j, i)` is entry `(i, j)`, the blocks moved
whole, not transposed inside (`Tensor.Lemmas.getElem_transposeBlocks`).

* at `SmallTensor Float64 h(2)` over `Fin 2 × Fin 3`, the components of the transpose are those of the
  matrix, block by block, bit for bit;
* at a scalar `Float64` entry it is bit-equal to `Tensor.transpose`, for a plain and for a nested
  index type, with a `-0` and a `NaN` entry;
* the entry law and the scalar equivalence hold as theorems at `ℝ` and at `SmallTensor`. -/

@[expose] public section

namespace NumLean.Tests.TransposeBlocks

open NumLean

/-- A matrix of small vectors, entry `(i, j)` being `[10 i + j, 0.5 - j]`. -/
def blocks : Tensor (SmallTensor Float64 h(2)) (Fin 2 × Fin 3) :=
  Tensor.ofFn fun ij => (⊞ k => if k.val = 0 then 10.0 * ij.1.val.toFloat + ij.2.val.toFloat else 0.5 - ij.2.val.toFloat : SmallTensor Float64 h(2))

/-- The transpose entry by entry, read through the components of the blocks. -/
def blocksRef : Tensor (SmallTensor Float64 h(2)) (Fin 3 × Fin 2) :=
  Tensor.ofFn fun ji => (⊞ k => if k.val = 0 then 10.0 * ji.2.val.toFloat + ji.1.val.toFloat else 0.5 - ji.1.val.toFloat : SmallTensor Float64 h(2))

/-- All the components of a tensor of small vectors, as the bits of the floats. -/
def componentBits {I : Type} {nI : Nat} [IndexType I nI]
    (A : Tensor (SmallTensor Float64 h(2)) I) : List UInt64 :=
  (List.finRange nI).flatMap fun k =>
    let b := A[(IndexType.fromFin k : I)]
    [(b[(0 : Fin 2)]).toBits, (b[(1 : Fin 2)]).toBits]

#guard componentBits blocks.transposeBlocks == componentBits blocksRef

-- The block `(j, i)` of the transpose is the block `(i, j)`, not transposed inside.
#guard (blocks.transposeBlocks[(2 : Fin 3), (1 : Fin 2)])[(0 : Fin 2)] == 12.0
#guard (blocks.transposeBlocks[(2 : Fin 3), (1 : Fin 2)])[(1 : Fin 2)] == -1.5
#guard (blocks.transposeBlocks[(0 : Fin 3), (1 : Fin 2)])[(0 : Fin 2)] == 10.0
#guard (blocks.transposeBlocks[(0 : Fin 3), (1 : Fin 2)])[(1 : Fin 2)] == 0.5

-- Transposing twice is the identity on the components.
#guard componentBits blocks.transposeBlocks.transposeBlocks == componentBits blocks

/-! ### The scalar case -/

def a34 : Float64^[3, 4] := Tensor.ofFn fun ij => 0.1 + ij.1.val * 1.25 - ij.2.val * 0.7 + 1e-17

#guard a34.transposeBlocks.toVector.toArray.map Float.toBits ==
  a34.transpose.toVector.toArray.map Float.toBits

/-- A nested row index type, with a `-0` and a `NaN` entry. -/
def ap : Tensor Float64 ((Fin 2 × Fin 3) × Fin 4) :=
  Tensor.ofFn fun ij =>
    if ij.1 = (1, 2) ∧ ij.2 = 3 then -0.0
    else if ij.1 = (0, 1) ∧ ij.2 = 2 then 0.0 / 0.0
    else 0.5 + ij.1.1.val * 1.25 - ij.1.2.val * 0.7 + ij.2.val * 3.1

#guard ap.transposeBlocks.toVector.toArray.map Float.toBits ==
  ap.transpose.toVector.toArray.map Float.toBits

/-! ### The laws -/

example (A : Tensor (SmallTensor ℝ h(2)) (Fin 2 × Fin 3)) (i : Fin 2) (j : Fin 3) :
    A.transposeBlocks[j, i] = A[i, j] :=
  Tensor.Lemmas.getElem_transposeBlocks A i j

example (A : ℝ^[3, 4]) : A.transposeBlocks = A.transpose :=
  Tensor.Lemmas.transposeBlocks_eq_transpose A

example (A : Tensor Float64 ((Fin 2 × Fin 3) × Fin 4)) : A.transposeBlocks = A.transpose :=
  Tensor.Lemmas.transposeBlocks_eq_transpose A

end NumLean.Tests.TransposeBlocks
