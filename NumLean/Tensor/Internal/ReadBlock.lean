/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas

/-!
# Reading a block of a flat storage

`readBlock ks off h` is the sub-tensor stored at the components `off, …, off + nI * nX - 1` of the
storage `ks`; `readBlockImpl` is its run-time body (an `@[implemented_by]` pair, kept together).
Used by the `get` of the `HasFlatRepr` instance of `Tensor` (`NumLean/Tensor/HasFlatRepr.lean`).
-/

@[expose] public section

namespace NumLean

namespace Tensor

open NumLean.Tensor.Lemmas

variable {X : Type u} {I : Type v}
    {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    [IndexType I nI]

/-- Run-time body of `readBlock`: one `ArrayType.ofFnBlocks` on uninitialised memory with a single
block, whose value is the `USize` offset (computed once); each component is an `ArrayType.uget` at
the offset plus `k`, with no `Nat` arithmetic per element. The block lies in range by the
hypothesis of `readBlock`, and arrays have fewer than `USize.size` elements.
The size of the result, `nI * nX`, is the number of components `ofFnBlocks` writes (`size_data` by
`lcProof`). -/
@[inline] unsafe def readBlockImpl (ks : Ks) (off : Nat) (_h : off + nI * nX ≤ ArrayType.size ks) :
    Tensor X I :=
  { data := ArrayType.ofFnBlocks 1 (nI * nX) (fun _ => off.toUSize)
      (fun base k => ArrayType.uget ks (base + k.val.toUSize) lcProof)
    size_data := lcProof }

/-- The sub-tensor stored at the components `off, …, off + nI * nX - 1` of `ks`. Run time:
`readBlockImpl`. -/
@[implemented_by readBlockImpl]
def readBlock (ks : Ks) (off : Nat) (h : off + nI * nX ≤ ArrayType.size ks) : Tensor X I :=
  { data := ArrayType.ofFn (nI * nX) fun k => ArrayType.get ks (off + k.1) (by omega)
    size_data := by simp }

end Tensor

end NumLean
