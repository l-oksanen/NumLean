/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.KernelsSpec
public import NumLean.Storage.Internal.IndexArray.WithStorage

/-!
# `CompressedLayout.compressByInner`: the dispatch

A layout with `a` segments over inner indices below `b` (the rows of a CSR matrix over its columns) has the same
entries as a layout with `b` segments over inner indices below `a` (the columns over the rows): the conversion
between CSR and CSC. `CompressedLayout.compressByInner` (`Sparse/Compressed.lean`) is the formula
(`Internal.compressByInnerFormula`, `Formula.lean`: the inner-major positions `outer + a * inner` of the stored
entries in increasing order, read as a linear pattern of the result, with the stored values moved and never added,
so the entries are equal for every `X`, `Lemmas.get_compressByInner`), and compiled code runs
`compressByInnerImpl`, which is `Internal.compressByInner` (`Lemmas.compressByInner_eq_compressByInnerImpl`,
`@[csimp]`). Its code is the template of `Storage/Internal/IndexArray/WithStorage.lean`: `Internal.compressByInner`
is one `withStorage` on the inner indices whose function is one call of `Internal.compressByInnerArray`, which runs
`Internal.compressByInnerKernel` (`Kernels.lean`, its law in `KernelsSpec.lean`) on their store and falls back to the
formula where it gives `none`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal IndexInteger IndexArray.Internal Tensor
open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι]

/-- The conversion on the store `s` of the inner indices of `L`; the formula where the kernel gives
`none`. -/
@[specialize] def Internal.compressByInnerArray [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices.table) : CompressedLayout X b a :=
  match Internal.compressByInnerKernel L s hs hn hx with
  | some r => r
  | none => Internal.compressByInnerFormula L

/-- On the store of the inner indices, `compressByInnerArray` is the formula. -/
theorem Internal.compressByInnerArray_eq [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices.table) :
    Internal.compressByInnerArray L s hs hn hx = Internal.compressByInnerFormula L := by
  unfold Internal.compressByInnerArray
  split
  · rename_i r hr
    exact Internal.compressByInnerKernel_eq L s hs hn hx hr
  · rfl

/-- The conversion: the size rule and one match on the storage of the inner indices of `L`, whose branch
runs `compressByInnerArray`. The function passed to `withStorage` is one call. `compressByInner` is this
definition. -/
@[inline] def Internal.compressByInner [Zero X] (L : CompressedLayout X a b) : CompressedLayout X b a :=
  withStorage L.pattern.indices.table (fun _ => Internal.compressByInnerFormula L)
    (fun s hs hn hx => Internal.compressByInnerArray L s hs hn hx)
    (fun s hs hn hx => Internal.compressByInnerArray_eq L s hs hn hx)

/-- `Internal.compressByInner` is its formula. -/
theorem Internal.compressByInner_eq [Zero X] (L : CompressedLayout X a b) :
    Internal.compressByInner L = Internal.compressByInnerFormula L :=
  withStorage_eq _ _ _ _

end CompressedLayout

end NumLean
