/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.Scatter

/-!
# `ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks`: scatter of blocks through an index table

* `ArrayType.scatterBlocks src m width map … dst` is `dst` with the `m` blocks of `width` elements of `src`
  written, in place, at the block positions that the index table `map` (`m` entries of any `IndexInteger` store)
  holds: block `k` of `src` goes to the elements `map[k] * width + j`, `j < width`, of `dst`, for `k = 0, 1, …` in
  this order, so a position that the table hits twice holds the last block written.
* `ArrayType.scatterAddBlocks a src …` adds instead: it writes `a * src[k * width + j] + dst[map[k] * width + j]`,
  componentwise with `K`'s `*` and `+` and the accumulator on the right of the sum, so a repeated position
  accumulates in table order.
* `ArrayType.ScatterFit m width dstSize`: the sizes that the loop forms as `USize`s fit; it is decided.

The accesses are unchecked, with `ArrayType.uget` and `ArrayType.uset` at `USize` offsets. What makes them exact is
a hypothesis, not a test inside the loop: the table entries address blocks inside `dst` (`hmap`) and the sizes fit
(`hfit`), so a caller makes the size test once, before the loop, and runs its formula where it fails.

They are `@[inline]` definitions, not class fields: there is no `implemented_by` and no instance. They need the
store of `Storage/IndexInteger.lean`, so they cannot be in `Interface/ArrayType.lean`, which the storages import.
Their laws (`size_scatterBlocks`, `get_scatterBlocks`, `get_scatterAddBlocks`, `get_scatterBlocks_of_injective`,
`get_scatterBlocks_of_forall_ne`, …) are in `Storage/ScatterLemmas.lean`, in the namespace `ArrayType`; the loops
(`writeBlock`, `addBlock`, `addElem`, `blocksLoop`, `pushBlock`) and their laws are in `Storage/Internal/Scatter.lean`.

**One loop.** Every scatter of the library runs `ArrayType.Internal.blocksLoop`: `scatterBlocks` and
`scatterAddBlocks` (with the block operations `writeBlock` and `addBlock`), and so the scatters of `SparseVector`
(`SparseVector.toDense`, `axpy`, `SparseMatrix.toDense`); and the scatter-add of whole elements, with the element
operation `addElem` (`X`'s `+`, the accumulator on the left): `Tensor.scatterAdd` (`Tensor/Internal/ScatterAdd/`) and,
through its kernel at `dst := replicate 0`, `CooTensor.toDense` and `CooTensor.compress`.
-/

@[expose] public section

namespace NumLean

universe u v

namespace ArrayType

/-- The sizes that the scatter loop forms as `USize`s fit: the width, the destination, the table's blocks of
`src` (`m * width`) and the number of blocks. -/
def ScatterFit (m width dstSize : Nat) : Prop :=
  width < USize.size ∧ dstSize < USize.size ∧ m * width < USize.size ∧ m < USize.size

instance (m width dstSize : Nat) : Decidable (ScatterFit m width dstSize) := by
  unfold ScatterFit; infer_instance

open IndexInteger

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]

/-- `dst` with the blocks of `src` written at the block positions of the table `map`, in place: block `k` of
`src` (`src[k * width + j]`, `j < width`) is written at `dst[map[k] * width + j]`, for `k = 0, 1, …` in order.
The table `map` has `m` entries, each addressing a block inside `dst` (`hmap`), and the sizes fit (`hfit`). A
position that the table hits twice holds the last block written. -/
@[inline] def scatterBlocks (src : Ks) (m width : Nat) (map : Store ι) (hmap_size : IndexInteger.size map = m)
    (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
    (hfit : ScatterFit m width (ArrayType.size dst)) : Ks :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.writeBlock vals src dst w) 0 dst rfl).1

/-- `dst` with `a` times the blocks of `src` added at the block positions of the table `map`, in place: for
`k = 0, 1, …` in order, `dst[map[k] * width + j] := a * src[k * width + j] + dst[map[k] * width + j]` for
`j < width`. A position that the table hits twice accumulates in table order. -/
@[inline] def scatterAddBlocks [Mul K] [Add K] (a : K) (src : Ks) (m width : Nat) (map : Store ι)
    (hmap_size : IndexInteger.size map = m) (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ (k : USize) (hk : k.toNat < IndexInteger.size map), IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤ ArrayType.size dst)
    (hfit : ScatterFit m width (ArrayType.size dst)) : Ks :=
  (Internal.blocksLoop map src width m (ArrayType.size dst) hmap_size hsrc hmap hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2 (fun vals src dst w _ => Internal.addBlock a vals src dst w) 0 dst rfl).1

end ArrayType

end NumLean
