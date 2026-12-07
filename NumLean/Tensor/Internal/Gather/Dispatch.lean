/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Internal.Gather.KernelsSpec

/-!
# `Tensor.Internal.gatherBlocks`: the dispatch of the gather kernel

`gatherBlocks src width hsrc map` is the storage of `m` blocks of `width` scalars whose block `k` is the block
`map.get k` of the source `src` (of `n * width` scalars): the gather of blocks through a lookup map. It needs only
`[ArrayType Ks K]`, so the host `ArrayType.copyGather` (`Interface/Host/Internal/TensorType.lean`) and kernels
with no `TensorType` in their signatures call it. Its meaning is the cold formula `gatherFormula` (one
`ArrayType.ofFnBlocks` with the block values `map.get k`), and its code is the template of
`Storage/Internal/IndexArray/WithStorage.lean` on one array:

* one `withStorage` on the storage of the table `map.table`, whose function is one call of `gatherArray`, at the
  entry type of the storage: `UInt32`, `UInt64` and `Nat` each run their copy of the one generic kernel
  `gatherKernel` (`Gather/Kernels.lean`);
* `gatherArray` runs the kernel and falls back to the formula where it gives `none` (a size or a product that
  does not fit a `USize`): `match gatherKernel … with | some d => d | none => gatherFormula …`. The bound of the
  entries that the kernel's reads need is `map.bounded` through the link of the store to `map.table`
  (`toNat_uget_lt_of_entry_lt`), a proof, nothing checked at run time. On the store of the table the `some`
  result is the formula (`gatherKernel_eq_some`, with the entries read through the link,
  `entry_eq_toNat_uget`), so `gatherArray_eq`, and by `withStorage_eq` `gatherBlocks_eq`.

No code here is trusted: no `implemented_by`, no `unsafe`, no `lcProof`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

variable {Ks : Type} {K : Type} [ArrayType Ks K] {m n : Nat}

/-- The meaning of `gatherBlocks`: block `k` of the result is the block `map.get k` of `src`, built with one
`ofFnBlocks`. The cold branch of the size rule and the fallback of the kernel. -/
@[noinline] def gatherFormula (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) : Ks :=
  ArrayType.ofFnBlocks m width map.get fun b j =>
    ArrayType.get src (b.1 * width + j.1) (by
      rw [hsrc]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right b.2 j.2)

variable {ι : Type} [IndexInteger ι]

/-- The gather kernel on the store `s` of `map.table` (linked by `hlx`; `hm`: its size fits a `USize`); the
formula where the kernel gives `none`. -/
@[specialize] def gatherArray (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) (s : Store ι) (hs : size s = m) (hm : m < USize.size)
    (hlx : Quot.mk _ (wrap s hs) = map.table) : Ks :=
  match gatherKernel s hs hm width src hsrc (toNat_uget_lt_of_entry_lt hlx map.bounded) with
  | some d => d
  | none => gatherFormula src width hsrc map

/-- On the store of `map.table`, `gatherArray` is the formula. -/
theorem gatherArray_eq (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) (s : Store ι) (hs : size s = m) (hm : m < USize.size)
    (hlx : Quot.mk _ (wrap s hs) = map.table) :
    gatherArray src width hsrc map s hs hm hlx = gatherFormula src width hsrc map := by
  unfold gatherArray
  split
  · rename_i d hd
    rw [gatherKernel_eq_some s hs hm width src hsrc _ hd, gatherFormula]
    congr 1
    funext k
    exact Fin.ext (entry_eq_toNat_uget hlx hm k).symm
  · rfl

/-- The `m` blocks of `width` scalars whose block `k` is the block `map.get k` of `src`: the size rule and one
match on the storage of `map.table`, whose branch runs `gatherArray`. The function passed to `withStorage` is one
call. -/
@[inline] def gatherBlocks (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) : Ks :=
  withStorage map.table (fun _ => gatherFormula src width hsrc map)
    (fun s hs hm hlx => gatherArray src width hsrc map s hs hm hlx)
    (fun s hs hm hlx => gatherArray_eq src width hsrc map s hs hm hlx)

/-- `gatherBlocks` is its formula. -/
theorem gatherBlocks_eq (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) :
    gatherBlocks src width hsrc map = gatherFormula src width hsrc map :=
  withStorage_eq _ _ _ _

/-- `gatherBlocks` has `m * width` scalars. -/
theorem size_gatherBlocks (src : Ks) (width : Nat) (hsrc : ArrayType.size src = n * width)
    (map : LookupMap m n) : ArrayType.size (gatherBlocks src width hsrc map) = m * width := by
  rw [gatherBlocks_eq, gatherFormula, ArrayType.size_ofFnBlocks]

end Tensor.Internal

end NumLean
