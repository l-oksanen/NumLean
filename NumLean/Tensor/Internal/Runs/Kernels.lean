/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexInteger
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.Internal.LookupMap.Read

/-!
# The run numbering of equal keys along a sort

One pass along a sort permutation (the store `t` of the table of a `LookupMap n n`, read with
`Tensor.LookupMap.Internal.sourceAt`) over the entries of a store `s`: `runNumbers` pushes each distinct entry once,
in the entry type `κ` that the caller chooses, and writes the run number `slot[k]` of every source position `k`. Under a
stable sort of the entries (`Tensor.StableSortOf`, `Tensor/Lookup.lean`) the distinct entries come out in increasing
order and `slot[k] = r ↔ key k = idx[r]` (`Tensor/Internal/Runs/KernelsSpec.lean`).

It is the numbering of `CooTensor.compress` (`Sparse/Internal/CooTensor/KernelsSpec.lean`), and of anything else that
groups the entries of an `IndexArray` by value after a sort. `runLoop` is the loop (a `USize` recursion over the sorted
positions, the pushes of `idx` by `pushAt` at the number of runs so far, the writes of `slot` in place) and `runNumbers`
starts it at the first sorted position. Neither mentions a tensor, a sparse type or a value.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal Tensor.LookupMap.Internal

variable {ι : Type} [IndexInteger ι] {π : Type} [IndexInteger π] {n : Nat}

/-- The run numbering from the sorted position `p` on: the entry `key` at the source position
`t[p]` is pushed (cast to `κ`) as a new run if it differs from the entry `prev` of the previous
sorted position, and `slot[t[p]]` is written with the number of its run. `t` is the store of the table of the
sort permutation (sorted position ↦ source position, every entry below `n`: `htb`), read with `sourceAt`. `runs`
is the number of runs so far, the number of entries of `idx` (`hidx`), so the push is `pushAt` at `runs`; it is
at most `p` (`hrp`), so `runs + 1` does not wrap. -/
@[specialize] def runLoop {κ : Type} [IndexInteger κ] (s : Store ι) (hs : size s = n) (t : Store π)
    (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) (nu : USize)
    (hnu : nu.toNat = n) (p : USize)
    (prev : ι) (runs : USize) (idx : Store κ) (hidx : size idx = runs.toNat) (hrp : runs.toNat ≤ p.toNat)
    (slot : Buffer UInt64) (hslot : slot.size = n) :
    Store κ × { b : Buffer UInt64 // b.size = n } :=
  if hpu : p < nu then
    have hp : p.toNat < n := hnu ▸ USize.lt_iff_toNat_lt.mp hpu
    let src := sourceAt t ht htb hn p hp
    have hsrc : src.1.toNat < size s := hs ▸ src.2
    have hss : src.1.toNat < slot.size := hslot ▸ src.2
    have hp1 : (p + 1).toNat = p.toNat + 1 := USize.toNat_add_one_of_lt hpu
    let key := uget s src.1 hsrc
    if key = prev then
      runLoop s hs t ht htb hn nu hnu (p + 1) prev runs idx hidx (by omega)
        (slot.uset src.1 (runs - 1).toUInt64 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
    else
      have hr1 : (runs + 1).toNat = runs.toNat + 1 := USize.toNat_add_one_of_lt (upper := nu) (USize.lt_iff_toNat_lt.mpr (by omega))
      runLoop s hs t ht htb hn nu hnu (p + 1) key (runs + 1) (pushAt idx runs hidx.symm (cast key))
        (by rw [size_pushAt, hidx, hr1]) (by omega)
        (slot.uset src.1 runs.toUInt64 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
  else (idx, ⟨slot, hslot⟩)
termination_by n - p.toNat
decreasing_by
  all_goals
    have := USize.lt_iff_toNat_lt.mp hpu
    omega

/-- The runs of equal entries of `s` along the sorted order whose table has the store `t` (entries below `n`:
`htb`): the distinct entries in increasing order, each once, in a store of `κ` (exact when the entries fit `κ`
and a `USize`), and for every source position `k` the number `slot[k]` of the run of its entry. One pass along
the sorted order. -/
@[specialize] def runNumbers (κ : Type) [IndexInteger κ] (s : Store ι) (hs : size s = n) (t : Store π)
    (ht : size t = n) (htb : ∀ k hk, toNat (uget t k hk) < n) (hn : n < USize.size) :
    Store κ × { b : Buffer UInt64 // b.size = n } :=
  let slot := Buffer.replicate n (0 : UInt64)
  have hslot : slot.size = n := Buffer.Lemmas.size_replicate n 0
  if h0 : (0 : USize).toNat < n then
    let src := sourceAt t ht htb hn 0 h0
    have hsrc : src.1.toNat < size s := by rw [hs]; exact src.2
    have hss : src.1.toNat < slot.size := by rw [hslot]; exact src.2
    let key := uget s src.1 hsrc
    runLoop s hs t ht htb hn n.toUSize (USize.toNat_toUSize_of_lt n hn) 1 key 1 (push (emptyWithCapacity n) (cast key))
      (by rw [size_push, size_emptyWithCapacity]; simp) (Nat.le_refl _)
      (slot.uset src.1 0 hss) (by rw [Buffer.Lemmas.size_uset, hslot])
  else (emptyWithCapacity 0, ⟨slot, hslot⟩)

end Tensor.Internal

end NumLean
