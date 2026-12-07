/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.LookupMap.Read

/-!
# The composition kernel of two index tables

`compLoop` and `compKernel` compute, on the store `so` of an outer table (`m` entries) and the store `si` of an
inner table (`l` entries, each below `m`), the entries `so[si[p]]` for `p < l`, in the entry type of `so`:
the composition `outer ∘ inner` of the tables, stored in the storage of the outer table (no re-pack). They
are written once over `[IndexInteger ι] [IndexInteger κ]`, and the dispatch
(`CompDispatch.lean`, the two-input form of `Storage/Internal/IndexArray/WithStorage.lean`) specialises them
to each of the nine pairs of storages.

The output is pushed in order into a store of capacity `l` with `pushAt` at the position `p`, which is the
number of entries written (no `Nat` arithmetic at a push). The position `si[p]` is read with `sourceAt`
(`Read.lean`) as a `USize` below `m`, so the read of `so` there is a `uget` whose bound is in the logic:
the bound `hb` of the entries of `si` is the bound of the inner table, through its link
(`IndexArray.Internal.toNat_uget_lt_of_entry_lt`). The law of the kernel is in `CompKernelsSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.LookupMap.Internal

open IndexInteger

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m l : Nat}

/-- The composition from the position `p` on: push `so[si[p']]` for `p ≤ p' < l` (`lu` is `l` as a
`USize`). `out` holds the `p` entries before (`hout`), so the push is `pushAt` at `p`. -/
@[specialize] def compLoop (so : Store ι) (hso : size so = m) (si : Store κ) (hsi : size si = l)
    (hb : ∀ k hk, toNat (uget si k hk) < m) (hm : m < USize.size) (lu : USize) (hlu : lu.toNat = l)
    (p : USize) (out : Store ι) (hout : size out = p.toNat) : Store ι :=
  if hp : p < lu then
    have hp' : p.toNat < l := hlu ▸ USize.lt_iff_toNat_lt.mp hp
    let src := sourceAt si hsi hb hm p hp'
    compLoop so hso si hsi hb hm lu hlu (p + 1)
      (pushAt out p hout.symm (uget so src.1 (hso ▸ src.2)))
      (by rw [size_pushAt, hout, USize.toNat_add_one_of_lt hp])
  else
    out
termination_by l - p.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hp
  have := USize.lt_iff_toNat_lt.mp hp
  omega

/-- The entries `so[si[p]]` for `p < l`, in the entry type of `so`: the composition of the outer table store
`so` with the inner table store `si`, pushed in order into a store of capacity `l`. Both sizes fit a `USize`
(`hm`, `hl`: the size tests of the two dispatches). `none` if the output does not have `l` entries, which
does not happen. -/
@[specialize] def compKernel (so : Store ι) (hso : size so = m) (si : Store κ) (hsi : size si = l)
    (hb : ∀ k hk, toNat (uget si k hk) < m) (hm : m < USize.size) (hl : l < USize.size) :
    Option (IndexArray.Storage l) :=
  let out := compLoop so hso si hsi hb hm l.toUSize (USize.toNat_toUSize_of_lt l hl) 0
    (emptyWithCapacity l) (size_emptyWithCapacity l)
  if h : size out = l then some (wrap out h) else none

end Tensor.LookupMap.Internal

end NumLean
