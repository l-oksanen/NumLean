/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexIntegerLemmas

/-!
# Reading an entry of an index table as a `USize` position

The table of a lookup map is an `IndexArray l` whose entries are below `m`. A kernel runs on the store of
the table (`IndexArray.Internal.withStorage`) and reads its entry at the position `p < l` as a `USize`
position of a store of `m` entries, with the bound carried in the type, so that no read through it needs a
fact that the logic does not see. The statements are on the store, so this file does not import
`Tensor/Lookup.lean`:

* `sourceAt`: the entry `p` of the table store `t`, as a `USize` below `m` (it needs `m < USize.size`); the
  bound of the entries `hb` comes from the bound of the table through the link of `t`
  (`IndexArray.Internal.toNat_uget_lt_of_entry_lt`);
* `toNat_sourceAt`: `sourceAt` is the value of the entry read at `p`;
* `toNat_sourceAt_eq_getElem`: through the link `Quot.mk _ (wrap t ht) = x`, it is the entry `x[p]`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.LookupMap.Internal

open IndexInteger

variable {ι : Type} [IndexInteger ι] {l m : Nat}

/-- The entry `p` of the table store `t` (of `l` entries, each below `m`, by `hb`), as a `USize`
position below `m`: one read of `t` and `IndexInteger.toUSize`, exact since `m < USize.size`. -/
@[inline] def sourceAt (t : Store ι) (ht : size t = l) (hb : ∀ k hk, toNat (uget t k hk) < m)
    (hm : m < USize.size) (p : USize) (hp : p.toNat < l) : { src : USize // src.toNat < m } :=
  have hpt : p.toNat < size t := ht ▸ hp
  let w := uget t p hpt
  ⟨toUSize w, by
    rw [toNat_toUSize w (Nat.lt_trans (hb p hpt) hm)]
    exact hb p hpt⟩

/-- The position read by `sourceAt` at `p` is the value of the entry `p` of the store. -/
theorem toNat_sourceAt (t : Store ι) (ht : size t = l) (hb : ∀ k hk, toNat (uget t k hk) < m)
    (hm : m < USize.size) (p : USize) (hp : p.toNat < l) :
    (sourceAt t ht hb hm p hp).1.toNat = toNat (uget t p (ht ▸ hp)) :=
  toNat_toUSize _ (Nat.lt_trans (hb p _) hm)

/-- Through the link `hx` of the store `t` to the table `x`, the position read by `sourceAt` at `p` is the
entry `x[p]`. -/
theorem toNat_sourceAt_eq_getElem {x : IndexArray l} (t : Store ι) (ht : size t = l)
    (hx : Quot.mk _ (wrap t ht) = x) (hb : ∀ k hk, toNat (uget t k hk) < m) (hm : m < USize.size)
    (p : USize) (hp : p.toNat < l) :
    (sourceAt t ht hb hm p hp).1.toNat = x[(⟨p.toNat, hp⟩ : Fin l)] := by
  rw [toNat_sourceAt, IndexArray.Internal.toNat_uget_eq_entry hx]
  rfl

end Tensor.LookupMap.Internal

end NumLean
