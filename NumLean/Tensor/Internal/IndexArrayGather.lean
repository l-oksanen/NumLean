module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Tensor.Internal.LookupMapRead

/-!
# `IndexArray.gather`: the gather of an index array through a lookup map

`IndexArray.gather x map` (`NumLean/Tensor/Indirect.lean`) is the array of the entries `x[map.get i]`, `i < m`: an
index array of `n` entries moved through a `LookupMap m n`, as `Tensor.gather` moves a tensor. The entries of `x`
need no bound: the output keeps the entry type of the input. Its meaning is the cold formula `gatherFormula`
(`Array.ofFn` of the entries, as `Nat`s, which are always valid), and its code is the template of
`Storage/Internal/IndexArray/WithStorage.lean`: one `withStorage` whose function is one call of `gatherArray`, which
runs `gatherKernel` on the store and falls back to the formula where it gives `none` (`m` does not fit a `USize`).

* `gatherLoop`, `gatherKernel`: the entries `s[perm[p]]` for `p < m`, in the entry type of `s`, pushed in order into
  a store of capacity `m` (a loop of its own: `ofUFn` at `Nat` is `Array.ofFn` of a closure), with `pushAt` at the
  position `p`, which is the number of entries written (no `Nat` arithmetic at a push). Each source position
  is read through `Tensor.LookupMap.Internal.sourceAt` (`LookupMapRead.lean`), which carries its bound from the
  validity of the lookup map. No read needs a fact that the logic does not see.
* `toList_gatherLoop`, `getElem_gatherKernel`: the law of the kernel, `entry (Quot.mk _ r) p = entry x (perm.get p)`
  for the store of `x`. The loop is the fold of its pushes over the range (`rangeLoop_eq_foldl_dep`), so the store it
  ends with has the values `x[perm j]` in order (`toList_foldl_push`): the source entry is read through the link
  `hx` (`toNat_uget_eq_entry`) at the position that `sourceAt` reads (`toNat_sourceAt`).
* `gatherArray_eq`, `gather_eq`, `getElem_gather`: the characterizing facts.

`gather` is `@[inline]`, as every `Internal` operation of the template: its body is one `withStorage` call, so a
caller gets one dispatch with a kernel copy per storage, and the IR check reads that dispatch through a
`@[noinline]` caller (an importing module sees no IR body of a compiled definition).
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger Tensor Tensor.LookupMap.Internal
open NumLean.Tensor.Lemmas NumLean.Tensor.Lemmas.LookupMap

variable {ι : Type} [IndexInteger ι] {m n : Nat}

/-- The gather from the position `p` on: push `s[perm[p']]` for `p ≤ p' < m` (`mu` is `m` as a `USize`).
`out` holds the `p` entries before (`hout`), so the push is `pushAt` at `p`. -/
@[specialize] def gatherLoop (s : Store ι) (hs : IndexInteger.size s = n) (perm : LookupMap m n)
    (hn : n < USize.size) (mu : USize) (hmu : mu.toNat = m) (p : USize) (out : Store ι)
    (hout : IndexInteger.size out = p.toNat) : Store ι :=
  if hp : p < mu then
    have hp' : p.toNat < m := hmu ▸ USize.lt_iff_toNat_lt.mp hp
    let src := sourceAt perm hn p hp'
    gatherLoop s hs perm hn mu hmu (p + 1)
      (IndexInteger.pushAt out p hout.symm (IndexInteger.uget s src.1 (hs ▸ src.2)))
      (by rw [IndexInteger.size_pushAt, hout, USize.toNat_add_one_of_lt hp])
  else
    out
termination_by m - p.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hp
  have := USize.lt_iff_toNat_lt.mp hp
  omega

/-- The entries `s[perm[p]]` for `p < m`, in the entry type of `s`: the gather of an index store through the
lookup map `perm`, pushed in order into a store of capacity `m`. `none` if `m` does not fit a `USize` or the
output does not have `m` entries, which does not happen. -/
@[specialize] def gatherKernel (s : Store ι) (hs : IndexInteger.size s = n) (perm : LookupMap m n)
    (hn : n < USize.size) : Option (IndexArray.Storage m) :=
  if hm : m < USize.size then
    let out := gatherLoop s hs perm hn m.toUSize (USize.toNat_toUSize_of_lt m hm) 0 (IndexInteger.emptyWithCapacity m)
      (IndexInteger.size_emptyWithCapacity m)
    if h : IndexInteger.size out = m then some (wrap out h) else none
  else
    none

/-- **The entries of `gatherLoop`.** On the store `s` of `x` (the link `hx`), the loop from `0` into an empty
store has the values `x[perm j]` for `j < m`, in order. The loop is the fold of its pushes over the range
(`rangeLoop_eq_foldl_dep`, the state being a store of `p` entries), and a fold of pushes appends the values of
the pushed entries (`toList_foldl_push`). -/
theorem toList_gatherLoop {x : Quot (IndexArray.Storage.Equiv (n := n))} (s : Store ι)
    (hs : IndexInteger.size s = n) (hx : Quot.mk _ (wrap s hs) = x) (perm : LookupMap m n)
    (hn : n < USize.size) (hm : m < USize.size) (c : Nat) :
    IndexInteger.toList (gatherLoop s hs perm hn m.toUSize (USize.toNat_toUSize_of_lt m hm) 0
        (IndexInteger.emptyWithCapacity c) (by simp [IndexInteger.size_emptyWithCapacity])) =
      List.ofFn fun j : Fin m => entry x (perm.get j) := by
  have hmu : m.toUSize.toNat = m := USize.toNat_toUSize_of_lt m hm
  have hsrc : ∀ (k : USize) (hk : k < m.toUSize), k.toNat < m := fun k hk => by
    have := USize.lt_iff_toNat_lt.mp hk
    omega
  rw [rangeLoop_eq_foldl_dep (n := m) m.toUSize (fun p out => IndexInteger.size out = p.toNat) id
    (fun p out h => gatherLoop s hs perm hn m.toUSize hmu p out h)
    (fun k hk out => IndexInteger.push out (IndexInteger.uget s (sourceAt perm hn k (hsrc k hk)).1
      (hs ▸ (sourceAt perm hn k (hsrc k hk)).2)))
    (fun k hk out h => by rw [IndexInteger.size_push, h, USize.toNat_add_one_of_lt hk])
    (fun k out h => by
      rw [gatherLoop]
      simp only [IndexInteger.pushAt_eq]
      rfl)
    0 (by rw [USize.toNat_zero, hmu]; rfl) _ (by simp [IndexInteger.size_emptyWithCapacity])]
  rw [id, IndexInteger.toList_foldl_push, IndexInteger.toList_emptyWithCapacity, List.nil_append, List.ofFn_eq_map]
  refine List.map_congr_left fun t _ => ?_
  have hp : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, USize.toNat_toUSize_of_lt _ (by have := t.2; omega)]
  have h1 := toNat_sourceAt perm hn ((0 : USize).toNat + t.1).toUSize
    (hsrc _ (toUSize_add_lt (0 : USize) m.toUSize (by rw [USize.toNat_zero, hmu]; rfl) t.2))
  rw [toNat_uget_eq_entry hx]
  congr 1
  exact Fin.ext (h1.trans (by simp only [hp]))

/-- Entry `p` of `wrap out h` is that of `wrap out rfl` at the same position. -/
theorem entry_wrap_eq (out : Store ι) (h : IndexInteger.size out = m) (p : Fin m) :
    entry (Quot.mk _ (wrap out h)) p = (wrap out rfl).get ⟨p.1, h ▸ p.2⟩ := by
  subst h; rfl

/-- **The law of `gatherKernel`.** On the store `s` of `x` (the link `hx`), entry `p` of a result is the entry
`x[perm p]`. -/
theorem getElem_gatherKernel {x : Quot (IndexArray.Storage.Equiv (n := n))} (s : Store ι) (hs : IndexInteger.size s = n)
    (hx : Quot.mk _ (wrap s hs) = x) (perm : LookupMap m n) (hn : n < USize.size)
    {r : IndexArray.Storage m} (hr : gatherKernel s hs perm hn = some r) (p : Fin m) :
    entry (Quot.mk _ r) p = entry x (perm.get p) := by
  unfold gatherKernel at hr
  dsimp only at hr
  split at hr
  · rename_i hm
    split at hr
    · rename_i h
      cases hr
      have hL := toList_gatherLoop (c := m) s hs hx perm hn hm
      refine (entry_wrap_eq _ h p).trans ?_
      have h1 : p.1 < (IndexInteger.toList (gatherLoop s hs perm hn m.toUSize (USize.toNat_toUSize_of_lt m hm) 0
          (IndexInteger.emptyWithCapacity m) (by simp [IndexInteger.size_emptyWithCapacity]))).length := by
        rw [IndexInteger.length_toList]; omega
      rw [← IndexInteger.getElem_toList_wrap _ _ h1, List.getElem_of_eq hL h1, List.getElem_ofFn]
    · cases hr
  · cases hr

/-- The meaning of `gather`: the entries `x[perm p]`, as `Nat`s (always valid). The cold branch of the size rule
and the fallback of the kernel. -/
@[noinline] def gatherFormula (x : IndexArray n) (perm : LookupMap m n) : IndexArray m :=
  Quot.mk _ (IndexArray.Storage.nat (Array.ofFn fun p : Fin m => x[perm.get p]) Array.size_ofFn)

theorem getElem_gatherFormula (x : IndexArray n) (perm : LookupMap m n) (p : Fin m) :
    (gatherFormula x perm)[p] = x[perm.get p] := by
  show (Array.ofFn fun p : Fin m => x[perm.get p])[p.1]'(by simp) = _
  simp [Array.getElem_ofFn]

/-- The gather on the store `s` of `x`, as an array; the formula where the kernel gives `none`. -/
@[specialize] def gatherArray (x : IndexArray n) (perm : LookupMap m n) (s : Store ι) (hs : IndexInteger.size s = n)
    (hn : n < USize.size) (_hx : Quot.mk _ (wrap s hs) = x) : IndexArray m :=
  match gatherKernel s hs perm hn with
  | some r => Quot.mk _ r
  | none => gatherFormula x perm

/-- On the store of `x`, `gatherArray` is the formula. -/
theorem gatherArray_eq (x : IndexArray n) (perm : LookupMap m n) (s : Store ι) (hs : IndexInteger.size s = n)
    (hn : n < USize.size) (hx : Quot.mk _ (wrap s hs) = x) :
    gatherArray x perm s hs hn hx = gatherFormula x perm := by
  unfold gatherArray
  split
  · rename_i r hr
    refine IndexArray.Lemmas.ext fun p => ?_
    refine (getElem_gatherKernel s hs hx perm hn hr p).trans ?_
    rw [getElem_gatherFormula]
    rfl
  · rfl

/-- The entries `x[perm p]` of an index array `x`: the size rule and one match on the storage of `x`, whose
branch runs `gatherArray`. The function passed to `withStorage` is one call. `IndexArray.gather` is this
definition. -/
@[inline] def gather (x : IndexArray n) (perm : LookupMap m n) : IndexArray m :=
  withStorage x (fun _ => gatherFormula x perm)
    (fun s hs hn hx => gatherArray x perm s hs hn hx)
    (fun s hs hn hx => gatherArray_eq x perm s hs hn hx)

/-- `gather` is its formula. -/
theorem gather_eq (x : IndexArray n) (perm : LookupMap m n) : gather x perm = gatherFormula x perm :=
  withStorage_eq _ _ _ _

/-- Entry `p` of `gather` is the entry `x[perm p]`. -/
theorem getElem_gather (x : IndexArray n) (perm : LookupMap m n) (p : Fin m) :
    (gather x perm)[p] = x[perm.get p] := by
  rw [gather_eq, getElem_gatherFormula]

end IndexArray.Internal

end NumLean
