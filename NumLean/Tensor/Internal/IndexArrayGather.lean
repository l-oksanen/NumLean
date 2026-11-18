module

public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Tensor.Internal.LookupMapRead

/-!
# `IndexArray.gather`: the gather of an index array through a lookup map

`IndexArray.gather x map` (`NumLean/Tensor/Gather.lean`) is the array of the entries `x[map.get i]`, `i < m`: an
index array of `n` entries moved through a `LookupMap m n`, as `Tensor.gather` moves a tensor. The entries of `x`
need no bound: the output keeps the entry type of the input. Its meaning is the cold formula `gatherFormula`
(`Array.ofFn` of the entries, as `Nat`s, which are always valid), and its code is the template of
`Storage/Internal/IndexArray/Dispatch.lean`: one `withStorage` whose function is one call of `gatherArray`, which
runs `gatherKernel` on the store and falls back to the formula where it gives `none` (`m` does not fit a `USize`).

* `gatherLoop`, `gatherKernel`: the entries `s[perm[p]]` for `p < m`, in the entry type of `s`, pushed in order into
  a store of capacity `m` (a loop of its own: `ofUFn` at `Nat` is `Array.ofFn` of a closure), with `pushAt` at the
  position `p`, which is the number of entries written (no `Nat` arithmetic at a push). Each source position
  is read through `Tensor.LookupMap.Internal.sourceAt` (`LookupMapRead.lean`), which carries its bound from the
  validity of the lookup map. No read needs a fact that the logic does not see.
* `getElem_gatherKernel`: the law of the kernel, `entry (Quot.mk _ r) p = entry x (perm.get p)` for the store of
  `x`. The loop pushes the entries in order, so an entry already pushed is read with `get_wrap_push_lt`, the new
  one with `get_wrap_push_size`, and the source entry through the link `hx` (`toNat_uget_eq_entry`) at the
  position that `sourceAt` reads (`toNat_sourceAt`).
* `gatherArray_eq`, `gather_eq`, `getElem_gather`: the characterizing facts.

`gather` is `@[inline]`, as every `Internal` operation of the template: its body is one `withStorage` call, so a
caller gets one dispatch with a kernel copy per storage, and the IR check reads that dispatch through a
`@[noinline]` caller (an importing module sees no IR body of a compiled definition).
-/

@[expose] public section

namespace NumLean

namespace IndexArray.Internal

open IndexInteger Tensor Tensor.LookupMap.Internal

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

/-- The loop invariant of `gatherLoop`: from the position `p` on, with the entries `x[perm j]` pushed for
`j < p`, the loop ends with those for `j < m`. -/
theorem gatherLoop_inv {x : Quot (IndexArray.Storage.Equiv (n := n))} (s : Store ι) (hs : IndexInteger.size s = n)
    (hx : Quot.mk _ (wrap s hs) = x) (perm : LookupMap m n) (hn : n < USize.size) (mu : USize)
    (hmu : mu.toNat = m) :
    ∀ (d : Nat) (p : USize) (out : Store ι), m - p.toNat = d → p.toNat ≤ m →
      ∀ hsz : IndexInteger.size out = p.toNat,
      (∀ (j : Nat) (hj : j < IndexInteger.size out) (hjm : j < m),
        (wrap out rfl).get ⟨j, hj⟩ = entry x (perm.get ⟨j, hjm⟩)) →
      size (gatherLoop s hs perm hn mu hmu p out hsz) = m ∧
        ∀ (j : Nat) (hj : j < size (gatherLoop s hs perm hn mu hmu p out hsz)) (hjm : j < m),
          (wrap (gatherLoop s hs perm hn mu hmu p out hsz) rfl).get ⟨j, hj⟩ =
            entry x (perm.get ⟨j, hjm⟩) := by
  have hmU : m < USize.size := hmu ▸ mu.toNat_lt_size
  intro d
  induction d with
  | zero =>
    intro p out hd hp hsz hinv
    have hpu : ¬ p < mu := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    have e : gatherLoop s hs perm hn mu hmu p out hsz = out := by
      rw [gatherLoop]; simp only [hpu, ↓reduceDIte]
    rw [e]
    exact ⟨by omega, hinv⟩
  | succ d ih =>
    intro p out hd hp hsz hinv
    have hpu : p < mu := by rw [USize.lt_iff_toNat_lt]; omega
    have hp' : p.toNat < m := hmu ▸ USize.lt_iff_toNat_lt.mp hpu
    have hp1 := USize.toNat_add_one_of_lt hpu
    have e : gatherLoop s hs perm hn mu hmu p out hsz = gatherLoop s hs perm hn mu hmu (p + 1)
        (IndexInteger.push out (IndexInteger.uget s (sourceAt perm hn p hp').1 (hs ▸ (sourceAt perm hn p hp').2)))
        (by rw [IndexInteger.size_push, hsz, hp1]) := by
      rw [gatherLoop]; simp only [hpu, ↓reduceDIte, IndexInteger.pushAt_eq]
    rw [e]
    have hsrc := toNat_sourceAt perm hn p hp'
    have hread : toNat (IndexInteger.uget s (sourceAt perm hn p hp').1 (hs ▸ (sourceAt perm hn p hp').2)) =
        entry x (perm.get ⟨p.toNat, hp'⟩) := by
      rw [toNat_uget_eq_entry hx]
      congr 1
      exact Fin.ext hsrc
    refine ih (p + 1) _ (by omega) (by omega) _ (fun j hj hjm => ?_)
    have hj' : j < IndexInteger.size out + 1 := by rwa [IndexInteger.size_push] at hj
    by_cases hlt : j < IndexInteger.size out
    · rw [get_wrap_push_lt out _ j hj hlt (by omega)]
      exact hinv j hlt hjm
    · have hjp : j = IndexInteger.size out := by omega
      rw [get_wrap_push_size out _ j hj hjp (by omega), hread]
      congr 2
      exact Fin.ext (by simp only; omega)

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
      have hinv := gatherLoop_inv s hs hx perm hn m.toUSize (USize.toNat_toUSize_of_lt m hm) m 0
        (IndexInteger.emptyWithCapacity m) (by simp) (by simp) (by simp [IndexInteger.size_emptyWithCapacity])
        (fun j hj => by simp [IndexInteger.size_emptyWithCapacity] at hj)
      exact (entry_wrap_eq _ h p).trans (hinv.2 p.1 (by omega) p.2)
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
    refine IndexArray.ext fun p => ?_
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
