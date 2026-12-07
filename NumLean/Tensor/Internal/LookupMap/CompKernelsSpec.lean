/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.LookupMap.CompKernels
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Loop.Internal.RcoNative

/-!
# The law of the composition kernel

On the stores `so` of an outer table `outer` and `si` of an inner table `inner` (the links `hlo`, `hli`), the
kernel `compKernel` gives the entries `outer[inner[p]]`, `p < l`:

* `toList_compLoop`: the loop from `0` into an empty store has these values, in order. The loop is the fold of
  its pushes over the range (`rangeLoop_eq_foldl_dep`, the state being a store of `p` entries), and a fold of
  pushes appends the values of the pushed entries (`toList_foldl_push`). The entry of `outer` is read through
  `hlo` (`toNat_uget_eq_entry`) at the position that `sourceAt` reads, which is `inner[p]` through `hli`
  (`toNat_sourceAt_eq_getElem`).
* `getElem_compKernel`: entry `p` of a result of the kernel is `outer[inner[p]]`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.LookupMap.Internal

open IndexInteger IndexArray.Internal

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m l : Nat}

/-- **The entries of `compLoop`.** On the store `so` of `outer` and the store `si` of `inner` (the links `hlo`,
`hli`), the loop from `0` into an empty store has the values `outer[inner[j]]` for `j < l`, in order. -/
theorem toList_compLoop {outer : IndexArray m} {inner : IndexArray l} (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hlo : Quot.mk _ (wrap so hso) = outer)
    (si : Store κ) (hsi : size si = l) (hli : Quot.mk _ (wrap si hsi) = inner)
    (hb : ∀ k hk, toNat (uget si k hk) < m) (hm : m < USize.size) (hl : l < USize.size) (c : Nat) :
    toList (compLoop so hso si hsi hb hm l.toUSize (USize.toNat_toUSize_of_lt l hl) 0
        (emptyWithCapacity c) (by simp [size_emptyWithCapacity])) =
      List.ofFn fun j : Fin l => outer[(⟨inner[j], h j⟩ : Fin m)] := by
  have hlu : l.toUSize.toNat = l := USize.toNat_toUSize_of_lt l hl
  have hsrc : ∀ (k : USize) (hk : k < l.toUSize), k.toNat < l := fun k hk => by
    have := USize.lt_iff_toNat_lt.mp hk
    omega
  rw [rangeLoop_eq_foldl_dep (n := l) l.toUSize (fun p out => size out = p.toNat) id
    (fun p out h => compLoop so hso si hsi hb hm l.toUSize hlu p out h)
    (fun k hk out => push out (uget so (sourceAt si hsi hb hm k (hsrc k hk)).1
      (hso ▸ (sourceAt si hsi hb hm k (hsrc k hk)).2)))
    (fun k hk out h => by rw [size_push, h, USize.toNat_add_one_of_lt hk])
    (fun k out h => by
      rw [compLoop]
      simp only [pushAt_eq]
      rfl)
    0 (by rw [USize.toNat_zero, hlu]; rfl) _ (by simp [size_emptyWithCapacity])]
  rw [id, toList_foldl_push, toList_emptyWithCapacity, List.nil_append, List.ofFn_eq_map]
  refine List.map_congr_left fun t _ => ?_
  have hp : ((0 : USize).toNat + t.1).toUSize.toNat = t.1 := by
    rw [USize.toNat_zero, Nat.zero_add, USize.toNat_toUSize_of_lt _ (by have := t.2; omega)]
  have h1 := toNat_sourceAt_eq_getElem si hsi hli hb hm ((0 : USize).toNat + t.1).toUSize
    (hsrc _ (toUSize_add_lt (0 : USize) l.toUSize (by rw [USize.toNat_zero, hlu]; rfl) t.2))
  rw [toNat_uget_eq_entry hlo]
  show entry outer _ = entry outer _
  congr 1
  refine Fin.ext (h1.trans ?_)
  show entry inner _ = entry inner _
  congr 1
  exact Fin.ext hp

/-- Entry `p` of `wrap out h` is that of `wrap out rfl` at the same position (a step of the proof of
`getElem_compKernel`). -/
private theorem entry_wrap_eq (out : Store ι) (h : size out = l) (p : Fin l) :
    entry (Quot.mk _ (wrap out h)) p = (wrap out rfl).get ⟨p.1, h ▸ p.2⟩ := by
  subst h; rfl

/-- **The law of `compKernel`.** On the store `so` of `outer` and the store `si` of `inner` (the links `hlo`,
`hli`), entry `p` of a result is `outer[inner[p]]` (`entry` is `IndexArray.get`). -/
theorem getElem_compKernel {outer : IndexArray m} {inner : IndexArray l} (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hlo : Quot.mk _ (wrap so hso) = outer)
    (si : Store κ) (hsi : size si = l) (hli : Quot.mk _ (wrap si hsi) = inner)
    (hb : ∀ k hk, toNat (uget si k hk) < m) (hm : m < USize.size) (hl : l < USize.size)
    {r : IndexArray.Storage l} (hr : compKernel so hso si hsi hb hm hl = some r) (p : Fin l) :
    entry (Quot.mk _ r) p = outer[(⟨inner[p], h p⟩ : Fin m)] := by
  unfold compKernel at hr
  dsimp only at hr
  split at hr
  · rename_i hs
    cases hr
    have hL := toList_compLoop (c := l) h so hso hlo si hsi hli hb hm hl
    refine (entry_wrap_eq _ hs p).trans ?_
    have h1 : p.1 < (toList (compLoop so hso si hsi hb hm l.toUSize (USize.toNat_toUSize_of_lt l hl) 0
        (emptyWithCapacity l) (by simp [size_emptyWithCapacity]))).length := by
      rw [length_toList]; omega
    rw [← getElem_toList_wrap _ _ h1, List.getElem_of_eq hL h1, List.getElem_ofFn]
  · cases hr

end Tensor.LookupMap.Internal

end NumLean
