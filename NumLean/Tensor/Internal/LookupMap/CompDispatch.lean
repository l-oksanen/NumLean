/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.LookupMap.CompKernelsSpec

/-!
# `Tensor.LookupMap.Internal.comp`: the dispatch of the composition of two index tables

`comp outer inner h` is the array of the entries `outer[inner[i]]`, `i < l`, for an inner table `inner` whose
entries are below the size `m` of the outer table (`h`): the table of the composition of two lookup maps, which
`LookupMap.comp` calls. Its meaning is the cold formula `compFormula` (`Array.ofFn` of the entries, as `Nat`s),
and its code is the two-input form of `Storage/Internal/IndexArray/WithStorage.lean`:

* the outer `withStorage` on `outer` applies one call, `compInner`, which takes the store `so` of `outer`, its
  size bound `m < USize.size` and its link `hlo`;
* its `withStorage` on `inner` applies one call, `compArray`, at each of the nine pairs of storages;
* `compArray` runs `compKernel` (`CompKernels.lean`) and falls back to the formula where it gives `none`:
  `match compKernel … with | some r => Quot.mk _ r | none => compFormula …`. The bound of the entries of the
  inner store, which the kernel's reads of `so` need, is `h` through the link `hli`
  (`toNat_uget_lt_of_entry_lt`): a proof, nothing checked at run time. On the stores of the two tables the
  `some` result is the formula (`getElem_compKernel`), so each level is the formula (`compArray_eq`,
  `compInner_eq`, by `withStorage_eq`) and `comp_eq` holds.

The output keeps the entry type of `outer` (no re-pack): its entries are entries of `outer`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.LookupMap.Internal

open IndexInteger IndexArray.Internal

variable {m l : Nat}

/-- The meaning of `comp`: the entries `outer[inner[i]]`, as `Nat`s. The cold branch of the size rule at both
levels and the fallback of the kernel. -/
@[noinline] def compFormula (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m) :
    IndexArray l :=
  Quot.mk _ (IndexArray.Storage.nat (Array.ofFn fun i : Fin l => outer[(⟨inner[i], h i⟩ : Fin m)])
    Array.size_ofFn)

theorem getElem_compFormula (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m)
    (i : Fin l) : (compFormula outer inner h)[i] = outer[(⟨inner[i], h i⟩ : Fin m)] := by
  show (Array.ofFn fun i : Fin l => outer[(⟨inner[i], h i⟩ : Fin m)])[i.1]'(by simp) = _
  simp [Array.getElem_ofFn]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The composition on the store `so` of `outer` and the store `si` of `inner`, as an array; the formula where
the kernel gives `none`. The bound of the entries of `si` is `h` through the link `hli`. -/
@[specialize] def compArray (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hm : m < USize.size)
    (si : Store κ) (hsi : size si = l) (hl : l < USize.size) (hli : Quot.mk _ (wrap si hsi) = inner) :
    IndexArray l :=
  match compKernel so hso si hsi (toNat_uget_lt_of_entry_lt hli h) hm hl with
  | some r => Quot.mk _ r
  | none => compFormula outer inner h

/-- On the stores of `outer` and `inner`, `compArray` is the formula. -/
theorem compArray_eq (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hm : m < USize.size) (hlo : Quot.mk _ (wrap so hso) = outer)
    (si : Store κ) (hsi : size si = l) (hl : l < USize.size) (hli : Quot.mk _ (wrap si hsi) = inner) :
    compArray outer inner h so hso hm si hsi hl hli = compFormula outer inner h := by
  unfold compArray
  split
  · rename_i r hr
    refine IndexArray.Lemmas.ext fun i => ?_
    refine (getElem_compKernel h so hso hlo si hsi hli _ hm hl hr i).trans ?_
    rw [getElem_compFormula]
  · rfl

/-- The dispatch on the storage of `inner`, on the store `so` of `outer` (linked by `hlo`, whose size `m` fits a
`USize` by `hm`): the size rule, then `compArray` at the entry type of `inner`. The function passed to
`withStorage` is one call. -/
@[specialize] def compInner (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hm : m < USize.size) (hlo : Quot.mk _ (wrap so hso) = outer) :
    IndexArray l :=
  withStorage inner (fun _ => compFormula outer inner h)
    (fun si hsi hl hli => compArray outer inner h so hso hm si hsi hl hli)
    (fun si hsi hl hli => compArray_eq outer inner h so hso hm hlo si hsi hl hli)

theorem compInner_eq (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m)
    (so : Store ι) (hso : size so = m) (hm : m < USize.size) (hlo : Quot.mk _ (wrap so hso) = outer) :
    compInner outer inner h so hso hm hlo = compFormula outer inner h :=
  withStorage_eq _ _ _ _

/-- The entries `outer[inner[i]]`, in the storage of `outer`: the size rule and one match on the storage of
`outer`, whose branch runs the dispatch `compInner` on the storage of `inner`. The function passed to
`withStorage` is one call. `LookupMap.comp` is this definition on the tables. -/
@[inline] def comp (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m) : IndexArray l :=
  withStorage outer (fun _ => compFormula outer inner h)
    (fun so hso hm hlo => compInner outer inner h so hso hm hlo)
    (fun so hso hm hlo => compInner_eq outer inner h so hso hm hlo)

/-- `comp` is its formula. -/
theorem comp_eq (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m) :
    comp outer inner h = compFormula outer inner h :=
  withStorage_eq _ _ _ _

/-- Entry `i` of `comp` is `outer[inner[i]]`. -/
theorem getElem_comp (outer : IndexArray m) (inner : IndexArray l) (h : inner.Bounded m) (i : Fin l) :
    (comp outer inner h)[i] = outer[(⟨inner[i], h i⟩ : Fin m)] := by
  rw [comp_eq, getElem_compFormula]

end Tensor.LookupMap.Internal

end NumLean
