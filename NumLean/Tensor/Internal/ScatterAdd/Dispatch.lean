/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.ScatterAdd.KernelsSpec
public import NumLean.Tensor.Lookup
public import NumLean.Storage.Internal.IndexArray.WithStorage

/-!
# `Tensor.Internal.scatterAdd`: the dispatch of the scatter-add kernel

`scatterAdd dst map src` is `dst` with, for `k = 0, 1, …` in order, `src[k]` added at the position `map.get k`
(`X`'s `+`, the accumulator on the left). Its meaning is the cold formula `scatterAddFormula` (`Tensor.ofFn` of the
fold, in table order, of the entries at each position), and its code is the template of
`Storage/Internal/IndexArray/WithStorage.lean` on one array:

* one `withStorage` on the storage of the table `map.table`, whose function is one call of `scatterAddArray`, at the
  entry type of the storage: `UInt32`, `UInt64` and `Nat` each run their copy of the one generic kernel
  `scatterAddKernel` (`ScatterAdd/Kernels.lean`, the shared block loop `ArrayType.Internal.blocksLoop` with the
  element operation `ArrayType.Internal.addElem`);
* `scatterAddArray` runs the kernel and falls back to the formula where it gives `none` (a size that does not fit a
  `USize`): `match scatterAddKernel … with | some d => d | none => scatterAddFormula …`. The bound of the entries
  that the kernel needs is `map.bounded` through the link of the store to `map.table` (`toNat_uget_lt_of_entry_lt`).
  On the store of the table the `some` result is the formula (`getElem_scatterAddKernel`, with the entries read
  through the link, `entry_eq_toNat_uget`), so `scatterAddArray_eq`, and by `withStorage_eq` `scatterAdd_eq`.

`Tensor.scatterAdd` (`Tensor/Indirect.lean`) is this definition.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open IndexInteger IndexArray.Internal

universe u u' v'

variable {X : Type u} {Ks : Type u'} {K : Type v'} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X] {m n : Nat}

/-- The meaning of `scatterAdd`: entry `i` is `dst[i]` with the entries `src[k]` of the positions `map.get k = i`
added in table order, with the accumulator on the left. The cold branch of the size rule and the fallback of the
kernel. -/
@[noinline] def scatterAddFormula (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m)) :
    Tensor X (Fin n) :=
  Tensor.ofFn fun i : Fin n =>
    Fin.foldl m (fun acc k => if map.get k = i then acc + src[k] else acc) dst[i]

/-- Entry `i` of the formula. -/
theorem getElem_scatterAddFormula (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m))
    (i : Fin n) :
    (scatterAddFormula dst map src)[i] =
      Fin.foldl m (fun acc k => if map.get k = i then acc + src[k] else acc) dst[i] :=
  Tensor.Lemmas.getElem_ofFn _ _

variable {ι : Type} [IndexInteger ι]

/-- The scatter-add kernel on the store `s` of `map.table` (linked by `hlx`), as a tensor; the formula where the
kernel gives `none`. -/
@[specialize] def scatterAddArray (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m))
    (s : Store ι) (hs : size s = m) (hlx : Quot.mk _ (wrap s hs) = map.table) : Tensor X (Fin n) :=
  match scatterAddKernel s hs dst src (toNat_uget_lt_of_entry_lt hlx map.bounded) with
  | some d => d
  | none => scatterAddFormula dst map src

/-- On the store of `map.table`, `scatterAddArray` is the formula. -/
theorem scatterAddArray_eq (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m))
    (s : Store ι) (hs : size s = m) (hlx : Quot.mk _ (wrap s hs) = map.table) :
    scatterAddArray dst map src s hs hlx = scatterAddFormula dst map src := by
  unfold scatterAddArray
  split
  · rename_i d hd
    have hm := (fit_of_scatterAddKernel_eq_some s hs dst src _ hd).2.2.2
    apply Tensor.Lemmas.ext
    intro i
    rw [getElem_scatterAddKernel s hs dst src _ hd i, getElem_scatterAddFormula]
    congr 1
    funext acc k
    have e : map.get k = ⟨toNat (uget s k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge hm k.2)),
        (entry_eq_toNat_uget hlx (hs ▸ hm) k) ▸ map.bounded k⟩ :=
      Fin.ext (entry_eq_toNat_uget hlx hm k)
    simp only [e, Fin.ext_iff]
  · rfl

/-- `dst` with `src[k]` added at the position `map.get k`, for `k = 0, 1, …` in order: the size rule and one match
on the storage of `map.table`, whose branch runs `scatterAddArray`. The function passed to `withStorage` is one
call. -/
@[inline] def scatterAdd (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m)) :
    Tensor X (Fin n) :=
  withStorage map.table (fun _ => scatterAddFormula dst map src)
    (fun s hs _ hlx => scatterAddArray dst map src s hs hlx)
    (fun s hs _ hlx => scatterAddArray_eq dst map src s hs hlx)

/-- `scatterAdd` is its formula. -/
theorem scatterAdd_eq (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m)) :
    scatterAdd dst map src = scatterAddFormula dst map src :=
  withStorage_eq _ _ _ _

/-- Entry `i` of `scatterAdd` is the fold, in table order, of the entries added at `i`, from `dst[i]`. -/
theorem getElem_scatterAdd (dst : Tensor X (Fin n)) (map : LookupMap m n) (src : Tensor X (Fin m))
    (i : Fin n) :
    (scatterAdd dst map src)[i] =
      Fin.foldl m (fun acc k => if map.get k = i then acc + src[k] else acc) dst[i] := by
  rw [scatterAdd_eq, getElem_scatterAddFormula]

end Tensor.Internal

end NumLean
