/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.CooTensor.KernelsSpec
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.OfDenseDispatch

/-!
# `CooTensor.Internal.compress`: the dispatch of the compression kernel

`compress indices hb values` is the kept positions of `indices` (those at which an entry is stored), in
increasing order, as a `SparseVector.Pattern` with the value of each: the sum of the entries stored there, in
stored order from `0`. Its meaning is the cold formula `compressFormula` (`keptIndices` of `hasEntry`, the
values `condFold`), and its code is the template of `Storage/Internal/IndexArray/WithStorage.lean`:

* the entry type `κ` of the new positions is chosen from `nI` outside the loops: `UInt32` if
  `nI ≤ 2 ^ 31`, `UInt64` if `nI ≤ 2 ^ 63` (the formula where `nI > USize.size`, which only a 32-bit platform
  has), `Nat` otherwise, as `IndexArray.ofFn` chooses;
* one `withStorage` per output type applies one call, `compressArray`, which runs `compressKernel` on the store
  of the indices and falls back to the formula where the kernel gives `none`
  (`match compressKernel … with | some c => … | none => compressFormula …`). The proofs that the positions of
  `c` are sorted and below `nI` come from `compressKernel_spec`, so `compressArray` is the formula
  (`compressArray_eq`) and `compress_eq` follows by `withStorage_eq`.
-/

@[expose] public section

namespace NumLean

namespace CooTensor.Internal

open IndexInteger IndexArray.Internal SparseVector.Internal

universe u

section Dispatch

variable {Ks : Type} {K : Type} [ArrayType Ks K] {n : Nat}
  {X : Type u} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [Zero X] [Add X]

/-- The meaning of `compress`: the kept positions of `indices` as a pattern, and at each the fold of the
entries stored there, in stored order from `0`. The cold branch of the size rule and the fallback of the
kernel. `nospecialize`: it is called once, so that the compiled `compress` has no copy of it. -/
@[noinline, nospecialize] def compressFormula (indices : IndexArray n) (_hb : indices.Bounded nI)
    (values : Tensor X (Fin n)) : (p : SparseVector.Pattern nI) × Tensor X (Fin p.nnz) :=
  let kept := keptPositions nI (hasEntry nI indices)
  ⟨⟨kept.length, ⟨keptIndices nI _, bounded_keptIndices nI _⟩, sorted_keptIndices nI _⟩,
    Tensor.ofFn fun j => condFold indices values (kept[j]).1 0⟩

variable {ι : Type} [IndexInteger ι]

/-- The kernel's result on the store `s` of `indices` (linked by `hx`), the entries of `indices` being the
keys of the kernel: the result `CompressesTo` them. -/
theorem compressesTo_of_kernel (κ : Type) [IndexInteger κ] (indices : IndexArray n)
    (hb : indices.Bounded nI) (values : Tensor X (Fin n))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (s : Store ι) (hs : size s = n)
    (hn : n < USize.size) (hx : Quot.mk _ (wrap s hs) = indices) {c : Compacted Ks nX}
    (hc : compressKernel κ nI s hs values hn = some c) :
    CompressesTo c (fun k => indices[k]) values nI :=
  compressKernel_spec κ nI s hs values hn (fun k => indices[k])
    (fun k hk => (toNat_uget_eq_entry hx k hk).symm) hb hκ hc

/-- The compression kernel on the store `s` of `indices`, as a pattern and its values; the formula where the
kernel gives `none`. The positions of the result are sorted and bounded by the specification of the kernel. -/
@[specialize] def compressArray (κ : Type) [IndexInteger κ] (indices : IndexArray n)
    (hb : indices.Bounded nI) (values : Tensor X (Fin n))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (s : Store ι) (hs : size s = n)
    (hn : n < USize.size) (hx : Quot.mk _ (wrap s hs) = indices) :
    (p : SparseVector.Pattern nI) × Tensor X (Fin p.nnz) :=
  match h : compressKernel (Ks := Ks) κ nI s hs values hn with
  | some c =>
    ⟨⟨c.nnz, ⟨(Quot.mk _ c.indices : IndexArray c.nnz),
          (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz
            (compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).nnz_eq _
            fun j => (compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).indices_get j.1
              ((compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).nnz_eq ▸ j.2)).2⟩,
        (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz
          (compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).nnz_eq _
          fun j => (compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).indices_get j.1
            ((compressesTo_of_kernel κ indices hb values hκ s hs hn hx h).nnz_eq ▸ j.2)).1⟩,
      ⟨c.values, c.size_values⟩⟩
  | none => compressFormula indices hb values

/-- On the store of `indices`, `compressArray` is the formula. -/
theorem compressArray_eq (κ : Type) [IndexInteger κ] (indices : IndexArray n)
    (hb : indices.Bounded nI) (values : Tensor X (Fin n))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (s : Store ι) (hs : size s = n)
    (hn : n < USize.size) (hx : Quot.mk _ (wrap s hs) = indices) :
    compressArray (Ks := Ks) κ indices hb values hκ s hs hn hx = compressFormula indices hb values := by
  unfold compressArray
  split
  · rename_i c hc
    have hspec := compressesTo_of_kernel κ indices hb values hκ s hs hn hx hc
    refine sigma_eq_of_entries _ _ hspec.nnz_eq (fun j => ?_) (fun j => ?_)
    · refine (hspec.indices_get j.1 (hspec.nnz_eq ▸ j.2)).trans ?_
      show _ = (keptIndices nI _)[(⟨j.1, _⟩ : Fin (keptPositions nI _).length)]
      rw [getElem_keptIndices]
      rfl
    · have hj : j.1 < (keptPositions nI (hasEntry nI indices)).length := hspec.nnz_eq ▸ j.2
      show (⟨c.values, c.size_values⟩ : Tensor X (Fin c.nnz))[j] = _
      rw [← get_data_eq_getElem _ j.1 j.2 _]
      refine (hspec.values_get j.1 hj).trans ?_
      rw [Tensor.Lemmas.getElem_ofFn]
      rfl
  · rfl

/-- The kept positions of `indices` and the sum of the entries at each, in stored order from `0`: the entry
type of the new positions chosen from `nI` (module docstring), then the size rule and one match on the storage
of `indices`, whose branch runs `compressArray`. The function passed to `withStorage` is one call.
`CooTensor.toSparseVectorImpl`, the run-time body of `CooTensor.toSparseVector` (and so of `CooTensor.compress`),
is this definition. -/
@[inline] def compress (indices : IndexArray n) (hb : indices.Bounded nI) (values : Tensor X (Fin n)) :
    (p : SparseVector.Pattern nI) × Tensor X (Fin p.nnz) :=
  if h1 : nI ≤ 2 ^ 31 then
    withStorage indices (fun _ => compressFormula indices hb values)
      (fun s hs hn hx => compressArray (Ks := Ks) UInt32 indices hb values (toNat_ofNatUSize_uint32 h1) s hs hn hx)
      (fun s hs hn hx => compressArray_eq (Ks := Ks) UInt32 indices hb values (toNat_ofNatUSize_uint32 h1) s hs hn hx)
  else if nI ≤ 2 ^ 63 then
    if h3 : nI ≤ USize.size then
      withStorage indices (fun _ => compressFormula indices hb values)
        (fun s hs hn hx => compressArray (Ks := Ks) UInt64 indices hb values
          (toNat_ofNatUSize_uint64_of_le h3) s hs hn hx)
        (fun s hs hn hx => compressArray_eq (Ks := Ks) UInt64 indices hb values
          (toNat_ofNatUSize_uint64_of_le h3) s hs hn hx)
    else compressFormula indices hb values
  else
    withStorage indices (fun _ => compressFormula indices hb values)
      (fun s hs hn hx => compressArray (Ks := Ks) Nat indices hb values (fun v _ => toNat_ofNatUSize_nat v _)
        s hs hn hx)
      (fun s hs hn hx => compressArray_eq (Ks := Ks) Nat indices hb values
        (fun v _ => toNat_ofNatUSize_nat v _) s hs hn hx)

/-- `compress` is its formula. -/
theorem compress_eq (indices : IndexArray n) (hb : indices.Bounded nI) (values : Tensor X (Fin n)) :
    compress (Ks := Ks) indices hb values = compressFormula indices hb values := by
  unfold compress
  split_ifs <;> first
    | rfl
    | exact withStorage_eq _ _ _ fun _ _ _ _ => compressArray_eq ..

/-! ### What `compress` is, on the representation

Each fact is about a pair `r` that is `compressFormula …` (`hr`), so that it transfers to `compress` by
`compress_eq` without rewriting a dependent type. -/

section Facts

variable (indices : IndexArray n) (hb : indices.Bounded nI) (values : Tensor X (Fin n))
  {r : (p : SparseVector.Pattern nI) × Tensor X (Fin p.nnz)}

/-- The value at the `j`-th position of `compress` is the fold of the entries stored there. -/
theorem getElem_snd_of_eq_formula (hr : r = compressFormula indices hb values) (j : Fin r.1.nnz) :
    r.2[j] = condFold indices values r.1.indices.table[j] 0 := by
  subst hr
  refine (Tensor.Lemmas.getElem_ofFn _ j).trans ?_
  congr 1
  exact (getElem_keptIndices nI _ j).symm

/-- `compress` has a position exactly where `indices` has an entry. -/
theorem exists_indices_of_eq_formula (hr : r = compressFormula indices hb values) (p : Nat) :
    (∃ j : Fin r.1.nnz, r.1.indices.table[j] = p) ↔ ∃ k : Fin n, indices[k] = p := by
  subst hr
  exact exists_compressedIndices_iff indices hb p

/-- The value at the `j`-th position of `compress`, `compress indices hb values`. -/
theorem getElem_compress (j : Fin (compress (Ks := Ks) indices hb values).1.nnz) :
    (compress (Ks := Ks) indices hb values).2[j] =
      condFold indices values (compress (Ks := Ks) indices hb values).1.indices.table[j] 0 :=
  getElem_snd_of_eq_formula indices hb values (compress_eq indices hb values) j

/-- `compress` has a position exactly where `indices` has an entry. -/
theorem exists_indices_compress_iff (p : Nat) :
    (∃ j : Fin (compress (Ks := Ks) indices hb values).1.nnz,
      (compress (Ks := Ks) indices hb values).1.indices.table[j] = p) ↔ ∃ k : Fin n, indices[k] = p :=
  exists_indices_of_eq_formula indices hb values (compress_eq indices hb values) p

end Facts

end Dispatch

end CooTensor.Internal

end NumLean
