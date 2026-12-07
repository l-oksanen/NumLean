/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.Sparse.Internal.SparseVector.OfDenseFormula
public import NumLean.Sparse.SparseVector.Pattern

/-!
# `SparseVector.ofDense`: the formula and the dispatch

The kept positions of a dense tensor and the values there, as a pattern and its values (`ofDense`, the run-time body
of `SparseVector.ofDense`): the compaction kernel in the entry type that `nI` chooses (`compactStorage`) if the
sizes fit a `USize` (`CompactFit`), and the cold formula `ofDenseFormula` (`IndexArray.ofFn` of the kept positions,
`Tensor.ofFn` of the kept entries) otherwise. `ofDense_eq` says that `ofDense` is its formula. Sortedness and
boundedness of the indices are proved from the specification of the kernel (`compactStorage_spec` of
`KernelsSpec.lean`) through `sorted_bounded_of_entries`; `sigma_eq_of_entries` compares two such results entry by
entry.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v

section Dispatch

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {I : Type*} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X] [BEq X]

/-- The kept positions of `x` as a sparse pattern and the values there, by the formula: the indices are
`IndexArray.ofFn nI …` (the storage is chosen from the bound `nI`), the values are `Tensor.ofFn` of the kept
entries. The meaning of `ofDense`, and its branch where the sizes do not fit a `USize`. `nospecialize`: it is the cold
branch, called once, so that the compiled `ofDense` has no copy of it. -/
@[noinline, nospecialize] def ofDenseFormula (x : Tensor X I) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  let kept := keptOfDense x
  ⟨⟨kept.length, ⟨keptIndices nI _, bounded_keptIndices nI _⟩, sorted_keptIndices nI _⟩,
    Tensor.ofFn fun j => x[(fromFin kept[j] : I)]⟩

omit [Zero X] [BEq X] in
/-- An array whose entries are the kept positions is sorted and bounded: the entries are strictly increasing
(`pairwise_keptPositions`) and below `nI`. -/
theorem sorted_bounded_of_entries (kept : List (Fin nI)) (hp : kept.Pairwise (· < ·)) (n : Nat)
    (hn : n = kept.length) (a : IndexArray n) (ha : ∀ j : Fin n, a[j] = (kept[j.1]'(hn ▸ j.2)).1) :
    a.Sorted 0 n ∧ a.Bounded nI := by
  subst hn
  refine ⟨fun i j _ hij _ => ?_, fun j => ?_⟩
  · rw [ha, ha]
    exact List.pairwise_iff_getElem.mp hp i j i.2 j.2 hij
  · rw [ha]
    exact (kept[j.1]).2

omit [Zero X] [BEq X] in
/-- Two sigma values of a pattern and its values are equal when the numbers of entries, the indices and the
values agree entry by entry. -/
theorem sigma_eq_of_entries {p q : Pattern nI} (v : Tensor X (Fin p.nnz)) (w : Tensor X (Fin q.nnz))
    (hn : p.nnz = q.nnz)
    (hi : ∀ j : Fin p.nnz, p.indices.table[j] = q.indices.table[(⟨j.1, hn ▸ j.2⟩ : Fin q.nnz)])
    (hv : ∀ j : Fin p.nnz, v[j] = w[(⟨j.1, hn ▸ j.2⟩ : Fin q.nnz)]) :
    (⟨p, v⟩ : (p : Pattern nI) × Tensor X (Fin p.nnz)) = ⟨q, w⟩ := by
  obtain ⟨n, ⟨a, hb⟩, hs⟩ := p
  obtain ⟨m, ⟨b, hb'⟩, hs'⟩ := q
  simp only at hn
  subst hn
  have hab : a = b := IndexArray.Lemmas.ext hi
  subst hab
  have hvw : v = w := Tensor.Lemmas.ext fun j => hv j
  subst hvw
  rfl

/-- The kept positions and their entries, as a pattern and its values: the compaction kernel in the entry type
that `nI` chooses, `compactStorage`, if the sizes fit a `USize` (`CompactFit`), and the formula otherwise. The indices are the
store of the kernel, the values its flat data; sortedness and boundedness are proved from the spec of the kernel
(`compactStorage_spec`): its positions are the kept ones, in increasing order. There is no input array of
indices, and the loop counts with a `USize` and writes `ofNatUSize k`, exact in the width that `nI` chooses; the
size test is `CompactFit` (`nI`, `nX` and `nI * nX` fit a `USize`). `SparseVector.ofDenseImpl`, the run-time body of
`SparseVector.ofDense`, is this definition. -/
@[inline] def ofDense (x : Tensor X I) : (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  if hI : CompactFit nI nX then
    let c := compactStorage (Ks := Ks) x hI
    let hc := compactStorage_spec (Ks := Ks) x hI
    ⟨⟨c.nnz, ⟨(Quot.mk _ c.indices : IndexArray c.nnz),
          (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz hc.nnz_eq _
            fun j => hc.indices_get j.1 (hc.nnz_eq ▸ j.2)).2⟩,
        (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz hc.nnz_eq _
          fun j => hc.indices_get j.1 (hc.nnz_eq ▸ j.2)).1⟩,
      ⟨c.values, c.size_values⟩⟩
  else ofDenseFormula x

/-- `ofDense` is its formula. -/
theorem ofDense_eq (x : Tensor X I) : ofDense (Ks := Ks) x = ofDenseFormula x := by
  unfold ofDense
  split
  · rename_i hI
    have hc := compactStorage_spec (Ks := Ks) x hI
    refine sigma_eq_of_entries _ _ hc.nnz_eq (fun j => ?_) (fun j => ?_)
    · refine (hc.indices_get j.1 (hc.nnz_eq ▸ j.2)).trans ?_
      show _ = (keptIndices nI _)[(⟨j.1, _⟩ : Fin (keptPositions nI _).length)]
      rw [getElem_keptIndices]
      rfl
    · refine (hc.values_get j.1 (hc.nnz_eq ▸ j.2)).trans ?_
      rw [Tensor.Lemmas.getElem_ofFn]
      rfl
  · rfl

end Dispatch

end SparseVector.Internal

end NumLean
