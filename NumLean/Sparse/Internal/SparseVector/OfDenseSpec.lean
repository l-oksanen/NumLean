module

public import NumLean.Sparse.Internal.SparseVector.Kernels
public import NumLean.Sparse.Internal.SparseVector.OfDense
public import NumLean.Sparse.SparseVectorPattern
public import Mathlib.Data.List.GetD
public import NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas

/-!
# The compaction kernel of `SparseVector.ofDense`: its specification

`compactKernel κ x` (`Internal/SparseVector/Kernels.lean`) walks the positions `k < nI` of a dense tensor `x`
once, and for each position whose entry is not `0` pushes the position (as an entry of `κ`) onto a store and
the entry (one whole `X`, `HasFlatRepr.push`) onto the flat values. Its meaning is that the pushed positions
are the kept positions `keptPositions nI q`, `q k = !(x[fromFin k] == 0)`, in increasing order, and the values
are the entries there. This file proves it, stated on the dense tensor and the representation (the `Storage`
of the indices and the flat values), without `SparseVector`:

* `CompactsTo c x`: the number of entries of `c` is the number of kept positions, entry `j` of its indices is
  the position `(keptPositions nI q)[j]`, and block `j` of its values is `x` at that position;
* `compactKernel_spec`: `compactKernel κ x` compacts `x`, when the entry type `κ` holds the positions
  (`hκ : ∀ k < nI, toNat (ofNat k : κ) = k`) and `nI < USize.size` (so that every position of the result is read
  by a `USize`: the logic has no bound on the size of a store, and `IndexInteger` reads only at `USize`);
* `compactStorage_spec`: the same for `compactStorage x`, each of its three branches with its `hκ` from the laws
  of `IndexInteger` (`toNat_ofNat` below `2 ^ 31`, `toNat_ofNat_uint64` below `2 ^ 63`, `toNat_ofNat_nat`).

The proof is an invariant of `compactLoop` over the position `k`: the pushed positions are `(List.range k).filter P`
(`P m` the keptness of the position `m`, `false` from `nI` on), so that a step either leaves them (`e == 0`) or
appends `k`, and the loop ends at `k = nI` with the kept positions.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v

section Compact

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {I : Type*} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X] [BEq X]

/-- The kept positions of a dense tensor: those whose entry is not `0` (`!(x[i] == 0)`), in increasing order. -/
abbrev keptOfDense (x : Tensor X I) : List (Fin nI) :=
  keptPositions nI fun k => !(x[(fromFin k : I)] == 0)

/-- `c` is the compaction of `x`: the number of entries is the number of kept positions, entry `j` of the
indices is the `j`-th kept position, and block `j` of the values is the entry of `x` at it. -/
structure CompactsTo (c : Compacted Ks nX) (x : Tensor X I) : Prop where
  nnz_eq : c.nnz = (keptOfDense x).length
  indices_get : ∀ (j : Nat) (hj : j < (keptOfDense x).length),
    c.indices.get ⟨j, nnz_eq ▸ hj⟩ = ((keptOfDense x)[j]).1
  values_get : ∀ (j : Nat) (hj : j < (keptOfDense x).length),
    HasFlatRepr.get (X := X) c.values (j * nX)
        (by rw [c.size_values, nnz_eq]; exact Nat.mul_add_le_mul_of_lt _ hj) =
      x[(fromFin (keptOfDense x)[j] : I)]

/-- The keptness of the position `m` as a function of `Nat`: `false` from `nI` on. -/
private def keptNat (x : Tensor X I) (m : Nat) : Bool :=
  if h : m < nI then !(x[(fromFin ⟨m, h⟩ : I)] == 0) else false

/-- The entry of `x` at the position `m`, `0` from `nI` on. -/
private def entryNat (x : Tensor X I) (m : Nat) : X :=
  if h : m < nI then x[(fromFin ⟨m, h⟩ : I)] else 0

omit [Zero X] [BEq X] in
/-- The entry of `x` at the position `k` is the block of its flat data at `k * nX`. -/
private theorem getElem_fromFin_eq_get (x : Tensor X I) (k : Nat) (hk : k < nI)
    (h : k * nX + nX ≤ ArrayType.size x.data) :
    x[(fromFin ⟨k, hk⟩ : I)] = HasFlatRepr.get (X := X) x.data (k * nX) h := by
  simp only [Tensor.getElem_eq_get, Tensor.get, Tensor.offset, IndexType.toFin_fromFin]

omit [HasDefaultFlatRepr X Ks] [Zero X] [BEq X] in
/-- Reading a block at two equal offsets gives the same `X`. -/
private theorem get_congr_offset (ks : Ks) {off off' : Nat} (h : off = off')
    (h1 : off + nX ≤ ArrayType.size ks) (h2 : off' + nX ≤ ArrayType.size ks) :
    HasFlatRepr.get (X := X) ks off h1 = HasFlatRepr.get ks off' h2 := by
  subst h; rfl

/-- The kept positions as the `Nat`s `m < nI` with `keptNat`. -/
private theorem map_keptOfDense (x : Tensor X I) :
    (keptOfDense x).map (·.1) = (List.range nI).filter (keptNat x) := by
  unfold keptOfDense keptPositions
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  apply List.filter_congr
  intro k _
  simp [keptNat, k.2]

/-- The invariant of the loop: the store `idx` holds the positions `A` and `vals` their entries, a block each. -/
private structure Inv {κ : Type} [IndexInteger κ] (x : Tensor X I) (A : List Nat) (idx : Store κ)
    (vals : Ks) : Prop where
  size_eq : size idx = A.length
  vals_size : ArrayType.size vals = size idx * nX
  idx_get : ∀ (j : Nat) (hj : j < size idx), (wrap idx rfl).get ⟨j, hj⟩ = A.getD j 0
  vals_get : ∀ (j : Nat) (hj : j < size idx),
    HasFlatRepr.get (X := X) vals (j * nX) (by rw [vals_size]; exact Nat.mul_add_le_mul_of_lt _ hj) =
      entryNat x (A.getD j 0)

private theorem length_filter_range_le (P : Nat → Bool) (k : Nat) :
    ((List.range k).filter P).length ≤ k :=
  (List.length_filter_le _ _).trans (List.length_range.le)

/-- **The loop invariant.** From the position `k` on, with the positions `(List.range k).filter keptNat` pushed,
`compactLoop` ends with the kept positions `(List.range nI).filter keptNat` pushed. -/
private theorem compactLoop_inv {κ : Type} [IndexInteger κ] (x : Tensor X I)
    (hκ : ∀ m, m < nI → toNat (ofNat m : κ) = m) (hI : nI < USize.size) :
    ∀ (d k : Nat) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX),
      nI - k = d → k ≤ nI → Inv x ((List.range k).filter (keptNat x)) idx vals →
      Inv x ((List.range nI).filter (keptNat x))
        (compactLoop (X := X) (κ := κ) x.data x.size_data k idx vals hv).1.1
        (compactLoop (X := X) (κ := κ) x.data x.size_data k idx vals hv).1.2 := by
  intro d
  induction d with
  | zero =>
    intro k idx vals hv hd hk hinv
    have hk' : k = nI := by omega
    subst hk'
    rw [compactLoop]
    simpa only [Nat.lt_irrefl, ↓reduceDIte] using hinv
  | succ d ih =>
    intro k idx vals hv hd hk hinv
    have hk' : k < nI := by omega
    have hoff : k * nX + nX ≤ ArrayType.size x.data := by
      rw [x.size_data]; exact Nat.mul_add_le_mul_of_lt _ hk'
    have hex : x[(fromFin ⟨k, hk'⟩ : I)] = HasFlatRepr.get (X := X) x.data (k * nX) hoff :=
      getElem_fromFin_eq_get x k hk' hoff
    have hP : keptNat x k = !(HasFlatRepr.get (X := X) x.data (k * nX) hoff == 0) := by
      simp only [keptNat, hk', ↓reduceDIte, hex]
    have hE : entryNat x k = HasFlatRepr.get (X := X) x.data (k * nX) hoff := by
      simp only [entryNat, hk', ↓reduceDIte, hex]
    have hAle := length_filter_range_le (keptNat x) k
    rw [compactLoop]
    simp only [hk', ↓reduceDIte]
    split
    · rename_i he
      have hP' : keptNat x k = false := by rw [hP, he]; rfl
      refine ih (k + 1) idx vals hv (by omega) (by omega) ?_
      rw [List.range_succ, List.filter_append]
      simpa [hP'] using hinv
    · rename_i he
      have hP' : keptNat x k = true := by rw [hP]; simpa using he
      refine ih (k + 1) _ _ _ (by omega) (by omega) ?_
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, hP', ↓reduceIte]
      have hsz := hinv.size_eq
      have hU : ∀ j, j ≤ k → j < USize.size := fun j hj => by omega
      have hvs : ArrayType.size (HasFlatRepr.push (X := X) vals
          (HasFlatRepr.get (X := X) x.data (k * nX) hoff)) = (size (push idx (ofNat k)) * nX) := by
        rw [HasFlatRepr.size_push, size_push, hinv.vals_size]
        exact (Nat.succ_mul _ _).symm
      refine ⟨?_, hvs, ?_, ?_⟩
      · simp [size_push, hsz]
      · intro j hj
        by_cases hjs : j < size idx
        · rw [get_wrap_push_lt idx _ j hj hjs (hU j (by omega)), hinv.idx_get j hjs,
            List.getD_append _ _ _ _ (by omega)]
        · have hj' : j = size idx := by rw [size_push] at hj; omega
          rw [get_wrap_push_size idx _ j hj hj' (hU j (by omega)), hκ k hk', List.getD_append_right _ _ _ _ (by omega)]
          simp [hj', hsz]
      · intro j hj
        by_cases hjs : j < size idx
        · rw [HasFlatRepr.get_push_lt vals (j * nX) _
            (by rw [hinv.vals_size]; exact Nat.mul_add_le_mul_of_lt _ hjs), hinv.vals_get j hjs, List.getD_append _ _ _ _ (by omega)]
        · have hj' : j = size idx := by rw [size_push] at hj; omega
          have hoffj : j * nX = ArrayType.size vals := by rw [hj', hinv.vals_size]
          rw [get_congr_offset _ hoffj _ (HasFlatRepr.size_add_le_size_push _ _),
            HasFlatRepr.get_push_eq, List.getD_append_right _ _ _ _ (by omega)]
          simp only [hj', hsz, Nat.sub_self, List.getD_cons_zero]
          exact hE.symm

/-- A store and values with the invariant at the kept positions are the compaction. -/
private theorem compactsTo_of_inv {κ : Type} [IndexInteger κ] (x : Tensor X I)
    (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX })
    (hinv : Inv x ((List.range nI).filter (keptNat x)) r.1.1 r.1.2) :
    CompactsTo (⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩ : Compacted Ks nX) x := by
  have hL := map_keptOfDense x
  have hlen : size r.1.1 = (keptOfDense x).length := by
    rw [hinv.size_eq, ← hL, List.length_map]
  refine ⟨hlen, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < size r.1.1 := hlen ▸ hj
    refine (hinv.idx_get j hj').trans ?_
    rw [← hL, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  · have hj' : j < size r.1.1 := hlen ▸ hj
    refine (hinv.vals_get j hj').trans ?_
    rw [← hL, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    simp only [entryNat, (keptOfDense x)[j].2, ↓reduceDIte]

/-- **The compaction kernel.** If the entry type `κ` holds every position below `nI` and `nI < USize.size`, the
result of `compactKernel κ x` has the kept positions of `x`, in order, with their entries. -/
theorem compactKernel_spec (κ : Type) [IndexInteger κ] (x : Tensor X I)
    (hκ : ∀ m, m < nI → toNat (ofNat m : κ) = m) (hI : nI < USize.size) :
    CompactsTo (compactKernel (Ks := Ks) κ x) x :=
  compactsTo_of_inv x _ (compactLoop_inv x hκ hI nI 0 (emptyWithCapacity 0)
    (ArrayType.emptyWithCapacity 0)
    (by rw [size_emptyWithCapacity, ArrayType.size_emptyWithCapacity, Nat.zero_mul]) (by omega)
    (Nat.zero_le _)
    ⟨by simp [size_emptyWithCapacity], by simp [size_emptyWithCapacity, ArrayType.size_emptyWithCapacity],
      fun j hj => by simp [size_emptyWithCapacity] at hj,
      fun j hj => by simp [size_emptyWithCapacity] at hj⟩)

/-- **`compactStorage`.** The compaction in the entry type that `nI` chooses: each of the three branches has its
`hκ` from the laws of `IndexInteger`. -/
theorem compactStorage_spec (x : Tensor X I) (hI : nI < USize.size) :
    CompactsTo (compactStorage (Ks := Ks) x) x := by
  unfold compactStorage
  split_ifs with h1 h2
  · exact compactKernel_spec UInt32 x (fun m hm => IndexInteger.toNat_ofNat m (by omega)) hI
  · exact compactKernel_spec UInt64 x (fun m hm => toNat_ofNat_uint64 m (by omega)) hI
  · exact compactKernel_spec Nat x (fun m _ => toNat_ofNat_nat m) hI

/-! ### `ofDense` -/

/-- The kept positions of `x` as a sparse pattern and the values there, by the formula: the indices are
`IndexArray.ofFn nI …` (the storage is chosen from the bound `nI`), the values are `Tensor.ofFn` of the kept
entries. The meaning of `ofDense`, and its branch where `nI` does not fit a `USize`. `nospecialize`: it is the cold
branch, called once, so that the compiled `ofDense` has no copy of it. -/
@[noinline, nospecialize] def ofDenseFormula (x : Tensor X I) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  let kept := keptOfDense x
  ⟨⟨kept.length, keptIndices nI _, sorted_keptIndices nI _, bounded_keptIndices nI _⟩,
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
    (hi : ∀ j : Fin p.nnz, p.indices[j] = q.indices[(⟨j.1, hn ▸ j.2⟩ : Fin q.nnz)])
    (hv : ∀ j : Fin p.nnz, v[j] = w[(⟨j.1, hn ▸ j.2⟩ : Fin q.nnz)]) :
    (⟨p, v⟩ : (p : Pattern nI) × Tensor X (Fin p.nnz)) = ⟨q, w⟩ := by
  obtain ⟨n, a, hs, hb⟩ := p
  obtain ⟨m, b, hs', hb'⟩ := q
  simp only at hn
  subst hn
  have hab : a = b := IndexArray.ext hi
  subst hab
  have hvw : v = w := Tensor.ext fun j => hv j
  subst hvw
  rfl

/-- The kept positions and their entries, as a pattern and its values: the compaction kernel in the entry type
that `nI` chooses, `compactStorage`, if `nI` fits a `USize`, and the formula otherwise. The indices are the
store of the kernel, the values its flat data; sortedness and boundedness are proved from the spec of the kernel
(`compactStorage_spec`): its positions are the kept ones, in increasing order. There is no input array of
indices, and the loop counts with `Nat` and writes `ofNat k`, exact in the width that `nI` chooses. -/
@[inline] def ofDense (x : Tensor X I) : (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  if hI : nI < USize.size then
    let c := compactStorage (Ks := Ks) x
    let hc := compactStorage_spec (Ks := Ks) x hI
    ⟨⟨c.nnz, (Quot.mk _ c.indices : IndexArray c.nnz),
        (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz hc.nnz_eq _
          fun j => hc.indices_get j.1 (hc.nnz_eq ▸ j.2)).1,
        (sorted_bounded_of_entries _ (pairwise_keptPositions nI _) c.nnz hc.nnz_eq _
          fun j => hc.indices_get j.1 (hc.nnz_eq ▸ j.2)).2⟩,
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
      rw [Tensor.getElem_ofFn]
      rfl
  · rfl

end Compact

end SparseVector.Internal

end NumLean
