module

public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# What the scatter kernel of the products computes

On the stores of the pointers and of the indices of a layout `L` (linked by `hlp` and `hlx`), entry `n` of
a result of `scatterProductKernel` is `L.foldInner n 0 fun acc o v => acc + v * x[o]`
(`getElem_scatterProductKernel`). The statement is exact for every `R` with `Zero`, `Add` and `Mul` and
no laws: the output entry `n` receives its additions in increasing stored position, from `0`, with the
stored value on the left, which is the order of `foldInner`. No distinctness of the stored indices is
used: two stored entries of a segment with the same index would add into `n` one after the other, as
`foldInner` does.

The proof is the scatter form of the walk theorem (`obs_segmentWalk_eq_foldInner`,
`Tensor/Internal/Compressed/SegmentLoop.lean`) with one step lemma: the step of the kernel
(`scatterProductStep`) at the stored position `k` of the segment `o` changes only the output entry of the inner
index `innerIndex k`, by adding `L.values[k] * x[o]`. The entry `n` is observed through `ArrayType.get`; that a
result `some y` has passed the size test is core's `Option.dite_none_right_eq_some`, and the scalar entries are
read as the elements of their storages (`Tensor.Lemmas.getElem_eq_get_data`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}

/-- **The scatter kernel adds in the order of `foldInner`.** On the stores `sp` of the pointers and `sx`
of the indices of `L` (linked by `hlp` and `hlx`), entry `n` of a result of `scatterProductKernel` with
the values of `L` is `L.foldInner n 0 fun acc o v => acc + v * x[o]`: the additions to the entry `n`
happen in increasing stored position, from `0`, the stored value on the left. `hb` is any proof (at the
dispatch, `IndexArray.Internal.toNat_uget_lt_of_entry_lt hlx L.pattern.bounded`). -/
theorem getElem_scatterProductKernel (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (x : Tensor R (Fin nOuter)) {y : Tensor R (Fin nInner)}
    (hy : scatterProductKernel sp hp sx hx hb L.values x = some y) (n : Fin nInner) :
    y[n] = L.foldInner n 0 fun acc o v => acc + v * x[o] := by
  unfold scatterProductKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hvals : ArrayType.size L.values.data = L.pattern.nnz := by rw [L.values.size_data, Nat.mul_one]
  have hxs : ArrayType.size x.data = nOuter := by rw [x.size_data, Nat.mul_one]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nInner }
  let load : (o : USize) → o.toNat < nOuter → R := fun o ho => ArrayType.uget x.data o (by rw [hxs]; exact ho)
  let obs : Fin nInner → σ → R := fun q s => ArrayType.get s.1 q.1 (by rw [s.2]; exact q.2)
  let s0 : σ := ⟨ArrayType.replicate nInner 0, ArrayType.size_replicate _ _⟩
  -- one step changes the slot of its inner index, by adding `v * x[o]`
  have hstep : ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nInner),
      obs q (scatterProductStep L.values.data hvals k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2)
        (load o.1.toUSize (USize.toNat_toUSize_lt_of_lt o.2 (hno ▸ nOuter.toUSize.toNat_lt_size))) s) =
        if L.innerIndex k = q then obs q s + L.values[k] * x[o] else obs q s := by
    intro o k s q
    have hj : (L.innerIndex k).1.toUSize.toNat = (L.innerIndex k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex k).2 hfit.2.2)
    have hxo : load o.1.toUSize (USize.toNat_toUSize_lt_of_lt o.2 (hno ▸ nOuter.toUSize.toNat_lt_size)) = x[o] := by
      simp only [load]
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data x o (by rw [x.size_data, Nat.mul_one]; exact o.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)) _ _
    have hvk : ArrayType.uget L.values.data k.1.toUSize
          (by rw [hvals]; exact USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size)) =
        L.values[k] := by
      rw [ArrayType.uget_eq, Tensor.Lemmas.getElem_eq_get_data L.values k (by rw [L.values.size_data, Nat.mul_one]; exact k.2)]
      exact ArrayType.get_congr _ (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1)) _ _
    rw [hxo]
    simp only [obs, scatterProductStep, ArrayType.uset_eq, ArrayType.uget_eq]
    rw [ArrayType.get_set]
    by_cases h : L.innerIndex k = q
    · have hjn : (L.innerIndex k).1.toUSize.toNat = q.1 := hj.trans (congrArg Fin.val h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hjn), ite_eq_left_of_eq_true _ _ (eq_true h)]
      congr 1
      · exact ArrayType.get_congr _ hjn _ _
      · congr 1
        rw [← hvk, ArrayType.uget_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (Fin.ext (hj.symm.trans e)))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  have key := obs_segmentWalk_eq_foldInner L sp hp sx hx hlp hlx hb' load
    (scatterProductStep L.values.data hvals) (no := nOuter.toUSize) (nx := L.pattern.nnz.toUSize) hno hnx
    hfit.2.2 obs (fun acc o v => acc + v * x[o]) hstep s0 n
  have h0n : obs n s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0n] at key
  rw [Tensor.Lemmas.getElem_eq_get_data _ n (by
    show n.1 < ArrayType.size (segmentWalkStart sp sx hx hb' load (scatterProductStep L.values.data hvals)
      nOuter.toUSize L.pattern.nnz.toUSize _ _ _ s0).1
    rw [(segmentWalkStart sp sx hx hb' load (scatterProductStep L.values.data hvals)
      nOuter.toUSize L.pattern.nnz.toUSize _ _ _ s0).2]; exact n.2)]
  exact key

end CompressedLayout.Internal

end NumLean
