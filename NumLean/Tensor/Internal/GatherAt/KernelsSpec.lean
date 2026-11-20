module

public import NumLean.Tensor.Internal.GatherAt.Kernels
public import NumLean.Storage.IndexIntegerLemmas

/-!
# What `Tensor.Internal.gatherAtKernel` computes

Entry `k` of a result of `gatherAtKernel` is the entry `xs[idx[k]]` of the gathered tensor, `idx[k]` being the
value of the entry read at `k.toUSize` (`getElem_gatherAtKernel`). The values are moved, not computed, so the
statement holds for every entry type `X` with the kernel's instances. The proof is that of
`Tensor.Lemmas.getElem_gather`: the entries agree component by component (`HasFlatRepr.ext`), component `j` of
block `k` of the result is the read of `xs.data` at `b + j.toUSize` (`ArrayType.get_ofFnBlocks`), and the
`USize` position of the block base `idx[k] * nX` and of the component are exact by the size test of the
kernel (`hfit`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open NumLean.Tensor.Lemmas

open IndexInteger IndexArray.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {ι : Type} [IndexInteger ι] {m n : Nat}

/-- A result of `gatherAtKernel` has passed the size test: no size or product wraps. -/
theorem fit_of_gatherAtKernel_eq_some (s : Store ι) (hs : IndexInteger.size s = m) (xs : Tensor X (Fin n))
    (hb : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), toNat (IndexInteger.uget s k hk) < n) {t : Tensor X (Fin m)}
    (ht : gatherAtKernel s hs xs hb = some t) :
    nX < USize.size ∧ n * nX < USize.size ∧ m < USize.size ∧ n < USize.size := by
  unfold gatherAtKernel at ht
  split at ht
  · assumption
  · cases ht

/-- Entry `k` of a result of `gatherAtKernel` is the entry of `xs` at the index that the store holds at
`k`. -/
theorem getElem_gatherAtKernel (s : Store ι) (hs : IndexInteger.size s = m) (xs : Tensor X (Fin n))
    (hb : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), toNat (IndexInteger.uget s k hk) < n) {t : Tensor X (Fin m)}
    (ht : gatherAtKernel s hs xs hb = some t) (k : Fin m) :
    t[k] = xs[(⟨toNat (IndexInteger.uget s k.1.toUSize (toNat_toUSize_lt_size s m k.1 hs.ge
        (fit_of_gatherAtKernel_eq_some s hs xs hb ht).2.2.1 k.2)),
      hb _ _⟩ : Fin n)] := by
  have hfit := fit_of_gatherAtKernel_eq_some s hs xs hb ht
  unfold gatherAtKernel at ht
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at ht
  obtain rfl := Option.some.inj ht
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  rw [Tensor.Lemmas.getComp_getElem_eq_get, Tensor.Lemmas.getComp_getElem_eq_get]
  refine (ArrayType.get_ofFnBlocks (Ks := Ks) m nX _ _ k ⟨j, hj⟩ _).trans ?_
  -- the exact `USize` position of the block base and of the component
  have hk := toNat_toUSize_lt_size s m k.1 hs.ge hfit.2.2.1 k.2
  have he := hb _ hk
  have e1 : (toUSize (IndexInteger.uget s k.1.toUSize hk)).toNat = toNat (IndexInteger.uget s k.1.toUSize hk) :=
    toNat_toUSize _ (by have := hfit.2.2.2; omega)
  have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
  have hxn : (toNat (IndexInteger.uget s k.1.toUSize hk) + 1) * nX ≤ n * nX := Nat.mul_le_mul_right nX he
  rw [Nat.succ_mul] at hxn
  have e2 : (toUSize (IndexInteger.uget s k.1.toUSize hk) * nX.toUSize).toNat = toNat (IndexInteger.uget s k.1.toUSize hk) * nX := by
    rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; have := hfit.2.1; omega), e1, hw]
  have hj' : j.toUSize.toNat = j := USize.toNat_toUSize_of_lt _ (Nat.lt_trans hj hfit.1)
  have epos : (toUSize (IndexInteger.uget s k.1.toUSize hk) * nX.toUSize + j.toUSize).toNat =
      toNat (IndexInteger.uget s k.1.toUSize hk) * nX + j := by
    rw [USize.toNat_add_of_lt_size (by rw [e2, hj']; have := hfit.2.1; omega), e2, hj']
  dsimp only
  rw [ArrayType.uget_eq]
  exact ArrayType.get_congr _ epos _ _

end Tensor.Internal

end NumLean
