/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.Internal.LayoutInjective

/-!
# The range of a bounded affine map

Lemmas on `FinHTupleMap.range`, `rangeNat`, `indexFun` and `rangeNatInv`: membership and bounds,
disjointness of the ranges of the constructors, and the inverse `rangeNatInv`. They prove statements
about the definitions of `NumLean/Index/Layout.lean`.
-/

@[expose] public section

namespace NumLean

namespace FinHTupleMap

variable {p q : HTuple.Profile} {src : HTuple Nat p} {dst : HTuple Nat q}

@[simp]
theorem Lemmas.indexFun_apply {m} (f : FinHTupleMap src h(m))
    (i : {i' // i' ∈ ((0 : HTuple Nat p)...src)}) :
    f.indexFun i = (f.eval i.1).toScalar := rfl

open NumLean.FinHTupleMap.Lemmas

theorem Lemmas.indexFun_injective {m} {f : FinHTupleMap src h(m)} (hf : f.Injective) :
    Function.Injective f.indexFun := by
  intro i j hij
  apply Subtype.ext
  have hfin : (FinHTuple.zeroRangeEquiv src i) = (FinHTuple.zeroRangeEquiv src j) := by
    apply hf
    apply FinHTuple.Lemmas.ext
    apply HTuple.Lemmas.toScalar_injective
    simpa [FinHTuple.zeroRangeEquiv, FinHTuple.ofEntry, indexFun] using hij
  exact congrArg FinHTuple.val hfin

theorem Lemmas.mem_rangeNat_iff_mem_range_indexFun {m}
    (f : FinHTupleMap src h(m)) (j : Nat) :
    j ∈ f.rangeNat ↔ j ∈ Set.range f.indexFun := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.val, ?_⟩, ?_⟩
    · exact FinHTuple.Lemmas.val_mem_zero_shape i
    · simpa [indexFun] using hi
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.1, ?_⟩, ?_⟩
    · exact (HTuple.Range.lt_of_mem_zero_range i.2)
    · simpa [indexFun] using hi

@[grind →, grind_htuple_order →]
theorem Lemmas.mem_range_lt {f : FinHTupleMap src dst} {i : HTuple Nat q} (h : i ∈ f.range) : i <ₑ dst := by
  rcases h with ⟨j, rfl⟩
  exact f.inBounds j.val j.isLt

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.mem_range_eval {f : FinHTupleMap src dst} {i : FinHTuple src} : f i ∈ f.range := by
  simp [range]

@[grind →, grind_htuple_order →]
theorem Lemmas.mem_rangeNat_lt {f : FinHTupleMap src h(m)} {i : Nat} (h : i ∈ f.rangeNat) : i < m := by
  rcases h with ⟨j, rfl⟩
  have hb := f.inBounds j.val j.isLt
  change f.toHTupleMap.eval j.val <ₑ h(m) at hb
  change (f.toHTupleMap.eval j.val).toScalar < m
  cases hfi : f.toHTupleMap.eval j.val with
  | leaf x => simpa [hfi] using hb

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.mem_rangeNat_eval {m} {f : FinHTupleMap src h(m)} {i : FinHTuple src} :
    (f i : Nat) ∈ f.rangeNat := by
  simp [rangeNat]

section Disjoint

theorem Lemmas.disjoint_range_of_eval_ne {p' : HTuple.Profile} {src' : HTuple Nat p'}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src' dst}
    (h : ∀ i : FinHTuple src, ∀ j : FinHTuple src', f i ≠ g j) :
    Disjoint f.range g.range := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  exact h i j hj.symm

@[grind ←]
theorem Lemmas.disjoint_range_point {i j : HTuple Nat p}
    {hi : i <ₑ src} {hj : j <ₑ src} (hij : i ≠ j) :
    Disjoint (point src i hi).range (point src j hj).range := by
  apply disjoint_range_of_eval_ne
  intro x y hxy
  exact hij (by simpa [point] using hxy)

@[grind ←]
theorem Lemmas.disjoint_range_pair_left {p' q' p₀ p₁ : HTuple.Profile}
    {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    {src₀ : HTuple Nat p₀} {src₁ : HTuple Nat p₁}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src₀ dst}
    {f' : FinHTupleMap src' dst'} {g' : FinHTupleMap src₁ dst'}
    (hfg : Disjoint f.range g.range) :
    Disjoint (f.pair f').range (g.pair g').range := by
  apply disjoint_range_of_eval_ne
  intro i j hij
  cases i with | mk ival hi =>
  cases j with | mk jval hj =>
  cases ival with | prod il ir =>
  cases jval with | prod jl jr =>
  have hfst : f (⟨il, hi.1⟩ : FinHTuple src) = g (⟨jl, hj.1⟩ : FinHTuple src₀) := by
    simpa using congrArg HTuple.fst hij
  exact Set.disjoint_left.mp hfg mem_range_eval (by
    refine ⟨⟨jl, hj.1⟩, ?_⟩
    exact hfst.symm)

@[grind ←]
theorem Lemmas.disjoint_range_pair_right {p' q' p₀ p₁ : HTuple.Profile}
    {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    {src₀ : HTuple Nat p₀} {src₁ : HTuple Nat p₁}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src₀ dst}
    {f' : FinHTupleMap src' dst'} {g' : FinHTupleMap src₁ dst'}
    (hfg : Disjoint f'.range g'.range) :
    Disjoint (f.pair f').range (g.pair g').range := by
  apply disjoint_range_of_eval_ne
  intro i j hij
  cases i with | mk ival hi =>
  cases j with | mk jval hj =>
  cases ival with | prod il ir =>
  cases jval with | prod jl jr =>
  have hsnd : f' (⟨ir, hi.2⟩ : FinHTuple src') = g' (⟨jr, hj.2⟩ : FinHTuple src₁) := by
    simpa using congrArg HTuple.snd hij
  exact Set.disjoint_left.mp hfg mem_range_eval (by
    refine ⟨⟨jr, hj.2⟩, ?_⟩
    exact hsnd.symm)

@[grind ←]
theorem Lemmas.disjoint_range_comp_of_injective {p₀ : HTuple.Profile} {src₀ : HTuple Nat p₀}
    {mid : HTuple Nat q} {r : HTuple.Profile} {dst₀ : HTuple Nat r}
    {f : FinHTupleMap src mid} {g : FinHTupleMap src₀ mid} {h : FinHTupleMap mid dst₀}
    (hfg : Disjoint f.range g.range) (hh : h.Injective) :
    Disjoint (h.comp f).range (h.comp g).range := by
  apply disjoint_range_of_eval_ne
  intro i j hij
  have hmid : f i = g j := by
    have hfin : h.evalFin ⟨f i, f.inBounds i i.isLt⟩ =
        h.evalFin ⟨g j, g.inBounds j j.isLt⟩ := by
      apply FinHTuple.Lemmas.ext
      simpa [evalFin] using hij
    exact congrArg FinHTuple.val (hh hfin)
  exact Set.disjoint_left.mp hfg mem_range_eval (by
    refine ⟨j, ?_⟩
    exact hmid.symm)

@[grind ←]
theorem Lemmas.disjoint_range_linearize {p₀ : HTuple.Profile} {src₀ : HTuple Nat p₀}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src₀ dst}
    (hfg : Disjoint f.range g.range) :
    Disjoint f.linearizeRowMajor.range g.linearizeRowMajor.range := by
  exact disjoint_range_comp_of_injective hfg (injective_rowMajorMap dst)

end Disjoint

@[grind _=_, grind_htuple_order _=_]
theorem Lemmas.mem_range_iff_mem_rangeNat
    {p} {src : HTuple Nat p}
    (map : FinHTupleMap src h(n)) (i : Nat) :
    h(i) ∈ map.range ↔ i ∈ map.rangeNat := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simpa using congrArg HTuple.toScalar hj
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    apply HTuple.Lemmas.toScalar_injective
    simpa using hj

@[grind ←, grind_htuple_order ←]
theorem Lemmas.rangeNatInv_lt_src (f : FinHTupleMap src h(m)) (i : Nat) (h : i ∈ f.rangeNat) :
    (f.rangeNatInv i h).val <ₑ src :=
  (f.rangeNatInv i h).isLt

theorem Lemmas.eval_rangeNatInv (f : FinHTupleMap src h(m)) (i : Nat) (h : i ∈ f.rangeNat) :
    (f (f.rangeNatInv i h) : Nat) = i := by
  exact Classical.choose_spec h

theorem Lemmas.rangeNatInv_eval (f : FinHTupleMap src h(m)) (i : FinHTuple src) (h : f.Injective) :
    f.rangeNatInv (f i) mem_rangeNat_eval = i := by
  apply h
  apply FinHTuple.Lemmas.ext
  apply HTuple.Lemmas.toScalar_injective
  simpa using (NumLean.FinHTupleMap.Lemmas.eval_rangeNatInv f) (f i) (by simp)

theorem Lemmas.mem_rangeNat_of_eval_eq (f : FinHTupleMap src h(m)) (t : FinHTuple src) {k : Nat}
    (hk : (f t : Nat) = k) : k ∈ f.rangeNat :=
  ⟨t, hk⟩

theorem Lemmas.rangeNatInv_eq_of_eval_eq (f : FinHTupleMap src h(m)) (hf : f.Injective)
    (t : FinHTuple src) {k : Nat} (hk : (f t : Nat) = k) (hmem : k ∈ f.rangeNat) :
    f.rangeNatInv k hmem = t := by
  subst hk; exact (NumLean.FinHTupleMap.Lemmas.rangeNatInv_eval f) t hf

@[simp]
theorem Lemmas.rangeNat_unitBatch {m} (f : FinHTupleMap src h(m)) :
    f.unitBatch.rangeNat = f.rangeNat := by
  ext k
  constructor
  · rintro ⟨⟨v, hv⟩, hk⟩
    cases v with | prod b i =>
    exact ⟨⟨i, hv.2⟩, by simpa using hk⟩
  · rintro ⟨⟨i, hi⟩, hk⟩
    exact ⟨⟨.prod h() i, ⟨trivial, hi⟩⟩, by simpa using hk⟩

theorem Lemmas.rangeNatInv_unitBatch {m} (f : FinHTupleMap src h(m)) (hf : f.Injective) (idx : Nat)
    (h : idx ∈ f.unitBatch.rangeNat) (h' : idx ∈ f.rangeNat) :
    f.unitBatch.rangeNatInv idx h =
      (⟨h(), trivial⟩ : FinHTuple h()).prod (f.rangeNatInv idx h') := by
  apply rangeNatInv_eq_of_eval_eq _ (injective_unitBatch hf)
  simpa [FinHTuple.prod] using (NumLean.FinHTupleMap.Lemmas.eval_rangeNatInv f) idx h'

theorem Lemmas.mem_rangeNat_rowMajorIndex (shape : HTuple Nat p) (i : HTuple Nat p)
    (hi : i <ₑ shape) :
    i.rowMajorIndex shape ∈ (rowMajorMap shape).rangeNat := by
  exact ⟨⟨i, hi⟩, by simp⟩

/-- The row-major map is onto `0...shape.numel`: every in-bounds flat index is in its range. -/
theorem Lemmas.mem_rangeNat_rowMajorMap (shape : HTuple Nat p) {idx : Nat} (hidx : idx < shape.numel) :
    idx ∈ (rowMajorMap shape).rangeNat := by
  obtain ⟨i, hi⟩ := (bijective_rowMajorMap shape).2 (⟨h(idx), by simpa using hidx⟩ : FinHTuple h(shape.numel))
  exact mem_rangeNat_of_eval_eq _ i (by simpa [evalFin] using congrArg (fun t => t.val.toScalar) hi)

@[simp]
theorem Lemmas.rangeNatInv_rowMajorMap (shape : HTuple Nat p) (i : FinHTuple shape) :
    (rowMajorMap shape).rangeNatInv (i.val.rowMajorIndex shape)
      (mem_rangeNat_rowMajorIndex shape i.val i.isLt) = i := by
  simpa using (NumLean.FinHTupleMap.Lemmas.rangeNatInv_eval (rowMajorMap shape)) i (injective_rowMajorMap shape)

theorem Lemmas.rangeNatInv_rowMajorIndex (shape : HTuple Nat p) (i : HTuple Nat p)
    (hi : i <ₑ shape) :
    (rowMajorMap shape).rangeNatInv (i.rowMajorIndex shape)
      (mem_rangeNat_rowMajorIndex shape i hi) = ⟨i, hi⟩ := by
  simpa using (rangeNatInv_rowMajorMap shape (⟨i, hi⟩ : FinHTuple shape))

open Function in
theorem Lemmas.invFun_indexFun_eq_rangeNatInv {m}
    [Nonempty {i' // i' ∈ ((0 : HTuple Nat p)...src)}]
    (f : FinHTupleMap src h(m)) (j : Nat) (hj : j ∈ f.rangeNat) (hf : f.Injective) :
    invFun f.indexFun j =
      ⟨(f.rangeNatInv j hj).val, FinHTuple.Lemmas.val_mem_zero_shape _⟩ := by
  have hset : j ∈ Set.range f.indexFun := ((NumLean.FinHTupleMap.Lemmas.mem_rangeNat_iff_mem_range_indexFun f) j).1 hj
  apply indexFun_injective hf
  rw [Function.invFun_eq hset]
  simpa [indexFun] using ((NumLean.FinHTupleMap.Lemmas.eval_rangeNatInv f) j hj).symm

end FinHTupleMap

end NumLean
