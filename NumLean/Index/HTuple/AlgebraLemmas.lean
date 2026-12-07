/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.Algebra

/-!
# Lemmas of `Index/HTuple/Algebra.lean`

The theorems about the definitions and instances of `Index/HTuple/Algebra.lean` that they do not need
themselves.
-/

@[expose] public section

namespace NumLean

namespace HTuple

variable {α : Type u}
variable {R : Type v}

open NumLean.HTuple.Lemmas

section Transfer

/-! The pointwise algebra is transferred along the injective map `HTuple.get`, with the operations
of `Index/HTuple/Algebra.lean` as the data, so the compiled `+`, `*`, `•`, `npow` and casts are the
pointwise
functions defined there. -/

end Transfer

@[simp]
theorem Lemmas.natCast_eq_toScalar (n : Nat) : (n.cast : HTuple ℕ .leaf).toScalar = n := by rfl

@[simp]
theorem Lemmas.natCast_leaf (n : Nat) : (n : HTuple Nat .leaf) = .leaf n := rfl

/-- The dot product is the sum over the leaf selectors of the leafwise products. -/
theorem Lemmas.dot_eq_sum {β : Type v} [AddCommMonoid β] [SMul α β] {p : Profile}
    (x : HTuple α p) (y : HTuple β p) :
    x.dot y = ∑ i : Index p, x.get i • y.get i := by
  induction p with
  | unit =>
      cases x
      cases y
      have : IsEmpty (Index .unit) := ⟨fun i => nomatch i⟩
      simp [dot, dotWith]
  | leaf =>
      cases x with | leaf a =>
      cases y with | leaf b =>
      have : (Finset.univ : Finset (Index .leaf)) = {Index.leaf} := by
        ext i
        cases i
        simp
      simp [dot, dotWith, this]
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      rw [← Fintype.sum_equiv (Index.prodEquiv p q).symm
        (fun i => Sum.elim (fun i => x₀.get i • y₀.get i) (fun i => x₁.get i • y₁.get i) i) _
        (fun i => by cases i <;> rfl)]
      change dot x₀ y₀ + dot x₁ y₁ = _
      rw [hp, hq, Fintype.sum_sum_type]
      rfl

/-- Scaling the right argument of a dot product scales the resulting dot product. -/
theorem Lemmas.dot_smul_right {R : Type u} {S : Type v} {D : Type w}
    [Semiring R] [Monoid S] [AddCommMonoid D] [Module R D] [DistribSMul S D]
    [SMulCommClass R S D]
    {p : Profile} (idx : HTuple R p) (stride : HTuple D p) (s : S) :
    HTuple.dot idx (s • stride) = s • HTuple.dot idx stride := by
  simp [dot_eq_sum, Finset.smul_sum, smul_comm]

@[simp]
theorem Lemmas.dot_zero_left {R : Type u} {D : Type v} [Semiring R] [AddCommMonoid D] [Module R D]
    {p : Profile} (stride : HTuple D p) :
    HTuple.dot (0 : HTuple R p) stride = 0 := by
  simp [dot_eq_sum]

@[simp]
theorem Lemmas.dot_zero_right {R : Type u} {D : Type v} [Semiring R] [AddCommMonoid D] [Module R D]
    {p : Profile} (idx : HTuple R p) :
    HTuple.dot idx (0 : HTuple D p) = 0 := by
  simp [dot_eq_sum]

theorem Lemmas.dot_add_left {R : Type u} {D : Type v} [Semiring R] [AddCommMonoid D] [Module R D]
    {p : Profile} (idx idx' : HTuple R p) (stride : HTuple D p) :
    HTuple.dot (idx + idx') stride = HTuple.dot idx stride + HTuple.dot idx' stride := by
  simp [dot_eq_sum, add_smul, Finset.sum_add_distrib]

theorem Lemmas.dot_smul_left {R : Type u} {S : Type v} {D : Type w}
    [Semiring R] [Semiring S] [AddCommMonoid D]
    [Module R S] [Module S D] [Module R D] [IsScalarTower R S D]
    {p : Profile} (n : R) (idx : HTuple S p) (stride : HTuple D p) :
    HTuple.dot (n • idx) stride = n • HTuple.dot idx stride := by
  simp [dot_eq_sum, Finset.smul_sum, smul_assoc]

theorem Lemmas.dot_map_dot {R : Type u} {S : Type v} {D : Type w}
    [Semiring R] [Semiring S] [AddCommMonoid D]
    [Module R S] [Module S D] [Module R D] [IsScalarTower R S D]
    {p q : Profile} (idx : HTuple R q) (strides : HTuple (HTuple S p) q)
    (stride : HTuple D p) :
    HTuple.dot idx (HTuple.map (fun coord => HTuple.dot coord stride) strides) =
      HTuple.dot (HTuple.dot idx strides) stride := by
  induction q with
  | unit =>
      cases idx
      cases strides
      simpa [HTuple.dot, HTuple.dotWith] using (dot_zero_left stride).symm
  | leaf =>
      cases idx with | leaf i =>
      cases strides with | leaf coord =>
      simpa [HTuple.dot, HTuple.dotWith] using (dot_smul_left i coord stride).symm
  | prod q₀ q₁ h₀ h₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides with | prod strides₀ strides₁ =>
      change HTuple.dot idx₀ (HTuple.map (fun coord => HTuple.dot coord stride) strides₀) +
          HTuple.dot idx₁ (HTuple.map (fun coord => HTuple.dot coord stride) strides₁) =
        HTuple.dot (HTuple.dot idx₀ strides₀ + HTuple.dot idx₁ strides₁) stride
      rw [h₀ idx₀ strides₀, h₁ idx₁ strides₁]
      exact (dot_add_left (HTuple.dot idx₀ strides₀) (HTuple.dot idx₁ strides₁) stride).symm

theorem Lemmas.dot_map_prod_left {R : Type u} [Semiring R] {p q r : Profile}
    (idx : HTuple R r) (strides : HTuple (HTuple R p) r) :
    HTuple.dot idx (HTuple.map (fun x => HTuple.prod x (0 : HTuple R q)) strides) =
      HTuple.prod (HTuple.dot idx strides) 0 := by
  induction r with
  | unit =>
      cases idx
      cases strides
      rfl
  | leaf =>
      cases idx with | leaf i =>
      cases strides with | leaf stride =>
      change i • HTuple.prod stride (0 : HTuple R q) = HTuple.prod (i • stride) 0
      simp [HTuple.Lemmas.smul_prod]
  | prod r₀ r₁ h₀ h₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides with | prod strides₀ strides₁ =>
      change HTuple.dot idx₀ (HTuple.map (fun x => HTuple.prod x (0 : HTuple R q)) strides₀) +
          HTuple.dot idx₁ (HTuple.map (fun x => HTuple.prod x (0 : HTuple R q)) strides₁) =
        HTuple.prod (HTuple.dot idx₀ strides₀ + HTuple.dot idx₁ strides₁) 0
      rw [h₀ idx₀ strides₀, h₁ idx₁ strides₁]
      simp

theorem Lemmas.dot_map_prod_right {R : Type u} [Semiring R] {p q r : Profile}
    (idx : HTuple R r) (strides : HTuple (HTuple R q) r) :
    HTuple.dot idx (HTuple.map (fun x => HTuple.prod (0 : HTuple R p) x) strides) =
      HTuple.prod 0 (HTuple.dot idx strides) := by
  induction r with
  | unit =>
      cases idx
      cases strides
      rfl
  | leaf =>
      cases idx with | leaf i =>
      cases strides with | leaf stride =>
      change i • HTuple.prod (0 : HTuple R p) stride = HTuple.prod 0 (i • stride)
      simp [HTuple.Lemmas.smul_prod]
  | prod r₀ r₁ h₀ h₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides with | prod strides₀ strides₁ =>
      change HTuple.dot idx₀ (HTuple.map (fun x => HTuple.prod (0 : HTuple R p) x) strides₀) +
          HTuple.dot idx₁ (HTuple.map (fun x => HTuple.prod (0 : HTuple R p) x) strides₁) =
        HTuple.prod 0 (HTuple.dot idx₀ strides₀ + HTuple.dot idx₁ strides₁)
      rw [h₀ idx₀ strides₀, h₁ idx₁ strides₁]
      simp

theorem Lemmas.dot_map_prod_fst {R : Type u} {D : Type v} [Zero D] [Add D] [SMul R D]
    {p q r : Profile} (idx : HTuple R p)
    (strides : HTuple (HTuple D (.prod q r)) p) :
    HTuple.dot idx (HTuple.map HTuple.fst strides) = (HTuple.dot idx strides).fst := by
  induction p with
  | unit =>
      cases idx
      cases strides
      rfl
  | leaf =>
      cases idx with | leaf idx =>
      cases strides with | leaf stride =>
      cases stride with | prod stride₀ stride₁ =>
      rfl
  | prod p₀ p₁ hp₀ hp₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides with | prod strides₀ strides₁ =>
      change HTuple.dot idx₀ (HTuple.map HTuple.fst strides₀) +
          HTuple.dot idx₁ (HTuple.map HTuple.fst strides₁) =
        (HTuple.dot idx₀ strides₀ + HTuple.dot idx₁ strides₁).fst
      rw [hp₀ idx₀ strides₀, hp₁ idx₁ strides₁]
      cases HTuple.dot idx₀ strides₀ with | prod x₀ y₀ =>
      cases HTuple.dot idx₁ strides₁ with | prod x₁ y₁ =>
      rfl

theorem Lemmas.dot_map_prod_snd {R : Type u} {D : Type v} [Zero D] [Add D] [SMul R D]
    {p q r : Profile} (idx : HTuple R p)
    (strides : HTuple (HTuple D (.prod q r)) p) :
    HTuple.dot idx (HTuple.map HTuple.snd strides) = (HTuple.dot idx strides).snd := by
  induction p with
  | unit =>
      cases idx
      cases strides
      simp [HTuple.dot, HTuple.dotWith]
  | leaf =>
      cases idx with | leaf idx =>
      cases strides with | leaf stride =>
      cases stride with | prod stride₀ stride₁ =>
      rfl
  | prod p₀ p₁ hp₀ hp₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides with | prod strides₀ strides₁ =>
      change HTuple.dot idx₀ (HTuple.map HTuple.snd strides₀) +
          HTuple.dot idx₁ (HTuple.map HTuple.snd strides₁) =
        (HTuple.dot idx₀ strides₀ + HTuple.dot idx₁ strides₁).snd
      rw [hp₀ idx₀ strides₀, hp₁ idx₁ strides₁]
      cases HTuple.dot idx₀ strides₀ with | prod x₀ y₀ =>
      cases HTuple.dot idx₁ strides₁ with | prod x₁ y₁ =>
      rfl

theorem Lemmas.dot_map₂_prod {R : Type u} {D : Type v} [Zero D] [Add D] [SMul R D]
    {p q r : Profile} (idx : HTuple R p)
    (strides₀ : HTuple (HTuple D q) p) (strides₁ : HTuple (HTuple D r) p) :
    HTuple.dot idx (HTuple.map₂ (fun x y => HTuple.prod x y) strides₀ strides₁) =
      HTuple.prod (HTuple.dot idx strides₀) (HTuple.dot idx strides₁) := by
  induction p with
  | unit =>
      cases idx
      cases strides₀
      cases strides₁
      simp [HTuple.dot, HTuple.dotWith]
  | leaf =>
      cases idx with | leaf idx =>
      cases strides₀ with | leaf stride₀ =>
      cases strides₁ with | leaf stride₁ =>
      rfl
  | prod p₀ p₁ hp₀ hp₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases strides₀ with | prod strides₀₀ strides₀₁ =>
      cases strides₁ with | prod strides₁₀ strides₁₁ =>
      change HTuple.dot idx₀ (HTuple.map₂ (fun x y => HTuple.prod x y) strides₀₀ strides₁₀) +
          HTuple.dot idx₁ (HTuple.map₂ (fun x y => HTuple.prod x y) strides₀₁ strides₁₁) =
        HTuple.prod (HTuple.dot idx₀ strides₀₀ + HTuple.dot idx₁ strides₀₁)
          (HTuple.dot idx₀ strides₁₀ + HTuple.dot idx₁ strides₁₁)
      rw [hp₀ idx₀ strides₀₀ strides₁₀, hp₁ idx₁ strides₀₁ strides₁₁]
      rfl

theorem Lemmas.dot_map_leaf {R : Type u} {D : Type v} [Zero D] [Add D] [SMul R D]
    {p : Profile} (idx : HTuple R p) (stride : HTuple D p) :
    HTuple.dot idx (HTuple.map HTuple.leaf stride) = HTuple.leaf (HTuple.dot idx stride) := by
  induction p with
  | unit =>
      cases idx
      cases stride
      simp [HTuple.dot, HTuple.dotWith]
  | leaf =>
      cases idx with | leaf idx =>
      cases stride with | leaf stride =>
      rfl
  | prod p₀ p₁ hp₀ hp₁ =>
      cases idx with | prod idx₀ idx₁ =>
      cases stride with | prod stride₀ stride₁ =>
      change HTuple.dot idx₀ (HTuple.map HTuple.leaf stride₀) +
          HTuple.dot idx₁ (HTuple.map HTuple.leaf stride₁) =
        HTuple.leaf (HTuple.dot idx₀ stride₀ + HTuple.dot idx₁ stride₁)
      rw [hp₀ idx₀ stride₀, hp₁ idx₁ stride₁]
      rfl

theorem Lemmas.get_sum [AddCommMonoid α] {p : Profile} {ι : Type*} (s : Finset ι)
    (f : ι → HTuple α p) (i : Index p) : (∑ j ∈ s, f j).get i = ∑ j ∈ s, (f j).get i := by
  have h := congrFun (map_sum (getAddMonoidHom (α := α) (p := p)) f s) i
  rw [Finset.sum_apply] at h
  exact h

theorem Lemmas.get_basis [Zero α] [One α] {p : Profile} (i j : Index p) :
    (basis i : HTuple α p).get j = if i = j then 1 else 0 := by
  induction p with
  | unit => exact nomatch i
  | leaf => cases i; cases j; simp [basis]
  | prod p q hp hq =>
      cases i <;> cases j <;> simp [basis, hp, hq]

theorem Lemmas.get_basisTuple [Zero α] [One α] {p : Profile} (i : Index p) :
    (basisTuple p : HTuple (HTuple α p) p).get i = basis i := by
  induction p with
  | unit => exact nomatch i
  | leaf => cases i; rfl
  | prod p q hp hq => cases i <;> simp [basisTuple, basis, hp, hq]

@[simp]
theorem Lemmas.dot_basisTuple {R : Type u} [Semiring R] {p : Profile} (idx : HTuple R p) :
    HTuple.dot idx (HTuple.basisTuple p) = idx := by
  apply ext
  intro i
  simp [dot_eq_sum, get_sum, get_smul, get_basisTuple, get_basis]

@[simp]
theorem Lemmas.map_dot_basisTuple {R : Type u} {D : Type v} [Semiring R] [AddCommMonoid D] [Module R D]
    {p : Profile} (stride : HTuple D p) :
    HTuple.map (fun coord : HTuple R p => HTuple.dot coord stride) (HTuple.basisTuple p) = stride := by
  apply ext
  intro i
  simp [dot_eq_sum, get_basisTuple, get_basis, ite_smul]

end HTuple

end NumLean
