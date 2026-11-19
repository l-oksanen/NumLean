module

public import NumLean.Index.HTuple.Algebra
public import NumLean.Tactic.GetTensorElemInit
public import Mathlib.Data.List.Lex

/-!
# Orders on hierarchical tuples

The elementwise order on `HTuple α p` (`elementwiseLT`, `elementwiseLE`, the `ElementwiseOrder`
instances, notation `<ₑ`, `≤ₑ`), its simp lemmas at leaves, products, `0` and casts, the preorder
`instElementwiseOrderPreorder`, the comparison with `get`, and the lexicographic and
colexicographic linear orders. The lemmas are tagged `grind_htuple_order` for the tactic in
`NumLean/Tactic/GetTensorElem.lean`. It serves the wrappers in `NumLean/Index/Order.lean`
and the range membership in `NumLean/Index/Range.lean`.
-/

@[expose] public section

open Lean Std PRange

namespace NumLean

namespace HTuple

variable {α : Type u}

section Elementwise

def elementwiseLT {α : Type u} [LT α] : {p : Profile} → HTuple α p → HTuple α p → Prop
  | .unit, .unit, .unit => True
  | .leaf, .leaf x, .leaf y => x < y
  | .prod _ _, .prod x₀ x₁, .prod y₀ y₁ => elementwiseLT x₀ y₀ ∧ elementwiseLT x₁ y₁

def elementwiseLE {α : Type u} [LE α] : {p : Profile} → HTuple α p → HTuple α p → Prop
  | .unit, .unit, .unit => True
  | .leaf, .leaf x, .leaf y => x ≤ y
  | .prod _ _, .prod x₀ x₁, .prod y₀ y₁ => elementwiseLE x₀ y₀ ∧ elementwiseLE x₁ y₁

instance {α : Type u} [LT α] {p : Profile} : LT (ElementwiseOrder (HTuple α p)) where
  lt x y := elementwiseLT x.val y.val

attribute [grind_htuple_order =] elementwiseLT_iff_mk_lt

instance {α : Type u} [LE α] {p : Profile} : LE (ElementwiseOrder (HTuple α p)) where
  le x y := elementwiseLE x.val y.val

attribute [grind_htuple_order =] elementwiseLE_iff_mk_le

section ElwiseSimps

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_unit [LE α] :
    ((HTuple.unit : HTuple α .unit) ≤ₑ HTuple.unit) ↔ True := Iff.rfl

open NumLean.HTuple.Lemmas

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_unit [LT α] :
    ((HTuple.unit : HTuple α .unit) <ₑ HTuple.unit) ↔ True := Iff.rfl

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLE_leaf [LE α] {x y : α} :
    ((.leaf x : HTuple α .leaf) ≤ₑ .leaf y) ↔ x ≤ y := by  rfl

@[simp, grind =, grind_htuple_order _=_]
theorem Lemmas.elementwiseLE_leaf' [LE α] {x : α} {y : HTuple α .leaf} :
    (.leaf x ≤ₑ y) ↔ x ≤ (y : α) := by have .leaf y := y; rfl

@[simp, grind =, grind_htuple_order _=_]
theorem Lemmas.elementwiseLE_leaf'' [LE α] {x : HTuple α .leaf} {y : α} :
    (x ≤ₑ .leaf y) ↔ (x : α) ≤ y := by have .leaf x := x; rfl

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLT_leaf [LT α] {x y : α} :
    ((.leaf x : HTuple α .leaf) <ₑ .leaf y) ↔ x < y := by rfl

@[simp, grind =, grind_htuple_order _=_]
theorem Lemmas.elementwiseLT_leaf' [LT α] {x : α} {y : HTuple α .leaf} :
    (.leaf x <ₑ y) ↔ x < (y : α) := by have .leaf y := y; rfl

@[simp, grind =, grind_htuple_order _=_]
theorem Lemmas.elementwiseLT_leaf'' [LT α] {x : HTuple α .leaf} {y : α} :
    (x <ₑ .leaf y) ↔ (x : α) < y := by have .leaf x := x; rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_natCast_left {x : Nat} {y : HTuple Nat .leaf} :
    ((Nat.cast x : HTuple Nat .leaf) ≤ₑ y) ↔ x ≤ (y : Nat) := by
  cases y
  rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_natCast_right {x : HTuple Nat .leaf} {y : Nat} :
    (x ≤ₑ (Nat.cast y : HTuple Nat .leaf)) ↔ (x : Nat) ≤ y := by
  cases x
  rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_natCast_left {x : Nat} {y : HTuple Nat .leaf} :
    ((Nat.cast x : HTuple Nat .leaf) <ₑ y) ↔ x < (y : Nat) := by
  cases y
  rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_natCast_right {x : HTuple Nat .leaf} {y : Nat} :
    (x <ₑ (Nat.cast y : HTuple Nat .leaf)) ↔ (x : Nat) < y := by
  cases x
  rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_prod [LE α] {p q : Profile}
    {x₀ y₀ : HTuple α p} {x₁ y₁ : HTuple α q} :
    ((.prod x₀ x₁ : HTuple α (.prod p q)) ≤ₑ .prod y₀ y₁) ↔
      x₀ ≤ₑ y₀ ∧ x₁ ≤ₑ y₁ := by rfl

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_prod [LT α] {p q : Profile}
    {x₀ y₀ : HTuple α p} {x₁ y₁ : HTuple α q} :
    ((.prod x₀ x₁ : HTuple α (.prod p q)) <ₑ .prod y₀ y₁) ↔
      x₀ <ₑ y₀ ∧ x₁ <ₑ y₁ := by rfl

end ElwiseSimps

/-- The elementwise `≤` on tuples is a preorder. Its `<` (`x ≤ y ∧ ¬ y ≤ x`) is not the strict
elementwise `<ₑ` of the instance above, which requires every leaf to be strictly smaller; `<ₑ` keeps
resolving to that instance. -/
instance instElementwiseOrderPreorder [Preorder α] {p : Profile} :
    Preorder (ElementwiseOrder (HTuple α p)) where
  le x y := elementwiseLE x.val y.val
  lt x y := elementwiseLE x.val y.val ∧ ¬ elementwiseLE y.val x.val
  le_refl := by
    have aux : ∀ {p : Profile} (x : HTuple α p), elementwiseLE x x := by
      intro p
      induction p with
      | unit => intro x; cases x; exact True.intro
      | leaf => intro x; cases x with | leaf x => exact le_rfl
      | prod p q hp hq => intro x; cases x with | prod x₀ x₁ => exact ⟨hp x₀, hq x₁⟩
    exact fun x => aux x.val
  le_trans := by
    have aux : ∀ {p : Profile} {x y z : HTuple α p},
        elementwiseLE x y → elementwiseLE y z → elementwiseLE x z := by
      intro p
      induction p with
      | unit => intro x y z _ _; cases x; cases y; cases z; exact True.intro
      | leaf =>
          intro x y z hxy hyz
          cases x with | leaf x =>
          cases y with | leaf y =>
          cases z with | leaf z =>
          exact _root_.le_trans hxy hyz
      | prod p q hp hq =>
          intro x y z hxy hyz
          cases x with | prod x₀ x₁ =>
          cases y with | prod y₀ y₁ =>
          cases z with | prod z₀ z₁ =>
          exact ⟨hp hxy.1 hyz.1, hq hxy.2 hyz.2⟩
    exact fun _ _ _ hxy hyz => aux hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- On a nonempty profile, a strict elementwise inequality excludes the reverse weak one.

The size hypothesis is necessary: the empty tuple satisfies both relations vacuously. -/
theorem Lemmas.elementwise_lt_not_le_of_pos [LinearOrder α] {p : Profile} (hsize : 0 < p.size)
    {a b : HTuple α p} (hab : a <ₑ b) : ¬ b ≤ₑ a := by
  induction p with
  | unit => simp at hsize
  | leaf =>
      cases a with | leaf a =>
      cases b with | leaf b =>
      exact _root_.not_le_of_gt (α := α) hab
  | prod p q ihp ihq =>
      cases a with | prod a₀ a₁ =>
      cases b with | prod b₀ b₁ =>
      intro hba
      rcases Nat.eq_zero_or_pos p.size with hp | hp
      · have hq : 0 < q.size := by simpa [Profile.size, hp] using hsize
        exact ihq hq hab.2 hba.2
      · exact ihp hp hab.1 hba.1

/-- On a nonempty profile, a weak elementwise inequality excludes the reverse strict one.

The size hypothesis is necessary: the empty tuple satisfies both relations vacuously. -/
theorem Lemmas.elementwise_le_not_lt_of_pos [LinearOrder α] {p : Profile} (hsize : 0 < p.size)
    {a b : HTuple α p} (hab : a ≤ₑ b) : ¬ b <ₑ a := by
  induction p with
  | unit => simp at hsize
  | leaf =>
      cases a with | leaf a =>
      cases b with | leaf b =>
      exact _root_.not_lt_of_ge (α := α) hab
  | prod p q ihp ihq =>
      cases a with | prod a₀ a₁ =>
      cases b with | prod b₀ b₁ =>
      intro hba
      rcases Nat.eq_zero_or_pos p.size with hp | hp
      · have hq : 0 < q.size := by simpa [Profile.size, hp] using hsize
        exact ihq hq hab.2 hba.2
      · exact ihp hp hab.1 hba.1

theorem Lemmas.elementwiseLE_iff_get [LE α] {p : Profile} {x y : HTuple α p} :
    x ≤ₑ y ↔ ∀ i : Index p, x.get i ≤ y.get i := by
  induction p with
  | unit =>
      cases x
      cases y
      change True ↔ ∀ i : Index .unit, HTuple.unit.get i ≤ HTuple.unit.get i
      constructor
      · intro _ i
        exact nomatch i
      · intro _
        trivial
  | leaf =>
      cases x with | leaf x =>
      cases y with | leaf y =>
      rw [elementwiseLE_leaf]
      constructor
      · intro h i
        cases i
        exact h
      · intro h
        exact h .leaf
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      rw [elementwiseLE_prod, hp, hq]
      constructor
      · rintro ⟨h₀, h₁⟩ i
        cases i with
        | left i => exact h₀ i
        | right i => exact h₁ i
      · intro h
        exact ⟨fun i => h (.left i), fun i => h (.right i)⟩

theorem Lemmas.elementwiseLT_iff_get [LT α] {p : Profile} {x y : HTuple α p} :
    x <ₑ y ↔ ∀ i : Index p, x.get i < y.get i := by
  induction p with
  | unit =>
      cases x
      cases y
      change True ↔ ∀ i : Index .unit, HTuple.unit.get i < HTuple.unit.get i
      constructor
      · intro _ i
        exact nomatch i
      · intro _
        trivial
  | leaf =>
      cases x with | leaf x =>
      cases y with | leaf y =>
      rw [elementwiseLT_leaf]
      constructor
      · intro h i
        cases i
        exact h
      · intro h
        exact h .leaf
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      rw [elementwiseLT_prod, hp, hq]
      constructor
      · rintro ⟨h₀, h₁⟩ i
        cases i with
        | left i => exact h₀ i
        | right i => exact h₁ i
      · intro h
        exact ⟨fun i => h (.left i), fun i => h (.right i)⟩

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_zero_leaf [Zero α] [LE α] {x : α} :
    ((0 : HTuple α .leaf) ≤ₑ .leaf x) ↔ 0 ≤ x := by
  rw [zero_leaf, elementwiseLE_leaf]

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_zero_leaf [Zero α] [LT α] {x : α} :
    ((0 : HTuple α .leaf) <ₑ .leaf x) ↔ 0 < x := by
  rw [zero_leaf, elementwiseLT_leaf]

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLE_zero_prod [Zero α] [LE α] {p q : Profile}
    {x₀ : HTuple α p} {x₁ : HTuple α q} :
    ((0 : HTuple α (.prod p q)) ≤ₑ .prod x₀ x₁) ↔
      (0 : HTuple α p) ≤ₑ x₀ ∧ (0 : HTuple α q) ≤ₑ x₁ := by
  rw [zero_prod, elementwiseLE_prod]

@[simp, grind =, grind_htuple_order =]
theorem Lemmas.elementwiseLT_zero_prod [Zero α] [LT α] {p q : Profile}
    {x₀ : HTuple α p} {x₁ : HTuple α q} :
    ((0 : HTuple α (.prod p q)) <ₑ .prod x₀ x₁) ↔
      (0 : HTuple α p) <ₑ x₀ ∧ (0 : HTuple α q) <ₑ x₁ := by
  rw [zero_prod, elementwiseLT_prod]

/-- `0` is below every tuple of a type whose elements are all nonnegative. -/
theorem Lemmas.zero_elementwiseLE [Zero α] [LE α] {p : Profile} {x : HTuple α p}
    (h : ∀ a : α, 0 ≤ a) : (0 : HTuple α p) ≤ₑ x := by
  induction p with
  | unit => cases x; exact True.intro
  | leaf => cases x with | leaf x => exact elementwiseLE_zero_leaf.2 (h x)
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ => exact elementwiseLE_zero_prod.2 ⟨hp, hq⟩

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLE_zero_nat {p} (x : HTuple ℕ p) : 0 ≤ₑ x :=
  zero_elementwiseLE fun _ => Nat.zero_le _

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLE_zero_usize {p} (x : HTuple USize p) : 0 ≤ₑ x :=
  zero_elementwiseLE fun a => by simp

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLE_zero_uint32 {p} (x : HTuple UInt32 p) : 0 ≤ₑ x :=
  zero_elementwiseLE fun a => by simp

@[simp, grind ←, grind_htuple_order ←]
theorem Lemmas.elementwiseLE_zero_uint64 {p} (x : HTuple UInt64 p) : 0 ≤ₑ x :=
  zero_elementwiseLE fun a => by simp

end Elementwise

section Lexicographic

instance instLexOrderLinearOrder [LinearOrder α] {p : Profile} :
    LinearOrder (LexOrder (HTuple α p)) :=
  LinearOrder.lift' (fun x : LexOrder (HTuple α p) => x.val.toList) (by
    intro x y h
    cases x with | mk x =>
    cases y with | mk y =>
    exact congrArg LexOrder.mk (HTuple.Lemmas.toList_injective h))

instance instColexOrderLinearOrder [LinearOrder α] {p : Profile} :
    LinearOrder (ColexOrder (HTuple α p)) :=
  LinearOrder.lift' (fun x : ColexOrder (HTuple α p) => x.val.toList.reverse) (by
    intro x y h
    cases x with | mk x =>
    cases y with | mk y =>
    apply congrArg ColexOrder.mk
    apply HTuple.Lemmas.toList_injective
    exact List.reverse_injective h)

attribute [grind_htuple_order =]
  lexLT_iff_mk_lt
  lexLE_iff_mk_le
  colexLT_iff_mk_lt
  colexLE_iff_mk_le

end Lexicographic

end HTuple

end NumLean
