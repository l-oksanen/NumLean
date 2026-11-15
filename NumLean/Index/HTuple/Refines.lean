module

public import NumLean.Index.HTuple
public import NumLean.Index.HTuple.Ops
public import NumLean.Index.HTuple.Algebra

@[expose] public section

/-!
# Refinement of profiles

`Profile.Refines p q` (`q` is obtained from `p` by collapsing subtrees) and `StrictlyRefines`, as
type classes with their instances, `refines?` (decide refinement) and `allCoarsenings`. It serves
`HTuple.Profile` in `NumLean/Index/HTuple.lean`.

Also the operations across refined profiles: `coarsenMap`, `allCoarseningsMap`, `coarsenMap₂`,
`refineMap`, `refineMap₂`, `refinedSMul`, the heterogeneous `SMul (HTuple α p) (HTuple β q)` and
`instModuleRefined` (the module structure), with their lemmas.
-/

namespace NumLean

namespace HTuple

namespace Profile

/-- `p.Refines q` means that `q` is obtained from `p` by collapsing subtrees. -/
class inductive Refines : Profile → Profile → Type where
  | unit : Refines .unit .unit
  | leaf (p : Profile) : Refines p .leaf
  | prod {p₁ p₂ q₁ q₂ : Profile} (h₁ : Refines p₁ q₁) (h₂ : Refines p₂ q₂) :
      Refines (.prod p₁ p₂) (.prod q₁ q₂)

/-- `p.StrictlyRefines q` means that `q` is obtained from `p` by at least one real collapse.

Unlike `Refines`, there is no reflexive constructor: `.leaf` does not strictly refine itself, and
products strictly refine products only when at least one component strictly refines its target. -/
class inductive StrictlyRefines : Profile → Profile → Type where
  | leaf (p₁ p₂ : Profile) : StrictlyRefines (.prod p₁ p₂) .leaf
  | prodLeft {p₁ p₂ q₁ q₂ : Profile} (h₁ : StrictlyRefines p₁ q₁) (h₂ : Refines p₂ q₂) :
      StrictlyRefines (.prod p₁ p₂) (.prod q₁ q₂)
  | prodRight {p₁ p₂ q₁ q₂ : Profile} (h₁ : Refines p₁ q₁) (h₂ : StrictlyRefines p₂ q₂) :
      StrictlyRefines (.prod p₁ p₂) (.prod q₁ q₂)

@[reducible] def StrictlyRefines.toRefines {p q : Profile} : p.StrictlyRefines q → p.Refines q
  | .leaf p₁ p₂ => .leaf (.prod p₁ p₂)
  | .prodLeft h₁ h₂ => .prod h₁.toRefines h₂
  | .prodRight h₁ h₂ => .prod h₁ h₂.toRefines

instance (priority := low) {p q : Profile} [h : p.StrictlyRefines q] : p.Refines q :=
  h.toRefines

instance {p₁ p₂ : Profile} : (Profile.prod p₁ p₂).StrictlyRefines .leaf :=
  .leaf p₁ p₂

instance {p₁ p₂ q₁ q₂ : Profile} [h₁ : p₁.StrictlyRefines q₁] [h₂ : p₂.Refines q₂] :
    (Profile.prod p₁ p₂).StrictlyRefines (Profile.prod q₁ q₂) :=
  .prodLeft h₁ h₂

instance {p₁ p₂ q₁ q₂ : Profile} [h₁ : p₁.Refines q₁] [h₂ : p₂.StrictlyRefines q₂] :
    (Profile.prod p₁ p₂).StrictlyRefines (Profile.prod q₁ q₂) :=
  .prodRight h₁ h₂

theorem not_strictlyRefines_self (p : Profile) : p.StrictlyRefines p → False := by
  induction p with
  | unit =>
      intro h
      cases h
  | leaf =>
      intro h
      cases h
  | prod p₁ p₂ ih₁ ih₂ =>
      intro h
      cases h with
      | prodLeft h₁ _ => exact ih₁ h₁
      | prodRight _ h₂ => exact ih₂ h₂

/-- Decide whether `p` refines `q`, returning the refinement proof when it does. -/
def refines? : (p q : Profile) → Option (p.Refines q)
  | .unit, .unit => some .unit
  | _, .unit => none
  | p, .leaf => some (.leaf p)
  | .unit, .prod _ _ => none
  | .leaf, .prod _ _ => none
  | .prod p₁ p₂, .prod q₁ q₂ =>
      match refines? p₁ q₁, refines? p₂ q₂ with
      | some h₁, some h₂ => some (.prod h₁ h₂)
      | _, _ => none

/-- All profiles obtained by coarsening `p`, including `.leaf` and `p` itself. -/
def allCoarsenings : Profile → Array Profile
  | .unit => #[.leaf, .unit]
  | .leaf => #[.leaf]
  | .prod p₁ p₂ => Id.run do
      let ps₁ := allCoarsenings p₁
      let ps₂ := allCoarsenings p₂
      let mut ps := #[.leaf]
      for q₁ in ps₁ do
        for q₂ in ps₂ do
          ps := ps.push (.prod q₁ q₂)
      return ps

instance {q : Profile} : q.Refines .leaf := .leaf q

instance {p₁ p₂ q₁ q₂ : Profile} [h₁ : p₁.Refines q₁] [h₂ : p₂.Refines q₂] :
    (Profile.prod p₁ p₂).Refines (Profile.prod q₁ q₂) := .prod h₁ h₂

end Profile

/-- Map a refined tuple to a coarser profile by collapsing each refined subtree. -/
def coarsenMap {α : Type u} {β : Type v} (p : Profile) {q : Profile} (x : HTuple α q)
    (f : {q' : Profile} → HTuple α q' → β) [h : q.Refines p] : HTuple β p :=
  match h, x with
  | .unit, .unit => .unit
  | .leaf _, x => .leaf (f x)
  | .prod _ _, .prod x₁ x₂ => .prod (coarsenMap _ x₁ f) (coarsenMap _ x₂ f)

/-- Apply `coarsenMap` at every coarsening of the input tuple's profile. -/
def allCoarseningsMap {α : Type u} {β : Type v} {p : Profile} (x : HTuple α p)
    (f : {q : Profile} → HTuple α q → β) : Array (Sigma fun q : Profile => HTuple β q) :=
  match x with
  | .unit => #[⟨.leaf, .leaf (f x)⟩, ⟨.unit, .unit⟩]
  | .leaf _ => #[⟨.leaf, .leaf (f x)⟩]
  | .prod x₁ x₂ => Id.run do
      let xs₁ := allCoarseningsMap x₁ f
      let xs₂ := allCoarseningsMap x₂ f
      let mut xs : Array (Sigma fun q : Profile => HTuple β q) := #[⟨.leaf, .leaf (f x)⟩]
      for ⟨q₁, y₁⟩ in xs₁ do
        for ⟨q₂, y₂⟩ in xs₂ do
          xs := xs.push ⟨.prod q₁ q₂, .prod y₁ y₂⟩
      return xs

/-- Binary version of `coarsenMap`, collapsing matching refined subtrees. -/
def coarsenMap₂ {α : Type u} {β : Type v} {γ : Type w} (p : Profile) {q : Profile}
    (x : HTuple α q) (y : HTuple β q)
    (f : {q' : Profile} → HTuple α q' → HTuple β q' → γ) [h : q.Refines p] : HTuple γ p :=
  match h, x, y with
  | .unit, .unit, .unit => .unit
  | .leaf _, x, y => .leaf (f x y)
  | .prod _ _, .prod x₁ x₂, .prod y₁ y₂ =>
      .prod (coarsenMap₂ _ x₁ y₁ f) (coarsenMap₂ _ x₂ y₂ f)

/-- Map a coarse tuple to a refined profile by broadcasting leaves over refined subtrees. -/
def refineMap {α : Type u} {β : Type v} (q : Profile) {p : Profile} (x : HTuple α p)
    (f : α → β) [h : q.Refines p] : HTuple β q :=
  match h, x with
  | .unit, .unit => .unit
  | .leaf q, .leaf x => HTuple.ofFn (p := q) fun _ => f x
  | .prod _ _, .prod x₁ x₂ => .prod (refineMap _ x₁ f) (refineMap _ x₂ f)

/-- Binary version of `refineMap`, broadcasting the left tuple over the refined right tuple. -/
def refineMap₂ {α : Type u} {β : Type v} {γ : Type w} (q : Profile) {p : Profile}
    (x : HTuple α p) (y : HTuple β q) (f : α → β → γ) [h : q.Refines p] : HTuple γ q :=
  match h, x, y with
  | .unit, .unit, .unit => .unit
  | .leaf _, .leaf x, y => y.map (f x)
  | .prod _ _, .prod x₁ x₂, .prod y₁ y₂ =>
      .prod (refineMap₂ _ x₁ y₁ f) (refineMap₂ _ x₂ y₂ f)

/-- Scalar multiplication where the left tuple may have a coarser profile than the right tuple. -/
def refinedSMul {α : Type u} {β : Type v} {p q : Profile} [SMul α β]
    [q.Refines p] (x : HTuple α p) (y : HTuple β q) : HTuple β q :=
  refineMap₂ q x y (· • ·)

instance {α : Type u} {β : Type v} [SMul α β] {p q : Profile} [q.Refines p] :
    SMul (HTuple α p) (HTuple β q) where
  smul := refinedSMul


@[simp]
theorem coarsenMap_leaf {α : Type u} {β : Type v} {q : Profile} (x : HTuple α q)
    (f : {q' : Profile} → HTuple α q' → β) [h : q.Refines .leaf] :
    coarsenMap .leaf x f = .leaf (f x) := by
  cases h
  simp [coarsenMap]

@[simp]
theorem coarsenMap_prod {α : Type u} {β : Type v} {p₁ p₂ q₁ q₂ : Profile}
    [q₁.Refines p₁] [q₂.Refines p₂] (x₁ : HTuple α q₁) (x₂ : HTuple α q₂)
    (f : {q' : Profile} → HTuple α q' → β) :
    coarsenMap (.prod p₁ p₂) (.prod x₁ x₂) f =
      .prod (coarsenMap p₁ x₁ f) (coarsenMap p₂ x₂ f) := rfl

@[simp]
theorem coarsenMap₂_leaf {α : Type u} {β : Type v} {γ : Type w} {q : Profile}
    (x : HTuple α q) (y : HTuple β q)
    (f : {q' : Profile} → HTuple α q' → HTuple β q' → γ) [h : q.Refines .leaf] :
    coarsenMap₂ .leaf x y f = .leaf (f x y) := by
  cases h
  simp [coarsenMap₂]

@[simp]
theorem coarsenMap₂_prod {α : Type u} {β : Type v} {γ : Type w} {p₁ p₂ q₁ q₂ : Profile}
    [q₁.Refines p₁] [q₂.Refines p₂] (x₁ : HTuple α q₁) (x₂ : HTuple α q₂)
    (y₁ : HTuple β q₁) (y₂ : HTuple β q₂)
    (f : {q' : Profile} → HTuple α q' → HTuple β q' → γ) :
    coarsenMap₂ (.prod p₁ p₂) (.prod x₁ x₂) (.prod y₁ y₂) f =
      .prod (coarsenMap₂ p₁ x₁ y₁ f) (coarsenMap₂ p₂ x₂ y₂ f) := rfl

@[simp]
theorem refineMap_leaf {α : Type u} {β : Type v} {q : Profile} (x : α) (f : α → β) :
    refineMap q (.leaf x) f = HTuple.ofFn (p := q) (fun _ => f x) := rfl

@[simp]
theorem refineMap_prod {α : Type u} {β : Type v} {p₁ p₂ q₁ q₂ : Profile}
    [q₁.Refines p₁] [q₂.Refines p₂] (x₁ : HTuple α p₁) (x₂ : HTuple α p₂)
    (f : α → β) :
    refineMap (.prod q₁ q₂) (.prod x₁ x₂) f =
      .prod (refineMap q₁ x₁ f) (refineMap q₂ x₂ f) := rfl

@[simp]
theorem refineMap₂_leaf {α : Type u} {β : Type v} {γ : Type w} {q : Profile}
    (x : α) (y : HTuple β q) (f : α → β → γ) :
    refineMap₂ q (.leaf x) y f = y.map (f x) := rfl

@[simp]
theorem refineMap₂_prod {α : Type u} {β : Type v} {γ : Type w} {p₁ p₂ q₁ q₂ : Profile}
    [q₁.Refines p₁] [q₂.Refines p₂] (x₁ : HTuple α p₁) (x₂ : HTuple α p₂)
    (y₁ : HTuple β q₁) (y₂ : HTuple β q₂) (f : α → β → γ) :
    refineMap₂ (.prod q₁ q₂) (.prod x₁ x₂) (.prod y₁ y₂) f =
      .prod (refineMap₂ q₁ x₁ y₁ f) (refineMap₂ q₂ x₂ y₂ f) := rfl

@[simp]
theorem smul_leaf_refined {α : Type u} {β : Type v} {q : Profile} [SMul α β]
    (x : α) (y : HTuple β q) :
    (.leaf x : HTuple α .leaf) • y = y.map (x • ·) := rfl

@[simp]
theorem smul_prod_refined {α : Type u} {β : Type v} [SMul α β]
    {p₁ p₂ q₁ q₂ : Profile} [q₁.Refines p₁] [q₂.Refines p₂]
    (x₁ : HTuple α p₁) (x₂ : HTuple α p₂) (y₁ : HTuple β q₁) (y₂ : HTuple β q₂) :
    (.prod x₁ x₂ : HTuple α (.prod p₁ p₂)) • (.prod y₁ y₂ : HTuple β (.prod q₁ q₂)) =
      .prod (x₁ • y₁) (x₂ • y₂) := rfl

/-- Refined module structure: a coarse scalar tuple acts on every leaf of each refined subtree. -/
instance instModuleRefined {α : Type u} {β : Type v} [Semiring α] [AddCommMonoid β] [Module α β]
    {p q : Profile} [h : q.Refines p] : Module (HTuple α p) (HTuple β q) where
  one_smul := by
    intro b
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        apply ext
        intro i
        simp
    | prod h₁ h₂ ih₁ ih₂ =>
        cases b with | prod b₁ b₂ =>
        simp [ih₁, ih₂]
  mul_smul := by
    intro x y b
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        cases x with | leaf x =>
        cases y with | leaf y =>
        apply ext
        intro i
        simp [mul_smul]
    | prod h₁ h₂ ih₁ ih₂ =>
        cases x with | prod x₁ x₂ =>
        cases y with | prod y₁ y₂ =>
        cases b with | prod b₁ b₂ =>
        simp [ih₁, ih₂]
  smul_zero := by
    intro x
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        cases x with | leaf x =>
        apply ext
        intro i
        simp
    | prod h₁ h₂ ih₁ ih₂ =>
        cases x with | prod x₁ x₂ =>
        simp [ih₁, ih₂]
  smul_add := by
    intro x b c
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        cases x with | leaf x =>
        apply ext
        intro i
        simp [smul_add]
    | prod h₁ h₂ ih₁ ih₂ =>
        cases x with | prod x₁ x₂ =>
        cases b with | prod b₁ b₂ =>
        cases c with | prod c₁ c₂ =>
        simp [ih₁, ih₂]
  add_smul := by
    intro x y b
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        cases x with | leaf x =>
        cases y with | leaf y =>
        apply ext
        intro i
        simp [add_smul]
    | prod h₁ h₂ ih₁ ih₂ =>
        cases x with | prod x₁ x₂ =>
        cases y with | prod y₁ y₂ =>
        cases b with | prod b₁ b₂ =>
        simp [ih₁, ih₂]
  zero_smul := by
    intro b
    induction h with
    | unit => apply ext; intro i; exact nomatch i
    | leaf q =>
        apply ext
        intro i
        simp
    | prod h₁ h₂ ih₁ ih₂ =>
        cases b with | prod b₁ b₂ =>
        simp [ih₁, ih₂]

end HTuple

end NumLean
