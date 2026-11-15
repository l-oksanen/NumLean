module

public import NumLean.Index.HTuple

@[expose] public section

/-!
# Refinement of profiles

`Profile.Refines p q` (`q` is obtained from `p` by collapsing subtrees) and `StrictlyRefines`, as
type classes with their instances, `refines?` (decide refinement) and `allCoarsenings`. It serves
`HTuple.Profile` in `NumLean/Index/HTuple.lean`.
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

end HTuple

end NumLean
