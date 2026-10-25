module

public import NumLean.Interfaces.Fold.RcoNative

/-!
# `ForAllIn'`: no-break iteration with the state type as a class parameter

`for_all_fast` (the `do` elaborator in `Meta/ForAll/Notation.lean`) runs `ForAllIn'.forAllIn'` over the
loop range. In contrast to `Fold.fold`, whose state type is a method argument, the state type `β` is a
class parameter, so an instance can be chosen by the state. This is the fast path of `for_all_fast`: a
loop with several mutable variables has the state `MProd β₁ (MProd β₂ …)`, and the `Std.Rco α`
instances for `MProd` states of arity 2 to 6 run `forAllInRcoNativeMProd{2..6}Loop`, which carry the
components as separate, unboxed arguments instead of one `MProd` object. A one-component state runs
`foldRcoNativeLoop`, the same loop as `for_all` (`Fold` over `Std.Rco α`), so both elaborators compile
one loop to the same code.

`LawfulForAllIn'` states that `forAllIn'` is a left fold over an enumeration with membership proofs.

The `Std.Rco α` instances use `RcoNativeStep α` (`Interfaces/Fold/RcoNative.lean`). Their loops take the
upper bound as a parameter (`upper`, with `hupper : xs.upper = upper`) and test against it, so `xs`
occurs only in types and in the termination measure and is erased: at run time a range costs no
allocation and the loop reads no bound from an object on each iteration. The `ForAllIn'` instances
pass `xs.upper rfl`. The `*_eq_foldl` theorems say that each loop is `List.foldl` over
`rcoNativeEntriesFrom`, which gives the `LawfulForAllIn'` instances. HTuple ranges are in
`Data/HTuple/ForAllIn.lean`.
-/

@[expose] public section

namespace NumLean

/-- Membership-aware no-break iteration with the state type as a class parameter. -/
class ForAllIn' (ρ : Type u) (α : outParam (Type v)) (β : Type w)
    (d : outParam (Membership α ρ)) where
  forAllIn' (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β) : β

attribute [always_inline, inline, specialize] ForAllIn'.forAllIn'

/-- Reference semantics for membership-aware no-break iteration.

`entries xs` is a concrete enumeration of values together with membership proofs.  Lawful instances
state that `forAllIn'` is extensionally the corresponding left fold. -/
class LawfulForAllIn' (ρ : Type u) (α : outParam (Type v)) (β : Type w)
    (d : outParam (Membership α ρ)) [ForAllIn' ρ α β d] where
  entries : (xs : ρ) → List {a : α // a ∈ xs}
  mem_entries : ∀ {xs : ρ} {a : α}, (h : a ∈ xs) → ⟨a, h⟩ ∈ entries xs
  forAllIn'_eq_foldl : ∀ (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β),
    ForAllIn'.forAllIn' xs init f =
      (entries xs).foldl (fun acc a => f a.1 a.2 acc) init

@[always_inline, inline, specialize] def forAllInRcoNativeMProd2Loop {α : Type u}
    {β γ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ)
    (f : (a : α) → a ∈ xs → MProd β γ → MProd β γ) : MProd β γ :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    let ⟨b', g'⟩ := f i hmem (MProd.mk b g)
    forAllInRcoNativeMProd2Loop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) b' g' f
  else
    MProd.mk b g
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

@[always_inline, inline, specialize] def forAllInRcoNativeMProd3Loop {α : Type u}
    {β γ δ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ δ) → MProd β (MProd γ δ)) :
    MProd β (MProd γ δ) :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    let ⟨b', ⟨g', d'⟩⟩ := f i hmem (MProd.mk b (MProd.mk g d))
    forAllInRcoNativeMProd3Loop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) b' g' d' f
  else
    MProd.mk b (MProd.mk g d)
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

@[always_inline, inline, specialize] def forAllInRcoNativeMProd4Loop {α : Type u}
    {β γ δ ε : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ ε)) →
      MProd β (MProd γ (MProd δ ε))) : MProd β (MProd γ (MProd δ ε)) :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    let ⟨b', ⟨g', ⟨d', e'⟩⟩⟩ := f i hmem (MProd.mk b (MProd.mk g (MProd.mk d e)))
    forAllInRcoNativeMProd4Loop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) b' g' d' e' f
  else
    MProd.mk b (MProd.mk g (MProd.mk d e))
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

@[always_inline, inline, specialize] def forAllInRcoNativeMProd5Loop {α : Type u}
    {β γ δ ε ζ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε) (z : ζ)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε ζ))) →
      MProd β (MProd γ (MProd δ (MProd ε ζ)))) : MProd β (MProd γ (MProd δ (MProd ε ζ))) :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    let ⟨b', ⟨g', ⟨d', ⟨e', z'⟩⟩⟩⟩ :=
      f i hmem (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e z))))
    forAllInRcoNativeMProd5Loop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) b' g' d' e' z' f
  else
    MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e z)))
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

@[always_inline, inline, specialize] def forAllInRcoNativeMProd6Loop {α : Type u}
    {β γ δ ε ζ η : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε) (z : ζ) (n : η)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η)))) →
      MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η))))) :
      MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η)))) :=
  if hhi : i < upper then
    let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
    let ⟨b', ⟨g', ⟨d', ⟨e', ⟨z', n'⟩⟩⟩⟩⟩ :=
      f i hmem (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e (MProd.mk z n)))))
    forAllInRcoNativeMProd6Loop xs upper hupper (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) b' g' d' e' z' n' f
  else
    MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e (MProd.mk z n))))
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

theorem forAllInRcoNativeMProd2Loop_eq_foldl {α : Type u} {β γ : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ)
    (f : (a : α) → a ∈ xs → MProd β γ → MProd β γ) :
    forAllInRcoNativeMProd2Loop xs upper hupper i hlo b g f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc) (MProd.mk b g) := by
  subst hupper
  unfold forAllInRcoNativeMProd2Loop rcoNativeEntriesFrom
  split
  · rename_i hhi
    let next := f i (by exact ⟨hlo, hhi⟩) (MProd.mk b g)
    exact forAllInRcoNativeMProd2Loop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) next.fst next.snd f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem forAllInRcoNativeMProd3Loop_eq_foldl {α : Type u} {β γ δ : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ δ) → MProd β (MProd γ δ)) :
    forAllInRcoNativeMProd3Loop xs upper hupper i hlo b g d f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc)
        (MProd.mk b (MProd.mk g d)) := by
  subst hupper
  unfold forAllInRcoNativeMProd3Loop rcoNativeEntriesFrom
  split
  · rename_i hhi
    let next := f i (by exact ⟨hlo, hhi⟩) (MProd.mk b (MProd.mk g d))
    exact forAllInRcoNativeMProd3Loop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) next.fst next.snd.fst next.snd.snd f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem forAllInRcoNativeMProd4Loop_eq_foldl {α : Type u} {β γ δ ε : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ ε)) →
      MProd β (MProd γ (MProd δ ε))) :
    forAllInRcoNativeMProd4Loop xs upper hupper i hlo b g d e f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc)
        (MProd.mk b (MProd.mk g (MProd.mk d e))) := by
  subst hupper
  unfold forAllInRcoNativeMProd4Loop rcoNativeEntriesFrom
  split
  · rename_i hhi
    let next := f i (by exact ⟨hlo, hhi⟩) (MProd.mk b (MProd.mk g (MProd.mk d e)))
    exact forAllInRcoNativeMProd4Loop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) next.fst next.snd.fst next.snd.snd.fst
      next.snd.snd.snd f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem forAllInRcoNativeMProd5Loop_eq_foldl {α : Type u} {β γ δ ε ζ : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε) (z : ζ)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε ζ))) →
      MProd β (MProd γ (MProd δ (MProd ε ζ)))) :
    forAllInRcoNativeMProd5Loop xs upper hupper i hlo b g d e z f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc)
        (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e z)))) := by
  subst hupper
  unfold forAllInRcoNativeMProd5Loop rcoNativeEntriesFrom
  split
  · rename_i hhi
    let next := f i (by exact ⟨hlo, hhi⟩)
      (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e z))))
    exact forAllInRcoNativeMProd5Loop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) next.fst next.snd.fst next.snd.snd.fst
      next.snd.snd.snd.fst next.snd.snd.snd.snd f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

theorem forAllInRcoNativeMProd6Loop_eq_foldl {α : Type u} {β γ δ ε ζ η : Type v}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
    (hlo : xs.lower ≤ i) (b : β) (g : γ) (d : δ) (e : ε) (z : ζ) (n : η)
    (f : (a : α) → a ∈ xs → MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η)))) →
      MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η))))) :
    forAllInRcoNativeMProd6Loop xs upper hupper i hlo b g d e z n f =
      (rcoNativeEntriesFrom xs i hlo).foldl (fun acc a => f a.1 a.2 acc)
        (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e (MProd.mk z n))))) := by
  subst hupper
  unfold forAllInRcoNativeMProd6Loop rcoNativeEntriesFrom
  split
  · rename_i hhi
    let next := f i (by exact ⟨hlo, hhi⟩)
      (MProd.mk b (MProd.mk g (MProd.mk d (MProd.mk e (MProd.mk z n)))))
    exact forAllInRcoNativeMProd6Loop_eq_foldl xs xs.upper rfl (RcoNativeStep.next i)
      (RcoNativeStep.lower_le_next hlo hhi) next.fst next.snd.fst next.snd.snd.fst
      next.snd.snd.snd.fst next.snd.snd.snd.snd.fst next.snd.snd.snd.snd.snd f
  · rfl
termination_by RcoNativeStep.measure xs i
decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

@[always_inline, inline, default_instance low] instance instForAllIn'RcoNative {α : Type u}
    {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α β inferInstance where
  forAllIn' xs init f :=
    foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

@[always_inline, inline, default_instance low] instance instLawfulForAllIn'RcoNative {α : Type u}
    {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α β inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    foldRcoNativeLoop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

@[always_inline, inline, default_instance 100] instance instForAllIn'RcoNativeMProd2 {α : Type u}
    {β γ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α (MProd β γ) inferInstance where
  forAllIn' xs init f :=
    forAllInRcoNativeMProd2Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init.fst init.snd f

@[always_inline, inline, default_instance 100] instance instLawfulForAllIn'RcoNativeMProd2 {α : Type u}
    {β γ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α (MProd β γ) inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    forAllInRcoNativeMProd2Loop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
      init.fst init.snd f

@[always_inline, inline, default_instance 200] instance instForAllIn'RcoNativeMProd3 {α : Type u}
    {β γ δ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α (MProd β (MProd γ δ)) inferInstance where
  forAllIn' xs init f :=
    forAllInRcoNativeMProd3Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init.fst init.snd.fst init.snd.snd f

@[always_inline, inline, default_instance 200] instance instLawfulForAllIn'RcoNativeMProd3 {α : Type u}
    {β γ δ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α (MProd β (MProd γ δ)) inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    forAllInRcoNativeMProd3Loop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
      init.fst init.snd.fst init.snd.snd f

@[always_inline, inline, default_instance 300] instance instForAllIn'RcoNativeMProd4 {α : Type u}
    {β γ δ ε : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ ε))) inferInstance where
  forAllIn' xs init f :=
    forAllInRcoNativeMProd4Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd f

@[always_inline, inline, default_instance 300] instance instLawfulForAllIn'RcoNativeMProd4 {α : Type u}
    {β γ δ ε : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ ε))) inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    forAllInRcoNativeMProd4Loop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
      init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd f

@[always_inline, inline, default_instance 400] instance instForAllIn'RcoNativeMProd5 {α : Type u}
    {β γ δ ε ζ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ (MProd ε ζ)))) inferInstance where
  forAllIn' xs init f :=
    forAllInRcoNativeMProd5Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd.fst init.snd.snd.snd.snd f

@[always_inline, inline, default_instance 400] instance instLawfulForAllIn'RcoNativeMProd5 {α : Type u}
    {β γ δ ε ζ : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ (MProd ε ζ)))) inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    forAllInRcoNativeMProd5Loop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
      init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd.fst
      init.snd.snd.snd.snd f

@[always_inline, inline, default_instance 500] instance instForAllIn'RcoNativeMProd6 {α : Type u}
    {β γ δ ε ζ η : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η))))) inferInstance where
  forAllIn' xs init f :=
    forAllInRcoNativeMProd6Loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd.fst init.snd.snd.snd.snd.fst init.snd.snd.snd.snd.snd f

@[always_inline, inline, default_instance 500] instance instLawfulForAllIn'RcoNativeMProd6 {α : Type u}
    {β γ δ ε ζ η : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α (MProd β (MProd γ (MProd δ (MProd ε (MProd ζ η))))) inferInstance where
  entries := rcoNativeEntries
  mem_entries h := mem_rcoNativeEntries h
  forAllIn'_eq_foldl xs init f :=
    forAllInRcoNativeMProd6Loop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower)
      init.fst init.snd.fst init.snd.snd.fst init.snd.snd.snd.fst
      init.snd.snd.snd.snd.fst init.snd.snd.snd.snd.snd f

end NumLean
