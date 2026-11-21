module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.LoadsLemmas

/-!
# The index expressions of `IR/Axes.lean` perform no load

The index expressions of the kernels over `r` axes are built by Lean functions (`IR/Axes.lean`). They perform no
load, whatever the condition `P` on loads (`Expr.Loads`, `IR/Loads.lean`); the in-place theorems of the kernels
over layouts (`Lib/Internal/UpdateN.lean`, `ScatterOpN.lean`, `ScatterN.lean`, `GerN.lean`) use it.

* `Expr.Lemmas.loads_axisSum`, `Expr.Lemmas.loads_layoutPos`: the position of the work item in a layout;
* `Expr.Lemmas.loads_linSum`, `Expr.Lemmas.loads_digitAt`, `Expr.Lemmas.loads_posAt`: the position in a layout of
  the entry at a row-major position `e`, which loads what `e` loads.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

section Loads

variable {S : Sig} {Γ : List Ty}

/-- **`Expr.axisSum` loads what its strides and its accumulator load**: the indices along the axes are no
loads. -/
theorem Expr.Lemmas.loads_axisSum (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ) (r : Nat) :
    ∀ (strs : List (Expr S Γ .int)) (k : Nat) (acc : Expr S Γ .int), (∀ s ∈ strs, s.Loads P c ρ) →
      acc.Loads P c ρ → (Expr.axisSum r strs k acc).Loads P c ρ
  | [], _, _, _, hacc => hacc
  | s :: ss, k, _, hs, hacc =>
    loads_axisSum P c ρ r ss (k + 1) _ (fun t ht => hs t (List.mem_cons_of_mem s ht))
      ⟨hacc, trivial, hs s List.mem_cons_self⟩

/-- **`Expr.layoutPos` performs no load**: the position of the work item in a layout is computed from the
integer parameters and the indices along the axes. -/
theorem Expr.Lemmas.loads_layoutPos (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N B : Nat) (h : B + r < N) (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) :
    (Expr.layoutPos (Γ := Γ) r N B h lift).Loads P c ρ := by
  refine loads_axisSum P c ρ r _ 0 _ (fun s hs => ?_) trivial
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hs
  trivial

/-- **`Expr.linSum` loads what its factors and its accumulator load.** -/
theorem Expr.Lemmas.loads_linSum (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (l : List (Expr S Γ .int × Expr S Γ .int)) (acc : Expr S Γ .int),
      (∀ ab ∈ l, ab.1.Loads P c ρ ∧ ab.2.Loads P c ρ) → acc.Loads P c ρ → (Expr.linSum l acc).Loads P c ρ
  | [], _, _, hacc => hacc
  | (a, b) :: t, _, hl, hacc =>
    loads_linSum P c ρ t _ (fun ab hab => hl ab (List.mem_cons_of_mem _ hab))
      ⟨hacc, (hl (a, b) List.mem_cons_self).1, (hl (a, b) List.mem_cons_self).2⟩

/-- **`Expr.digitAt` loads what the row-major position `e` loads.** -/
theorem Expr.Lemmas.loads_digitAt (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N D : Nat) (hD : D + 2 * r ≤ N) (lift : Var (List.replicate N Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) (k : Fin r) (he : e.Loads P c ρ) : (Expr.digitAt r N D hD lift e k).Loads P c ρ := by
  simp only [Expr.digitAt]
  split_ifs <;> first | exact he | exact ⟨he, trivial⟩ | exact ⟨⟨he, trivial⟩, trivial⟩

/-- **`Expr.posAt` loads what the row-major position `e` loads**: the position in a layout of the entry at `e`
is computed from `e` and the integer parameters. -/
theorem Expr.Lemmas.loads_posAt (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (r N D B : Nat) (hD : D + 2 * r ≤ N) (hB : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (e : Expr S Γ .int) (he : e.Loads P c ρ) :
    (Expr.posAt r N D B hD hB lift e).Loads P c ρ := by
  refine loads_linSum P c ρ _ _ (fun ab hab => ?_) trivial
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp hab
  exact ⟨loads_digitAt P c ρ r N D hD lift e k he, trivial⟩

end Loads

end NumLean.KernelLang
