module

public import NumLean.Kernel.Host.Test

/-!
# The test of a launch of a compiled kernel: what a verdict means

`Host.Lemmas.test_sound`: when the test of a launch with the plan of the kernel gives a verdict that runs the C
with the integers `w`, then

* the grid of the launch has no more axes than the host code serves, and every input is stored as the text reads
  it;
* `Kernel.launchWidth` gives `w` or a narrower width for the launch (with `⌈m / wd⌉` elements of the output),
  and the `m` scalars of the output fit `w`;
* if the verdict runs the code without bounds tests, `Kernel.launchInBounds … (lz := true)` holds for the launch
  (with `⌊m / wd⌋` elements of the output).

These are the hypotheses of the trusted statement about the compiled code (`Host.Compiled.store`,
`Host/Compiled.lean`), and of the soundness theorems of the two analyses
(`Kernel.Lemmas.storesW_eq_stores_of_launchWidth`, `Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds`,
`Kernel.Lemmas.storesInBounds_of_launchInBounds`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The width of the verdict of a width. -/
theorem Lemmas.width?_ofWidth (w : IntW) (allIn : Bool) : (Verdict.ofWidth w allIn).width? = some w := by
  cases w <;> cases allIn <;> rfl

/-- The flag of the verdict of a width. -/
theorem Lemmas.allIn_ofWidth (w : IntW) (allIn : Bool) : (Verdict.ofWidth w allIn).allIn = allIn := by
  cases w <;> cases allIn <;> rfl

/-- **A verdict that runs the C means that the launch passed every test** (see the module documentation). -/
theorem Lemmas.test_sound (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) (w : IntW) (h : ((Plan.of k).test k params ins gdims o m).width? = some w) :
    gridOK (Codegen.gridRank k) gdims = true ∧ storesOK k.sig.bufs ins = true ∧
    k.launchWidth params ins gdims (osizes o ((m + (k.sig.outs.map Ty.width).getD o 1 - 1)
      / (k.sig.outs.map Ty.width).getD o 1)) = some w ∧
    m < w.limit ∧
    (((Plan.of k).test k params ins gdims o m).allIn = true →
      k.launchInBounds params ins gdims (osizes o (m / (k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  by_cases hc : (gridOK (Codegen.gridRank k) gdims && storesOK k.sig.bufs ins) = true
  · have hc' := hc
    rw [Bool.and_eq_true] at hc'
    refine ⟨hc'.1, hc'.2, ?_⟩
    simp only [Plan.test, Plan.of, hc, ite_true] at h ⊢
    simp only [Kernel.launchWidth, Kernel.width]
    generalize (k.bound.bind fun q => Bound.width q _) = W at h ⊢
    cases W with
    | none => exact absurd h (by simp [Verdict.width?])
    | some w' =>
      simp only at h ⊢
      by_cases hm : m < w'.limit
      · simp only [hm, ite_true, Lemmas.width?_ofWidth, Lemmas.allIn_ofWidth] at h ⊢
        cases h
        refine ⟨rfl, hm, ?_⟩
        simp only [Kernel.launchInBounds, Kernel.inBounds]
        cases k.boundsWhen true with
        | none => intro hall; exact absurd hall (by simp)
        | some cs => exact id
      · simp only [hm, ite_false] at h
        exact absurd h (by simp [Verdict.width?])
  · simp only [Plan.test, Plan.of, hc] at h
    exact absurd h (by simp [Verdict.width?])

end NumLean.KernelLang.Host
