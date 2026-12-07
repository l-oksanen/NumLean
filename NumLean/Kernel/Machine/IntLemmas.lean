/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Int

/-!
# Lemmas about machine integers

* `IntW.Lemmas.wrap_eq`: wrapping to a width is the identity on the integers of that width;
* `IntW.Lemmas.wrap_eq_of_natAbs_lt`: in particular on the integers of magnitude below `2^31`, or `2^63`;
* `IntW.Lemmas.lt_limit_of_ofMag`: the width `IntW.ofMag m` holds the magnitudes below `m`.

That the semantics on machine integers is the semantics on `Int` for a launch that the bound of the kernel
accepts (`Kernel.Lemmas.evalGroupW_eq_evalGroup`) is in `Machine/BoundLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace IntW

/-- A value in range is its own machine integer. -/
theorem Lemmas.wrap_eq (w : IntW) (x : Int) (h1 : w.lo ≤ x) (h2 : x ≤ w.hi) : w.wrap x = x := by
  cases w
  · have h : Int.bmod x (2 ^ 32) = x := by
      simp only [lo, hi] at h1 h2
      rw [Int.bmod_def]; split <;> omega
    exact h
  · have h : Int.bmod x (2 ^ 64) = x := by
      simp only [lo, hi] at h1 h2
      rw [Int.bmod_def]; split <;> omega
    exact h

/-- A value of magnitude below the limit of a width is its own machine integer. -/
theorem Lemmas.wrap_eq_of_natAbs_lt (w : IntW) (x : Int) (h : x.natAbs < w.limit) : w.wrap x = x := by
  refine Lemmas.wrap_eq w x ?_ ?_ <;> cases w <;> simp only [lo, hi, limit] at * <;> omega

/-- The width chosen for a magnitude bound holds it. -/
theorem Lemmas.lt_limit_of_ofMag {m : Nat} {w : IntW} (h : ofMag m = some w) : m < w.limit := by
  unfold ofMag at h
  split at h
  · cases h; simpa [limit]
  · split at h
    · cases h; simpa [limit]
    · cases h

end IntW

end NumLean.KernelLang
