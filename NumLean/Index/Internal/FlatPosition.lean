/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Row-major positions of product index types

The flat position of a pair in a product index type is `finProdFinEquiv`: `blockPosition` is that of
`((i, a), (j, b))` in `(I × Fin m) × (J × Fin n)` from the linear position `p` of `(i, j)`, and
`swapPosition` is the position of `(j, i)` in `J × I` for the position `p` of `(i, j)` in `I × J`. The
lemmas are the bounds (`blockPosition_lt`, `swapPosition_lt`), the form through `finProdFinEquiv`
(`blockPosition_eq_finProdFinEquiv`) and the injectivity and inversion (`blockPosition_inj`,
`swapPosition_eq_iff`).
-/

@[expose] public section

namespace NumLean

namespace Internal

/-- The row-major position of `((i, a), (j, b))` in `(I × Fin m) × (J × Fin n)`, the block `(i, j)` having
the linear position `p = toFin j + nJ * toFin i`: the product instance of `IndexType` twice,
`(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))`. -/
abbrev blockPosition (nJ m n p a b : Nat) : Nat :=
  (b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))

/-- The position of a scalar of a block is below the scalar count: the bound of `finProdFinEquiv` twice. -/
theorem blockPosition_lt {nI nJ m n p a b : Nat} (hp : p < nI * nJ) (ha : a < m) (hb : b < n) :
    blockPosition nJ m n p a b < nI * m * (nJ * n) := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  let i : Fin nI := ⟨p / nJ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)⟩
  let j : Fin nJ := ⟨p % nJ, Nat.mod_lt _ hJ⟩
  exact (finProdFinEquiv (finProdFinEquiv (i, (⟨a, ha⟩ : Fin m)),
    finProdFinEquiv (j, (⟨b, hb⟩ : Fin n)))).2

/-- `blockPosition` is `finProdFinEquiv` of `finProdFinEquiv (p / nJ, a)` and
`finProdFinEquiv (p % nJ, b)`. -/
theorem blockPosition_eq_finProdFinEquiv {nI nJ m n p a b : Nat} (hi : p / nJ < nI) (hj : p % nJ < nJ)
    (ha : a < m) (hb : b < n) :
    blockPosition nJ m n p a b =
      (finProdFinEquiv (finProdFinEquiv ((⟨p / nJ, hi⟩ : Fin nI), (⟨a, ha⟩ : Fin m)),
        finProdFinEquiv ((⟨p % nJ, hj⟩ : Fin nJ), (⟨b, hb⟩ : Fin n)))).1 :=
  rfl

/-- `blockPosition` is injective in the block position `p < nI * nJ` and the component `(a, b)`. -/
theorem blockPosition_inj {nI nJ m n p p' a a' b b' : Nat} (hp : p < nI * nJ) (hp' : p' < nI * nJ)
    (ha : a < m) (ha' : a' < m) (hb : b < n) (hb' : b' < n)
    (h : blockPosition nJ m n p a b = blockPosition nJ m n p' a' b') : p = p' ∧ a = a' ∧ b = b' := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hi : ∀ {q}, q < nI * nJ → q / nJ < nI := fun hq =>
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
  rw [blockPosition_eq_finProdFinEquiv (hi hp) (Nat.mod_lt _ hJ) ha hb,
    blockPosition_eq_finProdFinEquiv (hi hp') (Nat.mod_lt _ hJ) ha' hb'] at h
  have e := finProdFinEquiv.injective (Fin.ext h)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
  refine ⟨?_, e2, e4⟩
  exact Nat.ext_div_mod e1 e3

/-- The position `p = j + nJ * i` of `I × J` as the position `i + nI * j` of `J × I`. -/
def swapPosition (nI nJ p : Nat) : Nat := p / nJ + nI * (p % nJ)

theorem swapPosition_lt {nI nJ p : Nat} (h : p < nI * nJ) : swapPosition nI nJ p < nJ * nI := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have h1 : p / nJ < nI := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
  have h2 : p % nJ < nJ := Nat.mod_lt _ hJ
  unfold swapPosition
  calc p / nJ + nI * (p % nJ) < nI + nI * (p % nJ) := by omega
    _ = nI * (p % nJ + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ nI * nJ := Nat.mul_le_mul_left _ h2
    _ = nJ * nI := Nat.mul_comm _ _

/-- The swapped position of `p` is `a + nI * b` (`a < nI`, `b < nJ`) exactly when `p` is `b + nJ * a`. -/
theorem swapPosition_eq_iff {nI nJ p a b : Nat} (hp : p < nI * nJ) (ha : a < nI) (hb : b < nJ) :
    swapPosition nI nJ p = a + nI * b ↔ p = b + nJ * a := by
  have hJ : 0 < nJ := by omega
  have hI : 0 < nI := by omega
  have h1 : p / nJ < nI := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
  constructor
  · intro h
    have e1 := (Nat.div_mod_unique (d := p % nJ) hI).2 ⟨rfl, h1⟩
    have e2 := (Nat.div_mod_unique (d := b) hI).2 ⟨rfl, ha⟩
    unfold swapPosition at h
    rw [h] at e1
    have hmod : p % nJ = b := e1.1.symm.trans e2.1
    have hdiv : p / nJ = a := e1.2.symm.trans e2.2
    rw [← hmod, ← hdiv]
    exact (Nat.mod_add_div p nJ).symm
  · rintro rfl
    have e := (Nat.div_mod_unique (d := a) hJ).2 ⟨rfl, hb⟩
    unfold swapPosition
    rw [e.1, e.2]

/-- Swapping twice gives the position back: the position `p` of `I × J` becomes that of `J × I` and returns. -/
theorem swapPosition_swapPosition {nI nJ p : Nat} (hp : p < nI * nJ) :
    swapPosition nJ nI (swapPosition nI nJ p) = p := by
  have hJ : 0 < nJ := Nat.pos_of_ne_zero fun e => by simp [e] at hp
  have h1 : p / nJ < nI := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
  have h2 : p % nJ < nJ := Nat.mod_lt _ hJ
  have := (swapPosition_eq_iff (nI := nJ) (nJ := nI) (p := swapPosition nI nJ p) (a := p % nJ) (b := p / nJ)
    (swapPosition_lt hp) h2 h1).2 rfl
  rw [this]
  exact Nat.mod_add_div p nJ

end Internal

end NumLean
