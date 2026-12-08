/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Layout

/-!
# Layouts that are row-major: the proof of the walk

`Layout.Lemmas.Internal.rowGo_spec`: when the walk `Layout.rowGo` does not fail, the strides are the row-major
ones (`Layout.rowStridesAcc`) and the walk counts the entries; with `rowStridesAcc_one`, `rowStridesAcc_append`.
For `Layout.Lemmas.rowMajorStrides_of_rowGo` (`Run/LayoutLemmas.lean`).

`Layout.Lemmas.Internal.chainGo_spec`: when the walk `Layout.chainGo` from `c` does not fail, an index of the group
is at `c` times its row-major position, and the walk ends at `c` times the entries of the group. For
`Layout.Lemmas.dot_groupStride`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Layout.Lemmas

/-- The strides before axes of one entry are the row-major strides. -/
theorem Internal.rowStridesAcc_one : ∀ es : List Nat, Layout.rowStridesAcc es 1 = Axes.rowStrides es
  | [] => rfl
  | _ :: es => by simp [Layout.rowStridesAcc, Axes.rowStrides, Internal.rowStridesAcc_one es]

/-- The strides of two groups of axes. -/
theorem Internal.rowStridesAcc_append : ∀ (xs ys : List Nat) (acc : Nat),
    Layout.rowStridesAcc (xs ++ ys) acc
      = Layout.rowStridesAcc xs (ys.prod * acc) ++ Layout.rowStridesAcc ys acc
  | [], _, _ => rfl
  | _ :: xs, ys, acc => by
    simp only [List.cons_append, Layout.rowStridesAcc, Internal.rowStridesAcc_append xs ys acc, List.prod_append,
      Nat.mul_assoc]

/-- When the walk does not fail, the strides are the row-major ones. -/
theorem Internal.rowGo_spec : {p : HTuple.Profile} → (sh : HTuple Nat p) → (st : HTuple (HTuple Nat .leaf) p) → (c : Nat) →
    Layout.rowGo sh st c ≠ 0 →
      c ≠ 0 ∧ (st.toList.map fun s => ((s.toScalar : Nat) : Int)) = Layout.rowStridesAcc sh.toList (c - 1) ∧
        Layout.rowGo sh st c - 1 = sh.toList.prod * (c - 1)
  | .unit, .unit, .unit, c, h => ⟨h, rfl, by simp [Layout.rowGo, HTuple.toList]⟩
  | .leaf, .leaf e, .leaf s, c, h => by
    by_cases hc : c ≠ 0 ∧ s.toScalar = c - 1
    · have hv : Layout.rowGo (.leaf e) (.leaf s) c = (c - 1) * e + 1 := by
        simp only [Layout.rowGo]
        split
        · rfl
        · contradiction
      rw [hv]
      exact ⟨hc.1, by simp [HTuple.toList, Layout.rowStridesAcc, hc.2], by simp [HTuple.toList, Nat.mul_comm]⟩
    · have hz : Layout.rowGo (.leaf e) (.leaf s) c = 0 := by
        simp only [Layout.rowGo]
        split
        · contradiction
        · rfl
      exact absurd hz h
  | .prod _ _, .prod a b, .prod sa sb, c, h => by
    simp only [Layout.rowGo] at h ⊢
    obtain ⟨h1, h2, h3⟩ := Internal.rowGo_spec a sa _ h
    obtain ⟨g1, g2, g3⟩ := Internal.rowGo_spec b sb c h1
    refine ⟨g1, ?_, ?_⟩
    · simp only [HTuple.toList, List.map_append, Internal.rowStridesAcc_append, h2, g2, g3]
    · simp only [HTuple.toList, List.prod_append, h3, g3, Nat.mul_assoc]

/-- When the walk over the strides of a group does not fail, the index `x` of the group is at `c` times its
row-major position. -/
theorem Internal.chainGo_spec : {p : HTuple.Profile} → (sh : HTuple Nat p) → (st : HTuple (HTuple Nat .leaf) p) →
    (c c' : Nat) → Layout.chainGo sh st c = some c' →
      c' = c * sh.numel ∧ ∀ x : HTuple Nat p, (x.dot st : HTuple Nat .leaf).toScalar = c * x.rowMajorIndex sh
  | .unit, .unit, .unit, c, c', h => by
    simp only [Layout.chainGo, Option.some.injEq] at h
    refine ⟨by rw [← h]; simp [HTuple.numel], fun x => ?_⟩
    cases x
    simp [HTuple.dot, HTuple.dotWith, HTuple.rowMajorIndex]
  | .leaf, .leaf e, .leaf s, c, c', h => by
    simp only [Layout.chainGo] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq] at h
      refine ⟨by rw [← h]; simp [HTuple.numel], fun x => ?_⟩
      cases x with | leaf i =>
      cases s with | leaf s =>
      simp only [HTuple.toScalar] at hs
      simp [HTuple.dot, HTuple.dotWith, HTuple.rowMajorIndex, hs, Nat.mul_comm]
    · exact absurd h (by simp)
  | .prod _ _, .prod a b, .prod sa sb, c, c', h => by
    simp only [Layout.chainGo] at h
    split at h
    · rename_i c1 h1
      obtain ⟨g1, g2⟩ := Internal.chainGo_spec b sb c c1 h1
      obtain ⟨f1, f2⟩ := Internal.chainGo_spec a sa c1 c' h
      refine ⟨by rw [f1, g1]; simp [HTuple.numel]; ring, fun x => ?_⟩
      cases x with | prod xa xb =>
      show ((xa.dot sa + xb.dot sb : HTuple Nat .leaf)).toScalar = c * (xb.rowMajorIndex b + b.numel * xa.rowMajorIndex a)
      have ea := f2 xa
      have eb := g2 xb
      generalize xa.dot sa = u at ea
      generalize xb.dot sb = v at eb
      cases u; cases v
      simp only [HTuple.toScalar] at ea eb ⊢
      show _ + _ = _
      rw [ea, eb, g1]
      ring
    · exact absurd h (by simp)

end Layout.Lemmas

end NumLean.KernelLang
