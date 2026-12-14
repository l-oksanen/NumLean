/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Entry

/-!
# What the test of a launch says

`Host.Jit.Lemmas.verdict_sound`: a launch whose verdict (`Host.Jit.verdict`) is not the semantics has the preconditions
of its primitives proved (or the kernel has none), a grid and storages that the text reads, and integers that fit 64 bits;
`verdict_inBounds`: without bounds tests every access is inside its buffer (`Kernel.launchInBounds`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **What holds of a launch that compiled code runs.** -/
theorem Lemmas.verdict_sound (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims ms : List Nat) (proved : Bool) (h : verdict k params ins gdims ms proved ≠ .semantics) :
    (k.hasPre = true → proved = true) ∧ gridOK (Codegen.gridRank k) gdims = true ∧ storesOK k.sig.bufs ins = true ∧
      (k.launchWidth params ins gdims
        (ms.mapIdx fun j m => elemsUp m ((k.sig.outs.map Ty.width).getD j 1))).isSome = true := by
  unfold verdict at h
  dsimp only at h
  split at h
  · exact absurd rfl h
  · rename_i hp
    split at h
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      refine ⟨fun h1 => ?_, hg.1.1, hg.1.2, ?_⟩
      · simpa [h1] using hp
      · split at h
        · exact absurd rfl h
        · rename_i hw
          simp only [hw, Option.isSome_some]
    · exact absurd rfl h

/-- **A launch without bounds tests has every access inside its buffer.** -/
theorem Lemmas.verdict_inBounds (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims ms : List Nat) (proved : Bool) (h : verdict k params ins gdims ms proved = .i64In) :
    k.launchInBounds params ins gdims
      (ms.mapIdx fun j m => elemsDown m ((k.sig.outs.map Ty.width).getD j 1)) true = true := by
  unfold verdict at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · assumption
        · cases h
    · cases h

end NumLean.KernelLang.Host.Jit
