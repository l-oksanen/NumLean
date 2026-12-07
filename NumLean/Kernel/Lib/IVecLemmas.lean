/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.IVec
public import NumLean.Kernel.IR.IntervalLemmas

/-!
# Lemmas about small arrays of integers

* `Lemmas.getFlat_isetc_natCast`: the component of `isetc` at a position.

`Lemmas.mem_icomp` and `Lemmas.mem_isetc` are proof obligations of `Lib.iget` and `Lib.iset` and are in
`Lib/IVec.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor Range

/-- A component of an array with the component `k` replaced. -/
theorem Lemmas.getFlat_isetc_natCast {r : Rank} {s : Shape r} (v : SmallTensor Int s) (k : Nat) (x : Int)
    (j : Fin s.numel) : (isetc v (k : Int) x).getFlat j = if j.val = k then x else v.getFlat j := by
  unfold isetc
  split
  · rw [SmallTensor.Lemmas.getFlat_ofFlat]; rfl
  · rename_i h
    have : j.val ≠ k := fun e => h ⟨Int.natCast_nonneg k, by rw [Int.toNat_natCast, ← e]; exact j.isLt⟩
    simp [this]

end NumLean.KernelLang
