/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.IndexType
public import NumLean.Kernel.Host.Ops.Gemm

/-!
# The fast matrix product on the host: the arithmetic of the positions

Two facts about the row-major position of a pair of indices, for the proofs of `Host/Ops/GemmLemmas.lean`:
`Host.Internal.val_pair_of_fromFin` (the position of the pair that `IndexType.fromFin` gives) and
`Host.Internal.div_mod_of_pair` (the quotients and the remainder of the position `i * J + j`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- The pair that `IndexType.fromFin` gives for the position `q` is at the row-major position `q`. -/
theorem Internal.val_pair_of_fromFin {I J : Nat} (q : Fin (I * J)) (i : Fin I) (j : Fin J)
    (hp : (IndexType.fromFin q : Fin I × Fin J) = (i, j)) : i.val * J + j.val = q.val := by
  have h1 := congrArg (fun p : Fin I × Fin J => (IndexType.toFin p).val) hp
  simp only [IndexType.toFin_fromFin] at h1
  rw [IndexType.val_toFin_pair] at h1
  exact h1.symm

/-- The quotients and the remainder of the row-major position `i * J + j` of a pair of indices. -/
theorem Internal.div_mod_of_pair {I J g i j : Nat} (hv : i * J + j = g) (hi : i < I) (hj : j < J) :
    g / (I * J) = 0 ∧ g / J = i ∧ g % J = j := by
  have hg : g < I * J := by
    rw [← hv]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj
  have hJ0 : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨Nat.div_eq_of_lt hg, ?_, ?_⟩
  · rw [← hv, Nat.mul_comm, Nat.mul_add_div hJ0, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [← hv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

end NumLean.KernelLang.Host
