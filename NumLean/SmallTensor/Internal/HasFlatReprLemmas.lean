/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.HasFlatRepr
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# Laws of the `USize`-offset reads and writes of a small tensor

The laws of `SmallTensor.ureadFlat` and `SmallTensor.uwriteFlat` (`HasFlatRepr.lean`):

* `getElem_ureadFlat`: component `i` of the small tensor read at `base` is the element
  `base + flatIndex i` of the store;
* `size_uwriteFlat`: the writer keeps the size of the store;
* `get_uwriteFlat`: position `q` of the store after writing `r` at `base` is `r[q - base]` for
  `base ≤ q < base + m`, and unchanged otherwise. The writes are composed by `SmallTensor.unrolledSum`, a
  left fold of the writes with no `0 +` where it is unrolled: it is the `Fin.foldl` of the writes
  (`unrolledSum_eq_foldl`, for a zero that is a left unit, which the identity write is; see
  `BlockWrites.run_unrolledSum`), so the law is the slot lemma `Fin.obs_foldl_eq_foldl` with one write per
  component.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace SmallTensor

open NumLean.SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]

/-- The composed writes of `unrolledSum` over `BlockWrites` are the `Fin.foldl` of the writes. -/
theorem BlockWrites.run_unrolledSum {N m : Nat} (F : Fin m → BlockWrites Ks N)
    (s : { ks : Ks // ArrayType.size ks = N }) :
    (@unrolledSum (BlockWrites Ks N) ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ m F).run s =
      Fin.foldl m (fun s a => (F a).run s) s := by
  rw [@unrolledSum_eq_foldl _ ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ (fun _ => rfl)]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact congrArg (F (Fin.last m)).run (ih (fun a => F a.castSucc))

/-- Component `i` of the small tensor read at `base` is the element `base + flatIndex i` of the store. -/
theorem getElem_ureadFlat {r : Rank} {s : Shape r} (ks : Ks) (base : USize)
    (h : base.toNat + s.numel ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size)
    (i : FinHTuple s) :
    (ureadFlat ks base h hs : SmallTensor R s)[i] =
      ArrayType.get ks (base.toNat + (flatIndex i).val)
        (by have := (flatIndex i).2; omega) := by
  unfold ureadFlat
  rw [SmallTensor.Lemmas.getElem_ofFn, ArrayType.uget_eq]
  have := (flatIndex i).2
  exact ArrayType.get_congr _ (USize.toNat_add_toUSize base _ (by omega)) _ _

/-- `uwriteFlat` keeps the size of the store. -/
theorem size_uwriteFlat {m : Nat} (ks : Ks) (base : USize) (r : SmallTensor R h(m))
    (h : base.toNat + m ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) :
    ArrayType.size (uwriteFlat ks base r h hs) = ArrayType.size ks :=
  ((@unrolledSum (BlockWrites Ks (ArrayType.size ks)) ⟨BlockWrites.andThen⟩ ⟨⟨fun ks => ks⟩⟩ m
    fun a => ⟨fun ks' => ⟨ArrayType.uset ks'.1 (base + a.val.toUSize) r[a]
      (by rw [ks'.2, USize.toNat_add_toUSize base a.val (by have := a.2; omega)]; have := a.2; omega),
      (ArrayType.size_uset _ _ _ _).trans ks'.2⟩⟩).run ⟨ks, rfl⟩).2

/-- Position `q` of the store after writing `r` at `base` is `r[q - base]` for `base ≤ q < base + m`, and
that of `ks` otherwise. -/
theorem get_uwriteFlat {m : Nat} (ks : Ks) (base : USize) (r : SmallTensor R h(m))
    (h : base.toNat + m ≤ ArrayType.size ks) (hs : ArrayType.size ks < USize.size) (q : Nat)
    (hq : q < ArrayType.size ks) :
    ArrayType.get (uwriteFlat ks base r h hs) q (by rw [size_uwriteFlat]; exact hq) =
      if hb : base.toNat ≤ q ∧ q < base.toNat + m then r[(⟨q - base.toNat, by omega⟩ : Fin m)]
      else ArrayType.get ks q hq := by
  let obs : { ks' : Ks // ArrayType.size ks' = ArrayType.size ks } → R := fun s =>
    ArrayType.get s.1 q (by rw [s.2]; exact hq)
  simp only [uwriteFlat, BlockWrites.run_unrolledSum]
  refine (Fin.obs_foldl_eq_foldl _ obs (fun a : Fin m => base.toNat + a.1) (fun a _ => r[a]) q ?_ _).trans ?_
  · intro a s
    have e := USize.toNat_add_toUSize base a.1 (by have := a.2; omega)
    simp only [obs, ArrayType.uset_eq]
    rw [ArrayType.get_set]
    by_cases hc : base.toNat + a.1 = q
    · rw [ite_eq_left (by omega), ite_eq_left hc]
    · rw [ite_eq_right (by omega), ite_eq_right hc]
  · split
    · rename_i hb
      exact Fin.foldl_update_of_eq _ _ q _ ⟨q - base.toNat, by omega⟩
        (fun a b e => Fin.ext (Nat.add_left_cancel e)) (by simp only; omega)
    · rename_i hb
      exact Fin.foldl_update_of_forall_ne _ _ q _
        (fun a ha => hb ⟨by omega, by have := a.2; omega⟩)

end SmallTensor

end NumLean
