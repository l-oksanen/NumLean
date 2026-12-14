/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Internal.ElemKernel
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.Run.SharedLemmas

/-!
# The launch of the kernel of a per-element kernel

The proofs behind `ElemKernel.runFlat` (`Run/ElemKernel.lean`), in the namespace `Internal` of their types
(`ElemKernel.Lemmas.independent_toKernel` and `covers_toKernel` are stated in `Run/ElemKernel.lean`,
`outStores_toKernel` in `Run/ElemKernelLemmas.lean`):

* `Write.Internal.scalarsAt_eq`: the stores of scalars of a store, with the width and the scalars of its type;
* `ElemKernel.Internal.outStores_toKernel`: the launch of `k.toKernel` stores, for every work item `g`, the scalars
  of its element at `w g, …, w g + w - 1`;
* `ElemKernel.Internal.covers_toKernel`: the launch stores to every scalar of its output;
* `ElemKernel.Internal.independent_toKernel`: the launch is independent, for every per-element kernel.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {out : Ty}

/-- The stores of scalars of a store, with the width and the scalars of its type. -/
theorem Write.Internal.scalarsAt_eq {O : List Ty} (j : Nat) {τ : Ty} (t : Var O τ) (i : Int) (v : τ.denote R) :
    Write.scalarsAt j ({ target := t, idx := i, val := v } : Write R O)
      = if t.idx = j then
          (List.range τ.outWidth).map fun c : Nat => ((τ.outWidth : Int) * i + (c : Int), τ.scalar v c)
        else [] := by
  cases τ with
  | real => simp [Write.scalarsAt, Ty.outWidth, Ty.scalar]
  | arr s =>
    simp only [Write.scalarsAt, Ty.outWidth, Ty.scalar]
    split
    · apply List.ext_getElem
      · simp
      · intro n h1 h2
        have hn : n < s.numel := by simpa using h1
        simp [hn]
    · rfl
  | int => simp [Write.scalarsAt, Ty.outWidth]
  | bool => simp [Write.scalarsAt, Ty.outWidth]
  | uint b => simp [Write.scalarsAt, Ty.outWidth]
  | iarr s => simp [Write.scalarsAt, Ty.outWidth]

/-- **What the launch of the kernel of a per-element kernel stores to its output**: for every work item `g`, the
scalars of its element at `w g, …, w g + w - 1`, `w` the width of the element type. -/
theorem ElemKernel.Internal.outStores_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) :
    k.toKernel.outStores params bufs gdims 0
      = (List.range (axesSize gdims)).flatMap fun g => (List.range out.outWidth).map fun c =>
          (((out.outWidth * g + c : Nat) : Int), out.scalar (k.evalAt params bufs g gdims) c) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [ElemKernel.Internal.evalGroup_toKernel]
  unfold ElemKernel.itemStores
  show List.flatMap (Write.scalarsAt (R := R) (outs := k.ksig.outs) 0) (_ ++ _) = _
  rw [List.flatMap_append, List.flatMap_map]
  have h1 : (List.flatMap (fun w : Write R k.sig.outs => Write.scalarsAt (R := R) (outs := k.ksig.outs) 0
        { τ := w.τ, target := .there w.target, idx := w.idx, val := w.val })
      (k.body.writes { params := params, bufs := bufs, gid := g, odims := gdims } ())) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun w _ => ?_
    exact Write.Lemmas.scalarsAt_of_idx_ne 0 _ (by simp [Var.idx])
  rw [h1, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.Internal.scalarsAt_eq]
  simp [Var.idx]

/-- **A per-element kernel stores to every scalar of its output** (`Kernel.Covers` of its one output): the
hypothesis of a launch into a fresh output that is not filled (`Kernel.runNewCovered`, `Host.Code.runNew`). -/
theorem ElemKernel.Internal.covers_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) :
    ∀ d : Fin (axesSize gdims * out.outWidth), ∃ x : R,
      ((d.val : Int), x) ∈ k.toKernel.outStores params bufs gdims 0 := by
  rintro ⟨d, hd⟩
  rw [ElemKernel.Internal.outStores_toKernel]
  generalize out.outWidth = w at hd ⊢
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hd
    omega
  refine ⟨out.scalar (k.evalAt params bufs (d / w) gdims) (d % w),
    List.mem_flatMap.mpr ⟨d / w, List.mem_range.mpr ?_,
      List.mem_map.mpr ⟨d % w, List.mem_range.mpr (Nat.mod_lt _ hw), ?_⟩⟩⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hd)
  · simp only [Nat.div_add_mod]

/-- **The launch of the kernel of a per-element kernel is independent**, for every kernel, parameters, inputs,
axes and size of the output: a work item stores only the scalars of its own element. -/
theorem ElemKernel.Internal.independent_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (m : Nat) :
    k.toKernel.Independent params bufs gdims m := by
  refine Kernel.Lemmas.independent_of (fun g _ => ?_) ?_
  · -- one step, and no shared array to store to
    have hs : Stmt.StepSafe (S := k.ksig) (shared := []) (d := 0) k.toKernel.groupSize gdims params bufs g
        (k.body.toStore k.stepMap .here) :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores])
    have ha : (Prog.step (k.body.toStore k.stepMap .here) : Prog k.ksig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.ksig) (shared := []) k.toKernel.groupSize gdims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.ksig) (shared := []) k.toKernel.groupSize gdims params bufs g _ ha () _
  rw [ElemKernel.Internal.outStores_toKernel]
  refine Stores.Lemmas.independent_of_inj _ _ _ _ fun g c g' c' _ hc _ hc' _ he => ?_
  have he' : out.outWidth * g + c = out.outWidth * g' + c' := by exact_mod_cast he
  have hW : 0 < out.outWidth := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have e1 : (out.outWidth * g + c) / out.outWidth = g := by
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hc, Nat.add_zero]
  have e2 : (out.outWidth * g' + c') / out.outWidth = g' := by
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hc', Nat.add_zero]
  have hg : g = g' := by rw [← e1, ← e2, he']
  subst hg
  exact ⟨rfl, Nat.add_left_cancel he'⟩

end NumLean.KernelLang
