module

public import NumLean.Kernel.IR.ElemKernelLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Kernel.Run.SharedLemmas

/-!
# A per-element kernel on tensors: one launch of its kernel

`ElemKernel.runFlat k params ins gdims` launches `k.toKernel` (`IR/ElemKernel.lean`) over the axes `gdims` and
returns the flat storage of the output: `out.outWidth` scalars per work item, the scalars of its element
(`Ty.scalar`). There is no class for per-element kernels: this is `Kernel.run`, so a backend that runs kernels
runs these.

The launch takes no proof from the caller. `ElemKernel.Lemmas.independent_toKernel` is the proof, once for every
per-element kernel: the work item `g` stores the scalars `w g, …, w g + w - 1` and nothing else to the output.
It is a proof obligation of `runFlat`, kept here with `ElemKernel.Lemmas.outStores_toKernel` (what the launch
stores) and the lemmas it needs. The theorems about the result are in `Run/ElemKernelLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The number of scalars an element of the type takes in the flat storage of an output: `1` for a real, the
number of components for a small array of reals, and `0` for a type that has no tensors yet (integers). -/
def Ty.outWidth : Ty → Nat
  | .real => 1
  | .arr s => s.numel
  | _ => 0

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {out : Ty}

/-- The scalar number `c` of a value in the flat storage of an output: the value itself for a real, the component
`c` (row-major) of a small array of reals. -/
def Ty.scalar : (τ : Ty) → τ.denote R → Nat → R
  | .real, v, _ => v
  | .arr s, v, c => if h : c < s.numel then SmallTensor.getFlat v ⟨c, h⟩ else 0
  | _, _, _ => 0

/-- The stores of scalars of a store, with the width and the scalars of its type. -/
theorem Write.Lemmas.scalarsAt_eq {O : List Ty} (j : Nat) {τ : Ty} (t : Var O τ) (i : Int) (v : τ.denote R) :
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
theorem ElemKernel.Lemmas.outStores_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) :
    k.toKernel.outStores params bufs gdims 0
      = (List.range (axesSize gdims)).flatMap fun g => (List.range out.outWidth).map fun c =>
          (((out.outWidth * g + c : Nat) : Int), out.scalar (k.evalAt params bufs g gdims) c) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [ElemKernel.Lemmas.evalGroup_toKernel]
  unfold ElemKernel.itemStores
  show List.flatMap (Write.scalarsAt (R := R) (outs := k.ksig.outs) 0) (_ ++ _) = _
  rw [List.flatMap_append, List.flatMap_map]
  have h1 : (List.flatMap (fun w : Write R k.sig.outs => Write.scalarsAt (R := R) (outs := k.ksig.outs) 0
        { τ := w.τ, target := .there w.target, idx := w.idx, val := w.val })
      (k.body.writes { params := params, bufs := bufs, gid := g, odims := gdims } ())) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun w _ => ?_
    exact Write.Lemmas.scalarsAt_of_idx_ne 0 _ (by simp [Var.idx])
  rw [h1, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.Lemmas.scalarsAt_eq]
  simp [Var.idx]

/-- **The launch of the kernel of a per-element kernel is independent**, for every kernel, parameters, inputs,
axes and size of the output: a work item stores only the scalars of its own element. -/
theorem ElemKernel.Lemmas.independent_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (m : Nat) :
    k.toKernel.Independent params bufs gdims m := by
  refine ⟨fun g _ => ?_, ?_⟩
  · -- one step, and no shared array to store to
    have hs : Stmt.StepSafe (S := k.ksig) (shared := []) (d := 0) k.toKernel.lsize gdims params bufs g
        (k.body.toStmt k.stepMap .here) :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores])
    have ha : (Prog.step (k.body.toStmt k.stepMap .here) : Prog k.ksig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.ksig) (shared := []) k.toKernel.lsize gdims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.ksig) (shared := []) k.toKernel.lsize gdims params bufs g _ ha () _
  rw [ElemKernel.Lemmas.outStores_toKernel]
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

end Eval

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {out : Ty}

/-- **The launch of a per-element kernel**, the flat storage of its output: one launch of `k.toKernel` over the
axes `gdims`, with one work item per position of the axes. The scalars `w g, …, w g + w - 1` of the result are the
element `k.evalAt … g` of the work item `g` (`ElemKernel.Lemmas.getElem_runFlat`). No proof is asked of the
caller. -/
def ElemKernel.runFlat [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  k.toKernel.run params ins gdims (Tensor.ofFn fun _ => 0)
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

end Tensor

end NumLean.KernelLang
