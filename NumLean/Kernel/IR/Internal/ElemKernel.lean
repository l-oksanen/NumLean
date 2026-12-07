/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.SubstLemmas

/-!
# The kernel of a per-element kernel stores its elements

The proof of `ElemKernel.Lemmas.evalGroup_toKernel` (`IR/ElemKernelLemmas.lean`), with
`Write.Internal.toOuts_nil_shared` and `ElemKernel.Internal.stepMap_agree`: the group `g` of `k.toKernel`, in a launch over the axes `gdims`, issues
`k.itemStores params bufs gdims g`: the stores of the statements of the body of `k` and then one store to the
output, the element `k.evalAt params bufs g gdims` at the position `g`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {out : Ty}

omit [ROps R] in
/-- Without shared arrays every store of a step goes to an output. -/
theorem Write.Internal.toOuts_nil_shared {S : Sig} (ws : List (Write R (([] : List Ty) ++ S.outs))) :
    Write.toOuts (S := S) (shared := []) ws = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have e : Write.toOuts (S := S) (shared := []) (w :: ws) = w :: Write.toOuts (S := S) (shared := []) ws := rfl
    rw [e, ih]

/-- The context of the one step of `k.toKernel` agrees with the context of the body of `k`. -/
theorem ElemKernel.Internal.stepMap_agree (k : ElemKernel out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (g lid : Nat) :
    k.stepMap.Agree (R := R) { params := params, bufs := bufs, gid := g, odims := gdims }
      (stepCtx (S := k.ksig) (shared := []) (d := 0) gdims params bufs g () () lid) () :=
  { param := fun _ => rfl, buf := fun _ => rfl, gid := rfl, gaxis := fun _ _ => rfl, odim := fun _ => rfl }

/-- **What a group of the kernel of a per-element kernel stores**: the stores of the statements of the body, and
the element of the work item at its position. -/
theorem ElemKernel.Internal.evalGroup_toKernel (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (g : Nat) :
    k.toKernel.evalGroup params bufs gdims g = k.itemStores params bufs gdims g := by
  have h := Body.Lemmas.writes_toStore_nil (ElemKernel.Internal.stepMap_agree k params bufs gdims g 0)
    (Var.here : Var (stepSig k.ksig [] 0).outs out) k.body
  show (([] : List (Write R k.ksig.outs)) ++ (List.finRange 1).flatMap fun lid : Fin 1 => Write.toOuts (S := k.ksig) (shared := [])
      (Vector.ofFn fun lid : Fin 1 => (k.body.toStore k.stepMap .here).writes
        (stepCtx (S := k.ksig) (shared := []) (d := 0) gdims params bufs g () () lid.val) ())[lid]) = _
  simp only [List.nil_append, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Write.Internal.toOuts_nil_shared, Fin.getElem_fin, Vector.getElem_ofFn]
  exact h

end NumLean.KernelLang
