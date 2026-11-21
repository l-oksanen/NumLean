module

public import NumLean.Kernel.Run.ElemKernel

/-!
# The launch of a per-element kernel returns its elements

`ElemKernel.Lemmas.getElem_runFlat`: in every model and on every backend, the scalar `w g + c` of the launch of a
per-element kernel is the scalar `c` of the element `k.evalAt … g` of the work item `g`. The specification of a
per-element kernel is therefore `ElemKernel.evalAt`, and a proof about one never looks at the work-group program
underneath.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {out : Ty}

/-- The scalar `c` of the work item `g` is inside the flat storage of the output. -/
theorem ElemKernel.Lemmas.scalar_lt {w G g c : Nat} (hg : g < G) (hc : c < w) : w * g + c < G * w :=
  calc w * g + c < w * g + w := Nat.add_lt_add_left hc _
    _ = w * (g + 1) := (Nat.mul_succ w g).symm
    _ ≤ w * G := Nat.mul_le_mul_left w hg
    _ = G * w := Nat.mul_comm w G

/-- **The launch of a per-element kernel returns the elements of its work items**: the scalar `c` of the work item
`g` is the scalar `c` of `k.evalAt params … g gdims`. -/
theorem ElemKernel.Lemmas.getElem_runFlat [KernelOps R] (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (g c : Nat) (hg : g < axesSize gdims) (hc : c < out.outWidth) :
    (k.runFlat params ins gdims)[(⟨out.outWidth * g + c, ElemKernel.Lemmas.scalar_lt hg hc⟩ :
        Fin (axesSize gdims * out.outWidth))]
      = out.scalar (k.evalAt params (Ins.views k.sig.bufs ins) g gdims) c := by
  unfold ElemKernel.runFlat
  refine Kernel.Lemmas.getElem_run_of_store k.toKernel params ins gdims _ _ _ _ _ ?_
  rw [ElemKernel.Lemmas.outStores_toKernel]
  exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩

end NumLean.KernelLang
