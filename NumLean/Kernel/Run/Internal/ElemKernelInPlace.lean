/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Internal.ElemKernel
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Run.InPlaceLemmas

/-!
# A per-element kernel that stores into a buffer it reads: proofs

The proofs behind `ElemKernel.runInPlace` (`Run/ElemKernel.lean`, `Run/ElemKernelLemmas.lean`):

* `ElemKernel.Internal.scalars_mapWrite`: the stores of the statements of the body are no stores to the output of
  the kernel;
* `ElemKernel.Internal.inPlaceW_of_item`: the kernel of a per-element kernel whose work item `g` loads the buffer `j` only
  at the scalars of its own element may store into that buffer; `ElemKernel.Internal.inPlace_of_item`, its case of reals: the kernel of a per-element kernel of reals whose work item `g` loads
  the buffer `j` at the index `g` only may store into that buffer: the one step of the kernel loads the buffer
  at the destination of its own store, before it issues it.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- The stores of the statements of the body of a per-element kernel, in the step of its kernel, are no stores
to the output of the kernel. -/
theorem ElemKernel.Internal.scalars_mapWrite {out : Ty} (k : ElemKernel out) (ws : List (Write R k.sig.outs)) :
    (ws.map (k.stepMap.mapWrite)).flatMap (Write.scalarsAt (R := R) (outs := k.ksig.outs) 0) = [] := by
  rw [List.flatMap_map]
  refine List.flatMap_eq_nil_iff.mpr fun w _ => ?_
  exact Write.Lemmas.scalarsAt_of_idx_ne 0 _ (by simp [Subst.mapWrite, ElemKernel.stepMap, Var.idx])

omit [ROps R] in
/-- The scalar `c` of the element that the work item `g` stores is a destination of its store. -/
theorem ElemKernel.Internal.mem_scalarsAt_here {out : Ty} {outs : List Ty} (g c : Nat) (hc : c < out.outWidth)
    (v : out.denote R) :
    ((out.outWidth * g + c : Nat) : Int) ∈ List.map Prod.fst (List.flatMap (Write.scalarsAt (R := R) (outs := out :: outs) 0)
      [{ τ := out, target := Var.here, idx := (g : Int), val := v }]) := by
  cases out with
  | real =>
    have h0 : c = 0 := Nat.lt_one_iff.mp hc
    subst h0
    simp [Write.scalarsAt, Var.idx, Ty.outWidth]
  | arr s =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.scalarsAt, Var.idx, ↓reduceIte, List.map_map,
      List.mem_map, List.mem_finRange, true_and, Function.comp_apply]
    exact ⟨⟨c, hc⟩, by simp [Ty.outWidth]⟩
  | _ => exact absurd hc (Nat.not_lt_zero _)

/-- **The kernel of a per-element kernel whose work item `g` loads the buffer `j`, of elements of `wb` scalars, only at the
scalars of its own element**, `w g, …, w g + w - 1` with `w` the width of `out`, may store into the buffer `j`. -/
theorem ElemKernel.Internal.inPlaceW_of_item {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (wb j m : Nat)
    (h : ∀ g, g < axesSize gdims →
      k.body.Loads (fun {_} b p => b.idx = j → ∀ c : Nat, c < wb →
          ∃ c' : Nat, c' < out.outWidth ∧ (wb : Int) * p + (c : Int) = ((out.outWidth * g + c' : Nat) : Int))
        { params := params, bufs := bufs, gid := g, odims := gdims } ()) :
    k.toKernel.InPlaceW params bufs gdims wb j m := by
  intro g hg lid
  have hlid : lid.val = 0 := Nat.lt_one_iff.mp lid.isLt
  rw [hlid]
  have ha := ElemKernel.Internal.stepMap_agree k params bufs gdims g 0
  show Stmt.Loads (S := stepSig k.ksig [] 0) (fun (ws : List (Write R (stepSig k.ksig [] 0).outs)) {σ₁ : Ty}
        (b : Var (stepSig k.ksig [] 0).bufs σ₁) (i : Int) =>
      (b.idx = ([] : List Ty).length + j → ∀ c : Nat, c < wb → Stores.InB m ((wb : Int) * i + (c : Int)) →
        (wb : Int) * i + (c : Int) ∈ ((k.toKernel.outStores params bufs gdims 0).map Prod.fst) →
        (wb : Int) * i + (c : Int) ∈ (Write.outDests (Write.toOuts (S := k.ksig) (shared := [])
          ((k.body.toStore k.stepMap .here).writes
            (stepCtx (S := k.ksig) (shared := []) (d := 0) gdims params bufs g () () 0) ()))) ∧
          (wb : Int) * i + (c : Int) ∉ Write.outDests (Write.toOuts (S := k.ksig) (shared := []) ws)))
    (stepCtx (S := k.ksig) (shared := []) (d := 0) gdims params bufs g () () 0) (k.body.toStore k.stepMap .here) () []
  rw [Body.Lemmas.writes_toStore_nil ha (Var.here : Var (stepSig k.ksig [] 0).outs out) k.body, Write.Internal.toOuts_nil_shared]
  refine Body.Lemmas.loads_toStore_nil ha [] (fun ws {σ₁} b i hp => ?_) (fun _ _ _ => trivial)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.body (h g hg)
  intro hb c hc _ _
  have hb' : (k.stepMap.buf b).idx = j := by simpa using hb
  obtain ⟨c', hc', hi⟩ := hp hb' c hc
  refine ⟨?_, ?_⟩
  · unfold Write.outDests Write.outDestsAt
    rw [List.flatMap_append, ElemKernel.Internal.scalars_mapWrite, hi, List.nil_append]
    exact ElemKernel.Internal.mem_scalarsAt_here g c' hc' _
  · rw [List.nil_append, Write.Internal.toOuts_nil_shared]
    unfold Write.outDests Write.outDestsAt
    rw [ElemKernel.Internal.scalars_mapWrite]
    simp

/-- The kernel of a per-element kernel of reals whose work item `g` loads the buffer `j` of reals at the index `g` only
may store into the buffer `j`. -/
theorem ElemKernel.Internal.inPlace_of_item (k : ElemKernel .real) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (j m : Nat)
    (h : ∀ g, g < axesSize gdims →
      k.body.Loads (fun {_} b p => b.idx = j → p = (g : Int))
        { params := params, bufs := bufs, gid := g, odims := gdims } ()) :
    k.toKernel.InPlace params bufs gdims j m :=
  ElemKernel.Internal.inPlaceW_of_item k params bufs gdims 1 j m fun g hg =>
    Body.Lemmas.loads_mono (fun {_} _ p hp hb c hc =>
      ⟨0, Nat.one_pos, by have := hp hb; simp only [Ty.outWidth]; omega⟩) k.body _ (h g hg)

end NumLean.KernelLang
