/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Gathering the complex entries of a layout

`Cx.gather P xmap`: **the entries a layout selects from a buffer of `real[2]`, as a fresh row-major buffer**, one launch of
`cgatherN`. An operation that wants its operand row-major takes any layout through it.

In compiled code `Cx.gather` is `Cx.gatherImpl`: **an operand that is row-major from position `0` and covers its storage
(`Layout.plain`) is its own gathered tensor, nothing is launched**; any other is one launch, the axes normalised once.

Proof obligations kept here: the entries of the gathered tensor (`Cx.Internal.getElem_gather`, `read_gather`, listed in
`Complex/Ops/ProductsLemmas.lean`) and the `@[csimp]` equation `Cx.Lemmas.gather_eq_impl`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The complex entries a layout selects, as a fresh row-major buffer of `real[2]`: the entry `e` is the
entry of `P` the layout sends the index `fromFin e` to (`Cx.Lemmas.getElem_gather`). One launch of `cgatherN`. -/
@[jit_unfold]
def Cx.gather {q : Rank} {shape : Shape q} {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  (cgatherN (Layout.dims1 xmap).length).runArr (K := cgatherN.built (Layout.dims1 xmap).length)
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensorArr P, ()) (Fin shape.numel)

/-! ### The run-time body -/

/-- The launch of `Cx.gather` on the axes `d` and the integers `l` of the layout. -/
@[jit_unfold]
def Cx.gatherWith {q : Rank} {shape : Shape q} {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) (d : List Nat) (_hd : d = Layout.dims1 xmap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  (cgatherN d.length).runArr (K := cgatherN.built d.length) (Env.ofList l _) (AnyBuf.ofTensorArr P, ()) (Fin shape.numel)

/-- The run-time body of `Cx.gather`: the operand itself when its layout is plain and covers its storage, else one launch, the
axes normalised once. -/
@[jit_unfold]
def Cx.gatherImpl {q : Rank} {shape : Shape q} {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Tensor (SmallTensor R h(2)) (Fin shape.numel) :=
  if h : Layout.plain xmap = true ∧ n = shape.numel then P.reindex (J := Fin shape.numel) h.2
  else
    let ax := Layout.axes1 xmap
    let d := ax.map (·.1)
    Cx.gatherWith P xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0))
      (Layout.Lemmas.ints1List_ints1 xmap)

end

namespace Cx.Internal

open Cx.Lemmas

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [ROps R] [HasDefaultFlatRepr R Rs] in
/-- The entry of a tensor at the image of an index under a layout, with a `Fin` position. -/
theorem atLayout_eq_fin {X : Type} {nX : Nat} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX] {n : Nat}
    {q : Rank} {shape : Shape q} (xs : Tensor X (Fin n)) (m : Layout shape h(n)) (t : FinHTuple shape) :
    xs.atLayout m t
      = xs[(⟨(m.eval t.val).toScalar, FinHTupleMap.Lemmas.eval_toScalar_lt m _ t.isLt⟩ : Fin n)] :=
  (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs
    ⟨(m.eval t.val).toScalar, FinHTupleMap.Lemmas.eval_toScalar_lt m _ t.isLt⟩).symm

variable [KernelOps R] {q : Rank} {shape : Shape q}

/-- **The entries of a gathered layout**: the entry `e` is the entry of `P` the layout sends the index
`fromFin e` to. In every model, for a layout of any shape. -/
theorem getElem_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (e : Fin shape.numel) :
    (Cx.gather P xmap)[e] = P.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) e) := by
  unfold Cx.gather
  refine (ElemKernel.Lemmas.getElem_runArr (cgatherN (Layout.dims1 xmap).length) _ _ (Fin shape.numel) e).trans ?_
  refine (cgatherN_evalAt (Layout.dims1 xmap).length (Layout.ints1 xmap) (AnyBuf.ofTensorArr P).view e.val
    [shape.numel]).trans ?_
  rw [Axes.Lemmas.posZ_ints1 xmap e.val e.isLt, atLayout_eq_fin]
  exact Ops.Internal.read_ofTensorArr P ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) e).isLt⟩

/-- The entry of a gathered layout read at the row-major position of an index: the entry of the layout there. -/
theorem read_gather {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n))
    (t : FinHTuple shape) :
    (AnyBuf.ofTensorArr (Cx.gather P xmap)).view.read (((IndexType.toFin t).val : Nat) : Int)
      = P.atLayout xmap t := by
  rw [Ops.Internal.read_ofTensorArr _ (IndexType.toFin t), getElem_gather]
  simp only [IndexType.fromFin_toFin]

end Pairs

end Cx.Internal

/-- The launch on axes and a list of integers is `Cx.gather`. -/
theorem Cx.Lemmas.gatherWith_eq {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q} {n : Nat}
    (P : Tensor (SmallTensor R h(2)) (Fin n)) (xmap : Layout shape h(n)) (d : List Nat) (hd : d = Layout.dims1 xmap)
    (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    Cx.gatherWith P xmap d hd l hl = Cx.gather P xmap := by
  subst hd
  unfold Cx.gatherWith Cx.gather
  rw [KernelLang.Lemmas.ofList_eq, hl]

/-- The compiled `Cx.gather` launches nothing for a plain operand that covers its storage: such a layout selects the entry `e` at
the position `e`. -/
@[csimp] theorem Cx.Lemmas.gather_eq_impl : @Cx.gather = @Cx.gatherImpl := by
  funext R Rs _ Rt _ _ _ _ q shape n P xmap
  unfold Cx.gatherImpl
  split
  · rename_i h
    obtain ⟨hp, hn⟩ := h
    subst hn
    refine Tensor.Lemmas.ext fun e => ?_
    rw [Cx.Internal.getElem_gather, Cx.Internal.atLayout_eq_fin]
    have hpos := Layout.Lemmas.pos_plain xmap hp e
    show _ = P[e]
    congr 1
    exact Fin.ext hpos
  · exact (Cx.Lemmas.gatherWith_eq ..).symm

end NumLean.KernelLang
