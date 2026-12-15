/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Gathering the entries of a layout: the theorems

* `gatherN.Internal.evalAt_eq`: the work item `e` of `gatherN r` is `x.read (Axes.posZ … e)`, in every model;
* `Layout.Internal.getElem_gather`: **the entry `e` of `Layout.gather xs xmap` is `xs[xmap (fromFin e)]`**, in every
  model, for a layout of any shape.

The definitions are in `Lib/Gather.lean`; the public list of these theorems is `Lib/GatherLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `gatherN` computes.** -/
theorem gatherN.Internal.evalAt_eq (r : Nat) (f : Nat → Int) (x : BufView R .real) (i : Nat) (odims : List Nat) :
    (gatherN r).evalAt (R := R) (Env.ints f (3 * r + 1)) (x, ()) i odims
      = x.read (Axes.posZ f r 0 (2 * r) (i : Int)) := by
  have h := Expr.Lemmas.eval_posAt (S := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.real] }) (Γ := [])
    ({ params := Env.ints f (3 * r + 1), bufs := (x, ()), gid := i, odims := odims } : Ctx R _) () r (3 * r + 1) 0
    (2 * r) (by omega) (by omega) id f (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) .gid
  exact congrArg x.read h

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The entries of a gathered layout**: the entry `e` is the entry of `xs` the layout sends the index
`fromFin e` to. In every model, for a layout of any shape. -/
theorem Layout.Internal.getElem_gather {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) (e : Fin shape.numel) :
    (Layout.gather xs xmap)[e]
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) e).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
          (IndexType.fromFin (I := FinHTuple shape) e).isLt) := by
  unfold Layout.gather
  refine (ElemKernel.Lemmas.getElem_run (gatherN (Layout.dims1 xmap).length) _ _ (Fin shape.numel) e).trans ?_
  refine (gatherN.Internal.evalAt_eq (Layout.dims1 xmap).length (Layout.ints1 xmap) (AnyBuf.ofTensor xs).view e.val
    [shape.numel]).trans ?_
  rw [Axes.Lemmas.posZ_ints1 xmap e.val e.isLt]
  exact AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) e).isLt⟩

/-- The entry of a gathered layout read at the row-major position of an index: the entry of the layout there. -/
theorem Layout.Internal.read_gather {q : Rank} {shape : Shape q} {n : Nat} (A : R^[n])
    (amap : Layout shape h(n)) (t : FinHTuple shape) :
    (AnyBuf.ofTensor (Layout.gather A amap)).view.read (((IndexType.toFin t).val : Nat) : Int)
      = A[amap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ t.isLt) := by
  rw [AnyBuf.Lemmas.read_ofTensor _ (IndexType.toFin t), Layout.Internal.getElem_gather]
  simp only [IndexType.fromFin_toFin]

/-- **A vector of one axis and its entries gathered** (read row-major, `Layout.rowMajor`) have the same gathered
entries. -/
theorem Layout.Internal.gather_gather_leaf {K xn : Nat} (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) :
    Layout.gather (Layout.gather x xmap) (Layout.rowMajor (.leaf K)) = Layout.gather x xmap := by
  refine Tensor.Lemmas.ext fun e => ?_
  rw [Layout.Internal.getElem_gather (Layout.gather x xmap)]
  have hp : Layout.plain (Layout.rowMajor (.leaf K)) = true := by
    simp [Layout.plain, Layout.rowGo, Layout.rowMajor, FinHTupleMap.rowMajorMap, HTupleMap.rowMajorMap,
      HTuple.rowMajorStride]
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  exact Tensor.Lemmas.getElem_nat_congr _ (Layout.Lemmas.pos_plain _ hp e) _ _

end

end NumLean.KernelLang
