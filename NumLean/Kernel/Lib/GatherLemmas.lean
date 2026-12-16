/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gather

/-!
# Gathering the entries of a layout: what it computes

The theorems about `gatherN` and `Layout.gather` (`Lib/Gather.lean`), proved in `Lib/Internal/Gather.lean`:

* `gatherN.Lemmas.evalAt_eq`: the work item `e` of `gatherN r` is `x.read (Axes.posZ … e)`, in every model;
* `Layout.Lemmas.getElem_gather`: **the entry `e` of `Layout.gather xs xmap` is `xs[xmap (fromFin e)]`**, in every
  model and on every backend, for a layout of any shape;
* `Layout.Lemmas.read_gather`: the same entry, as a kernel reads it from the gathered tensor at the row-major
  position of an index (`AnyBuf.ofTensor`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `gatherN` computes.** -/
theorem gatherN.Lemmas.evalAt_eq (r : Nat) (f : Nat → Int) (x : BufView R .real) (i : Nat) (odims : List Nat) :
    (gatherN r).evalAt (R := R) (Env.ints f (3 * r + 1)) (x, ()) i odims
      = x.read (Axes.posZ f r 0 (2 * r) (i : Int)) :=
  gatherN.Internal.evalAt_eq r f x i odims

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The entries of a gathered layout**: the entry `e` is the entry of `xs` the layout sends the index
`fromFin e` to. In every model, for a layout of any shape. -/
theorem Layout.Lemmas.getElem_gather {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n])
    (xmap : Layout shape h(n)) (e : Fin shape.numel) :
    (Layout.gather xs xmap)[e]
      = xs[xmap (IndexType.fromFin (I := FinHTuple shape) e).val]'(FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
          (IndexType.fromFin (I := FinHTuple shape) e).isLt) :=
  Layout.Internal.getElem_gather xs xmap e

/-- The entry of a gathered layout read at the row-major position of an index: the entry of the layout there. -/
theorem Layout.Lemmas.read_gather {q : Rank} {shape : Shape q} {n : Nat} (A : R^[n])
    (amap : Layout shape h(n)) (t : FinHTuple shape) :
    (AnyBuf.ofTensor (Layout.gather A amap)).view.read (((IndexType.toFin t).val : Nat) : Int)
      = A[amap t.val]'(FinHTupleMap.Lemmas.eval_toScalar_lt amap _ t.isLt) :=
  Layout.Internal.read_gather A amap t

/-- **A vector of one axis and its entries gathered** (read row-major, `Layout.rowMajor`) have the same gathered
entries. -/
theorem Layout.Lemmas.gather_gather_leaf {K xn : Nat} (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) :
    Layout.gather (Layout.gather x xmap) (Layout.rowMajor (.leaf K)) = Layout.gather x xmap :=
  Layout.Internal.gather_gather_leaf x xmap

end

end NumLean.KernelLang

namespace NumLean.KernelLang

end NumLean.KernelLang
