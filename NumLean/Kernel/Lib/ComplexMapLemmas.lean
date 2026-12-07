/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.ComplexMap

/-!
# The kernel of a complex element-wise map: what it computes

The theorems about `Lib/ComplexMap.lean`, proved in `Lib/Internal/ComplexMap.lean`:

* `ComplexMapExpr.Lemmas.evalP_toPair`, `RealMapExpr.Lemmas.evalP_toPair`: **the tree on pairs is the tree** for a
  complex scalar that computes on pairs (`ComplexPairMapArith`: `Complex64`, `Complex32`);
* `ComplexMapExpr.Lemmas.cmapN_countAt`, `cmapN_destAt`: a work item of `cmapN k r` has one slot, at its position in
  the layout of the first input (`Update.posN f r 0`); `cmapN_valAt`: **what it stores**, the tree on the pairs of
  the entries of the inputs, the input `i` read at the position of the work item in its layout, in every model;
  `cmapN_independent`: independent when different work items have different positions in the first layout;
  `cmapN_inPlace`: it may store into the first input;
* `RealMapExpr.Lemmas.rgmapN_countAt`, `rgmapN_destAt`, `rgmapN_valAt`, `rgmapN_independent`: the work item `g` of
  `rgmapN k r` stores the real tree on the pairs of the entries at its entry `g`; the launch is independent.
-/

@[expose] public section

namespace NumLean

open NumLean.KernelLang NumLean.Tensor

section Pair

variable {R K : Type} [ROps R] [RCOps R K] [ComplexPairMapArith R K] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rt] {nvar nrparam ncparam : Nat}

/-- **The complex tree on the pairs of the inputs and the parameters is the pair of the tree.** -/
theorem ComplexMapExpr.Lemmas.evalP_toPair (k : ComplexMapExpr R K nvar nrparam ncparam) (vars : Fin nvar → K)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) :
    k.evalP (fun i => Cx.toPair (vars i)) rparams (fun i => Cx.toPair (cparams i))
      = Cx.toPair (k.eval vars rparams cparams) :=
  ComplexMapExpr.Internal.evalP_toPair vars rparams cparams k

/-- **The real tree on the pairs of the inputs and the parameters is the tree.** -/
theorem RealMapExpr.Lemmas.evalP_toPair (k : RealMapExpr R K nvar nrparam ncparam) (vars : Fin nvar → K)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) :
    k.evalP (fun i => Cx.toPair (vars i)) rparams (fun i => Cx.toPair (cparams i)) = k.eval vars rparams cparams :=
  RealMapExpr.Internal.evalP_toPair vars rparams cparams k

end Pair

section Kernels

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat}

section Map

variable (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) (r : Nat) (f : Nat → Int) (rparams : Fin nrparam → R)
  (cparams : Fin ncparam → K) (bufs : Bufs R (CMap.sig (nvar + 1) r k.nreal).bufs) (n : Grid)

/-- A work item of `cmapN` has one slot. -/
theorem ComplexMapExpr.Lemmas.cmapN_countAt (g : Nat) :
    (k.cmapN r).countAt (k.layoutParams r f rparams cparams) bufs n g = 1 :=
  ComplexMapExpr.Internal.cmapN_countAt k r f rparams cparams bufs n g

/-- The destination of a work item of `cmapN`: its position in the first layout. -/
theorem ComplexMapExpr.Lemmas.cmapN_destAt (g s : Nat) :
    (k.cmapN r).destAt (k.layoutParams r f rparams cparams) bufs n g s = Update.posN f r 0 n g :=
  ComplexMapExpr.Internal.cmapN_destAt k r f rparams cparams bufs n g s

/-- **What a work item of `cmapN` stores**: the tree on the pairs of the entries of the inputs, each at the position
of the work item in its layout, in every model. -/
theorem ComplexMapExpr.Lemmas.cmapN_valAt (g s : Nat) :
    (k.cmapN r).valAt (k.layoutParams r f rparams cparams) bufs n g s
      = k.evalP (fun i => Cx.readPair (bufs.get (rvar (nvar + 1) i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g))
          rparams (fun i => Cx.toPair (cparams i)) :=
  ComplexMapExpr.Internal.cmapN_valAt k r f rparams cparams bufs n g s

/-- **`cmapN` is independent** when different work items have different positions in the first layout. -/
theorem ComplexMapExpr.Lemmas.cmapN_independent (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (k.cmapN r).Independent (k.layoutParams r f rparams cparams) bufs n m :=
  ComplexMapExpr.Internal.cmapN_independent k r f rparams cparams bufs n m hinj

/-- **`cmapN` may store into the first input**: a work item loads it only at its own destination. -/
theorem ComplexMapExpr.Lemmas.cmapN_inPlace (m : Nat) :
    (k.cmapN r).InPlace (k.layoutParams r f rparams cparams) bufs n m 0 :=
  ComplexMapExpr.Internal.cmapN_inPlace k r f rparams cparams bufs n m

end Map

section Gather

variable (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) (f : Nat → Int) (rparams : Fin nrparam → R)
  (cparams : Fin ncparam → K) (bufs : Bufs R (CMap.sig nvar r k.nreal).bufs) (n : Grid)

/-- A work item of `rgmapN` has one slot. -/
theorem RealMapExpr.Lemmas.rgmapN_countAt (g : Nat) :
    (k.rgmapN r).countAt (k.layoutParams r f rparams cparams) bufs n g = 1 :=
  RealMapExpr.Internal.rgmapN_countAt k r f rparams cparams bufs n g

/-- The destination of the work item `g` of `rgmapN` is `g`. -/
theorem RealMapExpr.Lemmas.rgmapN_destAt (g s : Nat) :
    (k.rgmapN r).destAt (k.layoutParams r f rparams cparams) bufs n g s = g :=
  RealMapExpr.Internal.rgmapN_destAt k r f rparams cparams bufs n g s

/-- **What a work item of `rgmapN` stores**: the real tree on the pairs of the entries of the inputs at the
position of the work item in their layouts, in every model. -/
theorem RealMapExpr.Lemmas.rgmapN_valAt (g s : Nat) :
    (k.rgmapN r).valAt (k.layoutParams r f rparams cparams) bufs n g s
      = k.evalP (fun i => Cx.readPair (bufs.get (rvar nvar i.val i.isLt)) (Update.posN f r (i.val * (r + 1)) n g))
          rparams (fun i => Cx.toPair (cparams i)) :=
  RealMapExpr.Internal.rgmapN_valAt k r f rparams cparams bufs n g s

/-- **`rgmapN` is independent**: every work item stores at its own entry. -/
theorem RealMapExpr.Lemmas.rgmapN_independent (m : Nat) :
    (k.rgmapN r).Independent (k.layoutParams r f rparams cparams) bufs n m :=
  RealMapExpr.Internal.rgmapN_independent k r f rparams cparams bufs n m

end Gather

end Kernels

end NumLean
