/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.MapLayout

/-!
# The kernel of an element-wise map through layouts: what it computes

The theorems about `MapExpr.mapN k r` (`Lib/MapLayout.lean`), in the namespace `MapExpr.Lemmas`, proved in
`Lib/Internal/MapLayout.lean`, with the integer parameters `f` of the layouts and the parameters `params` of the
tree (`MapExpr.layoutParams k r f params`):

* `mapN_countAt`, `mapN_destAt`: a work item has one slot, at its position in the layout of the first input
  (`Update.posN f r 0`);
* `mapN_valAt`: **what it stores**: `k.eval` of the entries of the inputs, the input `i` read at the position of the
  work item in its layout (`Update.posN f r (i (r + 1))`), in every model;
* `mapN_independent`: the launch is independent when different work items have different positions in the first
  layout; `mapN_inPlace`: it may store into the first input, with no hypothesis on the layouts.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nvar nparam : Nat}
  (k : MapExpr R (nvar + 1) nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.layoutSig r).bufs) (n : Grid)

/-- A work item of `mapN` has one slot. -/
theorem Lemmas.mapN_countAt (g : Nat) : (k.mapN r).countAt (k.layoutParams r f params) bufs n g = 1 :=
  Internal.mapN_countAt k r f params bufs n g

/-- The destination of a work item of `mapN`: its position in the layout of the first input. -/
theorem Lemmas.mapN_destAt (g s : Nat) :
    (k.mapN r).destAt (k.layoutParams r f params) bufs n g s = Update.posN f r 0 n g :=
  Internal.mapN_destAt k r f params bufs n g s

/-- **What a work item of `mapN` stores**: the tree at the entries of the inputs, each at the position of the work
item in its layout, in every model. -/
theorem Lemmas.mapN_valAt (g s : Nat) :
    (k.mapN r).valAt (k.layoutParams r f params) bufs n g s
      = k.eval (fun i => (bufs.get (rvar (nvar + 1) i.val i.isLt)).read (Update.posN f r (i.val * (r + 1)) n g))
          params :=
  Internal.mapN_valAt k r f params bufs n g s

/-- **`mapN` is independent** when different work items have different positions in the first layout. -/
theorem Lemmas.mapN_independent (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (k.mapN r).Independent (k.layoutParams r f params) bufs n m :=
  Internal.mapN_independent k r f params bufs n m hinj

/-- **`mapN` may store into the first input**: a work item loads it only at its own destination. -/
theorem Lemmas.mapN_inPlace (m : Nat) : (k.mapN r).InPlace (k.layoutParams r f params) bufs n m 0 :=
  Internal.mapN_inPlace k r f params bufs n m

end NumLean.MapExpr
