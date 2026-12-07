/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.ScatterRed

/-!
# The ordered scatter-add of one destination per work item: what it computes

The theorems about `scatterRedN p` (`Lib/ScatterRed.lean`), in the namespace `Update.Lemmas`. They are proved in
`Lib/Internal/ScatterRed.lean`; the ones to use, with the integer parameters `f` (`Env.ints`):

* `scatterRedN_countAt`, `scatterRedN_destAt`, `scatterRedN_valAt`: a work item has one slot, at its position in
  the layout of the destination (`Update.posN f p 0`), with the value
  `forLoop 0 T (fun t acc => acc + src[spos + t * sred]) dst[dpos]` in every model: the contributions added in
  order;
* `scatterRedN_independent`: the launch is independent when different work items have different destinations;
* `scatterRedN_inPlace`: the launch may store into the destination it reads (`StoreKernel.InPlace`), with no
  hypothesis.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `scatterRedN` has one slot. -/
theorem Update.Lemmas.scatterRedN_countAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i : Nat) :
    (scatterRedN p).countAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i = 1 :=
  Update.Internal.scatterRedN_countAt p f y x n i

/-- The destination of a work item of `scatterRedN`: its position in the layout of the destination. -/
theorem Update.Lemmas.scatterRedN_destAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterRedN p).destAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i s = Update.posN f p 0 n i :=
  Update.Internal.scatterRedN_destAt p f y x n i s

/-- **What a work item of `scatterRedN` stores**: the entry of the destination at its position, then
`+ src[spos + t * sred]` for `t = 0, 1, …, T - 1`, in this order, in every model (`T` is the parameter `2 p + 2`,
`sred` the parameter `2 p + 3`). -/
theorem Update.Lemmas.scatterRedN_valAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterRedN p).valAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i s
      = forLoop 0 (f (2 * p + 2)).toNat (fun t acc => acc + x.read (Update.posN f p (p + 1) n i + t * f (2 * p + 3)))
          (y.read (Update.posN f p 0 n i)) :=
  Update.Internal.scatterRedN_valAt p f y x n i s

/-- **`scatterRedN` is independent** when different work items have different positions in the layout of the
destination. -/
theorem Update.Lemmas.scatterRedN_independent (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f p 0 n i = Update.posN f p 0 n i' → i = i') :
    (scatterRedN p).Independent (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n m :=
  Update.Internal.scatterRedN_independent p f y x n m hinj

/-- **`scatterRedN` may store into the destination it reads**: a work item loads the destination only at its own
position. -/
theorem Update.Lemmas.scatterRedN_inPlace (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    (scatterRedN p).InPlace (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n m 0 :=
  Update.Internal.scatterRedN_inPlace p f y x n m

end NumLean.KernelLang
