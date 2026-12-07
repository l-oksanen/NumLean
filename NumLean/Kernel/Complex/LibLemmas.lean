/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Lib

/-!
# Complex kernels on buffers of `real[2]`: what they compute

The theorems about the kernels of `Complex/Lib.lean`, in the namespace `Cx.Lemmas`, proved in
`Complex/Internal/Lib.lean`, for `cupdN op r` with the complex parameter `a`, the integer
parameters `f` (`Env.ints`), the view `y` of the flat storage and the view `x` of the operand:

* `cupdN_countAt`, `cupdN_destAt`: a work item has one slot, whose destination is its position in the layout of
  `y` (`Update.posN f r (r + 1)`, the position of the real `updN`), an element of `real[2]`;
* `cupdN_valAt`: **what a work item stores**, in every model: `op.eval a (Cx.readPair y ypos) (x.read xpos)` (the
  operand is `0` for `scal`, which does not read it);
* `cupdN_independent`: the launch is independent when different work items have different positions in the
  layout of `y`;
* `cupdN_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), with no hypothesis
  on the layouts.

For `cgerS` on a launch over `I x J` (`Grid.ofDims [I, J]`), the work item `g` the entry `(g / J, g % J)`:
`cgerS_countAt`, `cgerS_destAt` (`ao + i ar + j ac`), `cgerS_valAt` (the old entry plus
`(alpha * x[xo + i xs]) * y[yo + j ys]`, on pairs), `cgerS_independent` (when the destinations of the work items
differ), `cgerS_inPlace`; `axisIndex_two`: the indices of the work item along the two axes.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

variable (op : Cx.Op) (r : Nat) (a : SmallTensor R h(2)) (f : Nat → Int) (y : BufView R .real)
  (x : BufView R (.vec 2)) (n : Grid)

/-- A work item of `cupdN` has one slot. -/
theorem cupdN_countAt (g : Nat) :
    (cupdN op r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g = 1 :=
  Internal.cupdN_countAt op r a f y x n g

/-- The destination of a work item of `cupdN`: its position in the layout of `y`. -/
theorem cupdN_destAt (g s : Nat) :
    (cupdN op r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g s = Update.posN f r (r + 1) n g :=
  Internal.cupdN_destAt op r a f y x n g s

/-- **What a work item of `cupdN` stores**: the update of the old entry at its position in the layout of `y`
with the entry of `x` at its position in the layout of `x` (zero for `scal`, which does not read it). -/
theorem cupdN_valAt (g s : Nat) :
    (cupdN op r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n g s
      = op.eval a (Cx.readPair y (Update.posN f r (r + 1) n g))
          (if op.usesX then x.read (Update.posN f r 0 n g) else 0) :=
  Internal.cupdN_valAt op r a f y x n g s

/-- **`cupdN` is independent** when different work items have different positions in the layout of `y`. -/
theorem cupdN_independent (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (cupdN op r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m :=
  Internal.cupdN_independent op r a f y x n m hinj

/-- **`cupdN` may store into the buffer `y` it reads**: a work item loads `y` only at the two scalars of its own
destination. -/
theorem cupdN_inPlace (m : Nat) :
    (cupdN op r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m 0 :=
  Internal.cupdN_inPlace op r a f y x n m

section Ger

variable (alpha : SmallTensor R h(2)) (xo xs yo ys ao ar ac : Int) (A : BufView R .real) (x y : BufView R (.vec 2))
  (I J : Nat)

/-- The row and the column of the work item `g` of a launch over `I x J`: `g / J` and `g % J`. -/
theorem axisIndex_two (g : Nat) : axisIndex [I, J] g 2 0 = g / J ∧ axisIndex [I, J] g 2 1 = g % J :=
  Internal.axisIndex_two I J g

/-- A work item of `cgerS` has one slot. -/
theorem cgerS_countAt (g : Nat) :
    cgerS.countAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g = 1 :=
  Internal.cgerS_countAt alpha xo xs yo ys ao ar ac A x y I J g

/-- The destination of the work item `g = i J + j` of `cgerS`: `ao + i ar + j ac`. -/
theorem cgerS_destAt (g s : Nat) :
    cgerS.destAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g s = ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac :=
  Internal.cgerS_destAt alpha xo xs yo ys ao ar ac A x y I J g s

/-- **What a work item of `cgerS` stores**: the old entry at its destination plus `(alpha * x[row]) * y[column]`,
the arithmetic on pairs. -/
theorem cgerS_valAt (g s : Nat) :
    cgerS.valAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) g s
      = Cx.add (Cx.readPair A (ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac))
          (Cx.mul (Cx.mul alpha (x.read (xo + ((g / J : Nat) : Int) * xs))) (y.read (yo + ((g % J : Nat) : Int) * ys))) :=
  Internal.cgerS_valAt alpha xo xs yo ys ao ar ac A x y I J g s

/-- **`cgerS` is independent** when different work items of `I x J` have different destinations. -/
theorem cgerS_independent (m : Nat) (hinj : ∀ g g' : Nat, g < I * J → g' < I * J →
      ao + ((g / J : Nat) : Int) * ar + ((g % J : Nat) : Int) * ac
        = ao + ((g' / J : Nat) : Int) * ar + ((g' % J : Nat) : Int) * ac → g = g') :
    cgerS.Independent (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m :=
  Internal.cgerS_independent alpha xo xs yo ys ao ar ac A x y I J m hinj

/-- **`cgerS` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem cgerS_inPlace (m : Nat) :
    cgerS.InPlace (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m 0 :=
  Internal.cgerS_inPlace alpha xo xs yo ys ao ar ac A x y I J m

end Ger

end Cx.Lemmas

end NumLean.KernelLang
