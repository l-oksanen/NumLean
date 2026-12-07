/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Lib.Update
public import Tests.Kernel.Lib.Examples.Update

/-!
# The entries of the updates in place, in every model

For `axpyT` and `scalT` (`Tests/Kernel/Lib/Update.lean`: `axpyS` and `scalS` through
`StoreKernel.runInPlace`), what every entry of the result is, in every model:

* `getElem_axpyT_dest`: the entry at the destination `yo + i ys` of the work item `i` is
  `fma a x[xo + i xs] y[yo + i ys]`; `getElem_axpyT_other`: an entry that is no destination is the entry of `y`;
* `getElem_scalT_dest`, `getElem_scalT_other`: the same for `a * y[yo + i ys]`.

So the result is determined entry by entry: on the floats this fixes the bits. The proofs use the library's
`AnyBuf.Lemmas.read_ofTensor` and `Lemmas.initFn_fin`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Update

open NumLean.KernelLang NumLean NumLean.Tensor
open NumLean.Tests.KernelLang.Examples

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry of `axpyT` at the destination of a work item.** -/
theorem getElem_axpyT_dest {m k : Nat} (a : R) (xo xs yo ys : Int) (hys : ys ≠ 0) (n : Nat) (x : R^[k]) (y : R^[m])
    (i : Nat) (hi : i < n) (j : Fin m) (hj : yo + (i : Int) * ys = (j.val : Int)) :
    (axpyT a xo xs yo ys hys n x y)[j]
      = ROps.fma a ((AnyBuf.ofTensor x).view.read (xo + (i : Int) * xs)) y[j] := by
  unfold axpyT
  refine (StoreKernel.Lemmas.getElem_runInPlace axpyS _ (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) (n : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.axpyS_destAt a xo xs yo ys (AnyBuf.ofTensor y).view (AnyBuf.ofTensor x).view n i 0
  have hv := Update.Lemmas.axpyS_valAt a xo xs yo ys (AnyBuf.ofTensor y).view (AnyBuf.ofTensor x).view n i 0
  have key := StoreKernel.Lemmas.evalSeq_dest axpyS (a, (xo, (xs, (yo, (ys, ())))))
    ((AnyBuf.ofTensor y).view, ((AnyBuf.ofTensor x).view, ())) n m
    (Update.Lemmas.axpyS_independent a xo xs yo ys hys _ _ n m) (initFn y) (i := i) (s := 0) hi
    (by rw [Update.Lemmas.axpyS_countAt]; omega)
    (by rw [hd, hj]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hj, hv, hj, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- **An entry of `axpyT` that is no destination is the entry of `y`.** -/
theorem getElem_axpyT_other {m k : Nat} (a : R) (xo xs yo ys : Int) (hys : ys ≠ 0) (n : Nat) (x : R^[k]) (y : R^[m])
    (j : Fin m) (hno : ∀ i : Nat, i < n → yo + (i : Int) * ys ≠ (j.val : Int)) :
    (axpyT a xo xs yo ys hys n x y)[j] = y[j] := by
  unfold axpyT
  refine (StoreKernel.Lemmas.getElem_runInPlace axpyS _ (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) (n : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched axpyS (a, (xo, (xs, (yo, (ys, ())))))
    ((AnyBuf.ofTensor y).view, ((AnyBuf.ofTensor x).view, ())) n m (initFn y) j.val fun i s hi _ => ?_).trans
    (NumLean.KernelLang.Lemmas.initFn_fin y j)
  rw [Update.Lemmas.axpyS_destAt]
  exact hno i hi

/-- **The entry of `scalT` at the destination of a work item.** -/
theorem getElem_scalT_dest {m : Nat} (a : R) (yo ys : Int) (hys : ys ≠ 0) (n : Nat) (y : R^[m])
    (i : Nat) (hi : i < n) (j : Fin m) (hj : yo + (i : Int) * ys = (j.val : Int)) :
    (scalT a yo ys hys n y)[j] = a * y[j] := by
  unfold scalT
  refine (StoreKernel.Lemmas.getElem_runInPlace scalS _ (AnyBuf.ofTensor y, ()) (n : Grid) .here _ _ j).trans ?_
  have hd := Update.Lemmas.scalS_destAt a yo ys (AnyBuf.ofTensor y).view n i 0
  have hv := Update.Lemmas.scalS_valAt a yo ys (AnyBuf.ofTensor y).view n i 0
  have key := StoreKernel.Lemmas.evalSeq_dest scalS (a, (yo, (ys, ()))) ((AnyBuf.ofTensor y).view, ()) n m
    (Update.Lemmas.scalS_independent a yo ys hys _ n m) (initFn y) (i := i) (s := 0) hi
    (by rw [Update.Lemmas.scalS_countAt]; omega)
    (by rw [hd, hj]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hj, hv, hj, AnyBuf.Lemmas.read_ofTensor] at key
  exact key

/-- **An entry of `scalT` that is no destination is the entry of `y`.** -/
theorem getElem_scalT_other {m : Nat} (a : R) (yo ys : Int) (hys : ys ≠ 0) (n : Nat) (y : R^[m])
    (j : Fin m) (hno : ∀ i : Nat, i < n → yo + (i : Int) * ys ≠ (j.val : Int)) :
    (scalT a yo ys hys n y)[j] = y[j] := by
  unfold scalT
  refine (StoreKernel.Lemmas.getElem_runInPlace scalS _ (AnyBuf.ofTensor y, ()) (n : Grid) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched scalS (a, (yo, (ys, ()))) ((AnyBuf.ofTensor y).view, ()) n m
    (initFn y) j.val fun i s hi _ => ?_).trans (NumLean.KernelLang.Lemmas.initFn_fin y j)
  rw [Update.Lemmas.scalS_destAt]
  exact hno i hi

end NumLean.Tests.KernelLang.Update
