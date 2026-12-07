/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.OperationsLemmas
public import NumLean.Rounding.Scalar

@[expose] public section

open NumLean.SmallTensor.Lemmas

/-!
# Elementwise `min`, `max` and `abs` on `SmallTensor` at floats

The finiteness and the exact value of the components of `x.min y`, `x.max y` and `x.abs`
(`NumLean/SmallTensor/Elementwise.lean`) at a float scalar with `LawfulRoundingROps`: the
operations are exact (`toReal_min`, `toReal_max`, `toReal_abs`), for finite components
(`isFinite_getElem_min`, `toReal_getElem_min`, the same for `max`, `isFinite_getElem_abs`,
`toReal_getElem_abs`).

It serves `NumLean/SmallTensor/Elementwise.lean`.
-/

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

variable [ROps R] [ToReal R] [LawfulRoundingROps R]

theorem Lemmas.isFinite_getElem_min (x y : SmallTensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : ROps.IsFinite (x.min y)[i] := by
  rw [getElem_min]; exact LawfulRoundingROps.isFinite_min hx hy

open NumLean.SmallTensor.Lemmas

theorem Lemmas.toReal_getElem_min (x y : SmallTensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : toReal (x.min y)[i] = min (toReal x[i]) (toReal y[i]) := by
  rw [getElem_min]; exact LawfulRoundingROps.toReal_min hx hy

theorem Lemmas.isFinite_getElem_max (x y : SmallTensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : ROps.IsFinite (x.max y)[i] := by
  rw [getElem_max]; exact LawfulRoundingROps.isFinite_max hx hy

theorem Lemmas.toReal_getElem_max (x y : SmallTensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i])
    (hy : ROps.IsFinite y[i]) : toReal (x.max y)[i] = max (toReal x[i]) (toReal y[i]) := by
  rw [getElem_max]; exact LawfulRoundingROps.toReal_max hx hy

theorem Lemmas.isFinite_getElem_abs (x : SmallTensor R s) (i : FinHTuple s) :
    ROps.IsFinite x.abs[i] ↔ ROps.IsFinite x[i] := by
  rw [getElem_abs]; exact LawfulRoundingROps.isFinite_abs

theorem Lemmas.toReal_getElem_abs (x : SmallTensor R s) (i : FinHTuple s) (hx : ROps.IsFinite x[i]) :
    toReal x.abs[i] = |toReal x[i]| := by
  rw [getElem_abs]; exact LawfulRoundingROps.toReal_abs hx

end SmallTensor

end NumLean
