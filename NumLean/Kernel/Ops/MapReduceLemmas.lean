/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.MapReduce

/-!
# The reductions of an element-wise map: what they compute

The theorems about `gatherMap`, `mapMax`, `mapMaxSeg`, `mapMaxSeg2` (`Ops/MapReduce.lean`), in the namespace
`Ops.Lemmas`, proved in
`Ops/Internal/MapReduce.lean`:

* `getElem_gatherMap`, `getElem_gatherMap_eq`: the entry `t` of the gather is the tree at the entry of the layout at
  `fromFin t`, in every model (`f` of the entry when the tree computes `f`);
* `mapMaxSeg_eq_foldl`, `mapMaxSeg2_eq_foldl`: the fold by segments (on one or two levels) is the same left fold
  **when `ROps.max` is associative** (the maxima of the segments folded in order);
* `mapMax_eq_foldl`: **the fold is the left fold of `ROps.max` of the law of `TensorKernelOps.tensorMapMax`**,
  `Fin.foldl m (fun acc i => max acc (f xᵢ₊₁)) (f x₀)` over a layout of one axis of `m + 1` entries, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}
variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry `t` of `gatherMap`**: the tree at the entry of the layout at `fromFin t`, in every model. -/
theorem getElem_gatherMap {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (t : Fin shape.numel) :
    (gatherMap k params xs xmap)[t]
      = k.eval (fun _ => xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) t)) params :=
  Internal.getElem_gatherMap k params xs xmap t

/-- **The entry `t` of `gatherMap` is `f` of the entry of the layout at `fromFin t`** when the tree computes `f`. -/
theorem getElem_gatherMap_eq {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout shape h(n)) (t : Fin shape.numel) :
    (gatherMap k params xs xmap)[t] = f (xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) t)) :=
  (Internal.getElem_gatherMap k params xs xmap t).trans (hk _)

/-- **`mapMax` is the left fold of `ROps.max` of the law of `tensorMapMax`**, through a layout of one axis of
`m + 1` entries, when the tree computes `f`, in every model. -/
theorem mapMax_eq_foldl {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMax k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) :=
  Internal.mapMax_eq_foldl k params f hk xs xmap

/-- **`mapMaxSeg` is the left fold of `ROps.max` of the law of `tensorMapMax`** when `ROps.max` is associative, through
a layout of one axis of `m + 1` entries, for every length of the segments, in every model. -/
theorem mapMaxSeg_eq_foldl (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C : Nat) {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMaxSeg C k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) :=
  Internal.mapMaxSeg_eq_foldl hassoc C k params f hk xs xmap

/-- **`mapMaxSeg2` is the left fold of `ROps.max` of the law of `tensorMapMax`** when `ROps.max` is associative. -/
theorem mapMaxSeg2_eq_foldl (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C₁ C₂ : Nat) {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMaxSeg2 C₁ C₂ k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) :=
  Internal.mapMaxSeg2_eq_foldl hassoc C₁ C₂ k params f hk xs xmap

end NumLean.KernelLang.Ops.Lemmas
