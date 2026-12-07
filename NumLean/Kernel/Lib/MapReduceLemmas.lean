/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.MapReduce

/-!
# The kernels of the reductions of an element-wise map: what they compute

The theorems about `MapExpr.gmapN` and `MapExpr.maxN` (`Lib/MapReduce.lean`), in the namespace `MapExpr.Lemmas`,
proved in `Lib/Internal/MapReduce.lean`:

* `gmapN_countAt`, `gmapN_destAt`, `gmapN_valAt`, `gmapN_independent`: the work item `g` of `gmapN k r` stores the
  tree at the entries of the inputs, each at the position of the work item in its layout, at the entry `g`, in
  every model; the launch is independent;
* `maxN_countAt`, `maxN_destAt`, `maxN_valAt`, `maxN_independent`: the one work item of `maxN k r` stores at the
  entry `0` **the left fold of `ROps.max`** over the tree at the entries of the layout at the row-major positions
  `0, 1, …, count - 1`, from the first one, in every model;
* `maxSegN_countAt`, `maxSegN_destAt`, `maxSegN_valAt`, `maxSegN_independent`: the work item `g` of `maxSegN k r`
  stores at the entry `g` the left fold of `ROps.max` over the tree at the entries of its segment.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nvar nparam : Nat}

section Gather

variable (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.layoutSig r).bufs) (n : Grid)

/-- A work item of `gmapN` has one slot. -/
theorem Lemmas.gmapN_countAt (g : Nat) : (k.gmapN r).countAt (k.layoutParams r f params) bufs n g = 1 :=
  Internal.gmapN_countAt k r f params bufs n g

/-- The destination of the work item `g` of `gmapN` is `g`. -/
theorem Lemmas.gmapN_destAt (g s : Nat) : (k.gmapN r).destAt (k.layoutParams r f params) bufs n g s = g :=
  Internal.gmapN_destAt k r f params bufs n g s

/-- **What a work item of `gmapN` stores**: the tree at the entries of the inputs, each at the position of the work
item in its layout, in every model. -/
theorem Lemmas.gmapN_valAt (g s : Nat) :
    (k.gmapN r).valAt (k.layoutParams r f params) bufs n g s
      = k.eval (fun i => (bufs.get (rvar nvar i.val i.isLt)).read (Update.posN f r (i.val * (r + 1)) n g)) params :=
  Internal.gmapN_valAt k r f params bufs n g s

/-- **`gmapN` is independent**: every work item stores at its own entry. -/
theorem Lemmas.gmapN_independent (m : Nat) : (k.gmapN r).Independent (k.layoutParams r f params) bufs n m :=
  Internal.gmapN_independent k r f params bufs n m

end Gather

section Max

variable (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count : Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.foldSig r).bufs) (n : Grid)

/-- A work item of `maxN` has one slot. -/
theorem Lemmas.maxN_countAt (g : Nat) : (k.maxN r).countAt (k.foldParams r f count params) bufs n g = 1 :=
  Internal.maxN_countAt k r f count params bufs n g

/-- The destination of a work item of `maxN` is the entry `0`. -/
theorem Lemmas.maxN_destAt (g s : Nat) : (k.maxN r).destAt (k.foldParams r f count params) bufs n g s = 0 :=
  Internal.maxN_destAt k r f count params bufs n g s

/-- **What the work item of `maxN` stores**: the left fold of `ROps.max` over the tree at the entries of the layout
at the row-major positions `0, 1, …, count - 1`, from the first one, in every model. -/
theorem Lemmas.maxN_valAt (g s : Nat) :
    (k.maxN r).valAt (k.foldParams r f count params) bufs n g s
      = Fin.foldl (count - 1).toNat
          (fun acc (j : Fin (count - 1).toNat) =>
            ROps.max acc (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) (1 + (j.val : Int)))) params))
          (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) 0)) params) :=
  Internal.maxN_valAt k r f count params bufs n g s

/-- **`maxN` is independent** on a launch of one work item. -/
theorem Lemmas.maxN_independent (m : Nat) :
    (k.maxN r).Independent (k.foldParams r f count params) bufs (1 : Nat) m :=
  Internal.maxN_independent k r f count params bufs m

end Max

section Seg

variable (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count len : Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.segSig r).bufs) (n : Grid)

/-- A work item of `maxSegN` has one slot. -/
theorem Lemmas.maxSegN_countAt (g : Nat) :
    (k.maxSegN r).countAt (k.segParams r f count len params) bufs n g = 1 :=
  Internal.maxSegN_countAt k r f count len params bufs n g

/-- The destination of the work item `g` of `maxSegN` is `g`. -/
theorem Lemmas.maxSegN_destAt (g s : Nat) :
    (k.maxSegN r).destAt (k.segParams r f count len params) bufs n g s = g :=
  Internal.maxSegN_destAt k r f count len params bufs n g s

/-- **What the work item `g` of `maxSegN` stores**: the left fold of `ROps.max` over the tree at the entries of its
segment, `g C, g C + 1, …` (`min C (count - g C)` of them), from the first one, in every model. -/
theorem Lemmas.maxSegN_valAt (g s : Nat) :
    (k.maxSegN r).valAt (k.segParams r f count len params) bufs n g s
      = Fin.foldl (Min.min len (count - (g : Int) * len) - 1).toNat
          (fun acc (j : Fin (Min.min len (count - (g : Int) * len) - 1).toNat) =>
            ROps.max acc (k.eval (fun _ => (bufs.get .here).read
              (Axes.posZ f r 0 (2 * r) ((g : Int) * len + (1 + (j.val : Int))))) params))
          (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) ((g : Int) * len + 0))) params) :=
  Internal.maxSegN_valAt k r f count len params bufs n g s

/-- **`maxSegN` is independent**: every work item stores at its own entry. -/
theorem Lemmas.maxSegN_independent (m : Nat) :
    (k.maxSegN r).Independent (k.segParams r f count len params) bufs n m :=
  Internal.maxSegN_independent k r f count len params bufs n m

end Seg

end NumLean.MapExpr
