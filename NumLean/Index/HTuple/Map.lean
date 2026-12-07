/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Index.Internal.RowMajor
public import NumLean.Index.HTuple.AlgebraLemmas
public import NumLean.Index.HTuple.RefinesLemmas

/-!
# Affine maps between hierarchical tuples

`HTupleMap D p q` is the affine map `x ↦ offset + x.dot stride` from `HTuple I p` to `HTuple D q`,
the data (offset and strides) of a tensor layout. It offers `eval`, `id`, `const`, `comp`, `fst`,
`snd`, `prod`, `cast`, the row-major and column-major maps `rowMajorMap` and `colMajorMap`, each with
its `eval_*` statement. The bounded version is `FinHTupleMap` in `NumLean/Index/Layout.lean`.
-/

@[expose] public section

namespace NumLean

/-- An affine map between hierarchical tuple profiles. -/
structure HTupleMap (D : Type u) (p q : HTuple.Profile) where
  offset : HTuple D q
  stride : HTuple (HTuple D q) p

namespace HTupleMap

variable {I : Type u} {J : Type v} {K : Type w}
variable {p q r : HTuple.Profile}

/-- Evaluate an affine `HTupleMap`. -/
def eval [Zero J] [Add J] [SMul I J] (f : HTupleMap J p q) (x : HTuple I p) : HTuple J q :=
  f.offset + x.dot f.stride

@[simp]
theorem Lemmas.eval_mk [Zero J] [Add J] [SMul I J]
    (offset : HTuple J q) (strides : HTuple (HTuple J q) p) (x : HTuple I p) :
    (HTupleMap.mk offset strides).eval x = offset + x.dot strides := rfl

open NumLean.HTupleMap.Lemmas

/-- Apply a natural-number affine map as a function. -/
instance : CoeFun (HTupleMap Nat p q) (fun _ => HTuple Nat p → HTuple Nat q) := ⟨eval⟩

variable (K) in
/-- Identity affine `HTupleMap`. -/
def id [Zero K] [One K] (p : HTuple.Profile) : HTupleMap K p p where
  offset := 0
  stride := HTuple.basisTuple p

@[simp]
theorem Lemmas.eval_id [Semiring I] (x : HTuple I p) : (id I p).eval x = x := by
  simp [id, eval]

/-- Constant affine map. -/
def const [Zero K] (p : HTuple.Profile) (x : HTuple K q) : HTupleMap K p q where
  offset := x
  stride := 0

@[simp]
theorem Lemmas.eval_const [Semiring I] [AddCommMonoid K] [Module I K]
    (x : HTuple K q) (i : HTuple I p) :
    (const p x).eval i = x := by
  simp [const, eval]

/-- Compose affine `HTupleMap`s. -/
def comp [Zero K] [Add K] [SMul J K] (g : HTupleMap K q r) (f : HTupleMap J p q) :
    HTupleMap K p r where
  offset := g.offset + f.offset.dot g.stride
  stride := f.stride.map fun fs => fs.dot g.stride

@[simp]
theorem Lemmas.eval_comp [Semiring I] [Semiring J] [AddCommMonoid K] [Module I J]
    [Module J K] [Module I K] [IsScalarTower I J K]
    (g : HTupleMap K q r) (f : HTupleMap J p q) (x : HTuple I p) :
    (g.comp f).eval x = g.eval (f.eval x) := by
  simp [comp, eval]
  rw [HTuple.Lemmas.dot_add_left, HTuple.Lemmas.dot_map_dot]
  simp [add_assoc]

/-- Project the left component of a product-valued affine map. -/
def fst (f : HTupleMap K p (.prod q r)) : HTupleMap K p q where
  offset := f.offset.fst
  stride := f.stride.map HTuple.fst

@[simp]
theorem Lemmas.eval_fst [Zero K] [Add K] [SMul I K] (f : HTupleMap K p (.prod q r))
    (i : HTuple I p) :
    f.fst.eval i = (f.eval i).fst := by
  cases f with | mk offset stride =>
  cases offset with | prod offset₀ offset₁ =>
  simp [fst, eval, HTuple.Lemmas.dot_map_prod_fst]
  cases i.dot stride with | prod x y => rfl

/-- Project the right component of a product-valued affine map. -/
def snd (f : HTupleMap K p (.prod q r)) : HTupleMap K p r where
  offset := f.offset.snd
  stride := f.stride.map HTuple.snd

@[simp]
theorem Lemmas.eval_snd [Zero K] [Add K] [SMul I K] (f : HTupleMap K p (.prod q r))
    (i : HTuple I p) :
    f.snd.eval i = (f.eval i).snd := by
  cases f with | mk offset stride =>
  cases offset with | prod offset₀ offset₁ =>
  simp [snd, eval, HTuple.Lemmas.dot_map_prod_snd]
  cases i.dot stride with | prod x y => rfl

/-- Pair two affine maps with the same source profile. -/
def prod (f : HTupleMap K p q) (g : HTupleMap K p r) : HTupleMap K p (.prod q r) where
  offset := .prod f.offset g.offset
  stride := HTuple.map₂ (fun x y => HTuple.prod x y) f.stride g.stride

@[simp]
theorem Lemmas.eval_prod [Zero K] [Add K] [SMul I K] (f : HTupleMap K p q) (g : HTupleMap K p r)
    (i : HTuple I p) :
    (f.prod g).eval i = HTuple.prod (f.eval i) (g.eval i) := by
  cases f with | mk offset₀ stride₀ =>
  cases g with | mk offset₁ stride₁ =>
  simp [prod, eval, HTuple.Lemmas.dot_map₂_prod]

/-- Cast an affine map across definitionally/simp-equal source and destination profiles. -/
def cast {p q : HTuple.Profile} (f : HTupleMap K p q) (p' q' : HTuple.Profile)
    (hp : p' = p := by exact show _ by simp) (hq : q' = q := by exact show _ by simp) :
    HTupleMap K p' q' := by
  cases hp
  cases hq
  exact f

@[simp]
theorem Lemmas.eval_cast [Zero J] [Add J] [SMul I J]
    {p q : HTuple.Profile} (f : HTupleMap J p q) (p' q' : HTuple.Profile)
    (hp : p' = p) (hq : q' = q) (i : HTuple I p') :
    (f.cast p' q' hp hq).eval i = hq.symm ▸ f.eval (hp ▸ i) := by
  cases hp
  cases hq
  rfl

/-- Row-major affine linearization map from `0...shape` into a flat natural coordinate. -/
def rowMajorMap (shape : HTuple Nat q) : HTupleMap Nat q .leaf where
  offset := .leaf 0
  stride := shape.rowMajorStride.map HTuple.leaf

/-- The row-major map sends `i` to its row-major index in `shape`. -/
@[simp]
theorem Lemmas.eval_rowMajorMap (shape : HTuple Nat q) (i : HTuple Nat q) :
    rowMajorMap shape i = h(i.rowMajorIndex shape) := by
  simp [rowMajorMap, HTuple.Lemmas.rowMajorIndex_eq_dot_rowMajorStride, HTuple.Lemmas.dot_map_leaf]

/-- The row-major map sends coordinates bounded by `shape` into `0...shape.numel`. -/
theorem Lemmas.eval_rowMajorMap_lt_card {shape : HTuple Nat q} {i : HTuple Nat q}
    (hi : i <ₑ shape) : rowMajorMap shape i <ₑ h(shape.numel) := by
  rw [eval_rowMajorMap]
  simpa using HTuple.Lemmas.rowMajorIndex_lt_numel hi

/-- Column-major affine linearization map from `0...shape` into a flat natural coordinate. -/
def colMajorMap (shape : HTuple Nat q) : HTupleMap Nat q .leaf where
  offset := .leaf 0
  stride := shape.colMajorStride.map HTuple.leaf

/-- The column-major map sends `i` to its column-major index in `shape`. -/
@[simp]
theorem Lemmas.eval_colMajorMap (shape : HTuple Nat q) (i : HTuple Nat q) :
    colMajorMap shape i = h(i.colMajorIndex shape) := by
  simp [colMajorMap, HTuple.Lemmas.colMajorIndex_eq_dot_colMajorStride, HTuple.Lemmas.dot_map_leaf]

/-- The column-major map sends coordinates bounded by `shape` into `0...shape.numel`. -/
theorem Lemmas.eval_colMajorMap_lt_card {shape : HTuple Nat q} {i : HTuple Nat q}
    (hi : i <ₑ shape) : colMajorMap shape i <ₑ h(shape.numel) := by
  rw [eval_colMajorMap]
  simpa using HTuple.Lemmas.colMajorIndex_lt_numel hi

end HTupleMap

end NumLean
