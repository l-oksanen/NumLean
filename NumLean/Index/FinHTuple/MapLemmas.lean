/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.FinHTuple.Map

/-!
# Lemmas of `FinHTupleMap`

The theorems about `Index/FinHTuple/Map.lean`, in the namespace `FinHTupleMap.Lemmas`: `eval_mk`,
`evalFin_val`, `getElem_val`, `getElem_isLt`, `not_le_toScalar_of_mem`, and the `eval_*` laws of the
constructors (`eval_id`, `eval_strided1D`, `eval_rowMajorMap`, `eval_cast`, …).
-/

@[expose] public section

namespace NumLean

namespace FinHTupleMap

variable {p q : HTuple.Profile} {src : HTuple Nat p} {dst : HTuple Nat q}

@[simp]
theorem Lemmas.eval_mk (f : HTupleMap Nat p q) (hf : ∀ i : HTuple Nat p, i <ₑ src → f.eval i <ₑ dst)
    (x : HTuple Nat p) :
    (FinHTupleMap.mk f hf) x = f x := by simp [eval]

open NumLean.FinHTupleMap.Lemmas

@[simp]
theorem Lemmas.evalFin_val (f : FinHTupleMap src dst) (i : FinHTuple src) :
    (f.evalFin i).val = f.eval i.val := rfl

@[simp]
theorem Lemmas.getElem_val (f : FinHTupleMap src dst) (i : HTuple Nat p) (h : i <ₑ src) :
    (f[i]'h).val = f.eval i := rfl

@[simp]
theorem Lemmas.getElem_isLt (f : FinHTupleMap src dst) (i : HTuple Nat p) (h : i <ₑ src) :
    (f[i]'h).isLt = f.inBounds i h := rfl
/-- Contradiction form of `eval_toScalar_lt_of_mem`, matching `grind`'s negated `<` goals. -/
theorem Lemmas.not_le_toScalar_of_mem {n : Nat} (f : FinHTupleMap src h(n)) (i : HTuple Nat p)
    (hi : i ∈ ((0 : HTuple Nat p)...src))
    (hle : n ≤ (f i : HTuple Nat .leaf).toScalar) : False := by
  exact (Nat.not_le_of_gt ((NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem f) i hi)) hle

grind_pattern not_le_toScalar_of_mem =>
  i ∈ ((0 : HTuple Nat p)...src), n ≤ (f i : HTuple Nat .leaf).toScalar

end FinHTupleMap

end NumLean

namespace NumLean

namespace FinHTupleMap

variable {p q : HTuple.Profile} {src : HTuple Nat p} {dst : HTuple Nat q}

@[simp]
theorem Lemmas.id_eval (src : HTuple Nat p) (i : HTuple Nat p) : id src i = i := by
  simp [id, eval]

open NumLean.FinHTupleMap.Lemmas

@[simp]
theorem Lemmas.eval_strided1D {len n : Nat} (off inc : Nat)
    (hb : off + len * inc ≤ n ∧ inc ≠ 0) (i : HTuple Nat .leaf) :
    strided1D off inc hb i = h(off + i.toScalar * inc) := by
  cases i
  simp [strided1D, eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith, nsmul_eq_mul]

@[simp]
theorem Lemmas.eval_contiguous1D {len n : Nat} (off : Nat) (hb : off + len ≤ n)
    (i : HTuple Nat .leaf) :
    contiguous1D off hb i = h(off + i.toScalar) := by
  cases i
  simp [contiguous1D, eval_strided1D]

/-- A map composed with the projection `sndMap` ignores the first (batch) coordinate: the layout
`g.comp (sndMap bs m)` has stride `0` along `bs`. -/
@[simp]
theorem Lemmas.eval_comp_sndMap {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (bs : HTuple Nat p) (b : HTuple Nat p) (x : HTuple Nat q) :
    (g.comp (sndMap bs mid)) (HTuple.prod b x) = g x := by
  simp [sndMap, eval_snd, eval_comp]

@[simp]
theorem Lemmas.eval_unitBatch (f : FinHTupleMap src dst) (i : HTuple Nat (.prod .unit p)) :
    f.unitBatch i = f i.snd := by
  cases i with | prod b i =>
  cases b
  simp [unitBatch, eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith]

@[simp]
theorem Lemmas.eval_pair {p' q' : HTuple.Profile} {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src' dst')
    (i : HTuple Nat (.prod p p')) :
    f.pair g i = HTuple.prod (f i.fst) (g i.snd) := by
  simp [pair]

@[simp]
theorem Lemmas.eval_rowMajorMap (shape : HTuple Nat p) (i : HTuple Nat p) :
    rowMajorMap shape i = h(i.rowMajorIndex shape) := by
  simp [rowMajorMap, eval]

theorem Lemmas.eval_rowMajorMap_eq_linearIndex (shape : HTuple Nat p) (i : HTuple Nat p) :
    rowMajorMap shape i = h(HTuple.Range.linearIndex 0 shape i) := by
  simp [HTuple.Range.linearIndex_zero]

@[simp]
theorem Lemmas.eval_colMajorMap (shape : HTuple Nat p) (i : HTuple Nat p) :
    colMajorMap shape i = h(i.colMajorIndex shape) := by
  simp [colMajorMap, eval]

@[simp]
theorem Lemmas.eval_point (shape : HTuple Nat p) (x : HTuple Nat .leaf) (y : HTuple Nat p)
    (h : y <ₑ shape := by get_elem_tactic) :
  (point shape y) x = y := by simp [point]

@[simp]
theorem Lemmas.eval_cast {p q} {src : HTuple Nat p} {dst : HTuple Nat q}
    (f : FinHTupleMap src dst) (src' dst')
    (hsrc : src' = src) (hdst : dst' = dst) (i : HTuple Nat p) :
    f.cast src' dst' hsrc hdst i = f i := by
  simp [cast, eval]

/-- A cast row-major layout evaluates to the row-major index. A pre-simp (`↓`) lemma: plain `simp`
would first rewrite `shape.numel` inside the arguments of the cast, after which `eval_cast` and
`eval_rowMajorMap` no longer match the stated `dst'`. -/
@[simp ↓]
theorem Lemmas.eval_cast_rowMajorMap {p} (shape : HTuple Nat p) (src' dst')
    (hsrc : src' = shape) (hdst : dst' = h(shape.numel)) (i : HTuple Nat p) :
    ((rowMajorMap shape).cast src' dst' hsrc hdst) i = h(i.rowMajorIndex shape) := by
  rw [eval_cast, eval_rowMajorMap]

end FinHTupleMap

end NumLean
