/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `SparseVector`. -/

namespace NumLean.Tests.SparseVector

/-- The positions `1` and `4`. -/
def positions : IndexArray 2 := IndexArray.ofFn 5 (fun k => 3 * k.1 + 1) (fun k => by have := k.2; omega)

theorem positions_sorted : positions.Sorted 0 2 := by
  intro i j _ hij _
  simp only [positions, IndexArray.Lemmas.getElem_ofFn]
  have := Fin.lt_def.mp hij
  omega

theorem positions_bounded : positions.Bounded 5 := fun k => by
  simp only [positions, IndexArray.Lemmas.getElem_ofFn]
  have := k.2
  omega

/-- The vector `[0, 2.5, 0, 0, -1]` of length 5, with two stored entries. -/
def x : SparseVector Float64 (Fin 5) :=
  ⟨⟨2, ⟨positions, positions_bounded⟩, positions_sorted⟩,
    Tensor.ofFn fun k => if k.1 = 0 then 2.5 else -1⟩

example (k : Fin x.nnz) :
    (SparseVector.toDense x)[(fromFin (x.indices.get k) : Fin 5)] = x.values[k] :=
  SparseVector.Lemmas.getElem_toDense_index x k

example (i : Fin 5) (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ i.1) : x[i] = 0 :=
  SparseVector.Lemmas.getElem_of_forall_ne x i h

example (i : Fin 5) : (SparseVector.toDense x)[i] = x[i] := by simp

example (i : Fin 5) (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ i.1) : (SparseVector.toDense x)[i] = 0 := by
  simp [SparseVector.Lemmas.getElem_of_forall_ne x i h]

example : SparseVector.mk? (I := Fin 5) positions (Tensor.ofFn fun _ : Fin 2 => (1 : Float64)) =
    some ⟨⟨2, ⟨positions, positions_bounded⟩, positions_sorted⟩, Tensor.ofFn fun _ => 1⟩ :=
  SparseVector.Lemmas.mk?_eq_some _ _ positions_sorted positions_bounded

end NumLean.Tests.SparseVector

namespace NumLean.Tests.SparseVector

/-- A dense vector of `Float64`: `ofDense` drops `-0.0` and keeps NaN, and has no theorem. -/
def dense : Tensor Float64 (Fin 5) :=
  Tensor.ofFn fun i => if i.1 = 1 then 2.5 else if i.1 = 4 then -1 else 0

example : (SparseVector.ofDense dense).nnz =
    (Finset.univ.filter fun i : Fin 5 => !(dense[i] == 0) = true).card :=
  SparseVector.Lemmas.nnz_ofDense dense

-- a type whose `==` is lawful: `ofDense` stores the vector
example (x : Tensor UInt64 (Fin 5)) : SparseVector.toDense (SparseVector.ofDense x) = x :=
  SparseVector.Lemmas.toDense_ofDense x

-- the definitions are the formulas; compiled code runs the kernels
example (x : SparseVector Float64 (Fin 5)) : SparseVector.toDense x = Tensor.ofFn fun i => x[i] := by
  unfold SparseVector.toDense; rfl

example (x : Tensor Float64 (Fin 5)) :
    (SparseVector.ofDense x).pattern = SparseVector.Pattern.filter 5 fun k => !(x[k] == 0) := by
  unfold SparseVector.ofDense; rfl

example : @SparseVector.toDense = @SparseVector.toDenseImpl := SparseVector.Lemmas.toDense_eq_toDenseImpl
example : @SparseVector.ofDense = @SparseVector.ofDenseImpl := SparseVector.Lemmas.ofDense_eq_ofDenseImpl
example : @SparseVector.add = @SparseVector.addImpl := SparseVector.Lemmas.add_eq_addImpl
example : @SparseVector.axpy = @SparseVector.axpyImpl := SparseVector.Lemmas.axpy_eq_axpyImpl

-- `x + y` is stored on the union of the patterns; in `x + x` every stored position is on both sides
example : (x + x).pattern = x.pattern.union x.pattern := SparseVector.Lemmas.pattern_add x x

example (i : Fin 5) (h : i.1 ∈ x.pattern.union x.pattern) :
    (x + x)[i] = if i.1 ∈ x.pattern then (if i.1 ∈ x.pattern then x[i] + x[i] else x[i]) else x[i] :=
  SparseVector.Lemmas.getElem_add_of_mem x x i h

-- the dot product with a dense vector over the exact scalars `ℝ` and `ℂ`
example (x : SparseVector ℝ (Fin 5)) (y : Tensor ℝ (Fin 5)) :
    x.dot y = (SparseVector.toDense x).dot y :=
  SparseVector.Lemmas.dot_eq_dot_toDense x y

example (x : SparseVector ℂ (Fin 5)) (y : Tensor ℂ (Fin 5)) :
    x.dot y = (SparseVector.toDense x).dot y :=
  SparseVector.Lemmas.dot_eq_dot_toDense x y

-- the merge over `ℝ`: `toDense_add` and, on the same pattern, `addSamePattern_eq_add`
example (x y : SparseVector ℝ (Fin 5)) :
    SparseVector.toDense (x + y) = SparseVector.toDense x + SparseVector.toDense y :=
  SparseVector.Lemmas.toDense_add x y

example (x y : SparseVector ℝ (Fin 5)) (h : x.pattern = y.pattern) :
    x.addSamePattern y h = x + y :=
  SparseVector.Lemmas.addSamePattern_eq_add x y h

example (x y : SparseVector ℝ (Fin 5)) :
    (x + y).pattern = x.pattern.union y.pattern := SparseVector.Lemmas.pattern_add x y

-- at floats `+` is the merge with no exact law
example (y : SparseVector Float64 (Fin 5)) : SparseVector Float64 (Fin 5) := x + y

-- at floats `dot` computes (gather, then `tensorDot`) and has no exact law
example (y : Tensor Float64 (Fin 5)) : Float64 := x.dot y

end NumLean.Tests.SparseVector

namespace NumLean.Tests.SparseVector

open _root_.NumLean.SparseVector in
example (p q : Pattern 5) (v : Nat) : v ∈ p.union q ↔ v ∈ p ∨ v ∈ q := _root_.NumLean.SparseVector.Lemmas.Pattern.mem_union

open _root_.NumLean.SparseVector in
example (p q : Pattern 5) : p.union q = q.union p := _root_.NumLean.SparseVector.Lemmas.Pattern.union_comm p q

open _root_.NumLean.SparseVector in
example : x.pattern.union x.pattern = x.pattern := by simp

open _root_.NumLean.SparseVector in
example (p q : Pattern 5) (h : ∀ v, v ∈ p ↔ v ∈ q) : p = q := _root_.NumLean.SparseVector.Lemmas.Pattern.ext_of_mem h

-- the positions of `filter`, and the checked constructor `mk?`
open _root_.NumLean.SparseVector in
example (keep : Fin 5 → Bool) (v : Nat) :
    v ∈ Pattern.filter 5 keep ↔ ∃ h : v < 5, keep ⟨v, h⟩ = true :=
  _root_.NumLean.SparseVector.Lemmas.Pattern.mem_filter

open _root_.NumLean.SparseVector in
example (keep : Fin 5 → Bool) :
    (Pattern.filter 5 keep).nnz = (Finset.univ.filter fun k : Fin 5 => keep k = true).card :=
  _root_.NumLean.SparseVector.Lemmas.Pattern.nnz_filter keep

open _root_.NumLean.SparseVector in
example (idx : IndexArray 3) (hs : idx.Sorted 0 3) (hb : idx.Bounded 5) :
    Pattern.mk? (n := 5) idx = some ⟨3, ⟨idx, hb⟩, hs⟩ :=
  _root_.NumLean.SparseVector.Lemmas.Pattern.mk?_eq_some idx hs hb

-- `union` is a formula; the merge `unionImpl` has the same positions
open _root_.NumLean.SparseVector in
example (p q : Pattern 5) : p.union q = p.unionImpl q :=
  congrFun (congrFun (congrFun _root_.NumLean.SparseVector.Lemmas.Pattern.union_eq_unionImpl 5) p) q

-- membership is decidable (by the search)
open _root_.NumLean.SparseVector in
example (p : Pattern 5) : Decidable (3 ∈ p) := inferInstance

end NumLean.Tests.SparseVector
