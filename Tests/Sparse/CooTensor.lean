/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `CooTensor`. -/

namespace NumLean.Tests.CooTensor

/-- The positions `1`, `3`, `1` of a vector of length 5: a duplicate. -/
def positions : IndexArray 3 :=
  IndexArray.ofFn 5 (fun k => if k.1 = 1 then 3 else 1) (fun k => by split_ifs <;> omega)

theorem positions_bounded : positions.Bounded 5 := IndexArray.Lemmas.bounded_ofFn _ _ _

def x : CooTensor Float64 (Fin 5) := ⟨3, ⟨positions, positions_bounded⟩, Tensor.ofFn fun _ => 1.5⟩

example : CooTensor.mk? (I := Fin 5) positions (Tensor.ofFn fun _ : Fin 3 => (1.5 : Float64)) =
    some x := CooTensor.Lemmas.mk?_eq_some _ _ positions_bounded

example : x.nnz = 3 := rfl

-- the row-major linear position of a pair
example (a : Fin 3) (b : Fin 4) : (toFin (a, b)).1 = b.1 + 4 * a.1 := by simp [toFin]

example (i : Fin 5) : (CooTensor.toDense x)[i] = Fin.foldl x.nnz
    (fun acc k => if x.indices.table[k] = (toFin i).1 then acc + x.values[k] else acc) 0 :=
  CooTensor.Lemmas.getElem_toDense x i

example (i : Fin 5) (v : Float64) :
    (x.push i v).indices.table[Fin.cast (CooTensor.Lemmas.nnz_push x i v).symm (Fin.last x.nnz)] = i.1 :=
  CooTensor.Lemmas.getElem_indices_push_last x i v

example (i : Fin 3 × Fin 4) (v : Float64) :
    ((CooTensor.empty : CooTensor Float64 (Fin 3 × Fin 4)).push i v).nnz = 1 := by simp

example (y z : CooTensor Float64 (Fin 3 × Fin 4)) : (y ++ z).nnz = y.nnz + z.nnz := rfl

example (f : Fin 4 → (Fin 3 × Fin 4) × Float64) (k : Fin 4) :
    ((CooTensor.ofFn f : CooTensor Float64 (Fin 3 × Fin 4)).nnz = 4) ∧
    (CooTensor.ofFn (I := Fin 3 × Fin 4) f).values[k] = (f k).2 :=
  ⟨rfl, CooTensor.Lemmas.getElem_values_ofFn f k⟩

-- the exact facts, at `Float64`, without any algebraic law
example (y : CooTensor Float64 (Fin 5)) (i j : Fin 5) (v : Float64) :
    (CooTensor.toDense (y.push i v))[j] =
      if toFin j = toFin i then (CooTensor.toDense y)[j] + v else (CooTensor.toDense y)[j] :=
  CooTensor.Lemmas.getElem_toDense_push y i j v

example (f : Fin 4 → Fin 5 × Float64) (i : Fin 5) :
    (CooTensor.toDense (CooTensor.ofFn f))[i] =
      Fin.foldl 4 (fun acc k => if toFin (f k).1 = toFin i then acc + (f k).2 else acc) 0 :=
  CooTensor.Lemmas.getElem_toDense_ofFn f i

example (i : Fin 5) (h : ∀ k : Fin x.nnz, x.indices.table[k] ≠ (toFin i).1) :
    (CooTensor.toDense x)[i] = 0 :=
  CooTensor.Lemmas.getElem_toDense_of_forall_ne x i h

-- no entry at `0` of `x`
example : (CooTensor.toDense x)[(0 : Fin 5)] = 0 :=
  CooTensor.Lemmas.getElem_toDense_of_forall_ne x 0 fun (k : Fin 3) => by
    simp only [x, positions, IndexArray.Lemmas.getElem_ofFn, toFin]
    split_ifs <;> simp

-- the lawful facts, over `ℝ`
example : CooTensor.toDense (CooTensor.empty : CooTensor ℝ (Fin 5)) = 0 :=
  CooTensor.Lemmas.toDense_empty

example (y z : CooTensor ℝ (Fin 3 × Fin 4)) :
    CooTensor.toDense (y ++ z) = CooTensor.toDense y + CooTensor.toDense z :=
  CooTensor.Lemmas.toDense_append y z

-- `compress` and `toSparseVector`: exact facts at `Float64`
example : (CooTensor.compress x).indices.table.Sorted 0 (CooTensor.compress x).nnz :=
  CooTensor.Lemmas.sorted_compress x

example (j : Fin (CooTensor.compress x).nnz) :
    (CooTensor.compress x).values[j] =
      (CooTensor.toDense x)[(fromFin ((CooTensor.compress x).indices.get j) : Fin 5)] :=
  CooTensor.Lemmas.getElem_values_compress x j

example (p : Nat) : (∃ j : Fin (CooTensor.compress x).nnz, (CooTensor.compress x).indices.table[j] = p) ↔
    ∃ k : Fin x.nnz, x.indices.table[k] = p :=
  CooTensor.Lemmas.exists_indices_compress_iff x p

example (i : Fin 5) : (CooTensor.toSparseVector x)[i] = (CooTensor.toDense x)[i] :=
  CooTensor.Lemmas.getElem_toSparseVector x i

example : SparseVector.toDense (CooTensor.toSparseVector x) = CooTensor.toDense x :=
  CooTensor.Lemmas.toDense_toSparseVector x

-- `toSparseVector` of a matrix-shaped tensor: a vector of the linear positions
example (y : CooTensor Float64 (Fin 3 × Fin 4)) (i : Fin 3 × Fin 4) :
    (CooTensor.toSparseVector y)[i] = (CooTensor.toDense y)[i] :=
  CooTensor.Lemmas.getElem_toSparseVector y i

-- the lawful fact, over `ℝ`
example (y : CooTensor ℝ (Fin 3 × Fin 4)) :
    CooTensor.toDense (CooTensor.compress y) = CooTensor.toDense y :=
  CooTensor.Lemmas.toDense_compress y

-- the definitions are the formulas; compiled code runs the kernels
example : @CooTensor.toDense = @CooTensor.toDenseImpl := CooTensor.Lemmas.toDense_eq_toDenseImpl
example : @CooTensor.toSparseVector = @CooTensor.toSparseVectorImpl :=
  CooTensor.Lemmas.toSparseVector_eq_toSparseVectorImpl

example : (CooTensor.toSparseVector x).pattern =
    SparseVector.Pattern.filter 5 fun k => decide (∃ j : Fin x.nnz, x.indices.table[j] = k.1) := by
  unfold CooTensor.toSparseVector; rfl

-- `transpose` exchanges the index components, exactly for every `X`
example (y : CooTensor Float64 (Fin 3 × Fin 4)) (i : Fin 3) (j : Fin 4) :
    (CooTensor.toDense y.transpose)[(j, i)] = (CooTensor.toDense y)[(i, j)] :=
  CooTensor.Lemmas.getElem_toDense_transpose y j i

example (y : CooTensor Float64 (Fin 3 × Fin 4)) : y.transpose.nnz = y.nnz := CooTensor.Lemmas.nnz_transpose y

end NumLean.Tests.CooTensor
