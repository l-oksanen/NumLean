module

public import NumLean.Data.Tensor.HasFlatRepr
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reindexing, reshaping, currying

`reindex` and `reshape` reinterpret the storage under another index type of the same cardinality;
`curry` and `uncurry` view a product-index tensor `Tensor X (I × J)` as a tensor of tensors
`Tensor (Tensor X J) I` and back, with no copy. The entry lemmas are `getElem_reindex`, `getElem_reindex_of_fin`,
`getElem_reindex_to_fin`, `getElem_nat_reindex`,
`getElem_curry` (`x.curry[i][j] = x[(i, j)]`) and `getElem_uncurry`
(`x.uncurry[(i, j)] = x[i][j]`), for every element type `X`; `curry_uncurry` and `uncurry_curry`
are `rfl` and `@[simp]`.
-/

namespace NumLean
namespace Tensor

/-- This class statically evaluates `indexTypeOfShape shape` and provides its result as
`I : outParam Type`. -/
class IndexTypeOfShape {r} (shape : Shape r) (I : outParam Type) where
  valid : indexTypeOfShape shape = I

instance : IndexTypeOfShape h() Unit where
  valid := rfl

instance : IndexTypeOfShape h(n) (Fin n) where
  valid := rfl

instance {I I'} [inst : IndexTypeOfShape s I] [inst' : IndexTypeOfShape s' I'] :
    IndexTypeOfShape (.prod s s') (I × I') where
  valid := by rw [indexTypeOfShape, inst.valid, inst'.valid]

/-- Tactic used to prove that reshaping a tensor is valid. -/
macro "valid_reshape_tactic" : tactic =>
  `(tactic| (first | simp | decide | ring | (simp; ring) | (cbv; ring)))

variable {X : Type u} {I : Type v} {J : Type w}
    {Ks : Type} {K nX nI nJ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Reinterpret tensor storage with a directly supplied new index type of the same cardinality. -/
def reindex [IndexType I nI] [IndexType J nJ] (x : Tensor X I)
    (matching_size : nI = nJ := by valid_reshape_tactic) : Tensor X J :=
  { data := x.data, size_data := by rw [x.size_data, matching_size] }

/-- Reshape tensor given `shape : Shape r` which is usually given as `h(n₁, ..., nᵣ)` where
`n₁, ..., nᵣ` are the dimension sizes of the new shape.

Examples:
  - `x.reshape h(3,5) : Float64^[3,5]` for `x : Float64^[15]`
  - `A.reshape h(12) : Float64^[12]` for `A : Float64^[4,3]`
  - `A.reshape h(3,2,2) : Float64^[3,2,2]` for `A : Float64^[4,3]`
  - `y.reshape h(m + 1, n) : Float64^[m + 1, n]` for `y : Float64^[m * n + n]`

This function requires a proof `matching_size` that the new shape has the same number of elements
as the old shape. Use `reindex` when the target index type `J` is already known. -/
def reshape [IndexType I nI] {r : Rank} (x : Tensor X I) (shape : Shape r)
    {J} [IndexTypeOfShape shape J] [IndexType J nJ]
    (matching_size : nI = nJ := by valid_reshape_tactic) : Tensor X J :=
  x.reindex (J := J) matching_size

/-- View a product-index tensor as an outer tensor of inner tensors.

This is a zero-copy reinterpretation of the same row-major storage. -/
def curry [IndexType I nI] [IndexType J nJ]
    (x : Tensor X (I × J)) : Tensor (Tensor X J) I :=
  { data := x.data, size_data := by rw [x.size_data, flatLength_eq_mul, Nat.mul_assoc] }

/-- View an outer tensor of inner tensors as one product-index tensor.

This is a zero-copy reinterpretation of the same row-major storage. -/
def uncurry [IndexType I nI] [IndexType J nJ]
    (x : Tensor (Tensor X J) I) : Tensor X (I × J) :=
  { data := x.data, size_data := by rw [x.size_data, flatLength_eq_mul, Nat.mul_assoc] }

@[simp] theorem data_reindex [IndexType I nI] [IndexType J nJ] (x : Tensor X I) (h : nI = nJ) :
    (x.reindex (J := J) h).data = x.data := rfl

/-- The entry `j` of `x.reindex h` is the entry of `x` at the same flat position: `fromFin` of
`toFin j`, cast along `h : nI = nJ`. -/
theorem getElem_reindex [IndexType I nI] [IndexType J nJ] (x : Tensor X I) (h : nI = nJ) (j : J) :
    (x.reindex (J := J) h)[j] = x[(IndexType.fromFin (Fin.cast h.symm (IndexType.toFin j)) : I)] := by
  simp only [getElem_eq_get, get]
  congr 1
  simp [offset, IndexType.toFin_fromFin]

/-- The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`. -/
theorem getElem_reindex_of_fin [IndexType I nI] (y : Tensor X (Fin nI)) (i : I) :
    (y.reindex (I := Fin nI) (J := I) rfl)[i] = y[IndexType.toFin i] := rfl

/-- The entry `j` of `x` reindexed to `Fin nI` is the entry `fromFin j`. -/
theorem getElem_reindex_to_fin [IndexType I nI] (x : Tensor X I) (j : Fin nI) :
    (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] :=
  getElem_reindex x rfl j

/-- Entry `k` of a vector reindexed along `h : m = n` is entry `k` of the vector. -/
theorem getElem_nat_reindex {m n : Nat} (t : Tensor X (Fin m)) (h : m = n) (k : Nat)
    (hk : k < n) : (t.reindex (J := Fin n) h)[k]'hk = t[k]'(h ▸ hk) :=
  rfl

@[simp] theorem data_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) :
    x.curry.data = x.data := rfl

@[simp] theorem data_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.data = x.data := rfl

@[simp] theorem curry_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I) :
    x.uncurry.curry = x := rfl

@[simp] theorem uncurry_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) :
    x.curry.uncurry = x := rfl

/-- Entry `j` of row `i` of `x.curry` is the entry `(i, j)` of `x`. -/
@[simp] theorem getElem_curry [IndexType I nI] [IndexType J nJ] (x : Tensor X (I × J)) (i : I)
    (j : J) : x.curry[i][j] = x[(i, j)] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  simp only [getElem_eq_get, Tensor.get, HasFlatRepr.get, readBlock]
  rw [ArrayType.get_ofFn]
  refine ArrayType.get_congr _ ?_ _ _
  simp only [offset, flatLength_eq_mul, IndexType.toFin_prod, finProdFinEquiv_apply_val]
  ring

/-- Entry `(i, j)` of `x.uncurry` is entry `j` of the entry `i` of `x`. -/
@[simp] theorem getElem_uncurry [IndexType I nI] [IndexType J nJ] (x : Tensor (Tensor X J) I)
    (i : I) (j : J) : x.uncurry[(i, j)] = x[i][j] := by
  rw [← getElem_curry, curry_uncurry]

end Tensor
end NumLean
