module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.Internal.Compressed.Fold

/-!
# The block products as sums of scalars

The facts behind the specification of the block products (`NumLean/Sparse/BlockMatrixProduct.lean`).
Over a commutative ring, the fold of a compressed layout of small matrices that adds the small products
`v.matVecMul y` is, at the component `a`, the double sum over the inner indices `j` and the components `b`
of `v[a, b] * y[j][b]` (`foldSegment_add_eq_sum` at `M = SmallTensor R h(m)`, then the components of a sum of
small vectors). The transposed fold is the same with `transpose v`. The dense scalar products with a
matrix whose entries are the components of blocks are the same double sums (`Fintype.sum_prod_type`).
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {m n : Nat}

variable {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr (SmallTensor R h(m, n)) Ks] [ArrayType Ks K]
  [HasFlatRepr (SmallTensor R h(m, n)) Ks nX] [CommRing R] {nOuter nInner : Nat}

/-- The fold over the segment `o` that adds the block products `v.matVecMul y[j]` is, at the component
`a`, the sum over the inner indices `j` and the components `b` of `L.get o (toFin j)[a, b] * y[j][b]`. -/
theorem getElem_foldSegment_matVecMul {J : Type} [IndexType J nInner]
    (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner) (o : Fin nOuter) (y : J → SmallTensor R h(n))
    (a : Fin m) :
    (L.foldSegment o 0 fun acc j v => acc + v.matVecMul (y (fromFin j)))[(a : ℕ)] =
      ∑ j : J, ∑ b : Fin n, (L.get o (toFin j))[(a : ℕ), (b : ℕ)] * (y j)[(b : ℕ)] := by
  rw [CompressedLayout.foldSegment_add_eq_sum L o 0 (fun j v => v.matVecMul (y (fromFin j)))
    fun _ => SmallTensor.matVecMul_zero_left _, zero_add, SmallTensor.getElem_sum,
    ← IndexType.sum_fromFin (n := nInner) fun j : J =>
      ∑ b : Fin n, (L.get o (toFin j))[(a : ℕ), (b : ℕ)] * (y j)[(b : ℕ)]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SmallTensor.getElem_matVecMul_eq_sum _ _ _ a.2, IndexType.toFin_fromFin]

/-- The fold over the entries of the inner index `n'` that adds the transposed block products
`(transpose v).matVecMul y[i]` is, at the component `b`, the sum over the outer indices `i` and the
components `a` of `y[i][a] * L.get (toFin i) n'[a, b]`. -/
theorem getElem_foldInner_transpose_matVecMul {I : Type} [IndexType I nOuter]
    (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner) (n' : Fin nInner) (y : I → SmallTensor R h(m))
    (b : Fin n) :
    (L.foldInner n' 0 fun acc i v => acc + (SmallTensor.transpose v).matVecMul (y (fromFin i)))[(b : ℕ)] =
      ∑ i : I, ∑ a : Fin m, (y i)[(a : ℕ)] * (L.get (toFin i) n')[(a : ℕ), (b : ℕ)] := by
  rw [CompressedLayout.foldInner_add_eq_sum L n' 0
    (fun i v => (SmallTensor.transpose v).matVecMul (y (fromFin i)))
    fun _ => SmallTensor.transpose_matVecMul_zero_left _, zero_add, SmallTensor.getElem_sum,
    ← IndexType.sum_fromFin (n := nOuter) fun i : I =>
      ∑ a : Fin m, (y i)[(a : ℕ)] * (L.get (toFin i) n')[(a : ℕ), (b : ℕ)]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SmallTensor.getElem_matVecMul_eq_sum _ _ _ b.2, IndexType.toFin_fromFin]
  exact Finset.sum_congr rfl fun a _ => by rw [SmallTensor.getElem_transpose _ _ _ b.2 a.2, mul_comm]

end Internal

end NumLean
