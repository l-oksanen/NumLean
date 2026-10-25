module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Algebra.Ring
public import NumLean.Data.Vector.TensorAlgebra.Lemmas

@[expose] public section

/-!
Interfaces for tensor algebra operations on tensors of scalars `Tensor K (Fin n)`, stored in any
`ArrayType`. The operations take and return `Tensor K (Fin n)`, so the sizes stay in the
signatures; the laws are stated against the `Vector` specifications through `Tensor.toVector`.
-/

namespace NumLean

open Tensor Interfaces Algebra

/--
Tensor algebra operations for scalar tensors `Tensor K (Fin n)` stored in `Ks`.

`[Star K]` is needed only by `tensorDot`, which is sesquilinear (`∑ star xᵢ * yᵢ`, conjugate-linear
in the first argument, Mathlib's `Inner` convention). On real scalars `star` is the identity; all
other operations (`tensorGemv`, `tensorGemm`, `tensorGer`, …) are bilinear.
-/
@[hierarchy_graph algebra_ops]
class TensorRingOps (Ks : Type) (K : Type)
    [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where

  /-- Sum the entries selected by a tensor layout. -/
  tensorSum {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K

  /-- Add a scaled tensor into another tensor, writing through an injective destination layout. -/
  tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m)

  /-- Add a scaled slice of a tensor into a disjoint slice of the same tensor. -/
  tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n)

  /-- Scale the tensor entries selected by an injective layout in place. -/
  tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n)

  /-- Sesquilinear dot product `∑ star xᵢ * yᵢ` of two tensors sharing the same logical shape
  (the first argument is conjugated). -/
  tensorDot {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : K

  /-- Multiply selected entries of the destination tensor by entries from another tensor. -/
  tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m)

  /-- Matrix-vector multiplication over tensor-shaped row and column axes. -/
  tensorGemv {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) : Tensor K (Fin yn)

  /-- Add a scaled outer product to a matrix-shaped tensor. -/
  tensorGer {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) : Tensor K (Fin an)

  /-- Matrix-matrix multiplication over tensor-shaped axes. -/
  tensorGemm {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) : Tensor K (Fin cn)


/--
Laws relating `TensorRingOps` implementations to their `Vector` counterparts.

The laws only mention the scalar operations, so the class takes `[RingOps K] [Star K]` (the same
instances `TensorRingOps Ks K` is built over) and no Mathlib structure: it applies verbatim to a
NumLean scalar (`[RCOps R K]`) and, through the Mathlib→Ops bridge, to a Mathlib `[CommRing K]`
with a `[Star K]`.
-/
@[hierarchy_graph algebra_lawful]
class LawfulTensorRingOps (Ks : Type) (K : Type)
    [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] : Prop where

  tensorSum_eq_vector_tensorSum {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    TensorRingOps.tensorSum (Ks:=Ks) (K:=K) (r:=r) xs xmap
    =
    Vector.tensorSum xs.toVector xmap

  toVector_tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorAxpy (Ks:=Ks) (K:=K) (r:=r) a xs xmap ys ymap hymap).toVector
    =
    Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap

  toVector_tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (TensorRingOps.tensorAxpySelf (Ks:=Ks) (K:=K) (r:=r)
      a data srcMap dstMap hdst h).toVector
    =
    Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h

  toVector_tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) :
    (TensorRingOps.tensorScal (Ks:=Ks) (K:=K) (r:=r) a xs xmap hxmap).toVector
    =
    Vector.tensorScal a xs.toVector xmap hxmap

  tensorDot_eq_vector_tensorDot {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    TensorRingOps.tensorDot (Ks:=Ks) (K:=K) (r:=r) xs xmap ys ymap
    =
    Vector.tensorDot xs.toVector xmap ys.toVector ymap

  toVector_tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorMul (Ks:=Ks) (K:=K) (r:=r) xs xmap ys ymap hymap).toVector
    =
    Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap

  toVector_tensorGemv {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorGemv (Ks:=Ks) (K:=K)
      alpha beta A amap x xmap y ymap hymap).toVector
    =
    Vector.tensorGemv alpha beta A.toVector amap x.toVector xmap y.toVector ymap hymap

  toVector_tensorGer {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) :
    (TensorRingOps.tensorGer (Ks:=Ks) (K:=K)
      alpha x xmap y ymap A amap hamap).toVector
    =
    Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap

  toVector_tensorGemm {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) :
  (TensorRingOps.tensorGemm (Ks:=Ks) (K:=K)
      alpha beta A amap B bmap C cmap hcmap).toVector
    =
    Vector.tensorGemm alpha beta A.toVector amap B.toVector bmap C.toVector cmap hcmap

namespace TensorRingOps

open Classical IndexType

variable {Ks : Type} {K : Type} {r : Rank}

section RingOps

/-! Entry-wise lemmas: they only use the scalar operations, so `[RingOps K]` suffices. -/

variable [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

@[simp]
theorem get_tensorAxpy {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (TensorRingOps.tensorAxpy (Ks:=Ks) (K:=K) (r:=r)
      a xs xmap ys ymap hymap)[idx]'hidx
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx]'hidx
        + a * xs[(xmap (ymap.rangeNatInv idx hi)).toScalar]'(by get_elem_tactic)
    else
      ys[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpy]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorAxpy (a := a) (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem get_tensorAxpySelf {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (idx : Nat) (hidx : idx < n) :
    (TensorRingOps.tensorAxpySelf (Ks:=Ks) (K:=K) (r:=r)
      a data srcMap dstMap hdst h)[idx]'hidx
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx]'hidx
        + a * data[(srcMap (dstMap.rangeNatInv idx hi)).toScalar]'(by get_elem_tactic)
    else
      data[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpySelf]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorAxpySelf (a := a) (data := data.toVector) (srcMap := srcMap)
      (dstMap := dstMap) (hdst := hdst) (h := h) idx hidx)

@[simp]
theorem get_tensorScal {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (TensorRingOps.tensorScal (Ks:=Ks) (K:=K) (r:=r)
      a xs xmap hxmap)[idx]'hidx
    =
    if _hi : idx ∈ xmap.rangeNat then
      a * xs[idx]'hidx
    else
      xs[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorScal]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorScal (a := a) (xs := xs.toVector) (xmap := xmap)
      (hxmap := hxmap) idx hidx)

@[simp]
theorem get_tensorMul {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (TensorRingOps.tensorMul (Ks:=Ks) (K:=K) (r:=r)
      xs xmap ys ymap hymap)[idx]'hidx
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx]'hidx
        * xs[(xmap (ymap.rangeNatInv idx hi)).toScalar]'(by get_elem_tactic)
    else
      ys[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorMul]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorMul (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem get_tensorGer {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) (idx : Nat) (hidx : idx < an) :
    (TensorRingOps.tensorGer (Ks:=Ks) (K:=K)
      alpha x xmap y ymap A amap hamap)[idx]'hidx
    =
    if h : idx ∈ amap.rangeNat then
      let ⟨.prod i j, hij⟩ := amap.rangeNatInv idx h
      A[idx]'hidx
        + alpha * x[(xmap i).toScalar]'(by
            apply xmap.eval_toScalar_lt
            exact hij.1)
          * y[(ymap j).toScalar]'(by
            apply ymap.eval_toScalar_lt
            exact hij.2)
    else
      A[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGer]
  by_cases h : idx ∈ amap.rangeNat
  · cases hinv : amap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij with
      | prod i j =>
        simpa only [h, dite_true, hinv, Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
          (Vector.getElem_tensorGer (alpha := alpha) (x := x.toVector) (xmap := xmap)
            (y := y.toVector) (ymap := ymap) (A := A.toVector) (amap := amap)
            (hamap := hamap) idx hidx)
  · simpa only [h, dite_false, Tensor.getElem_nat_eq_getElem_toVector] using
      (Vector.getElem_tensorGer (alpha := alpha) (x := x.toVector) (xmap := xmap)
        (y := y.toVector) (ymap := ymap) (A := A.toVector) (amap := amap)
        (hamap := hamap) idx hidx)

@[simp mid+1]
theorem get_tensorAxpy_id
    {n : Nat} (a : K)
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (TensorRingOps.tensorAxpy (Ks:=Ks) (K:=K) (r:=.leaf)
      a xs (Layout.id h(n)) ys (Layout.id h(n)) (FinHTupleMap.injective_id h(n)))[idx]'hidx
    =
    ys[idx]'hidx + a * xs[idx]'hidx := by
  rw [get_tensorAxpy]
  by_cases hi : idx ∈ (Layout.id h(n)).rangeNat
  · have hinv : ∀ hmem : idx ∈ (Layout.id h(n)).rangeNat,
        (↑((Layout.id h(n)).rangeNatInv idx hmem).val : Nat) = idx := by
      intro hmem
      simpa using (Layout.id h(n)).eval_rangeNatInv idx hmem
    simp [hi, hinv]
  · have hmem : idx ∈ (Layout.id h(n)).rangeNat := by
      refine ⟨⟨h(idx), ?_⟩, ?_⟩
      · simpa using hidx
      · simp
    exact False.elim (hi hmem)

@[simp mid+1]
theorem get_tensorScal_id
    {n : Nat} (a : K)
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (TensorRingOps.tensorScal (Ks:=Ks) (K:=K) (r:=.leaf)
      a xs (Layout.id h(n)) (FinHTupleMap.injective_id h(n)))[idx]'hidx
    =
    a * xs[idx]'hidx := by
  rw [get_tensorScal]
  by_cases hi : idx ∈ (Layout.id h(n)).rangeNat
  · simp [hi]
  · have hmem : idx ∈ (Layout.id h(n)).rangeNat := by
      refine ⟨⟨h(idx), ?_⟩, ?_⟩
      · simpa using hidx
      · simp
    exact False.elim (hi hmem)

@[simp mid+1]
theorem get_tensorMul_id
    {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (TensorRingOps.tensorMul (Ks:=Ks) (K:=K) (r:=.leaf)
      xs (Layout.id h(n)) ys (Layout.id h(n)) (FinHTupleMap.injective_id h(n)))[idx]'hidx
    =
    ys[idx]'hidx * xs[idx]'hidx := by
  rw [get_tensorMul]
  by_cases hi : idx ∈ (Layout.id h(n)).rangeNat
  · have hinv : ∀ hmem : idx ∈ (Layout.id h(n)).rangeNat,
        (↑((Layout.id h(n)).rangeNatInv idx hmem).val : Nat) = idx := by
      intro hmem
      simpa using (Layout.id h(n)).eval_rangeNatInv idx hmem
    simp [hi, hinv]
  · have hmem : idx ∈ (Layout.id h(n)).rangeNat := by
      refine ⟨⟨h(idx), ?_⟩, ?_⟩
      · simpa using hidx
      · simp
    exact False.elim (hi hmem)

theorem get_tensorGer_rowMajor
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin rows.numel)) (y : Tensor K (Fin cols.numel))
    (A : Tensor K (Fin (rows.prod cols).numel))
    (i : HTuple Nat rr) (hi : i <ₑ rows)
    (j : HTuple Nat rc) (hj : j <ₑ cols) :
    (TensorRingOps.tensorGer (Ks:=Ks) (K:=K)
      alpha
      x (FinHTupleMap.rowMajorMap rows)
      y (FinHTupleMap.rowMajorMap cols)
      A (FinHTupleMap.rowMajorMap (rows.prod cols))
      (FinHTupleMap.injective_rowMajorMap (rows.prod cols)))[((i.prod j).rowMajorIndex (rows.prod cols))]'
      (HTuple.rowMajorIndex_lt_numel (by get_elem_tactic))
    =
    A[((i.prod j).rowMajorIndex (rows.prod cols))]'(HTuple.rowMajorIndex_lt_numel (by get_elem_tactic))
      + alpha * x[(i.rowMajorIndex rows)]'(HTuple.rowMajorIndex_lt_numel hi)
        * y[(j.rowMajorIndex cols)]'(HTuple.rowMajorIndex_lt_numel hj) := by
  rw [get_tensorGer]
  have hij : i.prod j <ₑ rows.prod cols :=
    HTuple.elementwiseLT_prod.mpr ⟨hi, hj⟩
  have hmem : (i.prod j).rowMajorIndex (rows.prod cols) ∈
      (FinHTupleMap.rowMajorMap (rows.prod cols)).rangeNat :=
    FinHTupleMap.mem_rangeNat_rowMajorIndex (rows.prod cols) (i.prod j) hij
  simp only [hmem, dite_true]
  rw [FinHTupleMap.rangeNatInv_rowMajorIndex (rows.prod cols) (i.prod j) hij]
  simp only [FinHTupleMap.eval_rowMajorMap, HTuple.coe_leaf]

end RingOps

section CommRing

/-! Lemmas with finite sums, stated over a Mathlib `CommRing`. -/

variable [CommRing K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
variable [LawfulTensorRingOps Ks K]

theorem tensorSum_eq_sum [LawfulRingOps K] {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    TensorRingOps.tensorSum (Ks:=Ks) (K:=K) (r:=r) xs xmap
    =
    ∑ i ∈ (NumLean.entries (0...shape)).toFinset,
      xs[(xmap i)]'(by get_elem_tactic) := by
  rw [LawfulTensorRingOps.tensorSum_eq_vector_tensorSum]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorSum_eq_sum (xs := xs.toVector) xmap)

theorem tensorSum_eq_sum' [LawfulRingOps K] {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    TensorRingOps.tensorSum (Ks:=Ks) (K:=K) (r:=r) xs xmap
    =
    ∑ i : Fin shape.numel,
      let i := fromFin (I:=FinHTuple shape) i
      xs[(xmap i)]'(by get_elem_tactic) := by
  rw [LawfulTensorRingOps.tensorSum_eq_vector_tensorSum]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorSum_eq_sum' (xs := xs.toVector) xmap)

theorem tensorDot_eq_sum [LawfulRingOps K] {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    TensorRingOps.tensorDot (Ks:=Ks) (K:=K) (r:=r) xs xmap ys ymap
    =
    ∑ i ∈ (NumLean.entries (0...shape)).toFinset,
      star (xs[(xmap i)]'(by get_elem_tactic))
        * ys[(ymap i)]'(by get_elem_tactic) := by
  rw [LawfulTensorRingOps.tensorDot_eq_vector_tensorDot]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorDot_eq_sum (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap))

theorem tensorDot_eq_sum' [LawfulRingOps K] {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    TensorRingOps.tensorDot (Ks:=Ks) (K:=K) (r:=r) xs xmap ys ymap
    =
    ∑ i : Fin shape.numel,
      let i := fromFin (I:=FinHTuple shape) i
      star (xs[(xmap i)]'(by get_elem_tactic))
        * ys[(ymap i)]'(by get_elem_tactic) := by
  rw [LawfulTensorRingOps.tensorDot_eq_vector_tensorDot]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorDot_eq_sum' (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap))

@[simp]
theorem get_tensorGemv [LawfulRingOps K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (TensorRingOps.tensorGemv (Ks:=Ks) (K:=K)
      alpha beta A amap x xmap y ymap hymap)[idx]'hidx
    =
    if h : idx ∈ ymap.rangeNat then
      let ⟨i, hi⟩ := ymap.rangeNatInv idx h
      alpha * (∑ ⟨j,hj⟩ ∈ (NumLean.entries (0...cols)).toFinset,
        A[(amap (i.prod j))]'(by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hi, (HTuple.Range.mem_iff_le_lt.mp hj).2⟩)
          * x[(xmap j).toScalar]'(by get_elem_tactic))
      +
      beta * y[idx]'hidx
    else
      y[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemv]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorGemv (alpha := alpha) (beta := beta) (A := A.toVector)
      (amap := amap) (x := x.toVector) (xmap := xmap) (y := y.toVector)
      (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem get_tensorGemv' [LawfulRingOps K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (TensorRingOps.tensorGemv (Ks:=Ks) (K:=K)
      alpha beta A amap x xmap y ymap hymap)[idx]'hidx
    =
    if h : idx ∈ ymap.rangeNat then
      let ⟨i, hi⟩ := ymap.rangeNatInv idx h
      alpha * (∑ j : Fin cols.numel,
        let j := fromFin (I:=FinHTuple cols) j
        A[(amap (i.prod j))]'(by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hi, j.isLt⟩)
          * x[(xmap j).toScalar]'(by get_elem_tactic))
      +
      beta * y[idx]'hidx
    else
      y[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemv]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorGemv' (alpha := alpha) (beta := beta) (A := A.toVector)
      (amap := amap) (x := x.toVector) (xmap := xmap) (y := y.toVector)
      (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem get_tensorGemm [LawfulRingOps K] {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (TensorRingOps.tensorGemm (Ks:=Ks) (K:=K)
      alpha beta A amap B bmap C cmap hcmap)[idx]'hidx
    =
    if h : idx ∈ cmap.rangeNat then
      let ⟨.prod i j, hij⟩ := cmap.rangeNatInv idx h
      alpha * (∑ ⟨k,hk⟩ ∈ (NumLean.entries (0...ks)).toFinset,
        A[(amap (i.prod k))]'(by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hij.1,
            (HTuple.Range.mem_iff_le_lt.mp hk).2⟩)
          * B[(bmap (k.prod j))]'(by
            apply bmap.eval_toScalar_lt
            rw [HTuple.elementwiseLT_prod]
            exact ⟨(HTuple.Range.mem_iff_le_lt.mp hk).2, hij.2⟩))
      +
      beta * C[idx]'hidx
    else
      C[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemm]
  by_cases h : idx ∈ cmap.rangeNat
  · cases hinv : cmap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij with
      | prod i j =>
        simpa only [h, dite_true, hinv, Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
          (Vector.getElem_tensorGemm (alpha := alpha) (beta := beta) (A := A.toVector)
            (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
            (cmap := cmap) (hcmap := hcmap) idx hidx)
  · simpa only [h, dite_false, Tensor.getElem_nat_eq_getElem_toVector] using
      (Vector.getElem_tensorGemm (alpha := alpha) (beta := beta) (A := A.toVector)
        (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
        (cmap := cmap) (hcmap := hcmap) idx hidx)

theorem get_tensorGemm' [LawfulRingOps K] {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (TensorRingOps.tensorGemm (Ks:=Ks) (K:=K)
      alpha beta A amap B bmap C cmap hcmap)[idx]'hidx
    =
    if h : idx ∈ cmap.rangeNat then
      let ⟨.prod i j, hij⟩ := cmap.rangeNatInv idx h
      alpha * (∑ k : Fin ks.numel,
        let k := fromFin (I := FinHTuple ks) k
        A[(amap (i.prod k.val))]'(by
          apply amap.eval_toScalar_lt
          rw [HTuple.elementwiseLT_prod]
          exact ⟨hij.1, k.isLt⟩)
          * B[(bmap (k.val.prod j))]'(by
            apply bmap.eval_toScalar_lt
            rw [HTuple.elementwiseLT_prod]
            exact ⟨k.isLt, hij.2⟩))
      +
      beta * C[idx]'hidx
    else
      C[idx]'hidx := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemm]
  by_cases h : idx ∈ cmap.rangeNat
  · cases hinv : cmap.rangeNatInv idx h with
    | mk ij hij =>
      cases ij with
      | prod i j =>
        simpa only [h, dite_true, hinv, Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
          (Vector.getElem_tensorGemm' (alpha := alpha) (beta := beta) (A := A.toVector)
            (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
            (cmap := cmap) (hcmap := hcmap) idx hidx)
  · simpa only [h, dite_false, Tensor.getElem_nat_eq_getElem_toVector] using
      (Vector.getElem_tensorGemm' (alpha := alpha) (beta := beta) (A := A.toVector)
        (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
        (cmap := cmap) (hcmap := hcmap) idx hidx)

theorem tensorSum_id [LawfulRingOps K] {n : Nat}
    (xs : Tensor K (Fin n)) :
    TensorRingOps.tensorSum (Ks:=Ks) (K:=K) (r:=.leaf) xs (Layout.id h(n))
    =
    ∑ i ∈ (NumLean.entries (0...h(n))).toFinset,
      xs[(i : Nat)]'(by get_elem_tactic) := by
  simpa using
    (tensorSum_eq_sum (Ks:=Ks) (K:=K) (r:=.leaf) (xs := xs) (xmap := Layout.id h(n)))

theorem tensorDot_id [LawfulRingOps K] {n : Nat}
    (xs ys : Tensor K (Fin n)) :
    TensorRingOps.tensorDot (Ks:=Ks) (K:=K) (r:=.leaf) xs (Layout.id h(n)) ys (Layout.id h(n))
    =
    ∑ i ∈ (NumLean.entries (0...h(n))).toFinset,
      star (xs[(i : Nat)]'(by get_elem_tactic)) * ys[(i : Nat)]'(by get_elem_tactic) := by
  simpa using
    (tensorDot_eq_sum (Ks:=Ks) (K:=K) (r:=.leaf) (xs := xs) (xmap := Layout.id h(n))
      (ys := ys) (ymap := Layout.id h(n)))

/-- **Exact `tensorDot` at the identity layouts**: the sesquilinear dot product of two vectors
`Tensor K (Fin n)` is `∑ k, star xs[k] * ys[k]`. -/
theorem tensorDot_id_eq_sum [LawfulRingOps K] {n : Nat}
    (xs ys : Tensor K (Fin n)) :
    TensorRingOps.tensorDot (Ks:=Ks) (K:=K) (r:=.leaf) xs (Layout.id h(n)) ys (Layout.id h(n))
    =
    ∑ k : Fin n, star xs[k] * ys[k] := by
  rw [tensorDot_eq_sum' (Ks:=Ks) (K:=K) (r:=.leaf) xs (Layout.id h(n)) ys (Layout.id h(n))]
  exact (FinHTuple.sum_fromFin _ _).trans (Tensor.sum_id_atLayout xs ys fun a b => star a * b)

omit [CommRing K] [Star K] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K] in
private theorem tensor_getElem_congr {n i j : Nat} (v : Tensor K (Fin n))
    (hi : i < n) (hj : j < n) (hij : i = j) : v[i]'hi = v[j]'hj := by
  subst hij
  rfl

theorem get_tensorGemv_rowMajor [LawfulRingOps K]
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Tensor K (Fin (rows.prod cols).numel))
    (x : Tensor K (Fin cols.numel)) (y : Tensor K (Fin rows.numel))
    (i : HTuple Nat ra) (hi : i <ₑ rows) :
    (TensorRingOps.tensorGemv (Ks:=Ks) (K:=K)
      alpha beta
      A (FinHTupleMap.rowMajorMap (rows.prod cols))
      x (FinHTupleMap.rowMajorMap cols)
      y (FinHTupleMap.rowMajorMap rows)
      (FinHTupleMap.injective_rowMajorMap rows))[(i.rowMajorIndex rows)]'(HTuple.rowMajorIndex_lt_numel hi)
    =
    alpha * (∑ ⟨j, hj⟩ ∈ (NumLean.entries (0...cols)).toFinset,
      A[((i.prod j).rowMajorIndex (rows.prod cols))]'(HTuple.rowMajorIndex_lt_numel (by get_elem_tactic))
        * x[(j.rowMajorIndex cols)]'(HTuple.rowMajorIndex_lt_numel (by get_elem_tactic)))
    +
    beta * y[(i.rowMajorIndex rows)]'(HTuple.rowMajorIndex_lt_numel hi)
    := by
  rw [get_tensorGemv]
  have hmem : i.rowMajorIndex rows ∈ (FinHTupleMap.rowMajorMap rows).rangeNat :=
    FinHTupleMap.mem_rangeNat_rowMajorIndex rows i hi
  have hinv : (FinHTupleMap.rowMajorMap rows).rangeNatInv (i.rowMajorIndex rows) hmem =
      (⟨i, hi⟩ : FinHTuple rows) :=
    FinHTupleMap.rangeNatInv_rowMajorIndex rows i hi
  have hamap : ∀ j : HTuple Nat rc,
      (↑((FinHTupleMap.rowMajorMap (rows.prod cols)) (i.prod j)) : Nat) =
        (i.prod j).rowMajorIndex (rows.prod cols) := by
    intro j
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl
  have hxmap : ∀ j : HTuple Nat rc,
      (↑((FinHTupleMap.rowMajorMap cols) j) : Nat) = j.rowMajorIndex cols := by
    intro j
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl
  simp only [hmem, ↓reduceDIte, hinv]
  apply congrArg (fun s => alpha * s + beta * y[(i.rowMajorIndex rows)]'(HTuple.rowMajorIndex_lt_numel hi))
  apply Finset.sum_congr rfl
  intro j _hj
  apply congrArg₂ (· * ·)
  · exact tensor_getElem_congr A _ _ (hamap j.1)
  · exact tensor_getElem_congr x _ _ (hxmap j.1)

theorem get_tensorGemm_rowMajor [LawfulRingOps K]
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin (is.prod ks).numel))
    (B : Tensor K (Fin (ks.prod js).numel))
    (C : Tensor K (Fin (is.prod js).numel))
    (i : HTuple Nat ri) (hi : i <ₑ is)
    (j : HTuple Nat rj) (hj : j <ₑ js) :
    (TensorRingOps.tensorGemm (Ks:=Ks) (K:=K)
      alpha beta
      A (FinHTupleMap.rowMajorMap (is.prod ks))
      B (FinHTupleMap.rowMajorMap (ks.prod js))
      C (FinHTupleMap.rowMajorMap (is.prod js))
      (FinHTupleMap.injective_rowMajorMap (is.prod js)))[((i.prod j).rowMajorIndex (is.prod js))]'
      (HTuple.rowMajorIndex_lt_numel (by get_elem_tactic))
    =
    alpha * (∑ ⟨k, hk⟩ ∈ (NumLean.entries (0...ks)).toFinset,
      A[((i.prod k).rowMajorIndex (is.prod ks))]'(HTuple.rowMajorIndex_lt_numel (by get_elem_tactic))
        * B[((k.prod j).rowMajorIndex (ks.prod js))]'(HTuple.rowMajorIndex_lt_numel (by get_elem_tactic)))
    +
    beta * C[((i.prod j).rowMajorIndex (is.prod js))]'
      (HTuple.rowMajorIndex_lt_numel (by get_elem_tactic)) := by
  rw [get_tensorGemm]
  have hmem : (i.prod j).rowMajorIndex (is.prod js) ∈
      (FinHTupleMap.rowMajorMap (is.prod js)).rangeNat :=
    FinHTupleMap.mem_rangeNat_rowMajorIndex (is.prod js) (i.prod j) (by get_elem_tactic)
  have hinv : (FinHTupleMap.rowMajorMap (is.prod js)).rangeNatInv
      ((i.prod j).rowMajorIndex (is.prod js)) hmem =
        (⟨i.prod j, by get_elem_tactic⟩ : FinHTuple (is.prod js)) :=
    FinHTupleMap.rangeNatInv_rowMajorIndex (is.prod js) (i.prod j) (by get_elem_tactic)
  have hamap : ∀ k : HTuple Nat rk,
      (↑((FinHTupleMap.rowMajorMap (is.prod ks)) (i.prod k)) : Nat) =
        (i.prod k).rowMajorIndex (is.prod ks) := by
    intro k
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl
  have hbmap : ∀ k : HTuple Nat rk,
      (↑((FinHTupleMap.rowMajorMap (ks.prod js)) (k.prod j)) : Nat) =
        (k.prod j).rowMajorIndex (ks.prod js) := by
    intro k
    rw [FinHTupleMap.eval_rowMajorMap]
    rfl
  simp only [hmem, ↓reduceDIte, hinv]
  apply congrArg (fun s => alpha * s + beta * C[((i.prod j).rowMajorIndex (is.prod js))]'
    (HTuple.rowMajorIndex_lt_numel (by get_elem_tactic)))
  apply Finset.sum_congr rfl
  intro k _hk
  apply congrArg₂ (· * ·)
  · exact tensor_getElem_congr A _ _ (hamap k.1)
  · exact tensor_getElem_congr B _ _ (hbmap k.1)

end CommRing

end TensorRingOps
