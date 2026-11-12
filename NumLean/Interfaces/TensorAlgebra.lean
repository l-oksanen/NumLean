module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Algebra.Ring
public import NumLean.Data.Vector.TensorAlgebra.Lemmas

@[expose] public section

/-!
Interfaces for tensor algebra operations on tensors of scalars `Tensor K (Fin n)`, stored in any
`ArrayType`. The operations take and return `Tensor K (Fin n)`, so the sizes stay in the
signatures; the laws are stated against the `Vector` specifications through `Tensor.toVector`.

`tensorGemvNew` and `tensorGemmNew` are the products into a fresh dense output (the row-major tensor
of the product, entry `b i j` at `toFin (b.prod (i.prod j))`), with no destination and no output
layout: the instance allocates the output itself, so it never has to fill it first.
-/

namespace NumLean

open Tensor Interfaces Algebra

/--
Tensor algebra operations for scalar tensors `Tensor K (Fin n)` stored in `Ks`.

`[Star K]` is needed by `tensorDot`, which is sesquilinear (`∑ star xᵢ * yᵢ`, conjugate-linear
in the first argument, Mathlib's `Inner` convention), and by the conjugation flags of `tensorGemv`
and `tensorGemm` (a flagged operand is read as `star a`). On real scalars `star` is the identity, so
the flags change nothing; `tensorGer` and the other operations are bilinear.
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

  /-- Matrix-vector multiplication over tensor-shaped row and column axes:
  `y ← alpha * op(A) x + beta * y`, where `op` conjugates the entries of `A` when `conjA` is set.
  With `beta = none`, `y` is a destination only: not read, the selected entries overwritten. -/
  tensorGemv {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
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

  /-- Batched matrix-matrix multiplication over tensor-shaped axes:
  `C[b] ← alpha * op(A[b]) op(B[b]) + beta * C[b]` for every batch index `b` of `bs`.

  The batch is the first factor of the source of all three layouts; a layout that ignores it
  (stride `0`) marks a shared operand. `conjA`, `conjB` conjugate the entries of that operand.
  With `beta = none`, `C` is a destination only: not read, the selected entries overwritten. -/
  tensorGemm {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) : Tensor K (Fin cn)

  /-- Matrix-vector multiplication into a fresh dense output: the row-major tensor of
  `alpha * op(A) x` over `rows`, `op` conjugating the entries of `A` when `conjA` is set. The output
  is allocated inside the instance and never escapes before it is complete, so no zero fill is
  needed; there is no destination and no output layout. -/
  tensorGemvNew {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) : Tensor K (Fin rows.numel)

  /-- Batched matrix-matrix multiplication into a fresh dense output: the row-major tensor over
  `(b, i, j)` with entry `alpha * op(A[b]) op(B[b])` at `b i j`; the batch is the first factor of
  the source of both layouts, as for `tensorGemm`. The output is allocated inside the instance and
  never escapes before it is complete, so no zero fill is needed; there is no destination and no
  output layout. -/
  tensorGemmNew {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor K (Fin (bs.prod (is.prod js)).numel)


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
    TensorRingOps.tensorSum (Ks:=Ks) xs xmap
    =
    Vector.tensorSum xs.toVector xmap

  toVector_tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorAxpy (Ks:=Ks) a xs xmap ys ymap hymap).toVector
    =
    Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap

  toVector_tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (TensorRingOps.tensorAxpySelf (Ks:=Ks)
      a data srcMap dstMap hdst h).toVector
    =
    Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h

  toVector_tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) :
    (TensorRingOps.tensorScal (Ks:=Ks) a xs xmap hxmap).toVector
    =
    Vector.tensorScal a xs.toVector xmap hxmap

  tensorDot_eq_vector_tensorDot {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    TensorRingOps.tensorDot (Ks:=Ks) xs xmap ys ymap
    =
    Vector.tensorDot xs.toVector xmap ys.toVector ymap

  toVector_tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorMul (Ks:=Ks) xs xmap ys ymap hymap).toVector
    =
    Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap

  toVector_tensorGemv {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) :
    (TensorRingOps.tensorGemv (Ks:=Ks)
      conjA alpha beta A amap x xmap y ymap hymap).toVector
    =
    Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap hymap

  toVector_tensorGer {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) :
    (TensorRingOps.tensorGer (Ks:=Ks)
      alpha x xmap y ymap A amap hamap).toVector
    =
    Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap

  toVector_tensorGemm {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
  (TensorRingOps.tensorGemm (Ks:=Ks)
      conjA conjB alpha beta A amap B bmap C cmap hcmap).toVector
    =
    Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector cmap hcmap

  toVector_tensorGemvNew {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    (TensorRingOps.tensorGemvNew (Ks:=Ks) conjA alpha A amap x xmap).toVector
    =
    Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap

  toVector_tensorGemmNew {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    (TensorRingOps.tensorGemmNew (Ks:=Ks) conjA conjB alpha A amap B bmap).toVector
    =
    Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap

namespace TensorRingOps

open Classical IndexType

variable {Ks : Type} {K : Type} {r : Rank}

section RingOps

/-! Entry-wise lemmas: they only use the scalar operations, so `[RingOps K]` suffices. -/

variable [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
  [LawfulTensorRingOps Ks K]

private theorem val_toFin_finHTuple {rk : Rank} {shape : Shape rk} (i : FinHTuple shape) :
    ((toFin i : Fin shape.numel) : Nat) = i.val.rowMajorIndex shape :=
  rfl

@[simp]
theorem get_tensorAxpy {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorAxpy (Ks := Ks) a xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] + a * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpy]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorAxpy (a := a) (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap) (hymap := hymap) idx hidx)

@[simp]
theorem get_tensorAxpySelf {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (idx : Nat) (hidx : idx < n) :
    (tensorAxpySelf (Ks := Ks) a data srcMap dstMap hdst h)[idx]
    =
    if hi : idx ∈ dstMap.rangeNat then
      data[idx] + a * data[srcMap (dstMap.rangeNatInv idx hi)]
    else
      data[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorAxpySelf]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorAxpySelf (a := a) (data := data.toVector) (srcMap := srcMap)
      (dstMap := dstMap) (hdst := hdst) (h := h) idx hidx)

@[simp]
theorem get_tensorScal {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (tensorScal (Ks := Ks) a xs xmap hxmap)[idx]
    =
    if _hi : idx ∈ xmap.rangeNat then
      a * xs[idx]
    else
      xs[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorScal]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorScal (a := a) (xs := xs.toVector) (xmap := xmap)
      (hxmap := hxmap) idx hidx)

@[simp]
theorem get_tensorMul {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < m) :
    (tensorMul (Ks := Ks) xs xmap ys ymap hymap)[idx]
    =
    if hi : idx ∈ ymap.rangeNat then
      ys[idx] * xs[xmap (ymap.rangeNatInv idx hi)]
    else
      ys[idx] := by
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
    (tensorGer (Ks := Ks) alpha x xmap y ymap A amap hamap)[idx]
    =
    if h : idx ∈ amap.rangeNat then
      let (i, j) := FinHTuple.prodEquiv rows cols (amap.rangeNatInv idx h)
      A[idx] + alpha * x[xmap i] * y[ymap j]
    else
      A[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGer]
  simpa only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] using
    (Vector.getElem_tensorGer (alpha := alpha) (x := x.toVector) (xmap := xmap)
      (y := y.toVector) (ymap := ymap) (A := A.toVector) (amap := amap)
      (hamap := hamap) idx hidx)

@[simp mid+1]
theorem get_tensorAxpy_id
    {n : Nat} (a : K)
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorAxpy (Ks := Ks)
      a xs (Layout.id h(n)) ys (Layout.id h(n)) (Layout.injective_id h(n)))[idx]
    =
    ys[idx] + a * xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem get_tensorScal_id
    {n : Nat} (a : K)
    (xs : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorScal (Ks := Ks) a xs (Layout.id h(n)) (Layout.injective_id h(n)))[idx]
    =
    a * xs[idx] := by
  simp [hidx]

@[simp mid+1]
theorem get_tensorMul_id
    {n : Nat}
    (xs ys : Tensor K (Fin n)) (idx : Nat) (hidx : idx < n) :
    (tensorMul (Ks := Ks)
      xs (Layout.id h(n)) ys (Layout.id h(n)) (Layout.injective_id h(n)))[idx]
    =
    ys[idx] * xs[idx] := by
  simp [hidx]

/-- `tensorGer` at the row-major layouts, read at the row-major flat positions of the tuples. -/
theorem get_tensorGer_rowMajor
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin rows.numel)) (y : Tensor K (Fin cols.numel))
    (A : Tensor K (Fin (rows.prod cols).numel))
    (i : FinHTuple rows) (j : FinHTuple cols) :
    (tensorGer (Ks := Ks) alpha
      x (FinHTupleMap.rowMajorMap rows)
      y (FinHTupleMap.rowMajorMap cols)
      A (FinHTupleMap.rowMajorMap (rows.prod cols))
      (FinHTupleMap.injective_rowMajorMap (rows.prod cols)))[toFin (i.prod j)]
    =
    A[toFin (i.prod j)] + alpha * x[toFin i] * y[toFin j] := by
  rw [Tensor.getElem_fin_eq_getElem_nat, get_tensorGer _ _ _ _ _ _ _ _ _ (toFin (i.prod j)).2]
  have hmem := FinHTupleMap.mem_rangeNat_rowMajorIndex (rows.prod cols) (i.prod j).val
    (i.prod j).isLt
  simp only [val_toFin_finHTuple, hmem, ↓reduceDIte, FinHTupleMap.rangeNatInv_rowMajorMap,
    Tensor.getElem_fin_eq_getElem_nat, FinHTupleMap.eval_rowMajorMap]
  have hij : FinHTuple.prodEquiv rows cols (i.prod j) = (i, j) := rfl
  simp only [hij]
  rfl

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemv` changes nothing. -/
theorem tensorGemv_conj_eq {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) :
    tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hymap
    =
    tensorGemv (Ks := Ks) false alpha beta A amap x xmap y ymap hymap := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemv, LawfulTensorRingOps.toVector_tensorGemv]
  exact Vector.tensorGemv_conj_eq hstar conjA alpha beta A.toVector amap x.toVector xmap
    y.toVector ymap hymap

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemm` change nothing. -/
theorem tensorGemm_conj_eq {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
    tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hcmap
    =
    tensorGemm (Ks := Ks) false false alpha beta A amap B bmap C cmap hcmap := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemm, LawfulTensorRingOps.toVector_tensorGemm]
  exact Vector.tensorGemm_conj_eq hstar conjA conjB alpha beta A.toVector amap B.toVector bmap
    C.toVector cmap hcmap

/-- The fresh-output `tensorGemv` is `tensorGemv` at `none` into any destination `y` with the
row-major layout. -/
theorem tensorGemvNew_eq_tensorGemv {an xn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (y : Tensor K (Fin rows.numel)) :
    tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap
    =
    tensorGemv (Ks := Ks) conjA alpha none A amap x xmap y
      (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.injective_rowMajorMap rows) := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemvNew, LawfulTensorRingOps.toVector_tensorGemv]
  exact Vector.tensorGemvNew_eq_tensorGemv conjA alpha A.toVector amap x.toVector xmap y.toVector

/-- The fresh-output `tensorGemm` is `tensorGemm` at `none` into any destination `C` with the
row-major layout. -/
theorem tensorGemmNew_eq_tensorGemm {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin (bs.prod (is.prod js)).numel)) :
    tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap
    =
    tensorGemm (Ks := Ks) conjA conjB alpha none A amap B bmap C
      (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
      (FinHTupleMap.injective_rowMajorMap _) := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemmNew, LawfulTensorRingOps.toVector_tensorGemm]
  exact Vector.tensorGemmNew_eq_tensorGemm conjA conjB alpha A.toVector amap B.toVector bmap
    C.toVector

/-- At a scalar with `star x = x` the conjugation flag of `tensorGemvNew` changes nothing. -/
theorem tensorGemvNew_conj_eq {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (hstar : ∀ x : K, star x = x) (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap
    =
    tensorGemvNew (Ks := Ks) false alpha A amap x xmap := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemvNew, LawfulTensorRingOps.toVector_tensorGemvNew]
  exact Vector.tensorGemvNew_conj_eq hstar conjA alpha A.toVector amap x.toVector xmap

/-- At a scalar with `star x = x` the conjugation flags of `tensorGemmNew` change nothing. -/
theorem tensorGemmNew_conj_eq {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (hstar : ∀ x : K, star x = x) (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap
    =
    tensorGemmNew (Ks := Ks) false false alpha A amap B bmap := by
  apply Tensor.toVector_injective
  rw [LawfulTensorRingOps.toVector_tensorGemmNew, LawfulTensorRingOps.toVector_tensorGemmNew]
  exact Vector.tensorGemmNew_conj_eq hstar conjA conjB alpha A.toVector amap B.toVector bmap

end RingOps

section CommRing

/-! Lemmas with finite sums, stated over a Mathlib `CommRing`. -/

variable [CommRing K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K]
variable [LawfulTensorRingOps Ks K]

theorem tensorSum_eq_sum {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    tensorSum (Ks := Ks) xs xmap = ∑ i : FinHTuple shape, xs[xmap i] := by
  rw [LawfulTensorRingOps.tensorSum_eq_vector_tensorSum]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorSum_eq_sum (xs := xs.toVector) xmap)

theorem tensorDot_eq_sum {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    tensorDot (Ks := Ks) xs xmap ys ymap = ∑ i : FinHTuple shape, star xs[xmap i] * ys[ymap i] := by
  rw [LawfulTensorRingOps.tensorDot_eq_vector_tensorDot]
  simpa [Tensor.getElem_nat_eq_getElem_toVector] using
    (Vector.tensorDot_eq_sum (xs := xs.toVector) (xmap := xmap)
      (ys := ys.toVector) (ymap := ymap))

@[simp]
theorem get_tensorGemv {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (idx : Nat) (hidx : idx < yn) :
    (tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hymap)[idx]
    =
    if h : idx ∈ ymap.rangeNat then
      let i := ymap.rangeNatInv idx h
      let s := alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j]
      match beta with
      | some β => s + β * y[idx]
      | none => s
    else
      y[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemv]
  have h := (Vector.getElem_tensorGemv (conjA := conjA) (alpha := alpha) (beta := beta)
      (A := A.toVector)
      (amap := amap) (x := x.toVector) (xmap := xmap) (y := y.toVector)
      (ymap := ymap) (hymap := hymap) idx hidx)
  simp only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] at h ⊢
  convert h using 0

@[simp]
theorem get_tensorGemm {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (idx : Nat) (hidx : idx < cn) :
    (tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hcmap)[idx]
    =
    if h : idx ∈ cmap.rangeNat then
      let (b, ij) := FinHTuple.prodEquiv bs (is.prod js) (cmap.rangeNatInv idx h)
      let (i, j) := FinHTuple.prodEquiv is js ij
      let s := alpha * ∑ k : FinHTuple ks,
        starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))]
      match beta with
      | some β => s + β * C[idx]
      | none => s
    else
      C[idx] := by
  rw [Tensor.getElem_nat_eq_getElem_toVector, LawfulTensorRingOps.toVector_tensorGemm]
  have h := (Vector.getElem_tensorGemm (conjA := conjA) (conjB := conjB) (alpha := alpha)
      (beta := beta) (A := A.toVector)
      (amap := amap) (B := B.toVector) (bmap := bmap) (C := C.toVector)
      (cmap := cmap) (hcmap := hcmap) idx hidx)
  simp only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf] at h ⊢
  convert h using 0

/-- `tensorGemv` at the row-major layouts, read at the row-major flat position of the tuple. -/
theorem get_tensorGemv_rowMajor
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin (rows.prod cols).numel))
    (x : Tensor K (Fin cols.numel)) (y : Tensor K (Fin rows.numel))
    (i : FinHTuple rows) :
    (tensorGemv (Ks := Ks) conjA alpha beta
      A (FinHTupleMap.rowMajorMap (rows.prod cols))
      x (FinHTupleMap.rowMajorMap cols)
      y (FinHTupleMap.rowMajorMap rows)
      (FinHTupleMap.injective_rowMajorMap rows))[toFin i]
    =
    let s := alpha * ∑ j : FinHTuple cols, starIf conjA A[toFin (i.prod j)] * x[toFin j]
    match beta with
    | some β => s + β * y[toFin i]
    | none => s := by
  rw [Tensor.getElem_fin_eq_getElem_nat, get_tensorGemv _ _ _ _ _ _ _ _ _ _ _ (toFin i).2]
  have hmem := FinHTupleMap.mem_rangeNat_rowMajorIndex rows i.val i.isLt
  simp only [val_toFin_finHTuple, hmem, ↓reduceDIte, FinHTupleMap.rangeNatInv_rowMajorMap,
    Tensor.getElem_fin_eq_getElem_nat, FinHTupleMap.eval_rowMajorMap]
  rfl

/-- `tensorGemm` at the row-major layouts, read at the row-major flat position of the tuple
`b.prod (i.prod j)`. -/
theorem get_tensorGemm_rowMajor
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin (bs.prod (is.prod ks)).numel))
    (B : Tensor K (Fin (bs.prod (ks.prod js)).numel))
    (C : Tensor K (Fin (bs.prod (is.prod js)).numel))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemm (Ks := Ks) conjA conjB alpha beta
      A (FinHTupleMap.rowMajorMap (bs.prod (is.prod ks)))
      B (FinHTupleMap.rowMajorMap (bs.prod (ks.prod js)))
      C (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
      (FinHTupleMap.injective_rowMajorMap (bs.prod (is.prod js))))[toFin (b.prod (i.prod j))]
    =
    let s := alpha * ∑ k : FinHTuple ks,
      starIf conjA A[toFin (b.prod (i.prod k))] * starIf conjB B[toFin (b.prod (k.prod j))]
    match beta with
    | some β => s + β * C[toFin (b.prod (i.prod j))]
    | none => s := by
  rw [Tensor.getElem_fin_eq_getElem_nat,
    get_tensorGemm _ _ _ _ _ _ _ _ _ _ _ _ (toFin (b.prod (i.prod j))).2]
  have hmem := FinHTupleMap.mem_rangeNat_rowMajorIndex (bs.prod (is.prod js))
    (b.prod (i.prod j)).val (b.prod (i.prod j)).isLt
  simp only [val_toFin_finHTuple, hmem, ↓reduceDIte, FinHTupleMap.rangeNatInv_rowMajorMap,
    Tensor.getElem_fin_eq_getElem_nat, FinHTupleMap.eval_rowMajorMap]
  have hbij : FinHTuple.prodEquiv bs (is.prod js) (b.prod (i.prod j)) = (b, i.prod j) := rfl
  have hij : FinHTuple.prodEquiv is js (i.prod j) = (i, j) := rfl
  simp only [hbij, hij]
  rfl

/-- Entry `i` of `tensorGemvNew`, read at the row-major flat position of the tuple. -/
@[simp]
theorem get_tensorGemvNew {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    (tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap)[toFin i]
    =
    alpha * ∑ j : FinHTuple cols, starIf conjA A[amap (i.prod j)] * x[xmap j] := by
  rw [Tensor.getElem_fin_eq_getElem_nat, Tensor.getElem_nat_eq_getElem_toVector,
    LawfulTensorRingOps.toVector_tensorGemvNew]
  have h := Vector.getElem_tensorGemvNew (conjA := conjA) (alpha := alpha) (A := A.toVector)
    (amap := amap) (x := x.toVector) (xmap := xmap) i
  simp only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf,
    FinHTupleMap.eval_rowMajorMap] at h ⊢
  simp only [val_toFin_finHTuple]
  exact h

/-- Entry `(b, i, j)` of `tensorGemmNew`, read at the row-major flat position of the tuple
`b.prod (i.prod j)`. -/
@[simp]
theorem get_tensorGemmNew {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap)[toFin (b.prod (i.prod j))]
    =
    alpha * ∑ k : FinHTuple ks,
      starIf conjA A[amap (b.prod (i.prod k))] * starIf conjB B[bmap (b.prod (k.prod j))] := by
  rw [Tensor.getElem_fin_eq_getElem_nat, Tensor.getElem_nat_eq_getElem_toVector,
    LawfulTensorRingOps.toVector_tensorGemmNew]
  have h := Vector.getElem_tensorGemmNew (conjA := conjA) (conjB := conjB) (alpha := alpha)
    (A := A.toVector) (amap := amap) (B := B.toVector) (bmap := bmap) b i j
  simp only [Tensor.getElem_nat_eq_getElem_toVector, HTuple.getElem_leaf,
    FinHTupleMap.eval_rowMajorMap] at h ⊢
  simp only [val_toFin_finHTuple]
  exact h

/-- **Exact `tensorDot` at the identity layouts**: the sesquilinear dot product of two vectors
`Tensor K (Fin n)` is `∑ k, star xs[k] * ys[k]`. -/
theorem tensorDot_id_eq_sum {n : Nat}
    (xs ys : Tensor K (Fin n)) :
    tensorDot (Ks := Ks) xs (Layout.id h(n)) ys (Layout.id h(n)) = ∑ k : Fin n, star xs[k] * ys[k] := by
  rw [tensorDot_eq_sum]
  exact (Tensor.sum_id_atLayout xs ys fun a b => star a * b)

end CommRing

end TensorRingOps
