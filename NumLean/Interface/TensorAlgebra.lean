/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Algebra.Ring
public import NumLean.Algebra.Bridge.Ring
public import NumLean.Interface.Spec.TensorAlgebraLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
# `TensorRingOps`: tensor algebra operations

Interfaces for tensor algebra operations on tensors of scalars `Tensor K (Fin n)`, stored in any
`ArrayType`. The operations take and return `Tensor K (Fin n)`, so the sizes stay in the
signatures; the laws are stated against the `Vector` specifications through `Tensor.toVector`.

`tensorGemvNew` and `tensorGemmNew` are the products into a fresh dense output (the row-major tensor
of the product, entry `b i j` at `toFin (b.prod (i.prod j))`), with no destination and no output
layout: the instance allocates the output itself, so it never has to fill it first. There is no public
`ArrayType.uninit`, because an uninitialised tensor cannot be a value: the output never escapes before it
is complete. A transposed output comes from the operands, `Cᵀ = Bᵀ Aᵀ` (swap them, transpose their
layouts, read the result row-major). `tensorGemmNew_eq_tensorGemm` and `tensorGemvNew_eq_tensorGemv`
say that the fresh product is the `beta = none` product into any placeholder destination.
The entry-wise lemmas (`getElem_tensor*`, the conjugation and `New` lemmas, the finite-sum forms) are
in `NumLean/Interface/TensorAlgebraLemmas.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor

/--
Tensor algebra operations for scalar tensors `Tensor K (Fin n)` stored in `Ks`; the suffix `New` of
`tensorGemvNew` and `tensorGemmNew` means "writes into a fresh output".

`[Star K]` is needed by `tensorDot`, which is sesquilinear (`∑ star xᵢ * yᵢ`, conjugate-linear
in the first argument, Mathlib's `Inner` convention), and by the conjugation flags of `tensorGemv`
and `tensorGemm` (a flagged operand is read as `star a`, `starIf` of `Mathlib/Algebra/Star/StarIf.lean`).
Transposition is not a flag: it is a matter of the layout (a column-major layout reads the transpose).
On real scalars `star` is the identity, so the flags change nothing: `tensorGemm_conj_eq`,
`tensorGemv_conj_eq` and their `New` forms state it, with `hstar : ∀ x, star x = x` as the first
argument, for the `Vector` specification and under `LawfulTensorRingOps`; an instance at a real scalar
may ignore the flags; `tensorGer` and the other operations are bilinear.
Each method is specified by the `Vector` function of the same name in
`NumLean/Interface/Spec/TensorAlgebra.lean`; the laws are `LawfulTensorRingOps`. The instances are listed in `NumLean/Interface/Host.lean`.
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
  With `beta = none`, `y` is a destination only: not read, the selected entries overwritten. There is
  no run-time test `beta = 0`: it would need `DecidableEq K`, and its meaning at `-0` is unclear; a caller
  who wants no read of `y` says `none`. -/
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
  (stride `0`) marks a shared operand: the layout of the matrix composed with `FinHTupleMap.sndMap`
  (`FinHTupleMap.Lemmas.eval_comp_sndMap` for the index goals). An unbatched call is the rank-0 batch: a layout
  over `.prod is ks` becomes one over `.prod .unit (.prod is ks)` by `FinHTupleMap.unitBatch`. An entry
  of the product is indexed by `b.prod (i.prod j)`. `conjA`, `conjB` conjugate the entries of that
  operand. With `beta = none`, `C` is a destination only: not read, the selected entries overwritten;
  there is no run-time test `beta = 0` (see `tensorGemv`). -/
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
The specification is `NumLean/Interface/Spec/TensorAlgebra.lean`. The instances are listed in `NumLean/Interface/Host.lean`.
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
