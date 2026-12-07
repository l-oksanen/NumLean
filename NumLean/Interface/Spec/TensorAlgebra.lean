/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Spec.LayoutMap
public import NumLean.Interface.Spec.LayoutMapLemmas
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.LayoutLemmas
public import NumLean.Index.Internal.Descriptor
public import NumLean.Index.ShapeLemmas
public import NumLean.Loop.FoldLemmas
public import NumLean.Mathlib.Algebra.Star.StarIf

/-!
# `Vector` specifications of the tensor algebra kernels

The reference implementations on `Vector` of the operations of `TensorRingOps`
(`NumLean/Interface/TensorAlgebra.lean`), addressed through layouts: `Vector.tensorSum`,
`tensorAxpy`, `tensorAxpySelf`, `tensorScal`, `tensorDot` (sesquilinear, conjugate-linear in the first
argument), `tensorMul`, `tensorGemv` and `tensorGemm` (with optional `beta` and conjugation flags),
`tensorGer`, and the dense-output forms `tensorGemvNew` and `tensorGemmNew`. The reductions are left
folds in the order of `for_all i in 0...shape`, which also fixes the floating-point accumulation
order; the updates go through `Tensor.Layout.map` and `map₂` of
`NumLean/Interface/Spec/LayoutMap.lean`. The elementwise kernel maps `Vector.tensorMap` and
`Vector.tensorZip` are in `NumLean/Interface/Spec/TensorKernel.lean`. The entries and the sums are in
`NumLean/Interface/Spec/TensorAlgebraLemmas.lean`, the left-fold forms in
`NumLean/Interface/Spec/TensorAlgebraFoldl.lean`.
-/

@[expose] public section

set_option backward.do.legacy false

namespace NumLean
namespace Vector

open Tensor

variable {K : Type} {m n : Nat} {r : Rank} {shape : Shape r}

/-- The sum `∑ᵢ xs[xmap i]` of the entries selected by `xmap`, accumulated left to right from `0`
in the traversal order of `shape`. -/
def tensorSum [Add K] [Zero K]
    (xs : Vector K n) (xmap : Layout shape h(n)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + xs[xmap i]
  return acc


/-- `y ← y + a * x` through layouts: `ys[ymap i] := ys[ymap i] + a * xs[xmap i]` for every logical
index `i` of `shape`; the other entries of `ys` are unchanged. -/
def tensorAxpy [Add K] [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi + a * getElem xs (xmap i : Nat) (by
    simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt xmap) i.val i.isLt)


/-- `tensorAxpy` within one vector: `data[dstMap i] := data[dstMap i] + a * data[srcMap i]`, with
disjoint source and destination locations. -/
def tensorAxpySelf [Add K] [Mul K] (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Vector K n :=
  Layout.map₂ dstMap srcMap data fun _ x y => x + a * y


/-- `x ← a * x` through a layout: `xs[xmap i] := a * xs[xmap i]` for every logical index `i`; the
other entries are unchanged. -/
def tensorScal [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => a * xi

/-- Entrywise product into a destination: `ys[ymap i] := ys[ymap i] * xs[xmap i]` for every logical
index `i`; the other entries of `ys` are unchanged. -/
def tensorMul [Mul K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi * getElem xs (xmap i : Nat) (by
    simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt xmap) i.val i.isLt)


/-- Add an outer product of two vectors to a matrix. -/
def tensorGer [Add K] [Mul K] {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Vector K xn) (xmap : Layout rows h(xn))
    (y : Vector K yn) (ymap : Layout cols h(yn))
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Vector K an :=
  Layout.map amap A fun ij Aij =>
    match ij with
    | ⟨.prod i j, _hij⟩ =>
        Aij + alpha * getElem x (xmap i : Nat) (by
          exact (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt xmap) i _hij.1) *
          getElem y (ymap j : Nat) (by
            exact (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt ymap) j _hij.2)


section Star

variable [Add K] [Mul K] [Zero K] [Star K]

/-- Sesquilinear dot product `∑ᵢ star xᵢ * yᵢ`: conjugate-linear in the **first** argument
(Mathlib's `Inner` convention), so on a complex scalar it is the Hermitian inner product. On a real
scalar `star` is the identity. -/
def tensorDot
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + star xs[xmap i] * ys[ymap i]
  return acc

section Gemv

variable {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
  (conjA : Bool) (alpha : K)

/-- Matrix vector multiplication `y ← alpha * op(A) x + beta * y`, where `op(A)` is `A` with every
entry replaced by `star a` when `conjA` is set. With `beta = none`, `y` is a destination only: it is
not read and every selected entry is overwritten with `alpha * op(A) x`. -/
def tensorGemv (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Vector K yn :=
  Layout.map ymap y fun i yi =>
    let s := alpha * (Fold.fold (0...cols) 0 fun j _hj acc =>
      acc + starIf conjA (getElem A (amap (i.val.prod j) : Nat) (by
        apply (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt amap)
        exact ⟨i.isLt, (HTuple.Range.lt_of_mem_zero_range _hj)⟩)) *
        getElem x (xmap j : Nat) (by
          exact (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt_of_mem xmap) j _hj))
    match beta with
    | some β => s + β * yi
    | none => s

/-- Matrix vector multiplication into a fresh dense output: the result is the row-major tensor of
`alpha * op(A) x` over `rows`, where `op(A)` is `A` with every entry replaced by `star a` when `conjA`
is set. Entry `i` (in the row-major order of `i`) is `alpha * ∑ⱼ op(A)ᵢⱼ xⱼ`.

The `Vector.replicate _ 0` is a placeholder for the destination of `tensorGemv`: with `beta = none`
it is not read, and the row-major layout covers every entry, so every entry is overwritten. -/
def tensorGemvNew
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) : Vector K rows.numel :=
  tensorGemv conjA alpha none A amap x xmap (Vector.replicate _ 0)
    (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.Lemmas.injective_rowMajorMap rows)

end Gemv

section Gemm

variable {an bn cn : Nat} {rb ri rj rk : Rank}
  {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
  (conjA conjB : Bool) (alpha : K)

/-- Batched matrix matrix multiplication
`C[b] ← alpha * op(A[b]) op(B[b]) + beta * C[b]` for every batch index `b` of `bs`.

The batch is the first factor of the source of all three layouts. A layout that ignores the batch
axis (batch stride `0`) marks an operand shared by all batch entries; `cmap` is injective. A
conjugation flag `conjA`, `conjB` reads `star a` for the entries of that operand. With
`beta = none`, `C` is a destination only: it is not read and every selected entry is overwritten
with `alpha * op(A[b]) op(B[b])`. Each entry is the same left fold over `ks` as in the unbatched
product. -/
def tensorGemm (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (_hcmap : cmap.Injective) : Vector K cn :=
  Layout.map cmap C fun bij Cij =>
    match bij with
    | ⟨.prod b (.prod i j), _hij⟩ =>
        let s := alpha * (Fold.fold (0...ks) 0 fun k _hk acc =>
          acc + starIf conjA (getElem A (amap (b.prod (i.prod k)) : Nat) (by
            apply (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt amap)
            exact ⟨_hij.1, _hij.2.1, (HTuple.Range.lt_of_mem_zero_range _hk)⟩)) *
            starIf conjB (getElem B (bmap (b.prod (k.prod j)) : Nat) (by
              apply (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt bmap)
              exact ⟨_hij.1, (HTuple.Range.lt_of_mem_zero_range _hk), _hij.2.2⟩)))
        match beta with
        | some β => s + β * Cij
        | none => s

/-- Batched matrix matrix multiplication into a fresh dense output: the result is the row-major
tensor over `(b, i, j)` whose entry `b i j` is `alpha * ∑ₖ op(A[b])ᵢₖ op(B[b])ₖⱼ`, where `op` replaces
every entry by its `star` when the flag `conjA`, `conjB` of the operand is set.

The `Vector.replicate _ 0` is a placeholder for the destination of `tensorGemm`: with `beta = none`
it is not read, and the row-major layout covers every entry, so every entry is overwritten. -/
def tensorGemmNew
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Vector K (bs.prod (is.prod js)).numel :=
  tensorGemm conjA conjB alpha none A amap B bmap (Vector.replicate _ 0)
    (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _)

end Gemm

end Star

end Vector
end NumLean
