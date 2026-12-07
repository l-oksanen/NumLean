/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.Host.Internal.StridedTensorAlgebra
public import NumLean.Interface.Spec.TensorAlgebraFoldl

/-!
# `TensorRingOps` for every `ArrayType`

One generic instance serves every storage `Ks` of scalars `K` with `[RingOps K] [Star K]`. The
operations are the `Vector` specifications of `NumLean/Interface/Spec/TensorAlgebra.lean` (the
`for_all` loops) run through `Tensor.toVector`/`Tensor.ofVector`, so each refinement equation is
`Tensor.Lemmas.toVector_ofVector`. The reductions `tensorSum` and `tensorDot` are the `Vector`
reductions on `Tensor.toVector`; the scalar constants `0` of the accumulators are evaluated once
per call, outside the loops.

Every operation runs as an `unsafe` `USize`-stride loop over `ArrayType.uget`/`uset`
(`NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean`), attached with `@[implemented_by]`; the loops
visit the elements in the order of the `for_all` loops, so they add in the same order.

`tensorGemm` is batched: the batch shape is the first factor of the source of all three layouts
(a batch stride `0` marks a shared operand), and every batch entry is the same left fold as the
unbatched product. The flags `conjA`, `conjB` read `star a` for the entries of that operand, and
`beta = none` overwrites the selected entries of the destination without reading them
(`tensorGemv` likewise, with `conjA` and `beta`).

The structure is a definition, not an instance (`Interface/Host/TensorAlgebra.lean`): a scalar that uses the
loops declares its instance with it (`ℝ`, `ℂ`, the complex floats), so no priority chooses between two
instances. `LawfulTensorRingOps` is registered only at the specification storage
`Array K` (`ℝ`, `ℂ`): the float storages `Buffer Float64` etc. deliberately have no exact lawful instance
(they have the rounding-error laws `LawfulRoundingTensorRingOps`/`LawfulRoundingComplexTensorRingOps`
instead), because their run-time loops add in the order of the `for_all` loop, which differs
from any reordered mathematical sum.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean

namespace ArrayType

open Tensor

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K]

/-! Each kernel is followed by its refinement equation (`toVector_*`, or `*_eq_vector_*`) and by its
entries at layout positions (`atLayout_*`, `*_eq_foldl`). The reductions are left folds from `0`
over the entries of `0...shape`, and the elementwise kernels are one expression at each position of
the output layout, all in `Tensor.atLayout`. -/

section NoStar

variable {r : Rank} {m n : Nat} {shape : Shape r}

section Sum

variable (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))

/-- Sum the entries selected by a layout: `Vector.tensorSum`. -/
@[implemented_by tensorSumImpl]
def tensorSum : K :=
  Vector.tensorSum xs.toVector xmap

theorem tensorSum_eq_vector_tensorSum :
    tensorSum xs xmap = Vector.tensorSum xs.toVector xmap := rfl

theorem tensorSum_eq_foldl :
    tensorSum xs xmap = (NumLean.entries ((0 : Shape r)...shape)).foldl
      (fun acc a => acc + xs.atLayout xmap (FinHTuple.ofEntry a)) 0 := by
  rw [tensorSum_eq_vector_tensorSum, Vector.tensorSum_eq_foldl]
  simp only [atLayout_eq_getElem_toVector]
  rfl

end Sum

section Axpy

variable (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
  (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)

/-- `ys[ymap i] := ys[ymap i] + a * xs[xmap i]`. -/
@[implemented_by tensorAxpyImpl]
def tensorAxpy : Tensor K (Fin m) :=
  ofVector (Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap)

theorem toVector_tensorAxpy :
    (tensorAxpy a xs xmap ys ymap hymap).toVector =
      Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap :=
  toVector_ofVector _

theorem atLayout_tensorAxpy (i : FinHTuple shape) :
    (tensorAxpy a xs xmap ys ymap hymap).atLayout ymap i =
      ys.atLayout ymap i + a * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorAxpy, Vector.getElem_tensorAxpy_eval]
  rfl

end Axpy

section AxpySelf

variable (a : K) (data : Tensor K (Fin n)) (srcMap : Layout shape h(n))
  (dstMap : Layout shape h(n)) (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)

/-- `data[dstMap i] := data[dstMap i] + a * data[srcMap i]`. -/
@[implemented_by tensorAxpySelfImpl]
def tensorAxpySelf : Tensor K (Fin n) :=
  ofVector (Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h)

theorem toVector_tensorAxpySelf :
    (tensorAxpySelf a data srcMap dstMap hdst h).toVector =
      Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h :=
  toVector_ofVector _

theorem atLayout_tensorAxpySelf (i : FinHTuple shape) :
    (tensorAxpySelf a data srcMap dstMap hdst h).atLayout dstMap i =
      data.atLayout dstMap i + a * data.atLayout srcMap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorAxpySelf,
    Vector.getElem_tensorAxpySelf_eval]
  rfl

end AxpySelf

section Scal

variable (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)

/-- `xs[xmap i] := a * xs[xmap i]`. -/
@[implemented_by tensorScalImpl]
def tensorScal : Tensor K (Fin n) :=
  ofVector (Vector.tensorScal a xs.toVector xmap hxmap)

theorem toVector_tensorScal :
    (tensorScal a xs xmap hxmap).toVector = Vector.tensorScal a xs.toVector xmap hxmap :=
  toVector_ofVector _

theorem atLayout_tensorScal (i : FinHTuple shape) :
    (tensorScal a xs xmap hxmap).atLayout xmap i = a * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorScal, Vector.getElem_tensorScal_eval]
  rfl

end Scal

section Mul

variable (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
  (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)

/-- `ys[ymap i] := ys[ymap i] * xs[xmap i]`. -/
@[implemented_by tensorMulImpl]
def tensorMul : Tensor K (Fin m) :=
  ofVector (Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap)

theorem toVector_tensorMul :
    (tensorMul xs xmap ys ymap hymap).toVector =
      Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap :=
  toVector_ofVector _

theorem atLayout_tensorMul (i : FinHTuple shape) :
    (tensorMul xs xmap ys ymap hymap).atLayout ymap i = ys.atLayout ymap i * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorMul, Vector.getElem_tensorMul_eval]
  rfl

end Mul

section Ger

variable {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} (alpha : K)
  (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
  (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
  (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (hamap : amap.Injective)

/-- `A[amap (i, j)] := A[amap (i, j)] + alpha * x[xmap i] * y[ymap j]`. -/
@[implemented_by tensorGerImpl]
def tensorGer : Tensor K (Fin an) :=
  ofVector (Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap)

theorem toVector_tensorGer :
    (tensorGer alpha x xmap y ymap A amap hamap).toVector =
      Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap :=
  toVector_ofVector _

theorem atLayout_tensorGer (i : FinHTuple rows) (j : FinHTuple cols) :
    (tensorGer alpha x xmap y ymap A amap hamap).atLayout amap (i.prod j) =
      A.atLayout amap (i.prod j) + alpha * x.atLayout xmap i * y.atLayout ymap j := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorGer, Vector.getElem_tensorGer_eval]
  rfl

end Ger

end NoStar

section Star

variable [Star K]

section Dot

variable {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
  (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))

/-- The sesquilinear dot product `∑ star xᵢ * yᵢ`: `Vector.tensorDot`. -/
@[implemented_by tensorDotImpl]
def tensorDot : K :=
  Vector.tensorDot xs.toVector xmap ys.toVector ymap

theorem tensorDot_eq_vector_tensorDot :
    tensorDot xs xmap ys ymap = Vector.tensorDot xs.toVector xmap ys.toVector ymap := rfl

theorem tensorDot_eq_foldl :
    tensorDot xs xmap ys ymap = (NumLean.entries ((0 : Shape r)...shape)).foldl
      (fun acc a => acc + star (xs.atLayout xmap (FinHTuple.ofEntry a)) *
        ys.atLayout ymap (FinHTuple.ofEntry a)) 0 := by
  rw [tensorDot_eq_vector_tensorDot, Vector.tensorDot_eq_foldl]
  simp only [atLayout_eq_getElem_toVector]
  rfl

end Dot

section Gemv

variable {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
  (conjA : Bool) (alpha : K) (beta : Option K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
  (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
  (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective)

/-- `y[ymap i] := alpha * ∑ⱼ op(A[amap (i, j)]) * x[xmap j] + beta * y[ymap i]`, with `op = star`
when `conjA` is set; for `beta = none` the last term is dropped and `y` is not read:
`Vector.tensorGemv`. -/
@[implemented_by tensorGemvImpl]
def tensorGemv : Tensor K (Fin yn) :=
  ofVector (Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap
    hymap)

theorem toVector_tensorGemv :
    (tensorGemv conjA alpha beta A amap x xmap y ymap hymap).toVector =
      Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap hymap :=
  toVector_ofVector _

theorem atLayout_tensorGemv (i : FinHTuple rows) :
    (tensorGemv conjA alpha beta A amap x xmap y ymap hymap).atLayout ymap i =
      let s := alpha * (NumLean.entries ((0 : Shape rc)...cols)).foldl
        (fun acc a => acc + starIf conjA (A.atLayout amap (i.prod (FinHTuple.ofEntry a))) *
          x.atLayout xmap (FinHTuple.ofEntry a)) 0
      match beta with
      | some β => s + β * y.atLayout ymap i
      | none => s := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorGemv,
    Vector.getElem_tensorGemv_eq_foldl]
  rfl

end Gemv

section GemvNew

variable {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
  (conjA : Bool) (alpha : K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
  (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))

/-- Matrix vector product into a fresh dense output, `alpha * op(A) x` in the row-major order of
`rows`: `Vector.tensorGemvNew`. The run-time body allocates the result once and pushes the entries
in that order, with no zero fill. -/
@[implemented_by tensorGemvNewImpl]
def tensorGemvNew : Tensor K (Fin rows.numel) :=
  ofVector (Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap)

theorem toVector_tensorGemvNew :
    (tensorGemvNew conjA alpha A amap x xmap).toVector =
      Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap :=
  toVector_ofVector _

/-- The entry `i` of `tensorGemvNew`, at the row-major flat position `toFin i`: `alpha` times the
left fold from `0` over the entries of `0...cols`, as in `atLayout_tensorGemv` at `beta = none`. -/
theorem getElem_tensorGemvNew_eq_foldl (i : FinHTuple rows) :
    (tensorGemvNew conjA alpha A amap x xmap)[IndexType.toFin i] =
      alpha * (NumLean.entries ((0 : Shape rc)...cols)).foldl
        (fun acc a => acc + starIf conjA (A.atLayout amap (i.prod (FinHTuple.ofEntry a))) *
          x.atLayout xmap (FinHTuple.ofEntry a)) 0 := by
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_nat_eq_getElem_toVector,
    toVector_tensorGemvNew]
  have h := Vector.getElem_tensorGemvNew_eq_foldl conjA alpha A.toVector amap x.toVector xmap i
  simp only [atLayout_eq_getElem_toVector, TensorRingOps.val_toFin_finHTuple]
  simp only [FinHTupleMap.Lemmas.eval_rowMajorMap] at h
  exact h

end GemvNew

section Gemm

variable {an bn cn : Nat} {rb ri rj rk : Rank}
  {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
  (conjA conjB : Bool) (alpha : K) (beta : Option K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
  (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
  (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
  (hcmap : cmap.Injective)

/-- `C[cmap (b, i, j)] := alpha * ∑ₖ opA(A[amap (b, i, k)]) * opB(B[bmap (b, k, j)]) +
beta * C[cmap (b, i, j)]` for every batch index `b`, with `opA = star` when `conjA` is set and
`opB = star` when `conjB` is set; for `beta = none` the last term is dropped and `C` is not read:
`Vector.tensorGemm`. -/
@[implemented_by tensorGemmImpl]
def tensorGemm : Tensor K (Fin cn) :=
  ofVector (Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector
    cmap hcmap)

theorem toVector_tensorGemm :
    (tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap).toVector =
      Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector cmap
        hcmap :=
  toVector_ofVector _

theorem atLayout_tensorGemm (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap).atLayout cmap
        (b.prod (i.prod j)) =
      let s := alpha * (NumLean.entries ((0 : Shape rk)...ks)).foldl
        (fun acc a => acc +
          starIf conjA (A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a)))) *
          starIf conjB (B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j)))) 0
      match beta with
      | some β => s + β * C.atLayout cmap (b.prod (i.prod j))
      | none => s := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorGemm,
    Vector.getElem_tensorGemm_eq_foldl]
  rfl

end Gemm

section GemmNew

variable {an bn : Nat} {rb ri rj rk : Rank}
  {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
  (conjA conjB : Bool) (alpha : K)
  (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
  (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))

/-- Batched matrix product into a fresh dense output, `alpha * op(A[b]) op(B[b])` in the row-major
order of `(b, i, j)`: `Vector.tensorGemmNew`. The run-time body allocates the result once and pushes
the entries in that order, with no zero fill. -/
@[implemented_by tensorGemmNewImpl]
def tensorGemmNew : Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  ofVector (Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap)

theorem toVector_tensorGemmNew :
    (tensorGemmNew conjA conjB alpha A amap B bmap).toVector =
      Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap :=
  toVector_ofVector _

/-- The entry `(b, i, j)` of `tensorGemmNew`, at the row-major flat position
`toFin (b.prod (i.prod j))`: `alpha` times the left fold from `0` over the entries of `0...ks`, as in
`atLayout_tensorGemm` at `beta = none`. -/
theorem getElem_tensorGemmNew_eq_foldl (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew conjA conjB alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] =
      alpha * (NumLean.entries ((0 : Shape rk)...ks)).foldl
        (fun acc a => acc +
          starIf conjA (A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a)))) *
          starIf conjB (B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j)))) 0 := by
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_nat_eq_getElem_toVector,
    toVector_tensorGemmNew]
  have h := Vector.getElem_tensorGemmNew_eq_foldl conjA conjB alpha A.toVector amap B.toVector
    bmap b i j
  simp only [atLayout_eq_getElem_toVector, TensorRingOps.val_toFin_finHTuple]
  simp only [FinHTupleMap.Lemmas.eval_rowMajorMap] at h
  exact h

end GemmNew

end Star

end ArrayType

/-- The construction of the generic `TensorRingOps Ks K` (`instTensorRingOpsOfArrayType`, a definition, in
`Interface/Host/TensorAlgebra.lean`). -/
@[instance_reducible]
def Internal.instTensorRingOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
    [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] : TensorRingOps Ks K where
  tensorSum := ArrayType.tensorSum
  tensorAxpy := ArrayType.tensorAxpy
  tensorAxpySelf := ArrayType.tensorAxpySelf
  tensorScal := ArrayType.tensorScal
  tensorDot := ArrayType.tensorDot
  tensorMul := ArrayType.tensorMul
  tensorGemv := ArrayType.tensorGemv
  tensorGer := ArrayType.tensorGer
  tensorGemm := ArrayType.tensorGemm
  tensorGemvNew := ArrayType.tensorGemvNew
  tensorGemmNew := ArrayType.tensorGemmNew

attribute [local instance] Internal.instTensorRingOpsOfArrayType

/-- Lawful at the specification storage `Array K` (`ℝ`, `ℂ`). There is deliberately no exact lawful
instance for `Buffer` storages (see the rounding laws). -/
instance instLawfulTensorRingOpsArray {K : Type} [HasDefaultFlatRepr K (Array K)] [RingOps K]
    [Star K] : LawfulTensorRingOps (Array K) K where
  tensorSum_eq_vector_tensorSum _ _ := ArrayType.tensorSum_eq_vector_tensorSum ..
  toVector_tensorAxpy := ArrayType.toVector_tensorAxpy
  toVector_tensorAxpySelf := ArrayType.toVector_tensorAxpySelf
  toVector_tensorScal := ArrayType.toVector_tensorScal
  tensorDot_eq_vector_tensorDot := ArrayType.tensorDot_eq_vector_tensorDot
  toVector_tensorMul := ArrayType.toVector_tensorMul
  toVector_tensorGemv := ArrayType.toVector_tensorGemv
  toVector_tensorGer := ArrayType.toVector_tensorGer
  toVector_tensorGemm := ArrayType.toVector_tensorGemm
  toVector_tensorGemvNew := ArrayType.toVector_tensorGemvNew
  toVector_tensorGemmNew := ArrayType.toVector_tensorGemmNew

end NumLean
