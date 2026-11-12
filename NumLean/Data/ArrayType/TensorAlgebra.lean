module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.ArrayType.StridedTensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl

/-!
# `TensorRingOps` for every `ArrayType`

One generic instance serves every storage `Ks` of scalars `K` with `[RingOps K] [Star K]`. The
operations are the `Vector` specifications of `NumLean/Data/Vector/TensorAlgebra/Core.lean` (the
`for_all` loops) run through `Tensor.toVector`/`Tensor.ofVector`, so each refinement equation is
`Tensor.toVector_ofVector`. The reductions `tensorSum` and `tensorDot` are the `Vector`
reductions on `Tensor.toVector`; the scalar constants `0` of the accumulators are evaluated once
per call, outside the loops.

Every operation runs as an `unsafe` `USize`-stride loop over `ArrayType.uget`/`uset`
(`NumLean/Data/ArrayType/StridedTensorAlgebra.lean`), attached with `@[implemented_by]`; the loops
visit the elements in the order of the `for_all` loops, so they add in the same order.

`tensorGemm` is batched: the batch shape is the first factor of the source of all three layouts
(a batch stride `0` marks a shared operand), and every batch entry is the same left fold as the
unbatched product. The flags `conjA`, `conjB` read `star a` for the entries of that operand, and
`beta = none` overwrites the selected entries of the destination without reading them
(`tensorGemv` likewise, with `conjA` and `beta`).

The instance has `low` priority so that storage-specific instances (the `Complex64` native
kernels) take precedence. `LawfulTensorRingOps` is registered only at the specification storage
`Array K` (`ℝ`, `ℂ`): the float storages `Buffer Float64` etc. deliberately have no exact lawful instance
(they have the rounding-error laws `LawfulRoundingTensorRingOps`/`LawfulRoundingComplexTensorRingOps`
instead), because their run-time loops add in the order of the `for_all` loop, which differs
from any reordered mathematical sum.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K]

/-- Sum the entries selected by a layout: `Vector.tensorSum`. -/
@[implemented_by tensorSumImpl]
def tensorSum {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  Vector.tensorSum xs.toVector xmap

/-- `ys[ymap i] := ys[ymap i] + a * xs[xmap i]`. -/
@[implemented_by tensorAxpyImpl]
def tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m) :=
  ofVector (Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap)

/-- `data[dstMap i] := data[dstMap i] + a * data[srcMap i]`. -/
@[implemented_by tensorAxpySelfImpl]
def tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  ofVector (Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h)

/-- `xs[xmap i] := a * xs[xmap i]`. -/
@[implemented_by tensorScalImpl]
def tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Tensor K (Fin n) :=
  ofVector (Vector.tensorScal a xs.toVector xmap hxmap)

/-- The sesquilinear dot product `∑ star xᵢ * yᵢ`: `Vector.tensorDot`. -/
@[implemented_by tensorDotImpl]
def tensorDot [Star K] {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : K :=
  Vector.tensorDot xs.toVector xmap ys.toVector ymap

/-- `ys[ymap i] := ys[ymap i] * xs[xmap i]`. -/
@[implemented_by tensorMulImpl]
def tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Tensor K (Fin m) :=
  ofVector (Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap)

/-- `y[ymap i] := alpha * ∑ⱼ op(A[amap (i, j)]) * x[xmap j] + beta * y[ymap i]`, with `op = star`
when `conjA` is set; for `beta = none` the last term is dropped and `y` is not read:
`Vector.tensorGemv`. -/
@[implemented_by tensorGemvImpl]
def tensorGemv [Star K] {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) : Tensor K (Fin yn) :=
  ofVector (Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap
    hymap)

/-- `A[amap (i, j)] := A[amap (i, j)] + alpha * x[xmap i] * y[ymap j]`. -/
@[implemented_by tensorGerImpl]
def tensorGer {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) : Tensor K (Fin an) :=
  ofVector (Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap)

/-- `C[cmap (b, i, j)] := alpha * ∑ₖ opA(A[amap (b, i, k)]) * opB(B[bmap (b, k, j)]) +
beta * C[cmap (b, i, j)]` for every batch index `b`, with `opA = star` when `conjA` is set and
`opB = star` when `conjB` is set; for `beta = none` the last term is dropped and `C` is not read:
`Vector.tensorGemm`. -/
@[implemented_by tensorGemmImpl]
def tensorGemm [Star K] {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) : Tensor K (Fin cn) :=
  ofVector (Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector
    cmap hcmap)

/-- Matrix vector product into a fresh dense output, `alpha * op(A) x` in the row-major order of
`rows`: `Vector.tensorGemvNew`. The run-time body allocates the result once and pushes the entries
in that order, with no zero fill. -/
@[implemented_by tensorGemvNewImpl]
def tensorGemvNew [Star K] {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) : Tensor K (Fin rows.numel) :=
  ofVector (Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap)

/-- Batched matrix product into a fresh dense output, `alpha * op(A[b]) op(B[b])` in the row-major
order of `(b, i, j)`: `Vector.tensorGemmNew`. The run-time body allocates the result once and pushes
the entries in that order, with no zero fill. -/
@[implemented_by tensorGemmNewImpl]
def tensorGemmNew [Star K] {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  ofVector (Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap)

/-! ### Refinement equations -/

theorem tensorSum_eq_vector_tensorSum {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    tensorSum xs xmap = Vector.tensorSum xs.toVector xmap := rfl

theorem toVector_tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    (tensorAxpy a xs xmap ys ymap hymap).toVector =
      Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap :=
  toVector_ofVector _

theorem toVector_tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    (tensorAxpySelf a data srcMap dstMap hdst h).toVector =
      Vector.tensorAxpySelf a data.toVector srcMap dstMap hdst h :=
  toVector_ofVector _

theorem toVector_tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    (tensorScal a xs xmap hxmap).toVector = Vector.tensorScal a xs.toVector xmap hxmap :=
  toVector_ofVector _

theorem tensorDot_eq_vector_tensorDot [Star K] {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap = Vector.tensorDot xs.toVector xmap ys.toVector ymap := rfl

theorem toVector_tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    (tensorMul xs xmap ys ymap hymap).toVector =
      Vector.tensorMul xs.toVector xmap ys.toVector ymap hymap :=
  toVector_ofVector _

theorem toVector_tensorGemv [Star K] {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective) :
    (tensorGemv conjA alpha beta A amap x xmap y ymap hymap).toVector =
      Vector.tensorGemv conjA alpha beta A.toVector amap x.toVector xmap y.toVector ymap hymap :=
  toVector_ofVector _

theorem toVector_tensorGer {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (hamap : amap.Injective) :
    (tensorGer alpha x xmap y ymap A amap hamap).toVector =
      Vector.tensorGer alpha x.toVector xmap y.toVector ymap A.toVector amap hamap :=
  toVector_ofVector _

theorem toVector_tensorGemm [Star K] {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
    (tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap).toVector =
      Vector.tensorGemm conjA conjB alpha beta A.toVector amap B.toVector bmap C.toVector cmap
        hcmap :=
  toVector_ofVector _

theorem toVector_tensorGemvNew [Star K] {an xn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    (tensorGemvNew conjA alpha A amap x xmap).toVector =
      Vector.tensorGemvNew conjA alpha A.toVector amap x.toVector xmap :=
  toVector_ofVector _

theorem toVector_tensorGemmNew [Star K] {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    (tensorGemmNew conjA conjB alpha A amap B bmap).toVector =
      Vector.tensorGemmNew conjA conjB alpha A.toVector amap B.toVector bmap :=
  toVector_ofVector _

/-- The fresh-output `tensorGemv` is `tensorGemv` at `none` into any destination `y` with the
row-major layout. -/
theorem tensorGemvNew_eq_tensorGemv [Star K] {an xn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (y : Tensor K (Fin rows.numel)) :
    tensorGemvNew conjA alpha A amap x xmap =
      tensorGemv conjA alpha none A amap x xmap y
        (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.injective_rowMajorMap rows) := by
  apply Tensor.toVector_injective
  rw [toVector_tensorGemvNew, toVector_tensorGemv]
  exact Vector.tensorGemvNew_eq_tensorGemv conjA alpha A.toVector amap x.toVector xmap y.toVector

/-- The fresh-output `tensorGemm` is `tensorGemm` at `none` into any destination `C` with the
row-major layout. -/
theorem tensorGemmNew_eq_tensorGemm [Star K] {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin (bs.prod (is.prod js)).numel)) :
    tensorGemmNew conjA conjB alpha A amap B bmap =
      tensorGemm conjA conjB alpha none A amap B bmap C
        (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
        (FinHTupleMap.injective_rowMajorMap _) := by
  apply Tensor.toVector_injective
  rw [toVector_tensorGemmNew, toVector_tensorGemm]
  exact Vector.tensorGemmNew_eq_tensorGemm conjA conjB alpha A.toVector amap B.toVector bmap
    C.toVector

/-! ### The kernels at layout positions

The reductions are left folds from `0` over the entries of `0...shape`, and the elementwise kernels
are one expression at each position of the output layout, all in `Tensor.atLayout`. -/

theorem tensorSum_eq_foldl {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    tensorSum xs xmap = (NumLean.entries ((0 : Shape r)...shape)).foldl
      (fun acc a => acc + xs.atLayout xmap (FinHTuple.ofEntry a)) 0 := by
  rw [tensorSum_eq_vector_tensorSum, Vector.tensorSum_eq_foldl]
  simp only [atLayout_eq_getElem_toVector]
  rfl

theorem tensorDot_eq_foldl [Star K] {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    tensorDot xs xmap ys ymap = (NumLean.entries ((0 : Shape r)...shape)).foldl
      (fun acc a => acc + star (xs.atLayout xmap (FinHTuple.ofEntry a)) *
        ys.atLayout ymap (FinHTuple.ofEntry a)) 0 := by
  rw [tensorDot_eq_vector_tensorDot, Vector.tensorDot_eq_foldl]
  simp only [atLayout_eq_getElem_toVector]
  rfl

theorem atLayout_tensorScal {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective)
    (i : FinHTuple shape) :
    (tensorScal a xs xmap hxmap).atLayout xmap i = a * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorScal, Vector.getElem_tensorScal_eval]
  rfl

theorem atLayout_tensorMul {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    (tensorMul xs xmap ys ymap hymap).atLayout ymap i = ys.atLayout ymap i * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorMul, Vector.getElem_tensorMul_eval]
  rfl

theorem atLayout_tensorAxpy {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (i : FinHTuple shape) :
    (tensorAxpy a xs xmap ys ymap hymap).atLayout ymap i =
      ys.atLayout ymap i + a * xs.atLayout xmap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorAxpy, Vector.getElem_tensorAxpy_eval]
  rfl

theorem atLayout_tensorAxpySelf {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) (i : FinHTuple shape) :
    (tensorAxpySelf a data srcMap dstMap hdst h).atLayout dstMap i =
      data.atLayout dstMap i + a * data.atLayout srcMap i := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorAxpySelf,
    Vector.getElem_tensorAxpySelf_eval]
  rfl

theorem atLayout_tensorGer {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (hamap : amap.Injective)
    (i : FinHTuple rows) (j : FinHTuple cols) :
    (tensorGer alpha x xmap y ymap A amap hamap).atLayout amap (i.prod j) =
      A.atLayout amap (i.prod j) + alpha * x.atLayout xmap i * y.atLayout ymap j := by
  simp only [atLayout_eq_getElem_toVector, toVector_tensorGer, Vector.getElem_tensorGer_eval]
  rfl

theorem atLayout_tensorGemv [Star K] {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective)
    (i : FinHTuple rows) :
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

theorem atLayout_tensorGemm [Star K] {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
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

/-- The entry `i` of `tensorGemvNew`, at the row-major flat position `toFin i`: `alpha` times the
left fold from `0` over the entries of `0...cols`, as in `atLayout_tensorGemv` at `beta = none`. -/
theorem get_tensorGemvNew_eq_foldl [Star K] {an xn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) (i : FinHTuple rows) :
    (tensorGemvNew conjA alpha A amap x xmap)[IndexType.toFin i] =
      alpha * (NumLean.entries ((0 : Shape rc)...cols)).foldl
        (fun acc a => acc + starIf conjA (A.atLayout amap (i.prod (FinHTuple.ofEntry a))) *
          x.atLayout xmap (FinHTuple.ofEntry a)) 0 := by
  rw [Tensor.getElem_fin_eq_getElem_nat, Tensor.getElem_nat_eq_getElem_toVector,
    toVector_tensorGemvNew]
  have h := Vector.getElem_tensorGemvNew_eq_foldl conjA alpha A.toVector amap x.toVector xmap i
  simp only [atLayout_eq_getElem_toVector, TensorRingOps.val_toFin_finHTuple]
  simp only [FinHTupleMap.eval_rowMajorMap] at h
  exact h

/-- The entry `(b, i, j)` of `tensorGemmNew`, at the row-major flat position
`toFin (b.prod (i.prod j))`: `alpha` times the left fold from `0` over the entries of `0...ks`, as in
`atLayout_tensorGemm` at `beta = none`. -/
theorem get_tensorGemmNew_eq_foldl [Star K] {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (b : FinHTuple bs) (i : FinHTuple is) (j : FinHTuple js) :
    (tensorGemmNew conjA conjB alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] =
      alpha * (NumLean.entries ((0 : Shape rk)...ks)).foldl
        (fun acc a => acc +
          starIf conjA (A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a)))) *
          starIf conjB (B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j)))) 0 := by
  rw [Tensor.getElem_fin_eq_getElem_nat, Tensor.getElem_nat_eq_getElem_toVector,
    toVector_tensorGemmNew]
  have h := Vector.getElem_tensorGemmNew_eq_foldl conjA conjB alpha A.toVector amap B.toVector
    bmap b i j
  simp only [atLayout_eq_getElem_toVector, TensorRingOps.val_toFin_finHTuple]
  simp only [FinHTupleMap.eval_rowMajorMap] at h
  exact h

end ArrayType

open Interfaces Algebra in
/-- The tensor algebra operations on every storage of scalars. Low priority: storage-specific
instances (the `Complex64` native kernels) take precedence. -/
instance (priority := low) instTensorRingOpsOfArrayType {Ks : Type} {K : Type} [ArrayType Ks K]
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

open Interfaces Algebra in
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
