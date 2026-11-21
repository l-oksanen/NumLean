module

public import NumLean.Kernel.Ops.Internal.GemvMat

/-!
# The matrix-vector product of a matrix through any layout: it is the product in the order of the host

The theorems about the operations of `Ops/GemvMat.lean`, in the namespaces `Layout.Lemmas` and `Ops.Lemmas`; the
long proofs are in `Ops/Internal/GemvMat.lean`.

* `Layout.Lemmas.mat_pos`, `vec_pos`: the entry a layout of a matrix (of a vector) sends an index to:
  `offset + i * matAR + k * matAC` (`offset + k * vecS`);
* `Ops.Lemmas.getElem_gemvRowsMat`: **in every model**, the row `i` of `gemvRowsMat` is the halving tree over the
  `16` lanes `Reduce.matLane` of the row;
* `Ops.Lemmas.gemvRowsMat_eq`: for a matrix, `gemvRowsMat` is `Ops.gemvRowsC`;
* `Ops.Lemmas.getElem_gemvNewMat`, `gemvNewMat_eq`: the row `i` of `gemvNewMat` is `alpha` times that tree, and
  for a matrix `gemvNewMat` is `Ops.gemvNewC`;
* `Ops.Lemmas.gemvSetMat_eq`: for a matrix, `gemvSetMat` is `Ops.gemvC` without `beta`;
* **`Ops.Lemmas.gemvRowsM_eq`, `gemvNewM_eq`, `gemvM_eq`**: `gemvRowsM`, `gemvNewM`, `gemvM` are `Ops.gemvRowsC`,
  `Ops.gemvNewC`, `Ops.gemvC`: the same tensors in every model, so bit for bit on floats.

So every theorem about `Ops.gemvC` and `Ops.gemvNewC` holds for `gemvM` and `gemvNewM`: the equality with
NumLean's `tensorGemv` and `tensorGemvNew` over `ℝ` (`Ops.Lemmas.gemvC_eq_tensorGemv`,
`gemvNewC_eq_tensorGemvNew`) and the rounding bounds of `Ring/ReduceChunkLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of the layout of a matrix**: the index `(i, k)` is at `offset + i * matAR + k * matAC`. -/
theorem Layout.Lemmas.mat_pos {I K m : Nat} (l : Layout (.prod (.leaf I) (.leaf K)) h(m)) (i k : Nat) :
    (((l.eval (.prod (.leaf i) (.leaf k))).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) * Layout.matAR l + (k : Int) * Layout.matAC l :=
  Layout.Internal.mat_pos l i k

/-- **The entry of the layout of a vector**: the index `k` is at `offset + k * vecS`. -/
theorem Layout.Lemmas.vec_pos {K m : Nat} (l : Layout (.leaf K) h(m)) (k : Nat) :
    (((l.eval (.leaf k)).toScalar : Nat) : Int) = Layout.offZ l + (k : Int) * Layout.vecS l :=
  Layout.Internal.vec_pos l k

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsMat`, in every model**: the halving tree over the `16` lanes of the row
(`Reduce.matLane`); the lane `v` adds the products `A[ao + i * ar + e * ac] * x[xo + e * xs]` of the columns
`e = v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem Lemmas.getElem_gemvRowsMat {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I])
    (i : Fin I) :
    (gemvRowsMat A amap x xmap zero)[i]
      = Reduce.tree 4 (fun v => Reduce.matLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view (K : Int) (2 ^ 4)
          (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap) (Layout.vecS xmap)
          (i.val : Int) (v : Int)) 4 0 :=
  Internal.getElem_gemvRowsMat A amap x xmap zero i

/-- **For a matrix, `gemvRowsMat` is `Ops.gemvRowsC`**: the same tensor, in every model. -/
theorem Lemmas.gemvRowsMat_eq {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvRowsMat A amap x xmap zero
      = gemvRowsC (rows := .leaf I) (cols := .leaf K) A amap x xmap zero :=
  Internal.gemvRowsMat_eq A amap x xmap zero

/-- **The rows of `gemvNewMat`, in every model**: `alpha` times the halving tree over the `16` lanes of the row
(`Reduce.matLane`). -/
theorem Lemmas.getElem_gemvNewMat {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I])
    (i : Fin I) :
    (gemvNewMat alpha A amap x xmap zero)[i]
      = alpha * Reduce.tree 4 (fun v => Reduce.matLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view (K : Int)
          (2 ^ 4) (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap) (Layout.vecS xmap)
          (i.val : Int) (v : Int)) 4 0 :=
  Internal.getElem_gemvNewMat alpha A amap x xmap zero i

/-- **For a matrix, `gemvNewMat` is `Ops.gemvNewC`**: the same tensor, in every model. -/
theorem Lemmas.gemvNewMat_eq {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvNewMat alpha A amap x xmap zero
      = gemvNewC (rows := .leaf I) (cols := .leaf K) alpha A amap x xmap zero :=
  Internal.gemvNewMat_eq alpha A amap x xmap zero

/-- **For a matrix, `gemvSetMat` is `Ops.gemvC` without `beta`**, whatever tensor of zeros that one stores its
rows into: the same tensor, in every model. -/
theorem Lemmas.gemvSetMat_eq {I K an xn yn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf I) h(yn)) (hy : ymap.Injective) (zero : R^[I]) :
    gemvSetMat alpha A amap x xmap y ymap hy
      = gemvC (rows := .leaf I) (cols := .leaf K) alpha none A amap x xmap y ymap hy zero :=
  Internal.gemvSetMat_eq alpha A amap x xmap y ymap hy zero

/-- For a matrix, the fused addition of `gemvNewMat` to `beta * y` through the layout of `y` is `Ops.gemvC` with
`beta`: the same tensor, in every model. -/
theorem Lemmas.gemvAddMat_eq {I K an xn yn : Nat} (alpha β : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf I) h(yn)) (hy : ymap.Injective) (zero : R^[I]) :
    scatterOpt (shape := .leaf I) (some β) (gemvNewMat alpha A amap x xmap zero) y ymap hy
      = gemvC (rows := .leaf I) (cols := .leaf K) alpha (some β) A amap x xmap y ymap hy zero :=
  congrArg (fun P => scatterOpt (shape := .leaf I) (some β) P y ymap hy)
    (Lemmas.gemvNewMat_eq alpha A amap x xmap zero)

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **`gemvRowsM` is `Ops.gemvRowsC`**: the same rows of `A x`, in every model, for shapes of any rank. -/
theorem Lemmas.gemvRowsM_eq {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRowsM A amap x xmap zero = gemvRowsC A amap x xmap zero := by
  unfold gemvRowsM
  split
  · exact Lemmas.gemvRowsMat_eq A _ x _ _
  · rfl

/-- **`gemvNewM` is `Ops.gemvNewC`**: the same fresh product `alpha * A x`, in every model. -/
theorem Lemmas.gemvNewM_eq {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvNewM alpha A amap x xmap zero = gemvNewC alpha A amap x xmap zero := by
  unfold gemvNewM
  split
  · exact Lemmas.gemvNewMat_eq alpha A _ x _ _
  · rfl

/-- **`gemvM` is `Ops.gemvC`**: the same `y := alpha A x + beta y`, in every model. -/
theorem Lemmas.gemvM_eq {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) :
    gemvM alpha beta A amap x xmap y ymap hy zero = gemvC alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvM
  split
  · cases beta with
    | none => exact Lemmas.gemvSetMat_eq alpha A _ x _ y _ _ _
    | some β => exact Lemmas.gemvAddMat_eq alpha β A _ x _ y _ _ _
  · rfl

end Ops

end NumLean.KernelLang
