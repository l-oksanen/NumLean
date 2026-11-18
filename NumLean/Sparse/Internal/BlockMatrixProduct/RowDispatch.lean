module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.KernelsSpec
public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch

/-!
# `CompressedLayout.Internal.blockProduct`: the dispatch of the block row kernel

`blockProduct L x` is the tensor whose block `o` adds the small products `v.matVecMul x[j]` over the stored
blocks of the segment `o` of `L`, in stored order, from `0`. Its meaning is the cold formula
`blockProductFormula` (`L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]` at each `o`), and its code is
the two-input form of the template of `Storage/Internal/IndexArray/Dispatch.lean`, as for the products with scalar
entries (`Internal/SparseMatrixProduct/RowDispatch.lean`):

* `blockProduct` builds the block step `blockStep m n L.values.data x.data` and applies `withStorage` to the
  pointers, whose function is one call, `blockProductInner`, which takes the step, the pointer store and its
  link; its `withStorage` on the indices applies one call, `blockProductArray`, at each of the 9 pairs of
  storages;
* `blockProductArray` runs the row kernel (`Kernels.lean`) with the step and falls back to the formula where
  it gives `none` (a size does not fit a `USize`). The bound of the indices comes from `L.pattern.bounded`
  through the link of the store. On the stores of `L` its `some` result is the formula
  (`getElem_blockProductKernel`), so each level is the formula and `blockProduct_eq` holds.

## The shape reaches the loops

The shape `(m, n)` is a `Nat`, which the specialiser does not specialise on, so the kernel and its loops take
the block step as an argument (`Kernels.lean`). `blockProduct` is `@[inline]`, as is the tier-1
`CsrMatrix.blockMatVecMul` that calls it: at a call with a literal shape the step is built with the literal,
the inner dispatch and the kernel are specialised on it (an erased proof `hstep` says that it is
`blockStep m n L.values.data x.data`), and the small tensors of the step fold to straight-line scalar code at a
covered shape. The formula is `@[nospecialize]`: it stays one call in the inlined caller, and is not
compiled again at each scalar (at a concrete scalar its generic shape would be the dispatch over every
covered shape, `ai/notes/sparse_merge_gaps.md`, "Code generation of `SmallTensor.matVecMul` at a concrete scalar").
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] [Zero R] [Add R] [Mul R] {m n nOuter nInner : Nat}

/-- The meaning of `blockProduct`: block `o` is `L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]`.
The cold branch of the size rules and the fall back of the kernel; `@[nospecialize]`, so that it stays one
call in the callers into which `blockProduct` is inlined. -/
@[nospecialize] def blockProductFormula (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) : Tensor (SmallTensor R h(m)) (Fin nOuter) :=
  Tensor.ofFn fun o => L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]

/-- Block `o` of `blockProductFormula`. -/
theorem getElem_blockProductFormula (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) (o : Fin nOuter) :
    (blockProductFormula L x)[o] = L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j] :=
  Tensor.getElem_ofFn _ _

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The block row kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by
`hlx`), with the block step `step` built by the caller (`hstep`: it is the step of the values of `L` and of
`x`); the formula where the kernel gives `none`. -/
@[specialize] def blockProductArray (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j o : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m })
    (_hstep : step = blockStep m n L.values.data x.data L.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) : Tensor (SmallTensor R h(m)) (Fin nOuter) :=
  match blockProductKernel m n sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) step with
  | some y => ⟨y.1, y.2⟩
  | none => blockProductFormula L x

/-- On the stores of `L`, `blockProductArray` is the formula. -/
theorem blockProductArray_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j o : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m })
    (hstep : step = blockStep m n L.values.data x.data L.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    blockProductArray L x step hstep sp hp sx hx hlx = blockProductFormula L x := by
  subst hstep
  unfold blockProductArray
  split
  · rename_i y hy
    exact Tensor.ext fun o => by
      rw [getElem_blockProductKernel L sp hp sx hx hlp hlx _ x hy o, getElem_blockProductFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`) and with
the step `step` built by the caller: one `withStorage`, whose function is one call of `blockProductArray`. -/
@[specialize] def blockProductInner (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j o : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m })
    (hstep : step = blockStep m n L.values.data x.data L.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    Tensor (SmallTensor R h(m)) (Fin nOuter) :=
  withStorage L.pattern.indices (fun _ => blockProductFormula L x)
    (fun sx hx _ hlx => blockProductArray L x step hstep sp hp sx hx hlx)
    (fun sx hx _ hlx => blockProductArray_eq L x step hstep sp hp sx hx hlp hlx)

theorem blockProductInner_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j o : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m })
    (hstep : step = blockStep m n L.values.data x.data L.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    blockProductInner L x step hstep sp hp hlp = blockProductFormula L x :=
  withStorage_eq _ _ _ _

/-- The tensor whose block `o` adds the small products `v.matVecMul x[j]` over the stored blocks of the
segment `o` of `L`, in stored order, from `0`: the block step built here, at the shape of the caller, then
one match on the storage of the pointers, whose branch runs the dispatch on the indices. The function passed
to `withStorage` is one call. -/
@[inline] def blockProduct (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) : Tensor (SmallTensor R h(m)) (Fin nOuter) :=
  let step := blockStep m n (nOuter := nOuter) L.values.data x.data L.values.size_data x.size_data
  withStorage L.pattern.pointers (fun _ => blockProductFormula L x)
    (fun sp hp _ hlp => blockProductInner L x step rfl sp hp hlp)
    (fun sp hp _ hlp => blockProductInner_eq L x step rfl sp hp hlp)

/-- `blockProduct` is its formula. -/
theorem blockProduct_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) : blockProduct L x = blockProductFormula L x := by
  simp only [blockProduct]
  exact withStorage_eq _ _ _ fun sp hp _ hlp => blockProductInner_eq L x _ rfl sp hp hlp

/-- Block `o` of `blockProduct`: the fold over the segment `o`. -/
theorem getElem_blockProduct (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) (o : Fin nOuter) :
    (blockProduct L x)[o] = L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j] := by
  rw [blockProduct_eq, getElem_blockProductFormula]

end CompressedLayout.Internal

namespace CsrMatrix.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]
  {m n : Nat} [Zero R] [Add R] [Mul R]

/-- `A *ᵥ x` for a block matrix: the block row kernel on the layout, `x` read as a
`Tensor _ (Fin nJ)` (no copy). `@[inline]`, so that the block step is built at the shape of the caller. -/
@[inline] def blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J) :
    Tensor (SmallTensor R h(m)) I :=
  (CompressedLayout.Internal.blockProduct A.layout (x.reindex (J := Fin nJ) rfl)).reindex rfl

/-- Block `i` of `A *ᵥ x`: the fold over the blocks of the row `i`. -/
theorem getElem_blockMatVecMul (A : CsrMatrix (SmallTensor R h(m, n)) I J) (x : Tensor (SmallTensor R h(n)) J)
    (i : I) :
    (blockMatVecMul A x)[i] =
      A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)] := by
  rw [blockMatVecMul, Tensor.getElem_reindex_of_fin, CompressedLayout.Internal.getElem_blockProduct]
  simp only [Tensor.getElem_reindex_to_fin]

end CsrMatrix.Internal

end NumLean
