module

public import NumLean.Sparse.CsrMatrix
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernelsSpec
public import NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch

/-!
# `CompressedLayout.Internal.blockScatter`: the dispatch of the block scatter kernel

`blockScatter L x` is the tensor whose block `j` adds the small products `(transpose v).matVecMul x[o]` over the
stored blocks of the rows `o` of `L` with column `j`, row by row, so in increasing stored position, from `0`. Its
meaning is the cold formula `blockScatterFormula` (`L.foldInner j 0 fun acc o v => acc + (transpose v).matVecMul
x[o]` at each `j`), and its code is the two-input form of the template of `Storage/Internal/IndexArray/Dispatch.lean`,
as `blockProduct` (`RowDispatch.lean`): `blockScatter` builds the load of `x[o]` and the block step
`blockScatterStep` and applies `withStorage` to the pointers, whose function is one call,
`blockScatterInner`, which takes the load, the step, the pointer store and its link; its `withStorage` on the
indices applies one call, `blockScatterArray`, at each of the 9 pairs of storages. `blockScatterArray` runs
the scatter kernel (`ScatterKernels.lean`) and falls back to the formula where it gives `none`; on the stores of
`L` its `some` result is the formula (`getElem_blockScatterKernel`), so each level is the formula and
`blockScatter_eq` holds.

The shape reaches the loops as for `blockProduct`: `blockScatter` is `@[inline]`, as is the tier-1
`CsrMatrix.blockVecMatMul` that calls it, so at a call with a literal shape the load and the step are built with
the literal and the inner dispatch and the kernel are specialised on them (erased proofs `hload`, `hstep` say
what they are). The formula is `@[nospecialize]`, as `blockProductFormula`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] [Zero R] [Add R] [Mul R] {m n nOuter nInner : Nat}

/-- The meaning of `blockScatter`: block `j` is `L.foldInner j 0 fun acc o v => acc + (transpose v).matVecMul
x[o]`. The cold branch of the size rules and the fall back of the kernel; `@[nospecialize]`, so that it stays
one call in the callers into which `blockScatter` is inlined. -/
@[nospecialize] def blockScatterFormula (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) : Tensor (SmallTensor R h(n)) (Fin nInner) :=
  Tensor.ofFn fun j =>
    L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o]

/-- Block `j` of `blockScatterFormula`. -/
theorem getElem_blockScatterFormula (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) (j : Fin nInner) :
    (blockScatterFormula L x)[j] =
      L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o] :=
  Tensor.Lemmas.getElem_ofFn _ _

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The block scatter kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by
`hlx`), with the load and the step built by the caller (`hload`, `hstep`: they are those of `x` and of the
values of `L`); the formula where the kernel gives `none`. -/
@[specialize] def blockScatterArray (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter))
    (load : BlockProductFit nOuter nInner L.pattern.nnz m n → (o : USize) → o.toNat < nOuter →
      SmallTensor R h(m))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n })
    (_hload : load = blockScatterLoad m n x.data x.size_data)
    (_hstep : step = blockScatterStep m n L.values.data L.values.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) : Tensor (SmallTensor R h(n)) (Fin nInner) :=
  match blockScatterKernel m n sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) load step with
  | some y => ⟨y.1, y.2⟩
  | none => blockScatterFormula L x

/-- On the stores of `L`, `blockScatterArray` is the formula. -/
theorem blockScatterArray_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter))
    (load : BlockProductFit nOuter nInner L.pattern.nnz m n → (o : USize) → o.toNat < nOuter →
      SmallTensor R h(m))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n })
    (hload : load = blockScatterLoad m n x.data x.size_data)
    (hstep : step = blockScatterStep m n L.values.data L.values.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    blockScatterArray L x load step hload hstep sp hp sx hx hlx = blockScatterFormula L x := by
  subst hload hstep
  unfold blockScatterArray
  split
  · rename_i y hy
    exact Tensor.Lemmas.ext fun j => by
      rw [getElem_blockScatterKernel L sp hp sx hx hlp hlx _ x hy j, getElem_blockScatterFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`) and with
the load and the step built by the caller: one `withStorage`, whose function is one call of
`blockScatterArray`. -/
@[specialize] def blockScatterInner (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter))
    (load : BlockProductFit nOuter nInner L.pattern.nnz m n → (o : USize) → o.toNat < nOuter →
      SmallTensor R h(m))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n })
    (hload : load = blockScatterLoad m n x.data x.size_data)
    (hstep : step = blockScatterStep m n L.values.data L.values.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    Tensor (SmallTensor R h(n)) (Fin nInner) :=
  withStorage L.pattern.indices (fun _ => blockScatterFormula L x)
    (fun sx hx _ hlx => blockScatterArray L x load step hload hstep sp hp sx hx hlx)
    (fun sx hx _ hlx => blockScatterArray_eq L x load step hload hstep sp hp sx hx hlp hlx)

theorem blockScatterInner_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter))
    (load : BlockProductFit nOuter nInner L.pattern.nnz m n → (o : USize) → o.toNat < nOuter →
      SmallTensor R h(m))
    (step : BlockProductFit nOuter nInner L.pattern.nnz m n → (k j : USize) → k.toNat < L.pattern.nnz →
      j.toNat < nInner → SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nInner * n →
      { y : Ks // ArrayType.size y = nInner * n })
    (hload : load = blockScatterLoad m n x.data x.size_data)
    (hstep : step = blockScatterStep m n L.values.data L.values.size_data)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    blockScatterInner L x load step hload hstep sp hp hlp = blockScatterFormula L x :=
  withStorage_eq _ _ _ _

/-- The tensor whose block `j` adds the small products `(transpose v).matVecMul x[o]` over the stored blocks
`v` with column `j` of every row `o` of `L`, in increasing stored position, from `0`: the load and the block
step built here, at the shape of the caller, then one match on the storage of the pointers, whose branch
runs the dispatch on the indices. The function passed to `withStorage` is one call. -/
@[inline] def blockScatter (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) : Tensor (SmallTensor R h(n)) (Fin nInner) :=
  let load := blockScatterLoad m n (nInner := nInner) (nnz := L.pattern.nnz) x.data x.size_data
  let step := blockScatterStep m n (nOuter := nOuter) (nInner := nInner) L.values.data L.values.size_data
  withStorage L.pattern.pointers (fun _ => blockScatterFormula L x)
    (fun sp hp _ hlp => blockScatterInner L x load step rfl rfl sp hp hlp)
    (fun sp hp _ hlp => blockScatterInner_eq L x load step rfl rfl sp hp hlp)

/-- `blockScatter` is its formula. -/
theorem blockScatter_eq (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) : blockScatter L x = blockScatterFormula L x := by
  simp only [blockScatter]
  exact withStorage_eq _ _ _ fun sp hp _ hlp => blockScatterInner_eq L x _ _ rfl rfl sp hp hlp

/-- Block `j` of `blockScatter`: the fold over the stored blocks with column `j`. -/
theorem getElem_blockScatter (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) (j : Fin nInner) :
    (blockScatter L x)[j] =
      L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o] := by
  rw [blockScatter_eq, getElem_blockScatterFormula]

end CompressedLayout.Internal

namespace CsrMatrix.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]
  {m n : Nat} [Zero R] [Add R] [Mul R]

/-- `x *ᵥ A` for a block matrix: the block scatter kernel on the layout (a segment is a row, `x[i]` its
block), `x` read as a `Tensor _ (Fin nI)` (no copy). `@[inline]`, so that the load and the block step are
built at the shape of the caller. -/
@[inline] def blockVecMatMul (x : Tensor (SmallTensor R h(m)) I) (A : CsrMatrix (SmallTensor R h(m, n)) I J) :
    Tensor (SmallTensor R h(n)) J :=
  (CompressedLayout.Internal.blockScatter A.layout (x.reindex (J := Fin nI) rfl)).reindex rfl

/-- Block `j` of `x *ᵥ A`: the fold over the blocks of the column `j`. -/
theorem getElem_blockVecMatMul (x : Tensor (SmallTensor R h(m)) I)
    (A : CsrMatrix (SmallTensor R h(m, n)) I J) (j : J) :
    (blockVecMatMul x A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v =>
      acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)] := by
  rw [blockVecMatMul, Tensor.Lemmas.getElem_reindex_of_fin, CompressedLayout.Internal.getElem_blockScatter]
  simp only [Tensor.Lemmas.getElem_reindex_to_fin]

end CsrMatrix.Internal

end NumLean
