module

public import NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch
public import NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernelsSpec

/-!
# `CompressedLayout.Internal.scatterProduct`: the dispatch of the scatter kernel

`scatterProduct L x` is the tensor whose entry `n` adds `v * x[o]` over the stored entries with inner index `n`,
segment by segment, so in increasing stored position, from `0`. Its meaning is the cold formula
`scatterProductFormula` (`L.foldInner n 0 fun acc o v => acc + v * x[o]` at each `n`), and its code is the
two-input form of the template of `Storage/Internal/IndexArray/WithStorage.lean`, as `segmentProduct`
(`RowDispatch.lean`): the outer `withStorage` on the pointers applies one call, `scatterProductInner`; its
`withStorage` on the indices applies one call, `scatterProductArray`, at each of the 9 pairs of storages.
`scatterProductArray` runs the scatter kernel (`ScatterKernels.lean`) and falls back to the formula where it
gives `none`; on the stores of `L` its `some` result is the formula (`getElem_scatterProductKernel`), so each
level is the formula and `scatterProduct_eq` holds.

The run-time bodies `CscMatrix.matVecMulImpl` and `CsrMatrix.vecMatMulImpl` of the products read the dense
vector as a `Tensor R (Fin n)` (`Tensor.reindex`, no copy) and call `scatterProduct` on the layout; by
`getElem_scatterProduct` they are the folds that the tier-1 definitions are (`@[csimp]`).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {nOuter nInner : Nat}

/-- The meaning of `scatterProduct`: entry `n` is `L.foldInner n 0 fun acc o v => acc + v * x[o]`. Built from
`ArrayType.ofFn` directly, so that its cold copy has no closure of a tensor structure. The cold branch of the
size rules and the fallback of the kernel. -/
@[noinline] def scatterProductFormula (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nOuter)) : Tensor R (Fin nInner) :=
  ⟨ArrayType.ofFn nInner fun n => L.foldInner n 0 fun acc o v => acc + v * x[o],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `n` of `scatterProductFormula`. -/
theorem getElem_scatterProductFormula (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nOuter)) (n : Fin nInner) :
    (scatterProductFormula L x)[n] = L.foldInner n 0 fun acc o v => acc + v * x[o] := by
  rw [Tensor.Lemmas.getElem_eq_get_data _ n (by rw [(scatterProductFormula L x).size_data, Nat.mul_one]; exact n.2)]
  simp only [scatterProductFormula, ArrayType.get_ofFn]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The scatter kernel on the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlx`);
the formula where the kernel gives `none`. -/
@[specialize] def scatterProductArray (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nOuter)) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    Tensor R (Fin nInner) :=
  match scatterProductKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx L.pattern.bounded) L.values x with
  | some y => y
  | none => scatterProductFormula L x

/-- On the stores of `L`, `scatterProductArray` is the formula. -/
theorem scatterProductArray_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nOuter))
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices) :
    scatterProductArray L x sp hp sx hx hlx = scatterProductFormula L x := by
  unfold scatterProductArray
  split
  · rename_i y hy
    exact Tensor.Lemmas.ext fun n => by
      rw [getElem_scatterProductKernel L sp hp sx hx hlp hlx _ x hy n,
        getElem_scatterProductFormula]
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`withStorage`, whose function is one call of `scatterProductArray`. -/
@[specialize] def scatterProductInner (L : CompressedLayout R nOuter nInner)
    (x : Tensor R (Fin nOuter)) (sp : Store ι) (hp : size sp = nOuter + 1)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) : Tensor R (Fin nInner) :=
  withStorage L.pattern.indices (fun _ => scatterProductFormula L x)
    (fun sx hx _ hlx => scatterProductArray L x sp hp sx hx hlx)
    (fun sx hx _ hlx => scatterProductArray_eq L x sp hp sx hx hlp hlx)

theorem scatterProductInner_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nOuter))
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) :
    scatterProductInner L x sp hp hlp = scatterProductFormula L x :=
  withStorage_eq _ _ _ _

/-- The tensor whose entry `n` adds `v * x[o]` over the stored entries with inner index `n`, in increasing
stored position, from `0`: one match on the storage of the pointers, whose branch runs the dispatch on the
indices. The function passed to `withStorage` is one call. -/
@[inline] def scatterProduct (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nOuter)) :
    Tensor R (Fin nInner) :=
  withStorage L.pattern.pointers (fun _ => scatterProductFormula L x)
    (fun sp hp _ hlp => scatterProductInner L x sp hp hlp)
    (fun sp hp _ hlp => scatterProductInner_eq L x sp hp hlp)

/-- `scatterProduct` is its formula. -/
theorem scatterProduct_eq (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nOuter)) :
    scatterProduct L x = scatterProductFormula L x :=
  withStorage_eq _ _ _ _

/-- Entry `n` of `scatterProduct`: the fold over the stored entries with inner index `n`. -/
theorem getElem_scatterProduct (L : CompressedLayout R nOuter nInner) (x : Tensor R (Fin nOuter))
    (n : Fin nInner) :
    (scatterProduct L x)[n] = L.foldInner n 0 fun acc o v => acc + v * x[o] := by
  rw [scatterProduct_eq, getElem_scatterProductFormula]

end CompressedLayout.Internal

end NumLean
