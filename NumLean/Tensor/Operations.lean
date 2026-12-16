/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Notation
public import NumLean.Scalar.ROps
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Scalar.Model
public import NumLean.Tensor.HasFlatRepr
public import NumLean.Tensor.View
public import NumLean.Storage.CopyInto

/-!
# Operations on tensors

The functions on `Tensor` beyond access and construction (`Tensor/Basic.lean`):

* tensors of tensors: `curry`, `uncurry` (no copy);
* growing along the leading axis: `push`, `append`, `appendRows`;
* `transpose` of a matrix, and `transposeBlocks` of a matrix whose entries have a flat representation (the blocks
  of `nX` components moved whole);
* real embedding, real and imaginary parts: `ofReal`, `re`, `im`;
* 1-D linear interpolation `linearInterp`, and `sumExp`, `logSumExpNaive`, `softmaxNaive` without a shift;
* the instance `CopyInto (Tensor X I)`.

The element-wise maps are above the kernel language (`Kernel/Map.lean`), and so are `maxEntry`, `minEntry`, `logSumExp` and
`softmax` (`Kernel/Softmax.lean`). Gathers, scatters and bucketing are in `Tensor/Indirect.lean`, the products in
`Tensor/LinAlg.lean`. The theorems about this file are in `Tensor/OperationsLemmas.lean`, in the
namespace `Tensor.Lemmas`.

The proof obligation kept here is `Lemmas.copySlice_id_eq`, which the law of the `CopyInto` instance rests on.
-/

@[expose] public section

namespace NumLean.Tensor

/-! ## Tensors of tensors

`curry` and `uncurry` view a product-index tensor `X^[I, J]` as a tensor of tensors
`Tensor (Tensor X J) I` and back, with no copy: both are the same row-major storage. -/

section Curry

variable {X : Type u} {I : Type v} {J : Type w}
    {Ks : Type} {K nX nI nJ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- View a product-index tensor as an outer tensor of inner tensors.

This is a zero-copy reinterpretation of the same row-major storage. -/
def curry [IndexType I nI] [IndexType J nJ]
    (x : X^[I, J]) : Tensor (Tensor X J) I :=
  { data := x.data, size_data := by rw [x.size_data, Lemmas.flatLength_eq_mul, Nat.mul_assoc] }

/-- View an outer tensor of inner tensors as one product-index tensor.

This is a zero-copy reinterpretation of the same row-major storage. -/
def uncurry [IndexType I nI] [IndexType J nJ]
    (x : Tensor (Tensor X J) I) : X^[I, J] :=
  { data := x.data, size_data := by rw [x.size_data, Lemmas.flatLength_eq_mul, Nat.mul_assoc] }

end Curry

/-! ## Growing a tensor along its leading axis

`Tensor.push` adds one element to a vector, `Tensor.append` concatenates two vectors and
`Tensor.appendRows` concatenates two tensors indexed by `Fin m × J` and `Fin n × J` (the indices
are row-major, so this is concatenation along the leading axis). All three go through the
storage's own `HasFlatRepr.push` and `ArrayType.append`: nothing is copied beyond the growth of
the storage.

The `getElem` lemmas say that the old elements keep their indices (`Fin.castSucc`,
`Fin.castAdd`) and the new ones are at `Fin.last`, `Fin.natAdd`. -/

section Append

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Add one element at the end of a vector. -/
@[inline]
def push {n : Nat} (xs : X^[n]) (x : X) : X^[n + 1] :=
  ⟨HasFlatRepr.push xs.data x, by
    rw [HasFlatRepr.size_push, xs.size_data, Nat.add_mul, Nat.one_mul]⟩

/-- Concatenate two vectors. -/
@[inline]
def append {m n : Nat} (xs : X^[m]) (ys : X^[n]) :
    X^[m + n] :=
  ⟨ArrayType.append xs.data ys.data, by
    rw [ArrayType.size_append, xs.size_data, ys.size_data, Nat.add_mul]⟩

/-- Concatenate two tensors along the leading axis. -/
@[inline]
def appendRows {m n nJ : Nat} {J : Type v'} [IndexType J nJ]
    (xs : X^[m, J]) (ys : X^[n, J]) :
    X^[m + n, J] :=
  ⟨ArrayType.append xs.data ys.data, by
    rw [ArrayType.size_append, xs.size_data, ys.size_data, Nat.add_mul, Nat.add_mul]⟩

end Append

/-! ## The transpose of a matrix

`Tensor.transpose A` of `A : R^[I, J]` is the tensor over `J × I` with entry `(j, i)` equal to
`A[i, j]` (`getElem_transpose`). It is a copy: one `View.extract` of the swap view of `A`, which at
run time is the `USize`-stride gather `ArrayType.layoutGatherImpl` by rows of the layout, not an
index computation per entry. A no-copy transpose would be a `View`, which has no `getElem`, so it
could not carry `getElem_transpose`. `getElem_transpose` follows from `View.getElem_extract`: entry
`(j, i)` of the swap view reads index `(i, j)`.

Products with a transposed operand need no copy: `Tensor.conjTransposeMatMul` and
`Tensor.matMulConjTranspose` read the transposed operand through its layout (`star` is the identity
at a real scalar), and the `View` products take the swap view directly.

The laws hold on every storage, floats included: the logical body of `View.extract` only moves
entries. -/

section Transpose

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type*} {nI : ℕ} [IndexType I nI] {J : Type*} {nJ : ℕ} [IndexType J nJ]

/-- The transpose of a matrix: entry `(j, i)` is `A[i, j]` (`getElem_transpose`).

It is a copy by one gather: `View.extract` of the swap view of `A` (reindexed to
`Fin nI × Fin nJ`, which does not touch the storage), a `USize`-stride gather by rows of the
layout. Products with a transposed operand need no copy: use `Tensor.conjTransposeMatMul` or
`Tensor.matMulConjTranspose`, or the swap view with the `View` products. -/
def transpose (A : R^[I, J]) : R^[J, I] :=
  ((A.reindex (J := Fin nI × Fin nJ) rfl).mkView (Layout.swap h(nJ) h(nI))
    (J := Fin nJ × Fin nI)).extract.reindex rfl

end Transpose

/-! ## The transpose of a matrix of blocks

`Tensor.transposeBlocks` is the transpose of a matrix whose entries have a flat representation
(`HasFlatRepr X Ks nX`), such as the small tensors of a block matrix: entry `(j, i)` is `A[i, j]`
(`getElem_transposeBlocks`), the blocks of `nX` components moved whole and not transposed inside. It is
one `Tensor.ofFn`, one pass that reads the block `(i, j)` and writes it at `(j, i)` into a fresh store,
with nothing filled first and no conversion to an `Array`. At a scalar entry it is `Tensor.transpose`
(`transposeBlocks_eq_transpose`), which keeps its gather. -/

section TransposeBlocks

universe u

variable {X : Type u} {Ks K : Type} {nX : ℕ} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {I : Type*} {J : Type*} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

/-- The transpose of a matrix of entries with a flat representation: entry `(j, i)` is `A[i, j]`
(`getElem_transposeBlocks`), each block of `nX` components moved whole. One `Tensor.ofFn`: a single
pass that copies the components of the block `(i, j)` to the block `(j, i)` of a fresh store.
`Tensor.transpose` is the scalar case (`transposeBlocks_eq_transpose`). -/
@[inline]
def transposeBlocks (A : X^[I, J]) : X^[J, I] :=
  Tensor.ofFn fun ji => A[ji.2, ji.1]

end TransposeBlocks

/-! ## Real embedding, real and imaginary parts

`Tensor.ofReal : Tensor R I → Tensor K I`, `Tensor.re` and `Tensor.im : Tensor K I → Tensor R I`
for a complex model `ComplexModelOps R K Ks`: the storage conversions `ofRealData`, `reData`,
`imData` of the model on the data of the tensor (one pass over the storage, no boxing, no fill), with
their laws at `getElem` level (`getElem_ofReal`, `getElem_re`, `getElem_im`).  -/

section RealImag

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
  {I : Type v} {nI : Nat} [IndexType I nI]

/-- The real embedding: element `i` is `make x[i] 0` (imaginary part zero). -/
@[inline] def ofReal (x : Tensor R I) : Tensor K I :=
  { data := ComplexModelOps.ofRealData K x.data
    size_data := (ComplexModelOps.size_ofRealData (K := K) x.data).trans x.size_data }

/-- The real parts: element `i` is `re z[i]`. -/
@[inline] def re (z : Tensor K I) : Tensor R I :=
  { data := ComplexModelOps.reData K z.data
    size_data := (ComplexModelOps.size_reData z.data).trans z.size_data }

/-- The imaginary parts: element `i` is `im z[i]`. -/
@[inline] def im (z : Tensor K I) : Tensor R I :=
  { data := ComplexModelOps.imData K z.data
    size_data := (ComplexModelOps.size_imData z.data).trans z.size_data }

end RealImag

/-! ## Copying into a destination

The instance `CopyInto (Tensor X I)`: `copyInto x dst` is the identity-layout `copySlice` of the flat
components of `x` into those of `dst`. Its law `copyInto x dst = x` rests on the proof obligation
`Lemmas.copySlice_id_eq` (the result does not depend on `dst`). -/

section CopyInto

open NumLean.Tensor.Lemmas

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorType Ks] [HasFlatRepr X Ks nX] [IndexType I nI]

/-- The identity-layout `copySlice` of `x` into `dst` is `x`, whatever `dst` holds: every index of
the flat view is in the range of `Layout.id`. -/
theorem Lemmas.copySlice_id_eq {n : Nat} (x dst : K^[n]) :
    TensorType.copySlice x (Layout.id h(n)) dst (Layout.id h(n))
      (FinHTupleMap.Lemmas.injective_id h(n)) = x := by
  apply Tensor.Lemmas.ext
  intro i
  have hmem : (i : ℕ) ∈ (Layout.id h(n)).rangeNat := ⟨⟨h(i.1), by simp⟩, by simp⟩
  have hinv : (↑((Layout.id h(n)).rangeNatInv i.1 hmem).val : ℕ) = i.1 := by
    simp
  rw [getElem_fin_eq_getElem_nat, TensorType.getElem_copySlice]
  simp only [hmem, ↓reduceDIte]
  rw [getElem_fin_eq_getElem_nat]
  simp [hinv]

instance instCopyInto : CopyInto (Tensor X I) where
  copyInto x dst :=
    ofFlat (TensorType.copySlice x.flat (Layout.id h(nI * nX)) dst.flat (Layout.id h(nI * nX))
      (Layout.Lemmas.injective_id _))
  copyInto_eq x dst := by
    refine Eq.trans (congrArg ofFlat (Lemmas.copySlice_id_eq x.flat dst.flat)) (Lemmas.ofFlat_flat x)

end CopyInto

/-! ## Linear interpolation

`Tensor.linearInterp f s` (`f.linearInterp s`) interpolates the nodes `f : R^[n+1]`, at unit
spacing `0, …, n`, at the grid coordinate `s`: with `k = cellIndex s n` (the clamped `⌊s⌋`, so
that every `s`, even `NaN` or `±∞`, indexes safely) and the fractional part `t = s - floor s`, it
returns `f[k] + t * (f[k'] - f[k])` with `k'` the next node. The real counterpart and its
Lipschitz bound are the toolkit of `NumLean/Mathlib/Analysis/LinearInterp.lean`.

The rounding error of `linearInterp` is bounded in `NumLean/Rounding/Algorithms.lean`. -/

section LinearInterp

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- Linear interpolation of the nodes `f 0, …, f n` (unit spacing) at the grid coordinate `s`:
`f[k] + t * (f[k'] - f[k])` with `k = cellIndex s n` and `t = s - floor s`. The cell index is
clamped to `[0, n]`, so every `s`, finite or not, is memory-safe. -/
@[inline] def linearInterp {n : ℕ} (f : R^[n + 1]) (s : R) : R :=
  let k := ROps.cellIndex s n
  let t := s - ROps.floor s
  f[k] + t * (f[Fin.clamp (k + 1) n] - f[k])

end Def

end LinearInterp

/-! ## `logsumexp` and `softmax` without a shift

They overflow for large entries. The versions shifted by the maximum, on the element-wise maps, are in
`Kernel/Softmax.lean`, the rounding-error bounds of all in `Rounding/Algorithms.lean`. -/

section LogSumExp

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

section Def

/-- The sum of the exponentials of the entries: a left-to-right loop from `0`. -/
@[inline] def sumExp {n : ℕ} (x : R^[n]) : R :=
  Fin.foldl n (fun s i => s + ROps.exp x[i]) 0

/-- `logsumexp`, unshifted: `log (Σ exp xᵢ)`. Overflows for large entries; see `logSumExp` for the
max-shifted version. -/
def logSumExpNaive {n : ℕ} (x : R^[n]) : R := ROps.log (sumExp x)

/-- `softmax`, unshifted: `exp xᵢ / Σ exp xⱼ`. -/
def softmaxNaive {n : ℕ} (x : R^[n]) : R^[n] :=
  let s := sumExp x
  Tensor.ofFn fun i => ROps.exp x[i] / s

end Def

end LogSumExp

end NumLean.Tensor
