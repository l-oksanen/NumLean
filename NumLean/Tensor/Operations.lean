/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Notation
public import NumLean.Interface.MapExpr
public import NumLean.Interface.TensorKernel
public import NumLean.Interface.ComplexTensorKernel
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
* element-wise maps and map-reductions, compiled to one kernel: `map`, `zipWith`, `mapMax`,
  `mapSum`, and for complex scalars `cmap`, `czipWith`, `cmapMax`, `cmapSum`;
* the max and min reductions `maxEntry`, `minEntry`;
* real embedding, real and imaginary parts: `ofReal`, `re`, `im`;
* 1-D linear interpolation `linearInterp`, and `sumExp`, `logSumExp`, `softmax` (shifted by the
  maximum) with their naive versions;
* the instance `CopyInto (Tensor X I)`.

Gathers, scatters and bucketing are in `Tensor/Indirect.lean`, the products in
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

/-! ## Element-wise maps and map-reductions

`x.map f` applies the scalar function `f` to every entry of a tensor of scalars, and
`x.zipWith f y` combines two tensors entry by entry. They replace `Tensor.ofFn fun i => f x[i]`:
the function runs as one loop over the storage (and, on a device storage, as one kernel) instead of
an index computation per entry. `x.mapMax f` and `x.mapSum f` are the maximum and the sum of `f`
over the entries, computed in one pass without building the mapped tensor; their laws
`mapMax_eq_foldl` and `mapSum_eq_foldl` (`Tensor/OperationsLemmas.lean`) are the `Fin.foldl` loops of
`Tensor.maxEntry` and of a left-to-right sum from `0`.

The complex counterparts, for tensors of a complex scalar `K` over its real scalar `R`
(`[RCOps R K]`), are `x.cmap f` and `x.czipWith f y` (complex-to-complex), and `x.cmapMax f` and
`x.cmapSum f`, which take a **real-valued** `f : K → R` and give a real result: the maximum
modulus of a complex tensor is `x.cmapMax fun z => RCOps.cabs z`, its squared Frobenius norm
`x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z`. The names take the `c`
prefix of `RCOps.cexp`/`cabs`: the real maps are bound to `ROps K` and `MapExpr`, and one name
cannot serve both without changing the real API.

The kernel expression `k`, its parameters (`params`, or `rparams` and `cparams`) and the proof `hk`
that `k` computes `f` are implicit and default arguments: the `compile_map` tactic
(`NumLean.Interface.MapExpr`) finds them from the lambda, so `x.map fun v => 2 * ROps.sin v + ROps.exp v`
needs nothing else. This module imports `NumLean.Interface.MapExpr` publicly, which provides the rules (see
`Interface/MapExpr.lean`). A host storage runs `f` and ignores the kernel expression; the laws mention `f` only
(`LawfulTensorKernelOps`, `LawfulComplexTensorKernelOps`).

`x.mapMax fun v => v` is `Tensor.maxEntry x` (`Tensor/Operations.lean`, which also says why there is no
min kernel: `minEntry` is the max kernel on negated entries). `softmax` (`Tensor/Operations.lean`)
is one max, two maps and one sum, with `exp` run once per entry. The laws are in
`Tensor/OperationsLemmas.lean`; they mention `f` only, never the kernel: the proofs reason about `f` as a
function, and `compile_map` only has to make the kernel agree with it (`IsMap₁ k params f`). -/

section Map

section Real

variable {K Ks I : Type} {nI : Nat} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [IndexType I nI] [TensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller, and the compiled code `c` of the
kernel by `map_code` (at `Float32`, `Float64` inside a declaration, the kernel of the tree is compiled there and
registered: `Kernel/Host/MapCode.lean`; elsewhere there is none and the instance of `TensorKernelOps` runs it). Use it
instead of `Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in place when `x` is not shared. -/
@[inline] def map (f : K → K) (x : Tensor K I) {nparam : Nat} {k : MapExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsMap₁ k params f := by compile_map) (c : MapCode₁ Ks k := by map_code) :
    Tensor K I :=
  (TensorKernelOps.tensorMapCode (Ks := Ks) c f params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI)) (Layout.Lemmas.injective_id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, `params` and the proof `hk` are filled by
`compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller, and the compiled code `c` by
`map_code` (as for `map`). Use it instead of `Tensor.ofFn fun i => f x[i] y[i]`. The result is written into the
storage of `x` (in place when `x` is not shared). -/
@[inline] def zipWith (f : K → K → K) (x y : Tensor K I) {nparam : Nat} {k : MapExpr K 2 nparam}
    {params : Fin nparam → K} (hk : IsMap₂ k params f := by compile_map) (c : MapCode₂ Ks k := by map_code) :
    Tensor K I :=
  (TensorKernelOps.tensorZipCode (Ks := Ks) c f params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI)) (Layout.Lemmas.injective_id h(nI)) (y.reindex (J := Fin nI) rfl)
    (Layout.id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- The maximum of `f x[i]` over the entries of a nonempty `x`: the left fold
`ROps.max (… (ROps.max (f x[0]) (f x[1])) …) (f x[n])`, in the same order as `Tensor.maxEntry`.
The maximum is `NaN`-propagating like `ROps.max`. The kernel `k`, `params` and the proof `hk` are
filled by `compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller. Use it
instead of `(x.map f).maxEntry`: no mapped tensor is built. -/
@[inline] def mapMax (f : K → K) {n : Nat} (x : K^[n + 1]) {nparam : Nat}
    {k : MapExpr K 1 nparam} {params : Fin nparam → K}
    (hk : IsMap₁ k params f := by compile_map) : K :=
  TensorKernelOps.tensorMapMax (Ks := Ks) f k params hk x (Layout.id h(n + 1))

/-- The sum of `f x[i]` over the entries of `x`, as a left fold from `0` in the order of
`IndexType.fromFin`. The kernel `k`, `params` and the proof `hk` are filled by `compile_map`,
which needs `NumLean.Interface.MapExpr` imported by the caller. No mapped tensor is built. -/
@[inline] def mapSum (f : K → K) (x : Tensor K I) {nparam : Nat} {k : MapExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsMap₁ k params f := by compile_map) : K :=
  TensorKernelOps.tensorMapSum (Ks := Ks) f k params hk (x.reindex (J := Fin nI) rfl)
    (Layout.id h(nI))

end Real

section Complex

variable {R K Ks I : Type} {nI : Nat} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [IndexType I nI] [ComplexTensorKernelOps Ks K]

/-- `f` applied to every entry of `x`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller, and the compiled code `c` by
`map_code` (at `Complex32`, `Complex64` inside a declaration the kernel of the tree is compiled there:
`Kernel/Host/MapCode.lean`). Use it instead of `Tensor.ofFn fun i => f x[i]`. The storage of `x` is updated in
place when `x` is not shared. -/
@[inline] def cmap (f : K → K) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : ComplexMapExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsComplexMap₁ k rparams cparams f := by compile_map) (c : CMapCode₁ Ks k := by map_code) : Tensor K I :=
  (ComplexTensorKernelOps.tensorMapCode (Ks := Ks) c f rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI)) (Layout.Lemmas.injective_id h(nI))).reindex
    (I := Fin nI) (J := I) rfl

/-- `f x[i] y[i]` for every entry `i`. The kernel `k`, its parameters and the proof `hk` are filled
by `compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller, and the compiled code `c` by
`map_code` (as for `cmap`). Use it instead of `Tensor.ofFn fun i => f x[i] y[i]`. The result is written into the
storage of `x` (in place when `x` is not shared). -/
@[inline] def czipWith (f : K → K → K) (x y : Tensor K I) {nrparam ncparam : Nat}
    {k : ComplexMapExpr R K 2 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsComplexMap₂ k rparams cparams f := by compile_map) (c : CMapCode₂ Ks k := by map_code) : Tensor K I :=
  (ComplexTensorKernelOps.tensorZipCode (Ks := Ks) c f rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI)) (Layout.Lemmas.injective_id h(nI))
    (y.reindex (J := Fin nI) rfl) (Layout.id h(nI))).reindex (I := Fin nI) (J := I) rfl

/-- The maximum of the real values `f x[i]` over the entries of a nonempty `x`: the left fold
`ROps.max (… (ROps.max (f x[0]) (f x[1])) …) (f x[n])` of the real scalar. The maximum is
`NaN`-propagating like `ROps.max`. With `f = RCOps.cabs` it is the maximum modulus. The kernel `k`,
its parameters and the proof `hk` are filled by `compile_map`, which needs
`NumLean.Interface.MapExpr` imported by the caller. No mapped tensor is built. -/
@[inline] def cmapMax (f : K → R) {n : Nat} (x : K^[n + 1]) {nrparam ncparam : Nat}
    {k : RealMapExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealMap₁ k rparams cparams f := by compile_map) : R :=
  ComplexTensorKernelOps.tensorMapMax (Ks := Ks) f k rparams cparams hk x (Layout.id h(n + 1))

/-- The sum, in the real scalar, of the real values `f x[i]` over the entries of `x`, as a left fold
from `0` in the order of `IndexType.fromFin`. The kernel `k`, its parameters and the proof `hk` are
filled by `compile_map`, which needs `NumLean.Interface.MapExpr` imported by the caller. No
mapped tensor is built. -/
@[inline] def cmapSum (f : K → R) (x : Tensor K I) {nrparam ncparam : Nat}
    {k : RealMapExpr R K 1 nrparam ncparam} {rparams : Fin nrparam → R}
    {cparams : Fin ncparam → K}
    (hk : IsRealMap₁ k rparams cparams f := by compile_map) : R :=
  ComplexTensorKernelOps.tensorMapSum (Ks := Ks) f k rparams cparams hk
    (x.reindex (J := Fin nI) rfl) (Layout.id h(nI))

end Complex

end Map

/-! ## The max and min reductions of a nonempty vector

`Tensor.maxEntry x` is the maximum of the entries of `x : K^[n + 1]` under `ROps.max`:
`x.mapMax fun v => v` (`Tensor.mapMax`, `NumLean.Tensor.Operations`), one kernel on a device storage
and a loop without allocation on a host storage. Like `ROps.max` it propagates `NaN`, and it folds
from the first entry in the order of `maxEntry_eq_foldl`. For finite entries
(`LawfulRoundingROps`, whose `max` is exact) the result is finite, an upper bound of all entries
and attained (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`, in
`NumLean/Rounding/TensorLemmas.lean`). It is the `vmax` of the max-shifted `logsumexp`/`softmax`
of `NumLean/Tensor/Operations.lean`. `mapMax_eq_maxEntry_map` turns `x.mapMax f` into
`(x.map f).maxEntry`, so these bounds apply to `mapMax` too.

`Tensor.minEntry x` is the minimum, with the laws of `maxEntry`. `TensorKernelOps` has no min
reduction, so it is the max kernel on negated entries, `-(x.mapMax fun v => -v)`: still one kernel
on a device storage and a loop without allocation on a host storage. At floats
`-ROps.max (-a) (-b)` is bit for bit `ROps.min a b` (signed zeros and `NaN` included), so
`minEntry_eq_foldl` is the fold of `ROps.min` over the entries from the first one; the exact-model
law needs `LawfulROps`. The finite-entry laws are `isFinite_minEntry`, `toReal_minEntry_le_toReal`
and `exists_toReal_minEntry_eq`, also in `NumLean/Rounding/TensorLemmas.lean`. -/

section MaxEntry

section Def

variable {K Ks : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorKernelOps Ks K]

/-- The maximum of the entries of a nonempty vector tensor: `x.mapMax fun v => v`, one kernel on a
device storage and a loop without allocation on a host storage, `NaN`-propagating like `ROps.max`,
folding from the first entry in the order of `maxEntry_eq_foldl`. -/
@[inline] def maxEntry {n : ℕ} (x : K^[n + 1]) : K :=
  x.mapMax fun v => v

/-- The minimum of the entries of a nonempty vector tensor: the negated maximum of the negated
entries, `-(x.mapMax fun v => -v)`. `TensorKernelOps` has no min reduction, so this reuses the
max kernel: one kernel on a device storage and a loop without allocation on a host storage. At
floats it is bit for bit the fold of `ROps.min` (see `minEntry_eq_foldl` for the exact model and
`minEntry_eq_neg_foldl` for the fold of the definition). -/
@[inline] def minEntry {n : ℕ} (x : K^[n + 1]) : K :=
  -(x.mapMax fun v => -v)

end Def

end MaxEntry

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

/-! ## `logsumexp` and `softmax`

`logsumexp` and `softmax` on `R^[n]`. The sum of exponentials is the left-to-right loop `Fin.foldl` from `0`, as in the
reference kernels. The operations are in namespace `NumLean.Tensor` (`x.softmax`, `x.sumExp`).

Plain (unshifted) versions: `logSumExpNaive x = log (Σ exp xᵢ)` and
`softmaxNaive x i = exp xᵢ / Σ exp xⱼ`. Overflow of `exp` makes the result non-finite.

Max-shifted versions, on `R^[n+1]`: `m = x.maxEntry` (exact), `dᵢ = fl(xᵢ - m) ≤ 0`,
`eᵢ = fl(exp dᵢ)`, `s = Σ eᵢ` (`sumExpSub`), then `logSumExp x = fl(m + fl(log s))` and
`softmax x i = fl(eᵢ / s)`. They are the default `logSumExp` and `softmax`; the unshifted ones are
`logSumExpNaive` and `softmaxNaive`.

They are written on the element-wise API of `Tensor.map`: the shifted sum `sumExpSub` is one
`mapSum`, and `softmax` is `sumExpSub` followed by one `map` of `exp (xᵢ - m) / s`: two passes over
`x` after the maximum and no intermediate tensor, with `exp` computed twice per entry (the cheap
choice on a device, where memory traffic costs more than `exp`). The sum is still the
left-to-right loop `Fin.foldl` from `0` over the terms `exp (xᵢ - m)` (`sumExpSub_eq_foldl`), and
`softmax x i = exp (xᵢ - m) / sumExpSub x m` (`getElem_softmax`). The unshifted `sumExp`,
`logSumExpNaive` and `softmaxNaive` keep their loops. The shifted functions need
`[TensorKernelOps Rs R]`.

Exact values: at an exact scalar (`[LawfulROps R]`, `[LawfulTensorKernelOps Rs R]`)
`toReal_sumExpSub : toReal (x.sumExpSub m) = ∑ i, exp (xᵢ - toReal m)`,
`logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x)` and
`softmax_eq : toReal x.softmax[i] = Real.softmax (toRealVec x) i`. The shift `m = x.maxEntry`
cancels for every `m` (`Real.logSumExp_sub_const`, `Real.softmax_sub_const`).

The rounding-error bounds of all six functions at float scalars are in
`NumLean/Rounding/Algorithms.lean`. -/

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

variable [TensorKernelOps Rs R]

/-- The sum of the shifted exponentials `exp (xᵢ - m)`: one `mapSum`, a left-to-right loop from `0`
(`sumExpSub_eq_foldl`). -/
@[inline] def sumExpSub {n : ℕ} (x : R^[n + 1]) (m : R) : R :=
  x.mapSum fun v => ROps.exp (v - m)

/-- Max-shifted `logsumexp`: `m + log (Σ exp (xᵢ - m))` with `m = max xᵢ`. -/
def logSumExp {n : ℕ} (x : R^[n + 1]) : R :=
  let m := x.maxEntry
  m + ROps.log (sumExpSub x m)

/-- Max-shifted `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. Two passes after the
maximum: `s` is `sumExpSub x m` (one `mapSum`, nothing stored), and the result is one `map`
`exp (xᵢ - m) / s` (in place into `x` when `x` is not shared). So `exp` is computed twice per entry,
but `x` is read twice and written once, with no intermediate tensor: on a device, where `exp` is
much cheaper than memory traffic, this is the fast form. The two `exp (xᵢ - m)` are the same
rounded value, so the result is the one of storing the exponentials first, bit for bit. The
captured scalars are bound by `have`, so that they are kernel parameters. The value is that of
`getElem_softmax`. -/
def softmax {n : ℕ} (x : R^[n + 1]) : R^[n + 1] :=
  have m := x.maxEntry
  have s := x.sumExpSub m
  x.map fun v => ROps.exp (v - m) / s

end Def

end LogSumExp

end NumLean.Tensor
