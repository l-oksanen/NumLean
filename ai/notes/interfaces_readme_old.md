The naming convention is in `NumLean/README.md`; the rest of the former `NumLean/Interfaces/README.md` follows.

## Coordinates

A tensor `x : Tensor X I` has two coordinate systems, both plain `Equiv`s that need no algebra
(`NumLean/Tensor/Algebra/ToRn.lean`):

* **Entry coordinates** `Tensor.equivFun : Tensor X I ≃ (I → X)`, the entries `x[i]`, indexed by
  the tensor's own `I`. `IndexType I n` extends `Fintype I`, so Mathlib's `Matrix I J X`,
  `dotProduct` and `EuclideanSpace K I` apply directly. `Fin`-indexing is derived through
  `IndexType.equivFin` and has no lemma family of its own.
* **Storage coordinates** `Tensor.flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K)`, the flat
  scalars of the storage.

Everything else is derived from these two. After Phase 2 the instance arguments are (the arguments
common to every tensor, `HasDefaultFlatRepr`, `ArrayType`, `HasFlatRepr`, `IndexType`, are left out;
the before/after listing is in `ai/notes/tensor_equivalences_plan.md`):

  - `linearEquivFun`, `matrixEquiv`: `equivFun` as a `K`-linear equivalence; `matrixEquiv` curries
    it to `Matrix I J X`. Instance arguments: `CommRing K`, `Star K`, `TensorRingOps Ks K`,
    `LawfulTensorRingOps Ks K`; `AddCommMonoid X`, `Module K X`, `LawfulAdd`, `LawfulSMul`. File:
    `Tensor/Algebra/Equiv.lean`. Through `linearEquivFun`, `Tensor X I` is `Module.Finite`/`Module.Free` over `K`
    when `X` is (so `FiniteDimensional` over a field), with `finrank_eq` (`nI * finrank K X`) and the simp
    lemma `finrank_scalar` (`finrank K (Tensor K I) = nI`).
  - `toEuclidean`, `euclideanEquiv`: `toLp 2 ∘ equivFun`; the isometric linear equivalence
    `Tensor X I ≃ₗᵢ[K] EuclideanSpace X I`, with
    `norm_toEuclidean : ‖x.toEuclidean‖ = ‖x‖`. Instance arguments: none for `toEuclidean`;
    `RCLike K`, `NormedAddCommGroup X`, `InnerProductSpace K X`, `LawfulInner` and the tensor ops
    for `euclideanEquiv`. File: `Tensor/Algebra/Equiv.lean`.
  - `toRn`, `fromRn`: `toLp 2 ∘ (toReal ∘ ·) ∘ flatEquiv : EuclideanSpace ℝ (Fin (nI *
    nX))`, and its explicit inverse formula. Instance arguments: `ToReal K` (the inverse laws
    `toRn_fromRn`, `fromRn_toRn`: `ROps K`, `LawfulROps K`). File: `Tensor/Algebra/ToRn.lean`.
  - `toRnIsometryEquiv`: `toRn` as an `≃ᵢ`, with inverse `fromRn`. Instance arguments: `ROps K`,
    `ToReal K`, `LawfulROps K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K`. File:
    `Tensor/Algebra/Normed.lean`.
  - `toCn`: `toRn` through `RCOps.toComplex`, in `EuclideanSpace ℂ (Fin (nI * nX))`. Instance
    arguments: `RCOps R K`, `ToReal R`. File: `Tensor/Algebra/ToRn.lean`.
  - `toRealVec`, `toRealMatrix`: the entries `toReal x[i]`, `toReal A[i, j]` as `I → ℝ` and
    `Matrix I J ℝ`. Instance arguments: `ToReal R`. File: `Tensor/Algebra/ToRn.lean`.
  - `toComplexVec`, `toComplexMatrix`: the same through `RCOps.toComplex`, over `ℂ`. Instance
    arguments: `FieldOps R'`, `RCOps R' R`, `ToReal R'`. File: `Tensor/Algebra/ToRn.lean`.

The maps are related by bridges, each a short proof: `toRealVec_eq_toRn` and `toCn_apply_eq_toRn`
(the entry and storage images agree), `toRealVec_eq_linearEquivFun` and
`toRealMatrix_eq_matrixEquiv` (the real image is the Mathlib-side image of the entrywise `toReal`
tensor), and `toEuclidean_eq_toLp_linearEquivFun` (`toEuclidean` is `linearEquivFun` read in
`ℓ²`).

Which map to use for what:

* **Exact reference of a bound**: `‖x.toRn‖` (`‖x.toCn‖` over `ℂ`), as in
  `rnorm_error_le`. It sums over the flat scalars and needs only `ToReal`, so it states the value at
  floats.
* **BLAS references**: `toRealVec`/`toRealMatrix` (and the complex ones) with Mathlib's `*ᵥ`,
  `⬝ᵥ` and `*`, as in `matVecMul_error_le`. They are `I`-indexed, so the references are
  Mathlib's own `A.mulVec x`.
* **Mathlib linear algebra on the exact model**: `matrixEquiv`/`linearEquivFun` with
  `matrixEquiv_mulVec`, `matrixEquiv_vecMul` and `matrixEquiv_mul`, which turn `*ᵥ` of tensors
  into `Matrix.mulVec`, `Matrix.vecMul` and `*`. The Euclidean image of a product is
  `toEuclidean_eq_toLp_linearEquivFun` followed by `matrixEquiv_mulVec`/`_vecMul`.
* **`ℓ²` geometry**: `euclideanEquiv`, which is a linear isometry; the norm of a tensor is
  `√(∑ᵢ ‖x[i]‖²)` (`norm_toEuclidean`).
* **Metric transport** (e.g. `CompleteSpace`): `toRnIsometryEquiv`. It is an `≃ᵢ`, not a linear
  isometry, because `Tensor X I` is a `K`-module and not an `ℝ`-module.

The postulate guards of the bridges, the `matrixEquiv` product lemmas, `norm_toEuclidean` and the
inverse of `toRnIsometryEquiv` are in `Tests/Tensor/TensorEquivAxioms.lean`.

## Small static tensors (`SmallTensor`)

`SmallTensor R s` is the tensor of scalars `R` and a static shape `s` (`h(3)`, `h(3, 3)`, …) that is
small enough to live in registers: a vector of 3 `Float64`s is a heap object with three unboxed
fields, `x[i]` at a literal `i` is one field read, `⊞` is one constructor. It is for the `x`, `g`,
`J` of numerical kernels; the big arrays stay `Tensor` (`R^[n]`). The plan, the measured compiler
facts and the results are in the small-tensor v2 plan in `ai/notes/`; the code is
`NumLean/SmallTensor/` (tier-1 modules per topic, the exact laws in `*Lemmas.lean` files, the representations in `Internal/`, all imported by `NumLean.SmallTensor`), the tests
are `Tests/SmallTensor/*.lean`.

### Design

* **`SmallTensor` is a plain `def`**, not `abbrev` or `@[reducible]`
  (`NumLean/SmallTensor/Basic.lean`):
  `def SmallTensor (R) {Rs} [SmallTensorOps R Rs] (s : Shape r) := Rs s`. Instance search must stop at
  `SmallTensor R s`. With an `abbrev`, the key of every instance would unfold to the family `Rs s`, a stuck
  application at a symbolic shape, and the instances declared on `SmallTensor R s` would not be found.
* **`SmallTensorOps R Rs` is the minimal class** (`Basic.lean`): `get`, `ofFn`, `const` and the storage
  laws `get_ofFn`, `ofFn_get`, `get_const` (default proofs `by intros; rfl`, as for the other `XOps`
  classes: they hold for floats). Nothing else is a field. `const` is a field because the
  generated `ofFn` applies the component function under an `inline` marker, which the compiler
  rejects once the function is a constant: `ofFn fun _ => c` does not compile at a covered shape,
  `const c` does. The wrappers `SmallTensor.get`, `SmallTensor.ofFn`, `SmallTensor.const` are the API (their
  signatures mention `SmallTensor R s`, which determines `R` although `Rs` is an `outParam`).
* **Instances**, all declared on `SmallTensor R s` and derived from `SmallTensorOps`, so they are found at a
  variable shape: `Zero` (`const 0`), `Add`, `Sub`, `Neg`, `SMul R` (`Ops.lean`); `GetElem` by
  `FinHTuple s`, and at ranks 1 and 2 by `Fin n`, `Nat` (with `i < n`), `Fin m × Fin n`,
  `Nat × Nat` (`GetElemLemmas.lean`). `x.get i` and `Fin` indices rewrite to `x[i]` with `Nat` indices (`get_eq_getElem`,
  `getElem_ix1/ix2`, `getElem_fin`, `getElem_fin₂`, as `Fin.getElem_fin` in core); `HasFlatRepr (SmallTensor R s) Ks s.numel` for every
  `ArrayType Ks R` and `HasDefaultFlatRepr` (`Internal/HasFlatRepr.lean`), so `Tensor (SmallTensor R s) I` is a
  packed buffer of `nI * s.numel` scalars; `Inner R (SmallTensor R h(n))` and
  `RNorm (SmallTensor R h(n)) R` (`LinAlg.lean`); `AddCommGroup` and `Module R` under the
  corresponding algebra of `R` (`Module.lean`).
* **Generic code** needs only `{Rs} [SmallTensorOps R Rs]` and the scalar classes it uses
  (`[Add R] [Mul R] [Zero R]`, `ROps R` for the norm). No operation is a field of the class.
* **Operations, written once** from `get`/`ofFn`, `@[inline]`, for every dimension:
  `set` (`Ops.lean`); `dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace`, `ddot`
  (`LinAlg.lean`); `det` and `inv` of `SmallTensor R h(n, n)` (`Det.lean`). The reductions go through
  `unrolledSum`/`unrolledAltSum` (`Internal/Sum.lean`), left-associated, unrolled up to the longest covered
  vector and a `Fin.foldl` loop above; they need `Add`/`Zero` (`Sub`) only, so they apply at
  `Float64`. `det` is the first-row cofactor expansion; since the compiler does not unroll a
  recursion at a `Nat` literal, `det` is dispatched on the literal `n` through `detUnrolled`
  (`n ≤ 4` straight-line, `detFn n` above), and `inv` is the adjugate times `1 / det A`.
  Also written once: `perm` (the permanent, `Perm.lean`, the same recursion as `det` with every sign
  `+`, needs no `Sub`); `cross` of `n` vectors in dimension `n + 1` and the binary `cross₃`
  (`Cross.lean`, cofactors by `detUnrolled`, no `neg` for `n ≥ 2`); elementwise `min`, `max`,
  `abs` (`Elementwise.lean`, through `ROps`, so they do not apply at `ℚ`); `map f` between two
  families and `toReal`, the image in `SmallTensor ℝ s` (`Map.lean`).
* **The `⊞` builder** at an expected type `SmallTensor R s` builds a `SmallTensor` (`ofFn1` at rank 1,
  `ofFn2` at `h(m, n)`, `ofFn` otherwise), applying the body under `inline`; `⊞ _ => c` is
  `const c` (`Notation.lean`). Without an expected type it still builds a `Tensor`.
* **Interop** (`Convert.lean`): `SmallTensor.toTensor`/`ofTensor` rebuild the value (inverse to each
  other); `SmallTensor.ofTensors`/`toTensors` turn `(Float64^[3])^[n]` into `Tensor (SmallTensor Float64 h(3))
  (Fin n)` and back **without copying**: the two share `.data` (`data_ofTensors`, `rfl`), and
  `getElem_ofTensors` says the elements agree, for every scalar. `Tests/SmallTensor/Convert.lean` checks
  the sharing with `ptrAddrUnsafe`, and the FMM benchmark asserts it.

### Instances (the families)

* **`NumLean.SmallTensor.Float64` and `NumLean.SmallTensor.Float32`** (`Internal/Scalars/Float64.lean`, `Internal/Scalars/Float32.lean`) are
  the generated families of the scalar `Float64`/`Float32` with `Buffer` as the fallback storage.
  The covered shapes (`SmallTensor.Generate.coveredShapes`) are rank 1 with `1 ≤ n ≤ 16` and rank 2
  with `1 ≤ m, n ≤ 4`: 32 structures `T…` (`T3` for `h(3)` with fields `x0 x1 x2`, `T2x3` for
  `h(2, 3)` with fields `a00 … a12`) with one unboxed scalar field per component. The family
  `Rep` maps a shape to its structure, and every other shape to the packed fallback
  `SmallTensor.Packed (Buffer Float64) s.numel` (`Internal/Packed.lean`: a buffer with the size in the type, no
  special kernels). `instSmallTensorOps` dispatches `get`, `ofFn`, `const` on the shape, with the
  dispatched laws.
* **`ℝ`** (`Internal/Scalars/Real.lean`): `SmallTensorOps ℝ (fun s => FinHTuple s → ℝ)`, the specification model; every
  law is `rfl`. It is not computable, and not a storage.
* **There is no generic instance for every scalar**: `Rs` is an `outParam` of `R`, so the family is
  a function of the scalar and each scalar has its own instance.
* **`SmallTensor.packedOps Ks`** (`Internal/Packed.lean`) is the one definition of `SmallTensorOps R (fun s =>
  SmallTensor.Packed Ks s.numel)` for any storage `[ArrayType Ks R]`. It is a `def`, not an instance:
  a scalar picks its storage by declaring an instance that unfolds it.
* **`ℚ`** (`instSmallTensorOpsRat`, `Internal/Scalars/Rat.lean`): `packedOps (Array ℚ)`, since `ℚ` has no `ByteRepr`.
  Exact reference arithmetic for tests and cold paths (`### Exact scalars`).
* **`AdaptiveFloat F`** (`instSmallTensorOpsAdaptiveFloat`, `NumLean/SmallTensor/Internal/Scalars/AdaptiveFloat.lean`):
  `packedOps (Array (AdaptiveFloat F))`; an entry is a packed expansion of variable size, so the
  entries cannot share one flat buffer of `F`.
* **The compiled code at a covered shape** (`Tests/SmallTensor/Exit.lean`, `Tests/SmallTensor/Family.lean`,
  `Tests/SmallTensor/LinAlgExit.lean`; tables in the plan note, `## Phase 1 results` and
  `## Phase 2 results`): `x[k]` at a literal `k` is exactly one `sproj`; `ofFn`, `⊞`, `0`, `const`
  are one `ctor_` with no `_lam_`; `matVecMul` at `h(3, 3)` is 9 `mul` and 6 `add` with one
  constructor, `matMul` 27 and 18, `det` at `h(3, 3)` 9 `mul` and 5 `add`/`sub` with no
  constructor, `inv` at `h(3, 3)` one constructor and one `div`; no closure, `Nat` arithmetic or
  loop. `@[unbox]` has no effect (the compiler does not unbox multi-field structures), which is why
  the representation is a generated structure with scalar fields.

### The laws split

The `XOps`/`LawfulXOps` convention of this README has no class split here:

* **The componentwise laws hold for every scalar, floats included**, and are theorems from
  `SmallTensorOps.get_ofFn`: `getElem_ofFn*`, `getElem_const*` (`GetElemLemmas.lean`), `getElem_zero`,
  `getElem_add`, `getElem_sub`, `getElem_neg`, `getElem_smul` (and their `_nat`/`_nat₂` forms),
  `getElem_set*` (`Ops.lean`), `getElem_ofFn1`, `getElem_ofFn2` (`Notation.lean`), `getElem_outer`, `getElem_transpose`,
  `getElem_matVecMul`, `getElem_matMul` (`LinAlg.lean`). `x[i]` with `i : Nat` is the `simp` normal form at ranks 1 and 2 (as for `Array` in core) and `x[i]`
  with `i : FinHTuple s` at a general shape. The `SmallTensorOps` fields `get_ofFn`, `ofFn_get`, `get_const`
  stay as the class's laws. Rewriting: `x.get i` rewrites to `x[i]` (`get_eq_getElem`, `get_ix1`,
  `get_ix2`), `x[ix1 i]` and a `Fin` index `x[i]` to `x[(i : ℕ)]` (`getElem_ix1`, `getElem_fin`,
  and `_ix2`, `_fin₂` at rank 2), and the laws come in the `FinHTuple s` form and the `Nat` forms
  (`getElem_add_nat`: `(x + y)[i] = x[i] + y[i]`, `getElem_add_nat₂`: `(x + y)[i, j] = …`). At
  rank 2 the bounds `i < m`, `j < n` of a `Nat` form are side conditions: simp proves them for
  `↑i` of a `Fin` and for literals, and needs them as arguments otherwise (`simp [hi, hj]`).
* **The contraction laws are theorems under `CommRing`/`Field`**, so they do not apply at `Float64`:
  `unrolledSum_eq_sum`, `dot_eq_sum`, `dot_eq_dotProduct`, `matrixEquiv_mulVec`, `matrixEquiv_mul`,
  `trace_eq_trace` (`Internal/Sum.lean`, `LinAlgLemmas.lean`), `det_eq_det` (`A.det = (matrixEquiv A).det`),
  `matrixEquiv_inv`, `matrixEquiv_matMul_inv` (`DetLemmas.lean`).
* **The equivalences are those of `Tensor`** (`Equiv.lean`; see "Which map to use for what" above):
  `equivFun : SmallTensor R s ≃ (FinHTuple s → R)` needs no algebra, and under `[CommRing R]`, where
  `SmallTensor R s` is an `R`-module, `linearEquivFun` is the same map `R`-linearly, with its
  `Fin`-indexed forms `vecEquiv : SmallTensor R h(n) ≃ₗ[R] (Fin n → R)` and
  `matrixEquiv : SmallTensor R h(m, n) ≃ₗ[R] Matrix (Fin m) (Fin n) R`. Where `NumLean.Tensor` is also
  open, write `SmallTensor.equivFun` when the argument is not typed.
* **The ℝ specifications** are in `RealSpec.lean`: `dot_real`, `matrixEquiv_mulVec_real`,
  `matrixEquiv_mul_real`, `trace_real`, `det_real`, `matrixEquiv_inv_real`, `inner_real`, `norm_real`
  (`x.norm = ‖x.toEuclidean‖`), `rnorm_real`. They state the operation by the Mathlib one
  (`⬝ᵥ`, `*ᵥ`, `Matrix.det`, `A⁻¹`, `EuclideanSpace`). A statement about floats is a rounding bound
  against these (see [Finite-precision guarantees](#finite-precision-guarantees)), not a law of
  the class.

### The generator

`NumLean/SmallTensor/Internal/Generate.lean` writes the representations so that nothing is written by hand
per shape or scalar.

* **`generate_small_tensor_family NumLean.SmallTensor.Float64 (scalar := Float64) (storage := Buffer)`** emits,
  in the namespace given: per covered shape the structure with its `get`, `ofFn`, `const` and the
  laws `T….get_ofFn`, `T….get_const`; `Rep`; the dispatched `get`, `ofFn`, `const`; the dispatched
  laws `get_ofFn`, `ofFn_get`, `get_const`; and the instance `instSmallTensorOps`. Nothing else: the
  operations, the instances on `SmallTensor` and the `HasFlatRepr` are generic and exist once.
* **`generate_small_tensor_flat_writer`**, run once (in `Internal/HasFlatRepr.lean`), generates the straight-line
  flat writer `SmallTensor.writeFlatImpl`, generic in the scalar and the family: one `ArrayType.uset`
  per component at a covered shape. **`generate_unrolled_sums`**, run once (in `Internal/Sum.lean`),
  generates `unrolledSum` and `unrolledAltSum`. `Generate.coveredShapes` is the only place where
  the covered set is decided; `Generate.maxVectorLength` is the longest covered vector (the
  unrolling limit of the sums).
* **A new scalar** is one module: import `NumLean.SmallTensor.Internal.Generate`, an `ArrayType Ks R`
  storage and the scalar's `ByteRepr`, and call `generate_small_tensor_family` for it (see
  `Internal/Scalars/Float32.lean`: three lines). Everything generic (operations, instances, laws) applies to it at
  once; add the scalar to the IR tests if its compiled code is to be checked.
* **Elaboration cost** per family: 20–30 s (about 20 s wall without the profiler; 27–29 s CPU with
  it, `Internal/Scalars/Float64.lean` header), two thirds of it the three dispatched laws, each match costing about
  0.3 s per alternative. Do not raise the heartbeat limit for a generic definition: restructure it
  (as `ddot` goes through a row vector).

### Exact scalars

Two scalars make `det`, `perm` and `cross` exact: `ℚ` and `AdaptiveFloat F`. Both run the same
`SmallTensor` code as the floats, so the result is compared with the specification at `ℝ` by one
statement.

* **`ℚ`** is for tests and cold paths. `ToReal ℚ` is the cast (`instToRealRat`), `IEEEBinary.toRat`
  is the exact rational value of any float, `IEEEBinary.cast_toRat` says `(toRat x : ℝ) = toReal x`
  for every `x`, and `SmallTensor.toReal_det` (with `toReal_perm`, `toReal_dot`, `toReal_cross`,
  `MapLemmas.lean`) says that the determinant at `ℚ` has the image `Matrix.det` of the image of the
  matrix. It is slow (rational arithmetic and `Array ℚ` storage).
* **`AdaptiveFloat F`** (`NumLean/Scalar/AdaptiveFloat.lean`, proofs in `NumLean/Scalar/Internal/AdaptiveFloat/`) is Shewchuk's floating-point
  expansion: an unevaluated sum `c₀ + ⋯ + c_{m-1}` of floats, packed in a `Buffer F`, with its exact
  value `eval` (`evalRat` at `ℚ`, for tests). The operations `sum`, `neg`, `sub`, `mul` are composed
  from the Grow-Expansion step `grow` (one `twoSum` per component) and compile to loops over packed
  floats with no boxing (`Tests/IR/AdaptiveFloatIR.lean`). `AdaptiveFloat F` has `+ - *`, `Zero`,
  `One` and `ToReal` (`toReal = eval`) through `NumLean/Scalar/AdaptiveFloat/Instances.lean`, and `sign` reads the last component.
* **The invariant** is `AdaptiveFloat.Nonoverlapping` (finite components, increasing magnitude, no
  zeros, each on a grid above the previous one), with the consequences `sign_eq_sign_eval` and
  `eval_eq_zero_iff` (`e.eval = 0 ↔ e.size = 0`). `Within U g e` adds that every component is a
  multiple of `2 ^ g` and that the magnitude sum is at most `2 ^ U`. The exactness theorems need
  three side conditions, named in `Within.lean`: `ProductExact F g` (a nonzero product on the grid
  `2 ^ g` is exactly representable by `twoProd`), `FitsMargin F V` (`2 ^ (V + 2)` fits in the
  format) and `GrowBudget F k` (at most `2 ^ (p - 4)` calls of `grow`). `grow_spec` needs no
  round-to-even and no hypothesis on the precision: only that the rounding is to a nearest float.
* **The graded theorems**: `sum_spec` (`Within U₁ g₁`, `Within U₂ g₂` give `Within (max U₁ U₂ + 2)
  (min g₁ g₂)` and the value `e.eval + f.eval`) and `mul_spec` (`Within (U₁ + U₂ + 1) (g₁ + g₂)`
  and the value `e.eval * f.eval`). A computation other than a determinant grades itself by
  composing them along its own expression tree.
* **Inputs.** `InputRange ⟨gridExp, magExp⟩` is the range `g`, `U` of the inputs, `ValidInput r x`
  says that `x` is finite, `|x| ≤ 2 ^ U` and a multiple of `2 ^ g`, and `isValidInput` is its slow
  check in `ℚ`. `SupportsDegree r F n` bundles the side conditions of the determinant of an
  `n × n` matrix (it is decidable): the magnitude exponent of the result is `detMagExp n =
  n U + n² - 1`, the grid is `n g`, and there are at most `detSize n = n (U - g) + n²` components.
  This formula is for determinant shapes only; another expression tree grades itself. At `Float64`
  with `g = -190`, `U = 190` the range supports `n ≤ 5` and not `n = 6` (`Tests/Scalar/AdaptiveFloat.lean`).
* **The exact determinant** (`SmallTensor/DetLemmas.lean`, the induction in `SmallTensor/Internal/AdaptiveFloatDet.lean`; the hypotheses are `EntriesWithin r A` and
  `r.SupportsDegree F n`): `within_det` (`Within (r.detMagExp n) (n * r.gridExp)` for `n ≥ 1`),
  `eval_det` (`A.det.eval = (matrixEquiv A.toReal).det`), `nonoverlapping_det`, `sign_det` (`A.det.sign`
  is the sign of that determinant) and `size_det_eq_zero_iff` (the result is empty exactly for a
  singular matrix); the same for `perm` (`within_perm`, …). The sizes measured on `h(2, 2)` to
  `h(4, 4)` are in the plan note, `### Phase 5 numbers`.

**Why `AdaptiveFloat F` has no lawful ring.** `RingOps (AdaptiveFloat F)` has data fields only, and
there is no `LawfulRingOps` instance (the docstring of `NumLean/Scalar/AdaptiveFloat/Instances.lean`):

* *The representation is not unique*, so a ring identity cannot hold in the type. The two
  nonoverlapping values `[-2^-53, 2]` (the components in order) and `[2^-53, 2 - 2^-52]` both have
  the value `2 - 2^-53`: equal `evalRat`, different components.
* *The operations are exact only on `Within` values.* `mul (ofFloat 2^-600) (ofFloat 2^-600)` is
  outside `ProductExact` (the product `2^-1200` is below the smallest subnormal `2^-1074`), so its
  `evalRat` is not the product of the `evalRat`s.

So the identities hold on the image `eval`, under the range hypotheses, and the statements about
`AdaptiveFloat` go through `eval` and the specification at `ℝ`: `eval_det` is stated as
`A.det.eval = (matrixEquiv A.toReal).det`, not as an equation in the type. Both examples are pinned
by `#guard` in `Tests/Scalar/AdaptiveFloat.lean`.

### Using it in hot code

* Mark generic kernels `@[inline]`, so that they are compiled at the literal shapes of the caller:
  without it the specialization keeps `m` and `n` as parameters and the dimension-generic sum is
  compiled (`axpyMv` in `Tests/SmallTensor/LinAlgExit.lean`).
* Write loops with a `SmallTensor` accumulator: a tail-recursive function or `Fin.foldl`, the
  accumulator starting at `0` and updated as `acc + c • v`. When the accumulator is unshared the
  compiler updates it in place; the only allocation is on the shared path (the persistent `0` of the
  first iteration, so one per outer iteration). The benchmark version 4 kernels in
  `Benchmarks/SmallTensor/` (`FemQuad.lean`, `P2P.lean`) are written this way, with no offsets and no
  closed forms (`J.det`, `J.inv`, `Xe.transpose.matMul Dq`). Against the same arithmetic written by
  hand on structures and packed buffers (version 3), they ran at 0.60–0.66× (FEM quadrature
  points) and 0.90–0.92× (FMM P2P pairs) of version 3's time in the same runs. Version 1 on
  `Float64^[3]`/`Float64^[3,3]` tensors is about 20× (FEM) and 6× (P2P) slower than version 3, and
  about 32–34× and 6.6–7.0× slower than version 4; the table, the C counts and the criterion are in
  the plan note, `## Phase 3 results`. A value that is passed to a non-inlined recursive function is boxed
  once per call: pass its components (P2P version 4 passes the target as three `Float64`s and
  rebuilds it with `⊞`, which the compiler fuses with the subtraction).
* Use `const c` (or `⊞ _ => c`, or `0`) for fills, never `ofFn fun _ => c`; a constant summand in
  `unrolledSum` at `n ≥ 2` is unsupported for the same reason (`n • c` instead).
* Annotate the binders of sums, `unrolledSum fun (j : Fin n) => A[i, j] * v[j]`: otherwise `n` is
  undetermined and `x[i]` does not elaborate.
* Write `SmallTensor.dot` (or `x.dot y`) where `NumLean.Tensor` is open: the unqualified `dot` is
  ambiguous with `Tensor.dot` when the arguments are not typed.
* IR tests (`NumLean/Meta/CodegenCheck.lean`, `assertIRHas`/`assertIRLacks`) use `@[noinline]` wrappers whose
  tensor arguments are borrowed (`@&`): with an owned tensor the compiler reuses it when it is
  unshared and adds an `isShared` `case`, so the counts would not be those of the operation.
