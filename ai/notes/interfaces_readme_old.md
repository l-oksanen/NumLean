The naming convention is in `NumLean/README.md`; the rest of the former `NumLean/Interfaces/README.md` follows.

## Matrix products: batch, conjugation, fresh outputs

The class method is `TensorRingOps.tensorGemm` (`NumLean/Interface/TensorAlgebra.lean`); the user
functions on `Tensor` and `View` are each one call of a method of the class.

**The signature.** Abridged (the class has the implicit sizes and ranks):

```
tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap
  -- conjA conjB : Bool,  alpha : K,  beta : Option K
  -- amap : Layout (.prod bs (.prod is ks)) h(an)
  -- bmap : Layout (.prod bs (.prod ks js)) h(bn)
  -- cmap : Layout (.prod bs (.prod is js)) h(cn),   hcmap : cmap.Injective
tensorGemv conjA alpha beta A amap x xmap y ymap hymap
```

The batch `bs` is the first factor of the source of every layout, and an entry of the product is
indexed by `b.prod (i.prod j)`. An unbatched call is the rank-0 batch: a layout over `.prod is ks`
becomes one over `.prod .unit (.prod is ks)` by `(layout).unitBatch` (`FinHTupleMap.unitBatch`),
and injectivity of `cmap` is `by grind`. A shared operand is a layout that ignores the batch
coordinate (stride `0`): the layout of the matrix composed with `FinHTupleMap.sndMap h(nS) _`, with
`FinHTupleMap.eval_comp_sndMap` for the index goals. There is no loop of single products in
library code.

**Conjugation is a flag of the operand.** `conjA`/`conjB` make the spec read `starIf conjA a`
(`NumLean/Mathlib/Algebra/Star/StarIf.lean`: `star a` when the flag is set, `a` otherwise).
Transposition is not a flag: it stays a matter of the layout (a column-major layout reads the
transpose). At real scalars the flags change nothing, which is stated as `tensorGemm_conj_eq`,
`tensorGemv_conj_eq` and their `New` forms `tensorGemmNew_conj_eq`, `tensorGemvNew_conj_eq`, with
`hstar : ∀ x, star x = x` as the first argument, at two levels: `Vector.*` (the specification) and
`TensorRingOps.*` (under `LawfulTensorRingOps`).
An instance at a real scalar may ignore the flags and discharge its law with the `Vector` lemma.

**`beta : Option K`.** `some β` is `alpha • (A B) + β • C`. `none` makes `C` a destination only: it
is not read, every entry selected by `cmap` is overwritten with `alpha • (A B)`, and the entries
outside `cmap` are untouched. There is no run-time test `beta = 0`: it would need `DecidableEq K`
and its meaning at `-0` is unclear; the caller who wants no read of `C` says `none`.

**Fresh outputs.** `tensorGemvNew conjA alpha A amap x xmap : Tensor K (Fin rows.numel)` and
`tensorGemmNew conjA conjB alpha A amap B bmap : Tensor K (Fin (bs.prod (is.prod js)).numel)`
return the dense row-major tensor of the product, with entry `b i j` at `toFin (b.prod (i.prod j))`
(`TensorRingOps.getElem_tensorGemmNew`, `getElem_tensorGemvNew`, both `@[simp]`). There is no output layout
and no destination: a transposed output comes from the operands, `Cᵀ = Bᵀ Aᵀ` (swap the operands
and transpose their layouts, read the result row-major). `tensorGemmNew_eq_tensorGemm` and
`tensorGemvNew_eq_tensorGemv` say that the fresh product is the `none` product into any placeholder
destination. There is no public `ArrayType.uninit`: an uninitialised tensor cannot be a value, so
each instance allocates privately and the output never escapes before it is complete. The generic
instance allocates with `ArrayType.emptyWithCapacity` and pushes each entry in walk order (the
`k`-th push is entry `k`); the native `Complex64` instance runs the C kernel with `hasBeta = false`
on `Bytes.allocUninit` (see [`unsafe` views and trusted run-time
code](#unsafe-views-and-trusted-run-time-code)).

**Laws.** The exact laws are fields of `LawfulTensorRingOps`: `toVector_tensorGemm`,
`toVector_tensorGemv`, `toVector_tensorGemmNew`, `toVector_tensorGemvNew`, each against the
`Vector` specification (`Vector.tensorGemm` and so on, `NumLean/Interface/Spec/TensorAlgebra.lean`).
The entry lemma is `getElem_tensorGemm` (at a flat index `idx`; `if idx ∈ cmap.rangeNat` then the
`b i j` formula, else `C[idx]`). The rounding fields are in [What is
covered](#what-is-covered).

**The user API** (`NumLean/Tensor/Algebra/Products.lean`, `NumLean/Tensor/View.lean`).
`matMul`, `matVecMul` and `vecMatMul` (the `*ᵥ` instances) go through the `New` methods, so there
is no zero fill before the product. The new functions are:

  - `Tensor.batchMatMul` (`A : S × I × J`, `B : S × J × L`: slice `s` is `A[s] *ᵥ B[s]`),
    `Tensor.batchMatMulSharedLeft` (`A : I × J` shared) and `Tensor.batchMatMulSharedRight`
    (`B : J × L` shared);
  - `Tensor.conjTransposeMatMul` (`Aᴴ B`, `A : J × I`) and `Tensor.matMulConjTranspose` (`A Bᴴ`,
    `B : L × J`): the flag is set on the operand that is read through the transposed layout;
  - `View.batchMatMul` (a broadcast view, one whose layout ignores the batch coordinate, is the
    shared operand, so there is one function for the shared forms), `View.conjTransposeMatMul` and
    `View.matMulConjTranspose`.

Each is one `tensorGemmNew` call: no loop, replication, conjugation pass or copy. Their entry
lemmas are `@[simp]` and in `x[s, i, l]` form (`NumLean/Tensor/Algebra/ProductsLemmas.lean`:
`getElem_batchMatMul`, `getElem_batchMatMulSharedLeft`, `getElem_batchMatMulSharedRight`,
`getElem_conjTransposeMatMul`, `getElem_matMulConjTranspose`), with
`matrixEquiv_conjTransposeMatMul` and `matrixEquiv_matMulConjTranspose` against Mathlib's `ᴴ` and
`*`; the `View` products at identity views are `View.batchMatMul_toView`,
`conjTransposeMatMul_toView`, `matMulConjTranspose_toView`. Write `star (A[j, i])` with
parentheses: `star A[j, i]` does not parse (the argument is read as the core single-index
`A[j]`), and write sums as `∑ j : Fin 4` so that the index type is determined. The examples below
are quoted verbatim from `Tests/Tensor/BatchConjMatMul.lean`, which also compares every product bit for
bit at run time with its definition, at `Float` and at `Complex64`:

```lean
example (A : ℝ^[2, 3, 4]) (B : ℝ^[2, 4, 5]) (s : Fin 2) (i : Fin 3) (l : Fin 5) :
    (A.batchMatMul B)[s, i, l] = ∑ j : Fin 4, A[s, i, j] * B[s, j, l] := by simp

example (A : ℂ^[4, 3]) (B : ℂ^[4, 5]) (i : Fin 3) (l : Fin 5) :
    (A.conjTransposeMatMul B)[i, l] = ∑ j : Fin 4, star (A[j, i]) * B[j, l] := by simp

open Matrix in
example (A : ℂ^[3, 4]) (B : ℂ^[5, 4]) :
    matrixEquiv (A.matMulConjTranspose B) = matrixEquiv A * (matrixEquiv B)ᴴ := by simp

example (A : ℝ^[2, 3, 4]) (B : ℝ^[2, 4, 5]) :
    View.batchMatMul A.asView B.asView = A.batchMatMul B :=
  View.batchMatMul_toView A B
```

These are named functions and not `*ᵥ` instances because `Tensor R (S × I × J)` is also the matrix
`Tensor R (S × (I × J))`, whose `*ᵥ` already has a meaning (`Tensor/Algebra/Products.lean`).
There is no lazy `ᴴ` wrapper type: tensors have no transpose, conjugation is the flag of the
operand and transposition is a layout.

## Element-wise code: `Tensor.map`

Write `x.map f`, `x.zipWith f y`, `x.mapMax f` (on `Fin (n + 1)`) and `x.mapSum f`
(`NumLean/Tensor/Map.lean`), not `Tensor.ofFn fun i => f x[i]`: the function runs as one loop
over the storage (one kernel on a device storage) and not as an index computation and a read per
entry, and the result is written into the storage of `x` when `x` is not shared. `mapMax` and
`mapSum` reduce without building the mapped tensor; `maxEntry x = x.mapMax fun v => v`, and
`minEntry x = -(x.mapMax fun v => -v)` (no min kernel: the max kernel on negated entries, bit for bit the
`ROps.min` fold at floats).

```lean
-- NumLean/Algorithms/LogSumExp.lean
def softmax {n : ℕ} (x : R^[n + 1]) : R^[n + 1] :=
  have m := x.maxEntry
  have e := x.map fun v => ROps.exp (v - m)
  have s := e.mapSum fun v => v
  e.map fun v => v / s
```

`exp` runs once per entry, and the result is one max, two maps and one sum. Callers import
`NumLean.Kernel` or `NumLean` (the rule procedures of `compile_kernel` must be
meta-imported).

**What `compile_kernel` accepts.** The kernel `k`, its parameters and the proof that `k` computes `f` are
implicit and default arguments filled by the tactic `compile_kernel`
(`NumLean/Kernel/Compile.lean`). The body of `f` may use the input variables, numeric
literals, captured scalars, `+`, `-`, `*`, `/`, unary `-`, and `ROps.abs`, `ROps.sqrt`, `ROps.exp`,
`ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min`, `ROps.max`; the point-free form `x.map ROps.exp` works. A
captured scalar (bound by a `fun`, a `let` or a `have`, or an outer variable) becomes a kernel parameter,
whatever its value, so `x.map fun v => ROps.exp (v - m) / s` needs nothing else. The matching is
structural: there is no reassociation or simplification, `f` is the tree as written (`a + b + c` is
`(a + b) + c`). With a `let`-bound scalar the elaborated parameter is its value, not the variable; for
code that may run on a device bind a captured reduction with `have`, as `softmax` does.

**Unsupported terms.** Anything else (an `if`, a comparison, an index, an array read, a cast) is an error at the call, with the innermost unsupported subterm (the
input `v` shows as `vars 0`); for `x.map fun v => 2 * (if v < 0 then -v else v)`:

```
error: compile_kernel: unsupported term
  if vars 0 < 0 then -vars 0 else vars 0
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`.
```

(pinned by `Tests/Kernel/KernelExpr.lean`). Write such a function with `ROps.abs`/`min`/`max` or as a loop.

**Laws.** `Tensor.getElem_map` (`(x.map f)[i] = f x[i]`, `@[simp]`), `getElem_zipWith`, `map_eq_ofFn`,
`zipWith_eq_ofFn`, `mapMax_eq_foldl` (the left fold of `ROps.max` from `f x[0]`, as `maxEntry_eq_foldl`),
`mapSum_eq_foldl` and `mapSum_eq_foldl_fin` (the left fold of `+` from `0`) need
`[LawfulTensorKernelOps Rs R]`. They mention `f` only, never the kernel: the proofs reason about `f`
as a function, and `compile_kernel` only has to make the kernel agree with it (`IsKernel₁ k params f`).

**Host and device.** The generic instance, for every `ArrayType` storage such as `Buffer`, runs `f` itself in a specialized loop and
ignores `k` and the parameters: no `KernelExpr`, no closure, no boxed float (`Tests/IR/TensorKernelIR.lean`);
it is lawful (`LawfulTensorKernelOps`), bit for bit. A device storage prints `k`
(`KernelExpr.toCExpr`) as one kernel and passes the parameters as arguments; whether its instance is
lawful depends on its `exp`, `sin`, ... being the ones of `ROps`.

### Complex element-wise code: `Tensor.cmap`

The complex kernels (`NumLean/Tensor/Map.lean`) are written the same way, with a `c`
prefix: `x.cmap f` and `x.czipWith f y` map complex entries to complex entries, `x.cmapMax f` (on
`Fin (n + 1)`, as `mapMax`) and `x.cmapSum f` take `f : K → R` and return the real scalar `R`
without building the mapped tensor. The maximum modulus of a complex tensor and its squared
Frobenius norm are one call each (`maxAbsC64`, `frobC64` of `Tests/Tensor/ComplexTensorMap.lean`, quoted
verbatim, there checked bit for bit against `Fin.foldl` references):

```lean
def maxAbsC64 (x : Complex64^[4]) : Float64 :=
  x.cmapMax fun z => RCOps.cabs z

def frobC64 (x : Complex64^[4]) : Float64 :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z
```

The `c` prefix is there because the real `map`, `zipWith`, `mapMax` and `mapSum` are bound to
`ROps K` and `KernelExpr` (one scalar type), and a function like `cabs : K → R` crosses between two
types; one name could not serve both without changing the real API.

**What `compile_kernel` accepts.** A complex kernel is a tree of two sorts
(`NumLean/Kernel/ComplexExpr.lean`): `ComplexKernelExpr R K nvar nrparam ncparam` for
values of `K` (inputs, `+ - * /`, unary `-`, `conj`, literals, and `make` from two real trees) and
`RealKernelExpr R K nvar nrparam ncparam` for values of `R` (the real operations of `KernelExpr`,
and the crossings `re`, `im`, `cabs` of a complex subtree). There is no real input variable: every
input is complex, and its real part is `RCOps.re z`. The matching is structural, as for real
kernels. `RCOps.cexp` and the other complex elementary functions are not supported; the error is
pinned by `Tests/Kernel/ComplexKernelExpr.lean`, and quoted verbatim from its `#guard_msgs` (for
`fun z : Complex64 => z + RCOps.cexp z`):

```
error: could not synthesize default value for parameter '_hk' using tactics
---
error: compile_kernel: unsupported complex term
  RCOps.cexp (vars 0)
Supported: the input variables, numeric literals, captured scalars (parameters), `+`, `-`, `*`, `/`, unary `-`, `star`, `RCOps.make`, `RCOps.re`, `RCOps.im`, `RCOps.cabs`, `ROps.abs`, `ROps.sqrt`, `ROps.exp`, `ROps.log`, `ROps.sin`, `ROps.cos`, `ROps.min` and `ROps.max`.
```

The projection `Complex64.re` is not accepted for `RCOps.re` (also pinned there: `unsupported real
term` at `(vars 0).re`): write `RCOps.re z`. Captured scalars of either sort become parameters, a
real one in `rparams` and a complex one in `cparams`, whatever their values. A closed compound is
one parameter of its own type: `RCOps.cabs c` is one real parameter (and `c` is not collected),
`RCOps.make s t` one complex parameter. A `have`-bound scalar stays a variable in the parameter
vector and a `let`-bound one is replaced by its value, as for real kernels; kernels compile under
`fun c =>` and `do` loops.

**Laws.** `Tensor.getElem_cmap` and `getElem_czipWith` (`@[simp]`: `(x.cmap f)[i] = f x[i]`),
`cmap_eq_ofFn`, `czipWith_eq_ofFn`, `cmapMax_eq_foldl` (the left fold of `ROps.max` from
`f x[0]`), `cmapSum_eq_foldl` and `cmapSum_eq_foldl_fin` (the left fold of `+`
in `R` from `0`) need `[LawfulComplexTensorKernelOps Ks K]`. As for the real kernels they mention
`f` only, never the tree: `compile_kernel` only has to make the kernel agree with `f`.

**Classes.** `ComplexTensorKernelOps Ks K` (`NumLean/Interface/ComplexTensorKernel.lean`, over
`[RCOps R K] [ArrayType Ks K]`) has the methods `tensorMap` and `tensorZip` (complex to complex)
and `tensorMapMax` and `tensorMapSum` (complex to `R`); each takes `f`, the tree and the two
parameter vectors. The generic host instance `instComplexTensorKernelOpsOfArrayType` and its
lawful instance `instLawfulComplexTensorKernelOpsOfArrayType` are in
`NumLean/Interface/Host/Internal/TensorKernel.lean`, tables over the same kernel-free `ArrayType.tensorMap`,
`tensorZip`, `tensorMapMax` and `tensorMapSum` as the real instance (the reductions at `R`). `ComplexModelOps` extends
`ComplexTensorKernelOps` and `LawfulComplexModelOps` extends `LawfulComplexTensorKernelOps`;
`Complex64`, `Complex32` and `ℂ` write no kernel field and get the kernels from the generic
instance.

**Host and device.** The host runs `f` in the shared strided loops `mapStrided`, `zipStrided`,
`mapSumStrided` and `mapMaxStrided` (`NumLean/Interface/Host/Internal/StridedTensorKernel.lean`) and ignores
the tree: no closure, no tree and no boxed float in the loop (`Tests/IR/ComplexTensorKernelIR.lean`,
an IR check in the build). Known leftover of the generic path: `Complex64.abs` is not inlined, so
`cmapMax` of `cabs` builds one `Complex64` constructor per element (the pin allows exactly that
one); the `cmapSum` loop is clean. A device prints the trees. The reference printer is
`ComplexKernelExpr.toCExpr` and `RealKernelExpr.toCExpr` (`Kernel/ComplexCExpr.lean`): C99
`<complex.h>` spelling, with the names of the operations from a `ComplexKernelCNames` (the tables
`ComplexKernelCNames.cComplex64` and `cComplex32`, in `Scalar/Internal/Complex64/CNames.lean` and
`Scalar/Internal/Complex32/CNames.lean`). A backend without complex types (OpenCL C) prints its own expression
from the trees.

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
