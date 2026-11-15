# Naming convention

  - `XOps A` means that type `A` provides the same operations as `X`
  - `XArrayOps As` means that `As` provides array bulk `X` operations
  - `XTensorOps As` means that `As` provides tensor bulk `X` operations
  - `XOps` classes carry the data and only the laws of the data, stated literally with default
    proofs `by intros; rfl`, like `ArrayType`, which has no `LawfulArrayType` (e.g.
    `RCOps.re_make`, `ROps.im_eq_zero`). Laws of arithmetic functions are never fields of an
    `XOps` class, even where they hold literally: they fix an evaluation, and signed zeros make
    them differ between real and complex scalars.
  - `LawfulXOps A` classes carry the arithmetic laws of an exact model, order, and anything NaN or
    `±∞` breaks (e.g. `LawfulRCOps.toComplex_mul`). `LawfulRoundingXOps A` classes carry the
    laws of floating-point evaluation, including the ones that hold exactly (e.g.
    `LawfulRoundingRCOps.re_add`, `LawfulRoundingROps.star_eq`).
  - Laws that hold for every instance of a subfamily go in a small Prop mixin, e.g.
    `ComplexPairOps` (`im (make a b) = b`, true for complex pairs, false on real scalars).
  - A law is never a hypothesis of a theorem: if a theorem needs it, it belongs in one of the
    classes above.

## Using NumLean from another Lake project: `-mfma -ffp-contract=off`

Specialised code (every generic NumLean function instantiated at `Float64`, e.g. `DoubleDouble.mul`
or a kernel using `IEEEBinary.fma`) is compiled in the calling package, so the flags in NumLean's
`lakefile.lean` do not reach SciLean, SciLeanFEM, SciLeanFMM or any other downstream package. Every
downstream package must add the flags to its targets:

```lean
-- lakefile.lean
package «my_pkg» where
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]
```

```toml
# lakefile.toml
moreLeancArgs = ["-mfma", "-ffp-contract=off"]
```

(`moreLeancArgs` is a field of Lake's `LeanConfig`, shared by package, `lean_lib` and `lean_exe`
configurations in Lake v4.35.0, so it can also go on individual `lean_lib`/`lean_exe` targets.)

  - Without `-mfma` the code is still correct, but `fma`/`fmaf` is a call to libm, which is slower;
    with it, clang emits an inline `vfmadd`.
  - `-ffp-contract=off` is mandatory together with `-mfma`: otherwise clang may fuse an `a * b + c`
    of Lean code into an FMA, and the rounding bounds no longer describe the code.
  - Binaries (and precompiled modules, which run in the elaborator) built with `-mfma` need an
    x86-64 CPU with FMA3 (Haswell, 2013, or newer) and stop with an illegal instruction elsewhere.
  - The flags are for x86-64; other architectures are out of scope.

How to check that a kernel compiles as intended (IR assertions, the C checker, the C-baseline
harness) is in [`ai/skills/lean-performance/codegen-checks.md`](../../ai/skills/lean-performance/codegen-checks.md).

## Storage

Numerical arrays are packed bytes with a logical array view. The design and its measurements are in
`ai/notes/storage_plan.md` (rules 1–11); this is the summary, bottom-up.

### Layers

  - **`ByteRepr X n`** (`NumLean/Storage/ByteRepr.lean`): a static encoding of `X` in `n` bytes
    with an alignment `align`. `read`/`write` take a `Nat` byte offset, `uread`/`uwrite` a `USize`
    byte offset (the fast paths; `uread_eq`/`uwrite_eq` tie them to the `Nat` versions). The laws
    are `read_write` (read-after-write), `getElem?_write_of_disjoint` (frame), `size_write` and
    `read_congr_offset` (the encoding does not depend on the offset), and only in the
    read-after-write direction: there is no `write (read bs) = bs`, because padding bytes and `NaN`
    payloads are not preserved. Instances: `UInt8/16/32/64`, `Int8/16/32/64`, `Float64`, `Float32`
    (`NumLean/Storage/Internal/ByteReprScalars.lean`), `Complex64`, `Complex32`, `Uninitialized k` (`k` padding
    bytes, reads `()`), and products with C layout and explicit padding: each field sits at a
    multiple of its alignment and the size is padded to the largest alignment (`Float64 × Int8` is
    16 bytes, `Float32 × Int8` is 8; `Tests/Storage/ByteRepr.lean`). An encoding through another type is
    the builder `ByteRepr.ofEquiv to of of_to` (read `of ∘ read`, write `write ∘ to`, the laws
    proved once from `of (to x) = x`): the `IntN` instances go through `UIntN`, and
    `Complex64`/`Complex32` through the pairs `Float64 × Float64`/`Float32 × Float32` (`re` at
    `0`, `im` at `8`/`4`).
  - **`Buffer K`** (`NumLean/Storage/Buffer*.lean`): the quotient of `ByteArray` by `Buffer.Rel K` (same
    element count, same decoded element at every index). Padding bytes, trailing bytes and `NaN`
    payloads are invisible, so `Buffer.ext` and `Buffer.ofArray_toArray` hold for every `K`,
    `Float64` included. Quotients are erased, so at run time a `Buffer K` is a `ByteArray`. The spec
    views are `Buffer.toArray`/`Buffer.ofArray`; `Buffer.ofByteArray` is the constructor from raw
    bytes. `InPlace.lean` has `Buffer.uninit`, `ofFn`, `mapInPlace`, `zipWithInPlace`,
    `ofFnBlocks` and friends: construct into uninitialised memory, never fill and then overwrite.
  - **`ArrayType Ks K`** (`NumLean/Interface/ArrayType.lean`): unsized array storage with its laws
    in the class (storage laws are about moving bits, so there is no `Ops`/`Lawful` split). All laws
    are stated against `toArray`. Indices carry bound proofs: `get`/`set` take a `Nat`,
    `uget`/`uset` a `USize` (`uget_eq : uget xs i h = get xs i.toNat h`). Sizes are `Prop`s, never
    type indices. Instances: `Buffer K` for every `ByteRepr K n` with `NeZero n`
    (`NumLean/Interface/Host/Internal/Buffer.lean`) and `Array K`, the specification storage that `ℝ` and
    `ℂ` use. Besides the access and update methods it has `reserve xs m` (room for at least `m`
    elements; the value does not change) and `copyRange` (replace a run of `dst` by a run of `src`,
    with the law `toArray_copyRange`).
  - **Packed integer arrays** are `Buffer UInt8/16/32/64` and `Buffer Int8/16/32/64`: the `ByteRepr`
    instances are in `NumLean/Storage/Internal/ByteReprScalars.lean`, the `ArrayType` instance is the generic
    one of `NumLean/Interface/Host/Internal/Buffer.lean`, and their tensors (`UInt64^[n]` and so on) come
    through the `HasDefaultFlatRepr` instances of `NumLean/Scalar/Integers.lean`. NumLean has
    no `*Array` scalar types of its own (`USizeArray`, `Int32Array` and `Int64Array` were removed;
    the replacements are in the removed-names table of `ai/notes/gaps_g2b_plan.md`). Indices and
    offsets are `UInt64` (plan rule 5; `UInt64.toUSize` is free on 64-bit targets):
    `LookupMap.table`, `Ragged.offsets` and `Bucketed.keys`/`permutation`/`inverse`/`offsets` are
    `Buffer UInt64`, read as a `Nat` with `Buffer.getNat! xs i` (`(xs.get! i).toNat`: at run time an
    inline bounds test and an unboxed read). Each of `LookupMap`, `Ragged` and `Bucketed` carries
    one `valid` field whose type is a `Prop` structure with named fields (`LookupMap.Valid`,
    `Tensor.OffsetsValid`, `Bucketed.Certificate`; `Bucketed.LinearCertificate` is the variant
    checked in linear time), and `mk?`/`bucket?` decide it with `Nat.decideForallFin`, the `Nat.all`
    loop specialised at the call site (core's `Nat.decidableForallFin` calls the test through a
    closure). Growth: `push` is amortised `O(1)`, `ArrayType.reserve` allocates the capacity up
    front, and `Buffer.set!` replaces an element in place, and returns the buffer unchanged when the
    index is out of bounds.
  - **`HasFlatRepr X Ks nX`** (`NumLean/Storage/HasFlatRepr.lean`, `NumLean/Storage/HasFlatRepr/`): `X` is `nX` scalars of the
    storage, with `nX` static. At a tensor the length is the normalized `Tensor.flatLength nI nX`
    (`NumLean/Tensor/HasFlatRepr.lean`), defined as `nI` for scalar elements (`nX = 1`) and
    `nI * nX` otherwise (neither `flatLength_one` nor `flatLength_eq_mul` is `[simp]`: a simp rewrite of `flatLength nJ 1` in the instance index would stop the entry lemmas `Tensor.getElem_ofFn`, … from matching on tensors of tensors). So
    `Float64^[I] ↦ nI`, `Float64^[I, J] ↦ nI * nJ`, `Float64^[I] × Float64^[J] ↦ nI + nJ`,
    and numerals evaluate. A nested `Tensor (Float64^[J]) I` has length `flatLength nI nJ`, equal to
    `nI * nJ` by `flatLength_eq_mul` and not by `rfl`. A length written `n * 1` no longer matches in
    instance search. The tensor's own `size_data` stays `nI * nX`. Test: `Tests/Storage/FlatLength.lean`.
  - **`Tensor X I`** (`NumLean/Tensor/Basic.lean`): `data : Ks` and `size_data : ArrayType.size
    data = nI * nX`; `K^[n]` is `Tensor K (Fin n)`. Sizes are in types only here. `Tensor.uget` and
    `Tensor.uset` are flat `USize` access to the storage. `Tensor.atLayout xs m i` is the entry
    `xs[m i]` of a flat tensor through a layout, with the bound proof built in (`atLayout_def`),
    which the kernel laws use. The coordinate maps of a tensor (entries, flat scalars, their exact
    real images) are in [Coordinates](#coordinates). The flat API (`getElem_flat`, its converse
    `get_data_eq_getElem_flat`, `equivFun`, `flatEquiv`, `flatEquiv_apply`) is in `Tensor/Internal/Flat.lean` and `Tensor/Convert.lean`; the
    norm and inner-product instances (`instLawfulRNorm`, `instLawfulRNormInner`) are in
    `Tensor/Algebra/NormedRCLike.lean`. `x[i] := row` on a tensor of tensors is one `ArrayType.copyRange` of the
    row into the storage. A `View` product at identity views is the `Tensor` product
    (`View.vecMatMul_toView`, `matVecMul_toView`, `matMul_toView` in
    `Tensor/Algebra/ViewProductsLemmas.lean`), and likewise `View.batchMatMul_toView`,
    `conjTransposeMatMul_toView` and `matMulConjTranspose_toView` for the batched and the
    conjugate-transpose products; in exact arithmetic only: the float storages have no such
    equation, because the kernel classes carry no laws.
  - **Algebra** (`TensorType`, `TensorRingOps`, `TensorScatterAddOps`, `RealModelOps`,
    `ComplexModelOps`) is stated on `Tensor`. Every `ArrayType` gets generic low-priority instances
    (`NumLean/Interface/Host/Internal/`), and `Complex64` additionally has native kernels
    (`NumLean/Interface/Host/Internal/Complex64/`). Exact lawful instances exist only at `Array` storage
    (`instLawfulTensorRingOpsArray`); the float storages have rounding-error laws
    (`LawfulRoundingTensorRingOps`/`LawfulRoundingComplexTensorRingOps`: a-priori bounds valid for
    every summation order and only when compiled with `-ffp-contract=off`) and still no exact
    lawful instance. `LawfulTensorKernelOps` is the exception: it holds on every storage, floats
    included (`instLawfulTensorKernelOpsOfArrayType`, `instLawfulTensorKernelOpsBuffer`), because
    its laws only fix the evaluation order (`f` entry by entry, the sum as `Vector.tensorSum`, the
    maximum as a left `Fin.foldl`) and add no arithmetic law; the order is a trusted property of the
    run-time loops, see [Run-time fast paths](#run-time-fast-paths). `LawfulComplexTensorKernelOps`
    (the complex maps, with a real result for the reductions) is the same: lawful on every storage,
    floats included (`instLawfulComplexTensorKernelOpsOfArrayType`), because it only fixes the
    evaluation order; see [Complex element-wise code](#complex-element-wise-code-tensorcmap). The matrix products
    (`tensorGemm` with its batch group and conjugation flags, the fresh-output `tensorGemmNew`, and
    the user functions on top of them) are in [Matrix products](#matrix-products-batch-conjugation-fresh-outputs).
    See [Finite-precision guarantees](#finite-precision-guarantees).

### Run-time fast paths

  - Element access of the scalar types is `@[extern c inline]` (`memcpy` at a computed offset, no
    call, no boxing) in `NumLean/Storage/Internal/Native.lean`. Writes copy a shared array and mutate
    an exclusive one. The module imports only `Init` and is a `precompileModules` `lean_lib`, so
    `#eval` uses the `___boxed` wrappers. Composite types (products, `Complex*`) read through their
    components' fast paths.
  - `USize` offset arithmetic lives only in `unsafe` `implemented_by` bodies, with `lcProof` for the
    bounds (arrays are smaller than `USize.size` at run time); the logic uses `Nat` offsets.
  - Instances on the access path are `@[inline]`, and layout arithmetic is foldable (the
    `roundUpImpl` `csimp` removes `%` at run time; the `numelImpl` `csimp` makes `HTuple.numel` of a
    literal rank-1 or rank-2 shape a literal, `@[inline_if_reduce]` so that at a symbolic shape it
    stays one call).
  - `ArrayType.copyRange` is one inline `memcpy` for `Buffer` (in place when the destination is
    exclusive; `Array K` runs an in-place loop). The byte offsets and the length are products with
    the element size, formed on unboxed scalars by `Bytes.copyRangeBlocks`
    (`NumLean/Storage/Internal/Native.lean`), so a row-wise copy such as the `set` of a tensor of
    tensors has no `lean_nat_mul` per element. `TensorType.copySlice` with contiguous source and
    destination layouts (`Tensor.layoutContiguous`, a recursion on the profile with no vector: every
    axis of extent `≠ 1` has the product of the later extents as its stride) and a nonempty shape
    is one `copyRange`; the strided element loop, run by `Tensor.walk2`, is the general case.
  - **BLAS-1 fast path.** The tensor kernels behind `@[implemented_by]`
    (`NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean`, `StridedTensorType.lean`,
    `TensorScatter.lean`) run the index space with `Tensor.walk1` and `Tensor.walk2`
    (`NumLean/Interface/Host/Internal/LayoutWalk.lean`): a recursion on the profile, specialized with
    `@[specialize body p]`, that reads extents and strides from the `HTuple`s with no `Vector` and
    no `Array`. Each has an `@[inline]` non-recursive entry, because a function in a mutual block is
    never inlined. The whole-tensor operations (`x + y`, `x - y`, `a • x`, `Axpy.axpy`,
    `dot`/`inner`) flatten to the rank-1 `Layout.id`, so a call is the read of the identity layout
    and one call of the strided `USize` kernel: no heap object per call (5 before). The fixed cost
    went from ≈ 100 ns to 1.4–3.7 ns at `n = 2`, and the L-BFGS direction at `Float64^[2]` from
    9.0× to 1.24× of flat loops. gemv and ger nest `walk2` in their row and column bodies
    (`gemvRowsStrided`, `gerRowsStrided`, `mulAddWalk`). gemm walks its batch group with
    `Tensor.walk3` over the three layouts, outermost (`gemmBatchStrided`; a rank-0 batch is one
    entry), and per batch entry nests `walk2` in `gemmRowsStrided` and `gemmColsStrided`. The
    conjugation flags and `beta` are resolved once per call, in the wrapper, into the operand maps
    (`fun a => a` or `star`) and the entry store, which are specialization arguments of the loops:
    no branch on a flag and no closure call per element. The fresh outputs
    (`tensorGemvNew`/`tensorGemmNew`) push each entry in walk order onto an array allocated with
    its final capacity, so they have no fill pass. `layoutGatherImpl` (`View.extract`) runs `walk1`
    with `gatherStrided`, pushing onto a result allocated with its final capacity. Known
    leftovers: the native `Complex64` dot, gemv and gemm (and their fresh-output forms) still build
    a descriptor `Array Nat` per call (`HTuple.pushTo`, `HTuple.pushAllTo` and
    `Tensor.Layout.pushTo`, `NumLean/Index/Internal/Descriptor.lean`;
    their call structure is the one measured in plan note s19a; for gemm the batch shape now comes
    first in it); the generic `Complex64` gemm path (the instance for any `ArrayType` storage)
    boxes its accumulator, the native instance on `Buffer Complex64` is the fast path; a run-time
    shape of rank ≥ 2 builds its `HTuple` nodes in the caller. Bench: `Benchmarks/Blas1FixedCostBenchmark.lean`
    (`lake build blas1FixedCostBenchmark`); the tables are in `ai/notes/gaps_g1_plan.md` § Phase 3
    decisions (s1–s5).
  - **Element-wise kernels** (how to write them: [Element-wise code](#element-wise-code-tensormap)).
    `TensorKernelOps` (`Tensor.map`, `zipWith`, `mapMax`, `mapSum`) runs
    on the same walks: `NumLean/Interface/Host/Internal/StridedTensorKernel.lean` has the loops
    `mapStrided`, `zipStrided`, `mapSumStrided` and `mapMaxStrided`, `@[specialize]`d on the
    callback so that `f` is inlined (no closure, no float boxed, no `KernelExpr`:
    `Tests/IR/TensorKernelIR.lean`). At `Buffer`, a layout that is the whole storage in order runs
    `Buffer.mapInPlace`/`zipWithInPlace` (`NumLean/Interface/Host/Internal/BufferTensorKernel.lean`). The complex
    kernels (`ComplexTensorKernelOps`: `Tensor.cmap`, `czipWith`, `cmapMax`, `cmapSum`) run on the
    same loops, relaxed to need only `ArrayType` (`mapStrided`, `zipStrided`) and a real sum or
    maximum (`mapSumStrided`, `mapMaxStrided`); see [Complex element-wise
    code](#complex-element-wise-code-tensorcmap).
  - **Real action on complex tensors.** `r • x`, `Axpy.axpy r x y` and `inner R x y` with a real
    `r : R` are written once, generically over `[RCOps R K] [ComplexPairOps R K]` on `Buffer K`
    storage (`Tensor.realScal`, `realAxpy`, `realInner`,
    `NumLean/Tensor/Internal/RealAction.lean`): `Buffer.mapInPlace`/`zipWithInPlace` and a
    four-lane inner product (`USize` loop `realInnerLoop`), which is what `Complex32` runs.
    `Complex64` attaches its C kernels to the same logical bodies with `@[implemented_by]`
    (`Complex64.realScal`, `realAxpy`, `realInner` in
    `NumLean/Interface/Host/Internal/Complex64/RealAction.lean`; their instances take priority).
  - `for_all` and `for_all_fast` over a `Std.Rco` pass the upper bound to the loop as a parameter
    (`foldRcoNativeLoop` in `Loop/Internal/RcoNative.lean`, and `forAllInRcoNativeMProd{2..6}Loop`
    in `Loop/Internal/ForAllRcoNative.lean`, generated by `rco_native_mprod_loop n`, for the mutable
    variables of `for_all_fast`; HTuple ranges: `Loop/Internal/HTupleForAllIn.lean`), so a range costs no
    allocation at loop entry and no read from an object per iteration; the range stays in the types
    and the termination measure only.
  - To check a new fast path, compile a scratch file with `lake env lean -c` and read the C: the
    element loop must have no `lean_nat_*`, boxing, `lean_apply_*` or allocation per element.

### Index ranges of a flat tensor

Operations on index ranges of a flat tensor are slice views `x[lo:hi]&` with the existing
`TensorRingOps` operations (`tensorAxpy`, `tensorScal`, `tensorDot`); see `Tests/Interface/SliceRangeOps.lean`
and `Benchmarks/SliceRangeOpsBenchmark.lean` for the tests and the measured cost. Fused solver
kernels such as AMR's residual update stay in the solver.

### Layouts, `HTuple.dot` and the sums of the exact lemmas

A layout is a `FinHTupleMap`: an offset and a stride tuple. Its evaluation at a tuple index is
`offset + x.dot stride` (`HTupleMap.eval`, `NumLean/Index/HTupleMap.lean`), where
`HTuple.dot x stride = ∑ᵢ xᵢ • strideᵢ` is a recursion on the profile; `HTuple.dot_eq_sum`
states it as a sum over the leaves (`NumLean/Index/HTuple/Algebra.lean`), and the lemmas about `dot`
are proved from that sum. The pointwise algebra of `HTuple` (`+`, `*`, `-`, `•`, the semiring and
module instances) is transferred along `HTuple.get`, and the `Vector` one along `Vector.toFn`; the
run-time functions are the `map`/`map₂` one-liners.

The exact lemmas of the tensor kernels sum over the index type, not over `Fin shape.numel`:
`tensorSum_eq_sum` is `∑ i : FinHTuple shape, xs[xmap i]`, `tensorDot_eq_sum` is
`∑ i : FinHTuple shape, star xs[xmap i] * ys[ymap i]`, and `getElem_tensorGemv` sums over
`FinHTuple cols` with the output index read through `ymap.rangeNatInv idx h`. `getElem_tensorGemm`
reads the output index through `cmap.rangeNatInv idx h`, splits it into the batch `b` and the entry
`(i, j)` by `FinHTuple.prodEquiv`, sums over `FinHTuple ks`, and reads a flagged operand with
`starIf` (`Interface/Spec/TensorAlgebraLemmas.lean`, `Interface/TensorAlgebra.lean`; see
[Matrix products](#matrix-products-batch-conjugation-fresh-outputs)). The
same holds for the summing fields of the rounding classes. Only `tensorDot_id_eq_sum` and
`tensorDot_id_error_le`, which are stated at the identity layout, and the matrix forms against
Mathlib's `*ᵥ`, `*` and `dotProduct` sum over `Fin N`; `FinHTuple.sum_fromFin` and
`FinHTuple.sum_entries_zeroRange` move between the forms. `FinHTuple.card_eq_numel` is
`Fintype.card (FinHTuple ns) = ns.numel`, and the field
`TensorIndexTypeOfRank.card_eq_numel : n = shape.numel` is the same fact for a flat index type. No
statement carries a `(by …)` bound proof; `get_tensor_elem_tactic` closes the bounds.

The range fold of an `HTuple` range is `HTuple.Range.fold` (`Loop/Internal/HTupleFold.lean`, with `entries`,
`prodRangeIso`, `fold_prod_eq_pair`); the kept fast loop is `HTuple.Range.foldRange`.

### Alignment policy

The data of a `ByteArray` is at offset 24 of an 8-byte-aligned object, so it is 8-byte aligned and
never more. Kernels must not assume more: they peel to alignment or use unaligned loads. There are
no shifted layouts and no external objects. Absolute 16/32/64-byte alignment would need a core
change (aligned scalar-array allocation).

### No transitional code

There is no `FloatArray`-based storage, no sized view of `ArrayType`, and no compatibility alias.
`FloatArray` appears only as the baseline of the benchmarks.

### Generic facts live in `NumLean/Mathlib/`

Facts that do not mention a tensor or a buffer are not stated in the storage files. The block
index arithmetic `i * w + j < m * w` (disjoint and in-range blocks, block and position of a flat
index, and `Nat.lt_of_mem_zero_div`, an entry of a block range is below its bound) is in
`Mathlib/Data/Nat/Block.lean`; the stack-safe decision of a bounded `∀` by `Nat.all`
(`Nat.all_eq_true_iff_forall_fin`, `Nat.decideForallFin`) is in `Mathlib/Data/Nat/All.lean`; the
no-wrap-around lemmas for `UInt64`/`USize` addition and the generic `UInt64` facts
(`UInt64.toNat_mod_toUInt64_lt`, `UInt64.div_add_mod'`, `UInt64.mod_toUInt64_eq_self`) are in `Mathlib/Data/UInt.lean`; the `HEq`
descent lemmas used by `Buffer.liftIdx`/`liftSize` are in `Mathlib/Logic/HEq.lean`; the entrywise
order on real matrices is in `Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean`; the order
independence of a left fold (`List.foldl_eq_of_perm_of_pairwise_commutes`, its `_distinct` form and
`List.foldl_get_eq_foldl_filter_affectors`) is in `Mathlib/Data/List/Fold.lean`; the real and
imaginary part of a sum of complex numbers (`Complex.re_list_sum`, `Complex.im_list_sum`) are in
`Mathlib/Analysis/Complex/ListSum.lean`; and `Real.sqrt_sq_add_sq_le`, `Real.sqrt_sq_add_sq_le_mul`
are in `Mathlib/Analysis/SpecialFunctions/Sqrt.lean`. The public
`IndexType.sum_fromFin` and `IndexType.card_eq` (`Index/IndexType.lean`) reindex a sum or a
cardinality along `fromFin`.

Mathlib has an `Inner` only on `WithLp 2 (E × F)` and `WithLp 2 (ι → E)`, so NumLean owns the
two instances on `E × F` and `ι → E`: `instInnerProd`, `instInnerPi` and their `_def` lemmas sit
side by side in `Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, which imports only Mathlib. The
lemma API of `AdjointSpace` (`AdjointSpace.inner_add_left`, `AdjointSpace.ext_inner_right`, …,
`protected` in `NumLean.AdjointSpace`) is in `Mathlib/AdjointSpace/`. No file of `NumLean/Mathlib/`
imports another layer of NumLean (`Data`, `Interfaces`, `Meta`, `Tactic`, `Algorithms`): a tag such
as `hierarchy_graph` on `AdjointSpace` is added in the layer above
(`attribute [hierarchy_graph algebra_lawful] AdjointSpace` in
`Algebra/Normed.lean`).

### Orders on `HTuple` and `Vector`

`ElementwiseOrder`, `LexOrder` and `ColexOrder` (`NumLean/Index/Order.lean`) select an order on
a type; `x <ₑ y` and `x ≤ₑ y` are `<` and `≤` of `ElementwiseOrder.mk x`. The `<ₑ` of
`HTuple` and `Vector` is the strict elementwise order (every entry strictly smaller). The `<` of
`Preorder (ElementwiseOrder _)` is **not** `<ₑ`: it is `≤ ∧ ¬ ≥`, as the `Preorder` class
requires, so Mathlib's strict-order lemmas on the wrapper are about that `<`. Only the `≤` lemmas
apply to `≤ₑ`; for `<ₑ` use the lemmas of `NumLean/Index/HTuple/Order.lean`
(`elementwiseLT_iff_get`, `elementwiseLT_iff_mk_lt` and the others there).

On `α × β` NumLean installs no `LT`/`LE` (`<`, `≤` are Mathlib's componentwise order); the lexicographic
and colexicographic orders are `<ˡ`/`≤ˡ` and `<ᶜ`/`≤ᶜ` (`NumLean/Index/Instances/Prod.lean`), and the position in
the linearization is compared with `toFin i < toFin j`.

### Float64 bits and postulates

The round trip `Float.ofBits_toBits` and `Float32.ofBits_toBits` comes from Batteries
(`Batteries.Data.Float.Lemmas`, proved from the core `Float.Model`/`Float32.Model` through the
generic `UnpackedFloat.pack_unpack_of_valid`); NumLean does not redeclare it. The IEEE layer
(`NumLean/Rounding/Internal/IEEE/Model/Pack.lean`) imports `Batteries.Data.Float.Lemmas`; injectivity of
`toBits` is Batteries' `Float.toBits_inj`/`Float32.toBits_inj`. The library depends only on
`propext`, `Classical.choice` and `Quot.sound`; `Tests/Audit.lean` checks this for every safe
`NumLean.*` constant at build time.

### `unsafe` views and trusted run-time code

Every `unsafe` declaration has a docstring with the logical definition it implements and the
assumption that makes it sound. The ones that reinterpret or trust:

  - `Buffer.unsafeToByteArray` (`NumLean/Storage/Buffer.lean`): the bytes of a buffer without a
    copy. The run time keeps `NaN` payloads and the logic does not, so only code that computes on
    the decoded values may use it (the C kernels).
  - `ArrayType.tensorOfData` (`NumLean/Interface/Host/Internal/StridedTensorType.lean`) and
    `Complex64.ofBytesUnchecked`, `Complex64.elemCount`
    (`NumLean/Interface/Host/Internal/Complex64/RealAction.lean`): build a `Tensor` with
    `size_data := lcProof`; the loop or kernel behind it keeps the size.
  - `Bytes.allocUninit`, `Bytes.unshareUninit` (uninitialised bytes; the caller writes every byte
    before reading), `Bytes.unboxIndex` and `Bytes.ltSizeDiv` (index unboxing after a size check),
    all in `NumLean/Storage/Internal/Native.lean`.
  - The `lcProof` bodies (`grep -rl lcProof NumLean` lists exactly the eighteen files below, besides
    this README): `USize` offsets and indices, and sizes, are taken as in bounds. In
    `NumLean/Storage/Internal/ByteReprElem.lean` (`ureadElemImpl`/`uwriteElemImpl`),
    `NumLean/Storage/Internal/ByteReprProd.lean` (the product `Impl`s),
    `NumLean/Storage/Buffer.lean`, `NumLean/Storage/BufferBuild.lean`,
    `NumLean/Interface/Host/Internal/StridedTensorType.lean`,
    `NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean`,
    `NumLean/Interface/Host/Internal/StridedTensorKernel.lean` (the `mapStrided`/`zipStrided`/
    `mapSumStrided`/`mapMaxStrided` loops and the four `tensor*Impl` bodies, one set shared by
    `TensorKernelOps` and `ComplexTensorKernelOps`; see the assumption below), `NumLean/Interface/Host/Internal/TensorScatter.lean`,
    `NumLean/Storage/Internal/BufferOps.lean`, `NumLean/Interface/Host/Internal/BufferTensorKernel.lean`
    (`Buffer.tensorZipImpl` passes `lcProof` to `Buffer.zipWithInPlace`: both layouts are checked
    to cover `n` entries and `m = n`), `NumLean/Tensor/HasFlatRepr.lean`,
    `NumLean/Storage/Internal/OfFlatFn.lean` (`HasFlatRepr.writeFlatImpl`: the block writer of
    `HasFlatRepr.ofFlatFn`, a `USize` loop of `ArrayType.uset` that takes `j < n` and the block as in
    bounds; `HasFlatRepr.readFlatImpl`: `n` `ArrayType.uget`s at an offset taken as in bounds),
    `NumLean/SmallTensor/Internal/HasFlatRepr.lean` (`SmallTensor.readFlatImpl`: `ofFn` of `ArrayType.uget`s at
    `off + flatIndex i`, the block taken as in bounds; `SmallTensor.writeFlatImpl`, generated by
    `generate_small_tensor_flat_writer` in `NumLean/SmallTensor/Internal/Generate.lean`: one `ArrayType.uset` per
    component at `off + k` at a covered shape, the loop `HasFlatRepr.writeFlatImpl` elsewhere),
    `NumLean/Tensor/Internal/RealAction.lean`, `NumLean/Interface/Host/Internal/Complex64/RealAction.lean`,
    `NumLean/Interface/Host/Internal/Complex64/NativeTensorAlgebra.lean` and
    `NumLean/Scalar/AdaptiveFloat.lean` (`AdaptiveFloat.growImpl`: the run-time body of
    `AdaptiveFloat.grow`, and `AdaptiveFloat.foldCompsImpl`: that of `AdaptiveFloat.foldComps`;
    both take `mu.toNat = e.comps.size` for `mu = e.comps.size.toUSize` as true, because a buffer
    has fewer than `USize.size` elements; the loops `grow.loop` and `foldComps.loop` themselves
    are the verified ones, `toList_grow` and `foldComps_eq_foldl`).
  - The native `Complex64` fresh outputs `Complex64.tensorGemvNew` and `Complex64.tensorGemmNew`
    (`@[implemented_by tensorGemvNewNative]`/`tensorGemmNewNative`,
    `NumLean/Interface/Host/Internal/Complex64/NativeTensorAlgebra.lean`): the C kernel runs on a private
    `Bytes.allocUninit (n * 16)` with `hasBeta = false` and the row-major output layout. The
    assumption: the kernel stores every output entry (also at inner dimension 0) and reads none,
    the row-major layout covers all `n` entries, and the fresh array is exclusive (so the kernel
    does not copy it), hence no uninitialised byte is read and every byte is written. Pinned by
    `Tests/Interface/GemmBatchConj.lean` and `Tests/Tensor/MatMulNoFill.lean` (bit-equality with the generic path
    and the references, and the IR check: one allocation, no fill).
  - `Float64.exactFloor`/`exactCeil`/`exactRound` (`NumLean/Scalar/Internal/Float64/Floor.lean`) and
    the `Float32` versions (`NumLean/Scalar/Internal/Float32/Floor.lean`): the logical body is the exact model function
    (`Float.Model.UnpackedFloat.floorToIntegral` & co., defined and proved exact in the generic
    `NumLean/Rounding/Internal/IEEE/Model/Floor.lean`, the functions themselves in
    `NumLean/Scalar/Internal/FloatModel.lean`, applied with `IEEEBinary.ofUnpacked₁` of the same file), the compiled code is C `floor`/`ceil`/`round`
    (`floorf`/`ceilf`/`roundf`) through `implemented_by`. IEEE rounding to an integer is exact, so
    the two agree bit for bit, signed zeros included (`ceil (-0.3) = -0`); only the `NaN` payload
    differs, and the model identifies it. `Tests/Scalar/ExactFloor.lean` pins the logical bodies to the C
    bits in the kernel and compares the compiled path and the model at run time. A proved
    replacement (bit manipulation on `toBits` with `@[csimp]`) was measured and rejected by rule 7
    for both formats: it is 1.05–1.9× slower than the C call (plan note, Phase 3 benchmark).
  - Core's `Float.fma`/`Float32.fma`: the fused multiply-add `a * b + c` rounded once. The logical
    body is core's model function `Float.Model.UnpackedFloat.fma`, the compiled code is the C
    library's `fma`/`fmaf` (`@[extern]` in core). The C standard requires `fma` to be correctly
    rounded, which is what the body says; that agreement is the one assumption.
    `Tests/Scalar/Fma.lean` pins the body to the C bits in the kernel on a table of hard cases (ties,
    cancellation, subnormals, overflow, signed zeros, `∞ * 0`, `NaN`) and compares the two at run
    time on random operands. FMA is a field `IEEEBinary.fma` of the IEEE layer, not of `ROps`: see
    [Fused multiply-add](#fused-multiply-add).
  - An unsafe gather that relies on a layout being in bounds, without `lcProof`:
    `Tensor.View.extractImpl` (`NumLean/Tensor/View.lean`) calls `ArrayType.layoutGatherImpl`
    with the extraction map of the view.
  - The `implemented_by` bodies of `TensorKernelOps` and `ComplexTensorKernelOps`
    (`ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`, `tensorMapSum`, one kernel-free set for
    both classes, and `Buffer.tensorMap`, `Buffer.tensorZip`) are the trusted refinement of
    `instLawfulTensorKernelOpsOfArrayType`, `instLawfulTensorKernelOpsBuffer` and
    `instLawfulComplexTensorKernelOpsOfArrayType`. The model classes take their kernel laws from
    these instances: `LawfulRealModelOps` through its parent `LawfulTensorKernelOps` and
    `LawfulComplexModelOps` through its parent `LawfulComplexTensorKernelOps`. (The instances of
    the two lawful model classes themselves are only at `ℝ` and `ℂ`,
    `Scalar/Internal/Real/RealModel.lean`; the float storages have the kernel instances and no lawful
    model instance.) These state exact float
    equalities: `tensorMapSum = Vector.tensorSum (xs.toVector.map f) xmap` (for the complex
    instance in the real scalar, from `(0 : R)`) and the left `Fin.foldl` of `ROps.max`. They hold for the compiled code only on the assumption that the
    strided loops and the `Buffer.mapInPlace`/`zipWithInPlace` fast path compute `f` entry by
    entry, and the reductions in the order of the `Vector.tensorSum`/`Fin.foldl` specifications
    (`walk1`/`walk2` visit the index space in the order of the `Fold.fold` over `0...shape`, and
    the accumulators are folded left to right from one `0` or from the first entry). Nothing in
    the logic checks this; it is pinned by `Tests/Interface/TensorKernelLayouts.lean`,
    `Tests/Interface/ComplexTensorKernelLayouts.lean`, `Tests/Interface/TensorKernelBuffer.lean` and
    `Tests/Tensor/TensorMapEval.lean`, which compare the compiled
    results bit for bit with the specifications, by `Tests/Tensor/ComplexTensorMap.lean` (the complex
    maps, the maximum modulus and the Frobenius sum, bit-equal to `Tensor.ofFn`/`Fin.foldl`
    references), and by `Tests/IR/TensorKernelIR.lean` and `Tests/IR/ComplexTensorKernelIR.lean` (no
    tree, no closure, no boxing in the loops; the one leftover of the complex one is below).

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

## Finite-precision guarantees

The native `Float64`, `Float32`, `Complex64`, `Complex32` and their tensors carry a-priori
error bounds against the exact real result, with no run-time cost (nothing is computed or checked
unless the user chooses to). The plan and its measurements are in `ai/notes/rounding_plan.md`;
this is the summary.

### What is stated

  - A bound has the form `|toReal computed - exact| ≤ C(data, n) u + C'(data, n) η`.
  - `toReal` comes from `ToReal R` (`NumLean/Scalar/ToReal.lean`): the exact real number a value
    represents, `0` for `NaN` and `±∞`.
  - `u := unitRoundoff R = toReal machinePrec / 2` and
    `η := underflowBound R = toReal minSubnormal / 2` (`NumLean/Rounding/Scalar.lean`).
    They are `2⁻⁵³` and `2⁻¹⁰⁷⁵` at `Float64` (`Float64.unitRoundoff_eq_two_zpow`,
    `Float64.underflowBound_eq_two_zpow`) and `2⁻²⁴` and `2⁻¹⁵⁰` at `Float32`
    (`Float32.unitRoundoff_eq_two_zpow`, `Float32.underflowBound_eq_two_zpow`), in
    `NumLean/Rounding/Instances.lean`.
  - Where the scalar instances come from. `Float64` and `Float32` are IEEE binary floats through
    core's model, stated once as the class `IEEEBinary F` (`NumLean/Rounding/Internal/IEEE/Binary.lean`):
    the format, the unpacking and the definitional facts that hold by `rfl`. Every law (the standard
    model, the exact operations, the constants, the rounding family, `cellIndex`, the generic part
    of the decimal-literal laws) is proved once, in the namespace `NumLean.IEEEBinary`.
    `ToReal Float64` and `ToReal Float32` are the generic `IEEEBinary.instToReal`, and
    `LawfulRoundingROps Float64`/`Float32` are `LawfulRoundingROps.ofIEEEBinary`. Users state their
    results with `LawfulRoundingROps` (the intended API); the `IEEEBinary.*` lemmas are for code
    that works with the model. The instances `IEEEBinary Float64`/`Float32` are in
    `Rounding/Internal/Float64.lean`/`Float32.lean`, which also hold what differs per type: the
    numeric `u`/`η` equations, the shape of core's `ofScientific` (`ofScientific_error_le` is one
    application of `IEEEBinary.ofScientific_error_le_of_table`; each row of the table of powers of
    ten is `IEEEBinary.toReal_of_unpack_eq_pow_ten`) and the bits of `π`. The per-type
    `exactFloor`, `exactCeil`, `exactRound` and `floorInt` are one line each,
    `IEEEBinary.ofUnpacked₁` with `Float64.unpack`/`pack`
    (`Float32.unpack`/`pack`), and `ROps.cellIndex` is `IEEEBinary.cellIndex` applied to the
    format's primitives.
  - `γ k = k u / (1 - k u)` is `NumLean.Rounding.gamma u k`
    (`NumLean/Mathlib/Rounding/Gamma.lean`), valid when `Rounding.GammaValid u k` (`k u < 1`); its
    lemmas are `gamma_succ`, `one_add_pow_sub_one_le_gamma`, `le_gamma` and `gamma_zero_left`.
  - Finiteness is the `Prop` `ROps.IsFinite x` (`RCOps.IsFinite z` for both parts of a complex
    scalar; `UnpackedFloat.IsFinite` in the model proofs), decidable by the `Bool` test `isFinite`.
  - Statements name their constants with `let` and state the exact side through Mathlib images
    (`‖toRn x‖`, `toRealMatrix A *ᵥ toRealVec x`, `|toRealMatrix A| *ᵥ |toRealVec x|`). The
    error constants that recur have names: `Rounding.loopUnderflow u η N = (1 + γ(N-1)) N η` (a
    bound reads `let D := 2 * loopUnderflow u η N`, never `2 * (1 + γ (N-1)) * N * η`),
    `Rounding.gemvUnderflow` (gemv and gemm), `Rounding.dotLoop` (the loop of products, with
    `Rounding.dotLoop_error_le` stating `let S` and `let T`, the exact and the absolute sum), and
    for complex scalars `cmulRelErr R = √2 γ 2`, `cmulAbsErr R = √2 (2 (1 + u) η)` and
    `cdotAbsErr R N` (`NumLean/Rounding/Scalar.lean`). `Format.unitRoundoff` and
    `Format.underflowBound` (`NumLean/Rounding/Internal/IEEE/Model/Basic.lean`) are the same constants for the
    model proofs.

### Which facts are allowed (plan rule 1)

A fact about a float type is allowed iff it holds for every IEEE-conforming evaluation, in any
order, with or without FMA. So the library states:

  - bounds against `toReal`;
  - exactness of `neg`, `abs`, `max`, `min`, the comparisons, `floor`, `ceil`, `round` and `0 + a`;
  - finiteness facts.

It never states an algebraic identity that would pin the evaluation (associativity,
`axpy a x y = a * x + y`, `rfl` spec lemmas). There are no exact `Lawful*` arithmetic instances at
float storage; exact algebra stays at `ℝ` and `ℂ` (`Array` storage).

The laws of the data are literal fields of the `XOps` classes with default proofs `by intros; rfl`,
and are never hypotheses of a theorem:

  - `RCOps` (`NumLean/Scalar/RCOps.lean`): `rnorm z = cabs z`,
    `re (make a b) = a`, `make (re z) (im z) = z`. `RCOps (R : outParam _) K [FieldOps R]` takes the
    arithmetic of `R` as an instance parameter.
  - `ROps` (`ROps R extends FieldOps R, RCOps R R`): `im x = 0`, `make x y = x`, `I = 0`.
    `ROps.re_eq : re x = x` is a theorem.
  - `ComplexPairOps R K`, a Prop mixin: `im (make a b) = b`. It is true for complex pairs and false
    on real scalars, where `im` is the constant `+0`.
  - `ComplexOf R C`, a fieldless Prop marker making `C` an output of `R` (`RCOps R C` determines
    `R` from `C`, not `C` from `R`). Binder pattern: `{C : Type} [ComplexOf R C] [RCOps R C]`.

`LawfulRCOps` and `LawfulROps` keep the `toReal` laws; `LawfulRoundingROps` has the single field
`isRoundingModel` (below) and `toReal_one`, and every exact `LawfulROps` is a `LawfulRoundingROps`
with `u = η = 0` by the generic instance `LawfulROps.toLawfulRoundingROps`.

### The three tiers

  - **Tier 1, the standard model** for `+ - * /`: relative error `u` for `+ -`, relative `u` plus
    absolute `η` for `* /`. Proved for `Float64` and `Float32`.
  - **Tier 2**: `sqrt`; the exact operations above (together with `floorInt`, `cellIndex` and
    `x - floor x`); correctly rounded literals (`OfScientific`) and `pi`. Also proved. The exact
    operations are the fields `toReal_neg`, `toReal_abs`, `toReal_max`, `toReal_min`,
    `toReal_floor`, `toReal_ceil`, `toReal_round`, `toReal_sub_floor`, `toReal_zero_add`,
    `floorInt_eq` and `cellIndex_eq` of `LawfulRoundingROps` (each says what `toReal` of the result
    is).
  - Tiers 1 and 2 are the class `LawfulRoundingROps` (`NumLean/Rounding/Scalar.lean`). Its
    field `isRoundingModel : Rounding.IsRoundingModel toReal ROps.IsFinite ...`
    (`NumLean/Mathlib/Rounding/Model.lean`) holds the standard-model laws, `toReal 0 = 0` and the
    exactness of `0 + a`; the old names (`add_error_le`, `isFinite_add`, `toReal_zero_add`, ...) are
    theorems derived from it. Complex scalars use `LawfulRoundingRCOps`
    (`NumLean/Rounding/Scalar.lean`); tensors use `LawfulRoundingTensorRingOps` and
    `LawfulRoundingComplexTensorRingOps` (`NumLean/Rounding/Interface.lean`,
    `NumLean/Rounding/ComplexInterface.lean`).
  - **Tier 3, the elementary functions** (`exp`, `log`, `sin`, `pow`, ...): `ElementaryFnAccuracy R`
    (`NumLean/Rounding/ElementaryFn.lean`), with one `ulpBudget` per function. It is an
    assumption and has no `Float64` or `Float32` instance, because core calls opaque libm. Theorems
    that use these functions take `[ElementaryFnAccuracy Float64]` as a hypothesis. `ℝ` is an
    instance with budget `0`.

### What is covered

**Classes and instances.**

  - `LawfulRoundingROps`: `ℝ`, `Float64`, `Float32` (`NumLean/Rounding/Instances.lean`). `Float64` and `Float32` are
    `LawfulRoundingROps.ofIEEEBinary` over the layer `IEEEBinary`
    (`NumLean/Rounding/Internal/IEEE/Binary.lean`), with their `IEEEBinary` instances in
    `Rounding/Internal/Float64.lean` and `Float32.lean`; their `ToReal` is the generic `IEEEBinary.instToReal`.
  - `LawfulRoundingRCOps`: `ℂ`, `Complex64`, `Complex32` (`Rounding/Instances.lean`,
    the proofs in `Rounding/Internal/Instances.lean`). Complex multiplication is
    given as bounds only (its real and imaginary parts are two roundings each, and the exact formula
    would fix an evaluation). The norm form is `LawfulRoundingRCOps.norm_mul_error_le`
    (`NumLean/Rounding/Internal/ComplexScalarBounds.lean`): `‖(z * w)~ - z̃ * w̃‖ ≤ cmulRelErr R
    ‖z̃‖ ‖w̃‖ + cmulAbsErr R`.
  - `ElementaryFnAccuracy ℝ` is the only tier-3 instance.
  - Kernels, `LawfulRoundingTensorRingOps` (componentwise; instances `Buffer Float64`,
    `Buffer Float32`, exact at `Array ℝ`) and `LawfulRoundingComplexTensorRingOps` (norm form;
    instances `Buffer Complex64`, `Buffer Complex32`, `Array ℂ`). The instances are in
    `NumLean/Rounding/Instances.lean`, with the proofs in `Rounding/Internal/Host.lean` and
    `Rounding/Internal/ComplexHost.lean`.
  - The real kernel fields (`NumLean/Rounding/Interface.lean`), `N` the number of
    summed terms, with the leading bound of each (the class docstrings have the full statements):
      - `tensorSum`: `γ(N-1) Σ |xᵢ|`;
      - `tensorDot`: `γ N Σ |xᵢ yᵢ| + loopUnderflow u η N` (at identity layouts over `Fin N`,
        `tensorDot_id_error_le` and the exact `tensorDot_id_eq_sum`);
      - `tensorScal` and `tensorMul`: `u |·| + η` per entry;
      - `tensorAxpy` (and `tensorAxpySelf`): `γ 2 (|a xᵢ| + |yᵢ|) + (1 + u) η`;
      - `tensorGer`: `γ 3 (|α xᵢ yⱼ| + |Aᵢⱼ|) + …η`;
      - `tensorGemv` and `tensorGemm`: `γ(N+2) (|α| Σⱼ |Aᵢⱼ xⱼ| + |β yᵢ|) +
        gemvUnderflow u η N |α|`. They take the conjugation flags and `beta : Option`, with
        `β := (beta.map toReal).getD 0`; the gemm is stated at the entry `b i j` of the batch, and
        the exact value has no `star` (the flags change nothing at a real scalar; the complex
        fields write `starIf` on the operands, with the same norms);
      - `tensorGemvNew` and `tensorGemmNew`: the same bound with `β = 0` and no destination
        (fields `tensorGemvNew_error_le`/`tensorGemmNew_error_le`, read at `toFin`, the
        row-major position of the entry), present in both `LawfulRoundingTensorRingOps` and
        `LawfulRoundingComplexTensorRingOps`.
    Each field names its constants with `let` and reads the entries with `Tensor.atLayout`. All of
    them are proved once, for every storage, by `ArrayType.lawfulRoundingTensorRingOps` and
    `ArrayType.lawfulRoundingComplexTensorRingOps`.
  - The complex bounds are in norm form with `√2 γ` constants (a complex product errs by at most
    `μ ‖·‖ ‖·‖ + κ` with `μ = cmulRelErr R`, `κ = cmulAbsErr R`; a dot product adds
    `cdotAbsErr R N`). The exact constants are in the
    docstrings of `NumLean/Rounding/ComplexInterface.lean` and in the plan note.

**The norm.** `Tensor.rnorm_error_le` and `Tensor.rnorm_error_le_complex`
(`NumLean/Rounding/Tensor.lean`) bound `RNorm.rnorm x = √(x·x)` against the exact
Euclidean norm of the entries, from the dot-product law: with `N = nI * nX` and `γ = gamma u N`,
`|toReal (rnorm x) - ‖toRn x‖| ≤ ((1 + u)(1 + 2γ) - 1) ‖toRn x‖ + (1 + u) √D + η`,
`D = 2 * Rounding.loopUnderflow u η N`; the complex form is against `‖toCn x‖`. Both end in
`LawfulRoundingROps.toReal_sqrt_sub_sqrt_le`.

**Derived results.**

  - Matrix forms against Mathlib's `*ᵥ`, `*` and `dotProduct`, on `toRealVec`/`toRealMatrix`
    (`NumLean/Rounding/Tensor.lean`, the norm and backward forms in `NumLean/Rounding/TensorLemmas.lean`):
    `Tensor.matVecMul_error_le` (entrywise
    `γ(N+2) (|A| |x|)ᵢ + …η`), `Tensor.matVecMul_sup_error_le`,
    `Tensor.matVecMul_euclidean_error_le`, `Tensor.matMul_error_le`, `Tensor.matMul_sup_error_le`,
    `Tensor.matMul_frobenius_error_le`, `Tensor.dot_error_le`; the hypotheses are `ROps.IsFinite`
    and `Rounding.GammaValid`; and the backward forms `Tensor.dot_backward`
    (`fl(x·y) = (x + Δx)·y + e`, `|Δxᵢ| ≤ γ N |xᵢ|`) and `Tensor.matVecMul_backward`
    (`fl(A x) = (A + ΔA) x + e`).
  - `logSumExp` and `softmax` are example algorithms, not operations
    (`NumLean/Algorithms/LogSumExp.lean`, namespace `NumLean.Tensor`: `x.logSumExp`, `x.softmax`,
    with `x : R^[n + 1]`). They are max-shifted, with `Tensor.maxEntry`
    (`NumLean/Tensor/MaxEntry.lean`), and written on `Tensor.map`, `mapSum` and `mapMax`
    (they need `[TensorKernelOps Rs R]`, the bounds also `[LawfulTensorKernelOps Rs R]`; see
    [Element-wise code](#element-wise-code-tensormap)). The naive versions `logSumExpNaive` and `softmaxNaive`
    (`x : R^[n]`) are there too. The bounds `logSumExp_error_le`, `softmax_error_le`,
    `logSumExp_error_le_of_huge_spread`, `softmax_error_le_of_huge_spread`,
    `logSumExpNaive_error_le` and `softmaxNaive_error_le` (`NumLean/Rounding/Algorithms.lean`, the
    error constants and intermediate lemmas in `AlgorithmsLemmas.lean`) take `[ElementaryFnAccuracy R]`.
    They compare with the real reference functions `Real.logSumExp (toRealVec x)` and
    `Real.softmax (toRealVec x) i` (`NumLean/Mathlib/Analysis/SpecialFunctions/ExpLog.lean`, which
    has `Real.logSumExp_sub_const`, `Real.softmax_sub_const` and the other lemmas about them).
    At an exact `R` (`[LawfulROps R]`, `[LawfulTensorKernelOps Rs R]`, no accuracy assumption) the values
    are the reference ones: `logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x)` and
    `softmax_eq : toReal x.softmax[i] = Real.softmax (toRealVec x) i`, from
    `toReal_sumExpSub : toReal (x.sumExpSub m) = ∑ i, Real.exp (toRealVec x i - toReal m)`; the shift
    `m = x.maxEntry` cancels, so no property of `maxEntry` is used.
  - 1-D linear interpolation is `Tensor.linearInterp` (`NumLean/Algorithms/LinearInterp.lean`,
    `f : R^[n + 1]`): the clamped `ROps.cellIndex`, the exact fractional part `s - floor s`, and
    `linearInterp_error_le` (`γ 3 (M + L) + (1 + u) η`) and `linearInterp_error_le_of_perturb`
    (the same against the interpolant at a nearby real, plus `L |s - σ|`, the cell flip). The
    reference is `Real.linearInterp (toRealVec f)`.

**The toolkit.** `NumLean/Mathlib/Rounding/` is pure `ℝ` and contains the rounding:
`IsRoundingModel`, `gamma`, `SumTree` (the exact sum of the leaves is `t.eval` at `ℝ`, equal to
the list sum over `leaves` by `eval_eq_sum_leaves`; the orders `sequential` and `pairwise`, with
`leaves_sequential`, `all_sequential` and `eval_pairwise`), the approximation lemmas, `Loop`
(`dotLoop`, `loopUnderflow`, the list loop lemmas and their `Fin.foldl` forms
`finFoldl_zero_add_error_le_of_approx` and `isFinite_of_isFinite_finFoldl_add`, `∑ i` sums) and
`Kernels` (`dotLoop_error_le`, `gemvUnderflow`), and the binary grid: `BinaryFormat`
(`IsBinaryFloat`, `IsNearestFloat`, the lattice lemmas `abs_sub_le_of_lattice` and
`eq_zero_or_two_zpow_le_abs_of_lattice`), `ErrorFreeGrid` (error-free transformations, magic-number
rounding) and `DoubleWord` (double-word addition), see [the exactness
toolkit](#exactness-toolkit-error-free-transformations-and-double-double). The bridge
`LawfulRoundingROps.isRoundingModel` lets a user's algorithm apply it. The analysis that needs no
rounding is in `NumLean/Mathlib/Analysis/`: `Normed/AbsBounds.lean` (`EuclideanSpace`, `Matrix` and
`Complex` norm bounds from entrywise bounds), `SpecialFunctions/{Sqrt,ExpLog}.lean` (`ExpLog` has
`Real.exp_sub_one_le_mul_exp`, `Real.logSumExp` and `Real.softmax`), `Backward.lean` and
`LinearInterp.lean` (`Real.linearInterp`, with `Fin.clamp` cells,
`abs_linearInterp_sub_le_of_mem_cell` for one cell and `linearInterp_lipschitzOnWith`). The total
reference functions that Mathlib lacks (`realAtan2`, `realCbrt`, `realRound`, `complexSqrt`;
`realAtan2_eq_arg` says `realAtan2 y x = Complex.arg ⟨x, y⟩`) are in
`Analysis/SpecialFunctions/Reference.lean`, with lemma names in the Mathlib style
(`realAtan2_of_pos`, `realCbrt_pow_three`, `complexSqrt_mul_self`, …), and `scientificValue` is in
`NumLean/Mathlib/Data/Real/Scientific.lean`. The `Float.Model` proofs (correct rounding of the
operations, floor, `OfScientific`, `sqrt`) are in `NumLean/Rounding/Internal/IEEE/`, generic in the
format; `IEEE/Model/Basic.lean` has `UnpackedFloat.IsFinite`, the `Sign` and `Format` lemmas and the
constants `Format.unitRoundoff`/`Format.underflowBound`. `IEEE/Exact.lean` has the exactness lemmas
on the layer (`scaleB`: exact scaling by `2^k`, with the constant `twoPow F k` of `TwoPow.lean`, and
`sterbenz`); `IEEE/OfBits.lean` has `toReal (ofBits b)` as the rational read off the sign, exponent
and mantissa fields (`Float64.toReal_ofBits`: `toReal (Float.ofBits b) = bitsValue64 b`);
`NumLean/Rounding/ErrorFree.lean` has the error-free transformations `fastTwoSum`, `twoSum`,
`twoProd` and the magic-number rounding `roundToIntMagic` with their exactness theorems (proved over
`ℝ` in `Mathlib/Rounding/ErrorFreeGrid.lean`), its other lemmas are in `ErrorFreeLemmas.lean`;
`IEEE/Model/Fma.lean` has the specification `fma_spec` of core's
model function `UnpackedFloat.fma`; `IEEE/Binary.lean` is the layer `IEEEBinary` and
the laws of `Float64` and `Float32` proved from it once; `IEEE/Model/Floor.lean` has the model functions
`floorToIntegral`/`ceilToIntegral`/ `roundToIntegral` (and `floorInt`/`ceilInt`/`roundInt`) with
their exactness; `IEEE/Model/Pack.lean` has `toNat_one_append` and imports Batteries'
`pack_unpack_of_valid` (the generic core of `Float.ofBits_toBits`); `Scalar/Internal/FloatModel.lean` has
`UnpackedFloat.ofRat`, the correctly rounded conversion of a rational.

**Examples at `Float64`**, one constants-filled test per kernel with `u = 2⁻⁵³` and
`η = 2⁻¹⁰⁷⁵`, the others through the named constants: `Tests/Rounding/Instances.lean`,
`Tests/Rounding/TensorRounding.lean`, `Tests/Rounding/MatrixRounding.lean`, `Tests/Algorithms/LogSumExp.lean`,
`Tests/Algorithms/LinearInterp.lean`.

**Not covered.**

  - `TensorScatterAddOps`: accumulation into colliding indices is order-dependent, so it has no law.
  - Complex division. Complex powers `z ^ n`, `z ^ k` (`npowBinRec`, `zpowRec`: repeated squaring)
    have no stated bound.
  - Division and square root have no nearest-float statements in the toolkit, and there is no
    double-double division.
  - FMA contraction: the bounds hold with or without a fused multiply-add for the Lean bodies, but
    the C kernels must not contract (above). A *written* `IEEEBinary.fma` is modelled, see
    [Fused multiply-add](#fused-multiply-add).
  - Compensated (Kahan) summation.
  - libm accuracy: tier 3 is assumed, not proved.
  - `ROps.floorInt` is model code, about 2 µs per element, so it stays off hot paths;
    `ROps.cellIndex` is the fast clamped index; its body is written once, as
    `IEEEBinary.cellIndex` (`Scalar/Internal/FloatModel.lean`), and `LawfulRoundingROps.cellIndex_eq_clamp_floor`
    (`Rounding/ScalarLemmas.lean`) says it is `Fin.clamp ⌊toReal x⌋₊ n` on finite `x`.

### Trust

  - The proofs are about Lean core's logical model of the floats, `Float.Model` (and
    `Float32.Model`).
  - The compiled code calls the C operators. Lean already trusts them to agree with that model; this
    library adds no assumption there.
  - The tier-3 functions are assumptions, as above.
  - The only other trusted code is the `implemented_by` C `floor`/`ceil`/`round` and core's extern `fma`/`fmaf`,
    see [`unsafe` views and trusted run-time code](#unsafe-views-and-trusted-run-time-code).
  - There are no axioms beyond the standard three: `Tests/Audit.lean` checks it at build time.

### Fused multiply-add

`IEEEBinary.fma a b c` (a field of the layer `NumLean/Rounding/Internal/IEEE/Binary.lean`; instances
`Float.fma`, `Float32.fma`) is `a * b + c` rounded once. **Placement:** a field of
`IEEEBinary`, neither of `ROps` nor a class `FMAOps` of its own. Its only law is the single rounding
of the exact value, a statement about the model: the literal equation `fma a b c = a * b + c` is
false for floats (so it is not an `XOps` law, which holds for every instance) and nothing that
floats violate is left to put in a `LawfulXOps`. A field of `ROps` would need an `ℝ` instance and
make every `ROps` consumer and `LawfulRoundingROps` mention FMA, although the rounding bounds hold
with or without contraction; a separate `FMAOps F` would add a class parameter to every exactness
lemma, and all of them need `IEEEBinary F` anyway. A kernel that wants FMA is generic in
`[ROps F] [IEEEBinary F]`, like the exactness lemmas. The laws, all in `NumLean.IEEEBinary`:
`isFinite_fma` (a finite result has finite operands), `fma_error_le`
(`|fma a b c - (a * b + c)| ≤ u |a * b + c| + η`, the standard model with the underflow term of
`*`), `isNearestFloat_fma` (a nearest float of the exact value, which the error-free transformations
are proved from) and `toReal_fma_of_isBinaryFloat` (exact when the exact value is on the grid and
within `maxFinite F`).

At `Float64`/`Float32`, `IEEEBinary.fma` compiles to C `fma`/`fmaf`: an inline `vfmadd` with
`-mfma`, otherwise a call to libm.

### Exactness toolkit: error-free transformations and double-double

**Where things live.**

  - The pure-`ℝ` grid, namespace `NumLean.Rounding`, in `NumLean/Mathlib/Rounding/`:
    `BinaryFormat.lean` (`IsBinaryFloat`, `IsNearestFloat`, `isNearestFloat_of_lattice`),
    `ErrorFreeGrid.lean` (the error-free facts about sums and products on the grid,
    `IsNearestFloat.magic_round`), `DoubleWord.lean` (the analysis of double-word addition).
  - The bridge to the layer, `NumLean/Rounding/Internal/IEEE/Binary.lean`, namespace
    `NumLean.IEEEBinary`: `isBinaryFloat_toReal` (every value is on the grid); `isNearestFloat_add`,
    `isNearestFloat_sub`, `isNearestFloat_mul`, `isNearestFloat_fma` (a finite result is a nearest
    float of the exact one); `toReal_add_of_isBinaryFloat`, `toReal_sub_of_isBinaryFloat`,
    `toReal_mul_of_isBinaryFloat`, `toReal_fma_of_isBinaryFloat` (an exact result on the grid is
    returned exactly); `twoPow`, `toReal_twoPow`.
  - `IEEE/Exact.lean`: `scaleB` and `toReal_scaleB` (exact scaling by `2^k`), `sterbenz`, and
    `isFinite_add_of_abs_le`, `isFinite_sub_of_abs_le`, `isFinite_mul_of_abs_le` (no overflow when
    the exact value is at most `maxFinite F`).
  - `NumLean/Rounding/ErrorFree.lean`: `fastTwoSum`, `twoSum`, `twoProd` with `fastTwoSum_spec`,
    `twoSum_spec`, `twoProd_spec`, `toReal_fma_of_isBinaryFloat`; `roundToIntMagic` with
    `roundToIntMagic_spec`, which rounds ties to even, unlike `ROps.round`.
    `ErrorFreeLemmas.lean` next to it: `fastTwoSum_spec_of_exponent_le` and the grid facts.
  - `IEEE/OfBits.lean`: `IEEEBinary.toReal_ofBits`, `bitsValue64`, and `Float64.toReal_ofBits`
    (`toReal (Float.ofBits b) = bitsValue64 b`), the exact value of a constant given by its bits.
  - FMA: [above](#fused-multiply-add).
  - Exact scalars `ℚ` and `AdaptiveFloat F` (expansions built from `twoSum`/`twoProd`, with the exact
    `det`): [Exact scalars](#exact-scalars).
  - `DoubleDouble F` (`NumLean/Scalar/DoubleDouble.lean`, namespace `NumLean.DoubleDouble`): a
    pair `hi`, `lo`, with `ofFloat`, `IsNormalized`, `normalize`, `add`, `mulF` (by a float), `mul`,
    and `add_spec`, `mulF_spec`, `mul_spec`. Relative errors `5u²/(1-4u)`, `2u²/(1-u)²`,
    `6u²/(1-4u)` for `u = unitRoundoff F`. It has no `ROps` or notation instances (plan rule 6) and
    no `div`. The gap to Joldes–Muller–Popescu 2017 is recorded in
    `ai/notes/exactness_toolkit_plan.md` ("Phase 2 record: error constants").

**Hypotheses.** They are on exact values `toReal x` and on finiteness, never on unpacked records: no
overflow is `|exact| ≤ maxFinite F`; an underflow hypothesis appears only where the classical
proof needs one; format conditions such as `3 ≤ precision F` are explicit. Statements name their
results with `let`. The full list is in the layer docstring of
`NumLean/Rounding/Internal/IEEE/Grid.lean` ("Hypotheses of the exactness lemmas").

**How a kernel uses them.**

  - It is generic in `[ROps F] [IEEEBinary F]`, like the exactness lemmas.
  - The package that compiles the kernel needs `-mfma -ffp-contract=off` (see [Using NumLean from
    another Lake project](#using-numlean-from-another-lake-project--mfma--ffp-contractoff)).
  - Every function that returns a pair or a structure is `@[inline]`; otherwise a call at `Float64`
    is not specialised and is about 7 times slower (Phase 1 benchmarks in the plan note).
  - Its correctness is the composition of the `_spec` theorems; the proof is a few lines.
  - At `Float64`, format side conditions such as `3 ≤ precision Float64` close by
    `decide +kernel`, `u` by `Float64.unitRoundoff_eq_two_zpow`, and constants given by their bits
    by `Float64.toReal_ofBits`.

**Worked example.** The first step of `exp x`: `x - k·L` with `L` the float nearest `ln 2` and `k`
an integer-valued float. The product `k L` is not a float, so `x - k * L` loses its low bits; with
`twoProd` the pair `(r, ρ)` is `x - k L` exactly. The definition and the theorem, from
`Tests/Rounding/CodyWaite.lean`:

```lean
/-- Cody–Waite reduction, high part. `L` is the float nearest `ln 2` and `k` an integer-valued
float near `x / ln 2` (in practice `roundToIntMagic (x * invLn2)`). The pair is the reduced
argument `x - k·L` exactly, as an unevaluated sum. The low part of `ln 2`, `k·L_lo`, is subtracted
afterwards, with an error, e.g. by an `fma`. -/
@[inline] def reduce (x k L : F) : F × F :=
  let pe := IEEEBinary.twoProd k L
  (x - pe.1, -pe.2)

/-- **`reduce` is exact.** For finite `x`, `k`, `L` with no overflow and no underflow of the product
`k L` and `x` close to it (`|x - k L| ≤ |k L| / 3`, which is the case when `|k| ≥ 2`, `k` is the
nearest integer to `x / L` and `L` is `ln 2` up to rounding), the pair `(r, ρ) = reduce x k L` is
finite and `r + ρ = x - k L` exactly. -/
theorem reduce_spec {x k L : F} (hx : ROps.IsFinite x) (hk : ROps.IsFinite k)
    (hL : ROps.IsFinite L) (hover : |toReal k * toReal L| ≤ maxFinite F)
    (hunder : toReal k * toReal L = 0 ∨ exactProductBound F ≤ |toReal k * toReal L|)
    (hclose : |toReal x - toReal k * toReal L| ≤ |toReal k * toReal L| / 3) :
    let r := (reduce x k L).1
    let ρ := (reduce x k L).2
    ROps.IsFinite r ∧ ROps.IsFinite ρ ∧
      toReal r + toReal ρ = toReal x - toReal k * toReal L := by
  ...
```

`Tests/Rounding/CodyWaite.lean` is the compiled and checked version: it proves `reduce_spec` from
`twoProd_spec` and `sterbenz` (or the grid lemma `IsBinaryFloat.sub_of_sterbenz` for a negative
product), instantiates it at `Float64` with `ln2Hi = Float.ofBits 0x3FE62E42FEFA39EF` and
`k = roundToIntMagic (x * invLn2)`, and `#guard`s in exact `ℚ`, on about 11000 rows, the
hypotheses (for `|k| ≥ 2`) and the identity `r + ρ = x - k L`, and that the naive `x - k * ln2Hi`
is inexact. A real `exp` then subtracts `k·L_lo` (the low part of `ln 2`) from `r` with an `fma`,
and evaluates the table and the polynomial.

### Order independence and `-ffp-contract=off` (plan rule 5)

Every summation bound holds for any summation tree: a tree with `n` leaves has depth at most
`n - 1`, and the bound is `γ` of the depth. So the blocked and vectorized C kernels are covered as
well as the Lean bodies, provided no FMA contraction happens. The C files are compiled with
`-ffp-contract=off`. The flag stays in `lakefile.lean`, and the C file `c/complex64_tensor_ops.c`
says so in a comment. NumLean's Lean-generated C is also compiled with `-ffp-contract=off`
(package-level `moreLeancArgs` in `lakefile.lean`), and downstream packages must do the same (see
the section at the top).

### How to use a bound

Each bound assumes that the computed result is finite (`ROps.IsFinite r`). Test it at run time
(`ROps.IsFinite` is decided by `isFinite`, compiled to C `isfinite`) and pass the proof along.
`safeAdd` is compiled in `Tests/Rounding/Instances.lean`, with the `#guard`s that check it:

```lean
def safeAdd (a b : Float64) :
    Option {r : Float64 // |toReal r - (toReal a + toReal b)| ≤
      unitRoundoff Float64 * |toReal a + toReal b|} :=
  if h : ROps.IsFinite (a + b) then
    some ⟨a + b, LawfulRoundingROps.add_error_le h⟩
  else none
```

Side conditions such as `(n + 2) u < 1` are closed by `norm_num` after rewriting `u` with
`Float64.unitRoundoff_eq_two_zpow` (or the `Float32` version).

### What the bounds mean

  - **Consistency in precision.** The constants depend only on the data and `n`. As `u, η → 0`
    the computed result converges to the exact `ℝ` result, and the `ℝ` and `Array ℝ` instances
    (`u = η = 0`) are that limit.
  - **Worst case.** For sums `γ (n - 1) ≈ n u`, while typical (random-like) rounding errors grow
    like `√n u`, so the bounds are about `√n` pessimistic.
  - **Nothing is claimed when the result is not finite.**
