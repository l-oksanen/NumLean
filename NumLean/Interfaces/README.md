# Naming convention

  - `XOps A` means that type `A` provides the same operations as `X`
  - `XArrayOps As` means that `As` provides array bulk `X` operations
  - `XTensorOps As` means that `As` provides tensor bulk `X` operations
  - `XOps` classes carry the data and the laws that hold for every instance, floats included. The
    laws are stated literally (no `toReal`, no order, no exactness), with default proofs
    `by intros; rfl`, like `ArrayType`, which has no `LawfulArrayType` (e.g. `RCOps.re_add`,
    `ROps.star_eq`).
  - `LawfulXOps A` classes carry only the laws that floats violate: exact arithmetic, order, and
    anything NaN or `±∞` breaks (e.g. `LawfulRCOps.toComplex_mul`).
  - Laws that hold for every instance of a subfamily go in a small Prop mixin, e.g.
    `ComplexPairOps` (`im (make a b) = b`, true for complex pairs, false on real scalars).
  - A law is never a hypothesis of a theorem: if a theorem needs it, it belongs in one of the
    classes above.

## Storage

Numerical arrays are packed bytes with a logical array view. The design and its measurements are in
`ai/notes/storage_plan.md` (rules 1–11); this is the summary, bottom-up.

### Layers

  - **`ByteRepr X n`** (`NumLean/Interfaces/ByteRepr.lean`): a static encoding of `X` in `n` bytes
    with an alignment `align`. `read`/`write` take a `Nat` byte offset, `uread`/`uwrite` a `USize`
    byte offset (the fast paths; `uread_eq`/`uwrite_eq` tie them to the `Nat` versions). The laws
    are `read_write` (read-after-write), `getElem?_write_of_disjoint` (frame), `size_write` and
    `read_congr_offset` (the encoding does not depend on the offset), and only in the
    read-after-write direction: there is no `write (read bs) = bs`, because padding bytes and `NaN`
    payloads are not preserved. Instances: `UInt8/16/32/64`, `Int8/16/32/64`, `Float`, `Float32`
    (`NumLean/Data/ByteRepr/Scalars.lean`), `Complex64`, `Complex32`, `Uninitialized k` (`k` padding
    bytes, reads `()`), and products with C layout and explicit padding: each field sits at a
    multiple of its alignment and the size is padded to the largest alignment (`Float × Int8` is 16
    bytes, `Float32 × Int8` is 8; `Tests/ByteRepr.lean`).
  - **`Buffer K`** (`NumLean/Data/Buffer/`): the quotient of `ByteArray` by `Buffer.Rel K` (same
    element count, same decoded element at every index). Padding bytes, trailing bytes and `NaN`
    payloads are invisible, so `Buffer.ext` and `Buffer.ofArray_toArray` hold for every `K`,
    `Float` included. Quotients are erased, so at run time a `Buffer K` is a `ByteArray`. The spec
    views are `Buffer.toArray`/`Buffer.ofArray`; `Buffer.ofByteArray` is the constructor from raw
    bytes. `InPlace.lean` has `Buffer.uninit`, `ofFn`, `mapInPlace`, `zipWithInPlace`,
    `ofFnBlocks` and friends: construct into uninitialised memory, never fill and then overwrite.
  - **`ArrayType Ks K`** (`NumLean/Interfaces/ArrayType.lean`): unsized array storage with its laws
    in the class (storage laws are about moving bits, so there is no `Ops`/`Lawful` split). All laws
    are stated against `toArray`. Indices carry bound proofs: `get`/`set` take a `Nat`, `uget`/`uset`
    a `USize` (`uget_eq : uget xs i h = get xs i.toNat h`). Sizes are `Prop`s, never type indices.
    Instances: `Buffer K` for every `ByteRepr K n` with `NeZero n`
    (`NumLean/Data/Buffer/ArrayType.lean`) and `Array K`, the specification storage that `ℝ` and `ℂ`
    use.
  - **`HasFlatRepr X Ks nX`** (`NumLean/Interfaces/HasFlatRepr/`): `X` is `nX` scalars of the
    storage, with `nX` static.
  - **`Tensor X I`** (`NumLean/Data/Tensor/Basic.lean`): `data : Ks` and `size_data : ArrayType.size
    data = nI * nX`; `K^[n]` is `Tensor K (Fin n)`. Sizes are in types only here. `Tensor.uget` and
    `Tensor.uset` are flat `USize` access to the storage.
  - **Algebra** (`TensorType`, `TensorRingOps`, `TensorScatterAddOps`, `RealModelOps`) is stated on
    `Tensor`. Every `ArrayType` gets generic low-priority instances
    (`NumLean/Data/ArrayType/`), and `Complex64` additionally has native kernels
    (`NumLean/Data/Scalars/Complex64/`). Exact lawful instances exist only at `Array` storage
    (`instLawfulTensorRingOpsArray`); the float storages have rounding-error laws
    (`LawfulRoundingTensorRingOps`/`LawfulRoundingComplexTensorRingOps`: a-priori bounds valid for
    every summation order and only when compiled with `-ffp-contract=off`) and still no exact
    lawful instance. See [Finite-precision guarantees](#finite-precision-guarantees).

### Run-time fast paths

  - Element access of the scalar types is `@[extern c inline]` (`memcpy` at a computed offset, no
    call, no boxing) in `NumLean/Data/ByteRepr/Native.lean`. Writes copy a shared array and mutate
    an exclusive one. The module imports only `Init` and is a `precompileModules` `lean_lib`, so
    `#eval` uses the `___boxed` wrappers. Composite types (products, `Complex*`) read through their
    components' fast paths.
  - `USize` offset arithmetic lives only in `unsafe` `implemented_by` bodies, with `lcProof` for the
    bounds (arrays are smaller than `USize.size` at run time); the logic uses `Nat` offsets.
  - Instances on the access path are `@[inline]`, and layout arithmetic is foldable (the
    `roundUpImpl` `csimp` removes `%` at run time).
  - To check a new fast path, compile a scratch file with `lake env lean -c` and read the C: the
    element loop must have no `lean_nat_*`, boxing, `lean_apply_*` or allocation per element.

### Alignment policy

The data of a `ByteArray` is at offset 24 of an 8-byte-aligned object, so it is 8-byte aligned and
never more. Kernels must not assume more: they peel to alignment or use unaligned loads. There are
no shifted layouts and no external objects. Absolute 16/32/64-byte alignment would need a core
change (aligned scalar-array allocation).

### No transitional code

There is no `FloatArray`-based storage, no sized view of `ArrayType`, and no compatibility alias.
`FloatArray` appears only as the baseline of the benchmarks.

### Float bits and postulates

`Float.ofBits_toBits` and `Float32.ofBits_toBits` are proved from the core `Float.Model`/
`Float32.Model`. The library depends only on `propext`, `Classical.choice` and `Quot.sound`;
`Tests/Audit.lean` checks this for every safe `NumLean.*` constant at build time.

### `unsafe` views and trusted run-time code

Every `unsafe` declaration has a docstring with the logical definition it implements and the
assumption that makes it sound. The ones that reinterpret or trust:

  - `Buffer.unsafeToByteArray` (`NumLean/Data/Buffer/Basic.lean`): the bytes of a buffer without a
    copy. The run time keeps `NaN` payloads and the logic does not, so only code that computes on
    the decoded values may use it (the C kernels).
  - `ArrayType.tensorOfData` (`NumLean/Data/ArrayType/Impl/TensorType.lean`) and
    `Tensor.ofBytesUnchecked`, `Tensor.elemCount`
    (`NumLean/Data/Scalars/Complex64/RealAction.lean`): build a `Tensor` with `size_data := lcProof`;
    the loop or kernel behind it keeps the size.
  - `Bytes.allocUninit`, `Bytes.unshareUninit` (uninitialised bytes; the caller writes every byte
    before reading), `Bytes.unboxIndex` and `Bytes.ltSizeDiv` (index unboxing after a size check),
    all in `NumLean/Data/ByteRepr/Native.lean`.
  - The `lcProof` bodies (`grep -rl lcProof NumLean`): `USize` offsets and indices, and sizes, are
    taken as in bounds. In `NumLean/Interfaces/ByteRepr.lean` (`ureadElemImpl`/`uwriteElemImpl`, the
    product `Impl`s), `NumLean/Data/ByteRepr/Scalars.lean`, `NumLean/Data/Buffer/Basic.lean`,
    `NumLean/Data/Buffer/InPlace.lean`, `NumLean/Data/ArrayType/Impl/TensorType.lean`,
    `NumLean/Data/ArrayType/Impl/TensorAlgebra.lean`, `NumLean/Data/ArrayType/TensorScatter.lean`,
    `NumLean/Data/Tensor/HasFlatRepr.lean`, `NumLean/Data/Scalars/Complex64/RealAction.lean`,
    `NumLean/Data/Scalars/Complex64/Impl/TensorAlgebra.lean` and
    `NumLean/Data/Scalars/Complex32/RealAction.lean`.
  - `Float.exactFloor`/`exactCeil`/`exactRound` (`NumLean/Data/Scalars/Float64/Floor.lean`) and the
    `Float32` versions (`Float32/Floor.lean`): the logical body is the exact model function
    (`Float.Model.UnpackedFloat.floorToIntegral` & co.), the compiled code is C
    `floor`/`ceil`/`round` (`floorf`/`ceilf`/`roundf`) through `implemented_by`. IEEE rounding to an
    integer is exact, so the two agree bit for bit, signed zeros included (`ceil (-0.3) = -0`);
    only the `NaN` payload differs, and the model identifies it. `Tests/ExactFloor.lean` pins the
    logical bodies to the C bits in the kernel and compares the compiled path and the model
    at run time. A proved replacement (bit manipulation on `toBits` with `@[csimp]`) was measured
    and rejected by rule 7 for both formats: it is 1.05–1.9× slower than the C call (plan note, Phase 3
    benchmark).
  - An unsafe gather that relies on a layout being in bounds, without `lcProof`:
    `Tensor.View.extractImpl` (`NumLean/Data/Tensor/View.lean`) calls `ArrayType.layoutGatherImpl`
    with the extraction map of the view.

## Finite-precision guarantees

The native `Float`, `Float32`, `Complex64`, `Complex32` and their tensors carry a-priori
error bounds against the exact real result, with no run-time cost (nothing is computed or checked
unless the user chooses to). The plan and its measurements are in `ai/notes/rounding_plan.md`;
this is the summary.

### What is stated

  - A bound has the form `|toReal computed - exact| ≤ C(data, n) u + C'(data, n) η`.
  - `toReal` comes from `ToReal R` (`NumLean/Interfaces/ToReal.lean`): the exact real number a value
    represents, `0` for `NaN` and `±∞`.
  - `u := unitRoundoff R = toReal machinePrec / 2` and `η := underflowBound R = toReal minSubnormal / 2`
    (`NumLean/Interfaces/Rounding/ROps.lean`). They are `2⁻⁵³` and `2⁻¹⁰⁷⁵` at `Float`
    (`Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`) and `2⁻²⁴` and `2⁻¹⁵⁰` at
    `Float32` (`Float32.unitRoundoff_eq_two_zpow`, `Float32.underflowBound_eq_two_zpow`), in
    `NumLean/Data/Scalars/Float64/Rounding.lean` and `NumLean/Data/Scalars/Float32/Rounding.lean`.
  - `γ k = k u / (1 - k u)` is `NumLean.Rounding.gamma u k` (`NumLean/Mathlib/Rounding/Gamma.lean`).

### Which facts are allowed (plan rule 1)

A fact about a float type is allowed iff it holds for every IEEE-conforming evaluation, in any
order, with or without FMA. So the library states:

  - bounds against `toReal`;
  - exactness of `neg`, `abs`, `max`, `min`, the comparisons, `floor`, `ceil`, `round` and `0 + a`;
  - finiteness facts.

It never states an algebraic identity that would pin the evaluation (associativity,
`axpy a x y = a * x + y`, `rfl` spec lemmas). There are no exact `Lawful*` arithmetic instances at
float storage; exact algebra stays at `ℝ` and `ℂ` (`Array` storage).

### The three tiers

  - **Tier 1, the standard model** for `+ - * /`: relative error `u` for `+ -`, relative `u` plus
    absolute `η` for `* /`. Proved for `Float` and `Float32`.
  - **Tier 2**: `sqrt`; the exact operations above (together with `floorInt`, `cellIndex` and
    `x - floor x`); correctly rounded literals (`OfScientific`) and `pi`. Also proved.
  - Tiers 1 and 2 are the class `LawfulRoundingROps` (`NumLean/Interfaces/Rounding/ROps.lean`).
    Complex scalars use `LawfulRoundingRCOps` (`NumLean/Interfaces/Rounding/RCOps.lean`); tensors use
    `LawfulRoundingTensorRingOps` and `LawfulRoundingComplexTensorRingOps`
    (`NumLean/Interfaces/Rounding/TensorRingOps.lean`,
    `NumLean/Interfaces/Rounding/ComplexTensorRingOps.lean`).
  - **Tier 3, the elementary functions** (`exp`, `log`, `sin`, `pow`, ...): `ElementaryFnAccuracy R`
    (`NumLean/Interfaces/Rounding/Elem.lean`), with one `ulpBudget` per function. It is an
    assumption and has no `Float` or `Float32` instance, because core calls opaque libm. Theorems
    that use these functions take `[ElementaryFnAccuracy Float]` as a hypothesis. `ℝ` is an instance
    with budget `0`.

### What is covered

**Classes and instances.**

  - `LawfulRoundingROps`: `ℝ`, `Float`, `Float32` (`NumLean/Data/Scalars/Real/Rounding.lean`, `Float64/Rounding.lean`, `Float32/Rounding.lean`).
  - `LawfulRoundingRCOps`: `ℂ`, `Complex64`, `Complex32` (`Real/Rounding.lean`, `Complex64/Rounding.lean`, `Complex32/Rounding.lean`, same directory).
    Complex multiplication is given as bounds only (its real and imaginary parts are two roundings
    each, and the exact formula would fix an evaluation). The norm form is
    `LawfulRoundingRCOps.norm_mul_error_le` (`NumLean/Interfaces/Rounding/RCOpsNorm.lean`):
    `‖(z * w)~ - z̃ * w̃‖ ≤ √2 γ₂ ‖z̃‖ ‖w̃‖ + √2 (2 (1 + u) η)`.
  - `ElementaryFnAccuracy ℝ` is the only tier-3 instance.
  - Kernels, `LawfulRoundingTensorRingOps` (componentwise; instances `Buffer Float`, `Buffer Float32`,
    exact at `Array ℝ`) and `LawfulRoundingComplexTensorRingOps` (norm form; instances
    `Buffer Complex64`, `Buffer Complex32`, `Array ℂ`). The instances are in the
    `TensorRounding.lean` modules next to them (`Real/`, `Float64/`, `Float32/`, `Complex64/`, `Complex32/`).
  - The real kernel fields (`NumLean/Interfaces/Rounding/TensorRingOps.lean`), `N` the number of
    summed terms, with the leading bound of each (the class docstrings have the full statements):
      - `tensorSum`: `γ(N-1) Σ |xᵢ|`;
      - `tensorDot`: `γ N Σ |xᵢ yᵢ| + (1 + γ(N-1)) N η`;
      - `tensorScal` and `tensorMul`: `u |·| + η` per entry;
      - `tensorAxpy` (and `tensorAxpySelf`): `γ 2 (|a xᵢ| + |yᵢ|) + (1 + u) η`;
      - `tensorGer`: `γ 3 (|α xᵢ yⱼ| + |Aᵢⱼ|) + …η`;
      - `tensorGemv` and `tensorGemm`: `γ(N+2) (|α| Σⱼ |Aᵢⱼ xⱼ| + |β yᵢ|) + …η`.
  - The complex bounds are in norm form with `√2 γ` constants (a complex product errs by at most
    `μ ‖·‖ ‖·‖ + κ` with `μ = √2 γ 2`, `κ = √2 (2 (1 + u) η)`). The exact constants are in the
    docstrings of `NumLean/Interfaces/Rounding/ComplexTensorRingOps.lean` and in the plan note.

**The norm.** `Tensor.rnorm_error_le` and `Tensor.rnorm_error_le_complex`
(`NumLean/Data/Tensor/Algebra/Rounding.lean`) bound `RNorm.rnorm x = √(x·x)` against the exact
Euclidean norm of the entries, from the dot-product law.

**Derived results.**

  - Matrix forms against Mathlib's `*ᵥ`, `*` and `dotProduct`, on `toRealVec`/`toRealMatrix`
    (`NumLean/Data/Tensor/Algebra/MatrixRounding.lean`): `Tensor.matVecMul_error_le` (entrywise
    `γ(N+2) (|A| |x|)ᵢ + …η`), `Tensor.matVecMul_sup_error_le`, `Tensor.matVecMul_euclidean_error_le`,
    `Tensor.matMul_error_le`, `Tensor.matMul_sup_error_le`, `Tensor.matMul_frobenius_error_le`,
    `Tensor.dot_error_le`; and the backward forms `Tensor.dot_backward` (`fl(x·y) = (x + Δx)·y + e`,
    `|Δxᵢ| ≤ γ N |xᵢ|`) and `Tensor.matVecMul_backward` (`fl(A x) = (A + ΔA) x + e`).
  - `logSumExp` and `softmax` are example algorithms, not operations
    (`NumLean/Rounding/LogSumExp.lean`, namespace `NumLean.Rounding`). They are max-shifted, with
    `Tensor.maxEntry` (`NumLean/Data/Tensor/MaxEntry.lean`). The naive versions `logSumExpNaive` and
    `softmaxNaive` are there too. The bounds `logSumExp_error_le`, `softmax_error_le`,
    `logSumExp_error_le_of_huge_spread`, `softmax_error_le_of_huge_spread`, `logSumExpNaive_error_le`
    and `softmaxNaive_error_le` take `[ElementaryFnAccuracy R]` (tier 3).
  - 1-D linear interpolation is `Rounding.linearInterp` (`NumLean/Rounding/LinearInterp.lean`): the
    clamped `ROps.cellIndex`, the exact fractional part `s - floor s`, and
    `linearInterp_error_le` (`γ 3 (M + L) + (1 + u) η`) and `linearInterp_error_le_of_perturb`
    (the same against the interpolant at a nearby real, plus `L |s - σ|`, the cell flip).

**The toolkit.** `NumLean/Mathlib/Rounding/` is pure `ℝ`: `IsRoundingModel`, `gamma`, `SumTree`
(with the orders `sequential` and `pairwise`) and `exists_backward_of_forward`. The bridge
`LawfulRoundingROps.isRoundingModel` lets a user's algorithm apply it. The `Float.Model` proofs
(correct rounding of the operations, floor, `OfScientific`, `sqrt`) are in
`NumLean/Data/Scalars/IEEE/`, generic in the format.

**Examples at `Float`**, with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵` filled in: `Tests/Rounding.lean`,
`Tests/TensorRounding.lean`, `Tests/MatrixRounding.lean`, `Tests/LogSumExp.lean`,
`Tests/LinearInterp.lean`.

**Not covered.**

  - `TensorScatterAddOps`: accumulation into colliding indices is order-dependent, so it has no law.
  - Complex division.
  - FMA: core has no model of it. The bounds hold with or without it for the Lean bodies, but the C
    kernels must not contract (above).
  - Compensated (Kahan) summation.
  - libm accuracy: tier 3 is assumed, not proved.
  - `ROps.floorInt` is model code, about 2 µs per element, so it stays off hot paths;
    `ROps.cellIndex` is the fast clamped index.

### Trust

  - The proofs are about Lean core's logical model of the floats, `Float.Model` (and `Float32.Model`).
  - The compiled code calls the C operators. Lean already trusts them to agree with that model; this
    library adds no assumption there.
  - The tier-3 functions are assumptions, as above.
  - The only other trusted code is the `implemented_by` C `floor`/`ceil`/`round`, see
    [`unsafe` views and trusted run-time code](#unsafe-views-and-trusted-run-time-code).
  - There are no axioms beyond the standard three: `Tests/Audit.lean` checks it at build time.

### Order independence and `-ffp-contract=off` (plan rule 5)

Every summation bound holds for any summation tree: a tree with `n` leaves has depth at most `n - 1`,
and the bound is `γ` of the depth. So the blocked and vectorized C kernels are covered as well as the
Lean bodies, provided no FMA contraction happens. The C files are compiled with `-ffp-contract=off`.
The flag stays in `lakefile.lean`, and the C files (`c/scalar_arrays.c`,
`c/complex64_tensor_ops.c`) say so in a comment.

### How to use a bound

Each bound assumes that the computed result is finite (`ROps.IsFinite r`). Test it at run time
(`ROps.IsFinite` is decided by `isFinite`, compiled to C `isfinite`) and pass the proof along. `safeAdd` is compiled in
`Tests/Rounding.lean`, with the `#guard`s that check it:

```lean
def safeAdd (a b : Float) :
    Option {r : Float // |toReal r - (toReal a + toReal b)| ≤
      unitRoundoff Float * |toReal a + toReal b|} :=
  if h : ROps.IsFinite (a + b) then
    some ⟨a + b, LawfulRoundingROps.add_error_le h⟩
  else none
```

Side conditions such as `(n + 2) u < 1` are closed by `norm_num` after rewriting `u` with
`Float.unitRoundoff_eq_two_zpow` (or the `Float32` version).

### What the bounds mean

  - **Consistency in precision.** The constants depend only on the data and `n`. As `u, η → 0` the
    computed result converges to the exact `ℝ` result, and the `ℝ` and `Array ℝ` instances
    (`u = η = 0`) are that limit.
  - **Worst case.** For sums `γ (n - 1) ≈ n u`, while typical (random-like) rounding errors grow like
    `√n u`, so the bounds are about `√n` pessimistic.
  - **Nothing is claimed when the result is not finite.**
