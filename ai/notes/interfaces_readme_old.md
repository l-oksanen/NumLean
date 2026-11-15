The naming convention is in `NumLean/README.md`; the rest of the former `NumLean/Interfaces/README.md` follows.

## Small static tensors (`SmallTensor`)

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
