# Compiling Lean bodies to the kernel language: `Tensor.ofFnK` and `compile_ofFn`

Status: merged into `kernel-port` (2026-11-22) and in the library: `NumLean/Kernel/OfFn.lean` (`Tensor.ofFnK`,
`OfFnKernel`), `NumLean/Kernel/OfFn/Compile.lean` (`compile_ofFn`), the translator in `NumLean/Kernel/OfFn/Internal/`.
The sections below are the record of the work, by date; "Next" is what is open.

## Goal

Run the bodies of `Tensor.ofFn` (and later `map`, sums, small tensors) as kernels of the kernel language, so that
the hot `ofFn`s of NumLeanAD's GradBench benchmarks run as compiled C on the host (and as one launch on a
device). Index types are compiled to integer arithmetic on positions, which the kernel runs in 32 or 64 bits.

## Decisions (with the user, 2026-11-22)

* A **meta-program**, not an `apply_rulesets` search: it has to be fast. The extension hatch is the step lemmas
  (one per construct, `Kernel/OfFn/Internal/Rules.lean`); a later step can let users tag their own.
* `Tensor.ofFn` stays as it is; **`Tensor.ofFnK`** is the kernel version (`Tensor.Lemmas.ofFnK_eq`:
  `ofFnK f = ofFn f`). Code chooses it explicitly (`det` probably keeps `ofFn`: its launches are small).
* **Concrete scalar for compiled code**: at `Float32`/`Float64` the kernel is compiled to C; generic code
  translates and proves, and runs through `KernelOps R`. How generic code reaches compiled code is open.
* `tanh`: to be added to the IR as a primitive later (not translated through `exp`, which would change the bits).
* Reverse mode: later.
* No fast path for `Tensor.ofFn` itself (a temporary hack).

## Design

* `OfFnKernel R f` (`Kernel/OfFn.lean`): an `ElemKernel .real`, its parameters, its input buffers, the proof that
  the work item `j` (launch over the axes of `J`) computes `f j`, and optionally its compiled code.
* `compile_ofFn` (`Kernel/OfFn/Compile.lean`, translator in `Kernel/OfFn/Internal/Meta.lean`) works in two passes:
  the first reads the body and collects parameters (closed subterms) and buffers (captured tensors); the second
  builds the IR and the proof from the step lemmas once the signature is known.
* Encodings: a scalar is itself; a natural `n` is `(n : Int)`; an index `t` is `((toFin t).val : Int)`; a
  decidable `p` is `decide p`. A pair index is kept as its components until a load needs its position, so
  `(i, j).1` costs nothing; the work item reads its components from the axes of the launch (`gaxis`, nested
  loops on the host, no division).
* At `Float32`/`Float64` inside a declaration `d`: the kernel is declared as `d.ofFnK_<i>` and compiled by
  `@[kernel_extern]` (`withExporting`, so it works in private and non-exposed definitions of a module).

## Status (phase 1, 2026-11-22)

Supported: `let` of scalars, `ite`/`dite`, `+ - * /`, `neg`, `ROps.exp/log/sqrt/sin/cos/abs/min/max`, numeric
literals, reads of captured tensors of scalars over any index type (typed and untyped multi-indices
`W[i, 0, 0, j]`), on indices pairs and projections, `Fin.val/succ/castSucc/mk`, `if`; naturals `+ - * / %`;
comparisons on `Nat`, `Fin`, scalars; `¬ ∧ ∨`; unfolding of other definitions. Launch index types: `Fin n` and
products of them.

Tests: `Tests/Kernel/OfFn/Compile.lean` (GradBench bodies in every model, one at `Float64` with compiled code,
the error message). Benchmark and bit-for-bit check: `Benchmarks/OfFnKBench.lean`.

### Measurements

AMD Ryzen 9 9950X3D, one core (`taskset -c 5`), load ~3–6 (other agents running), `lake build ofFnKBench`,
median of 31, ns per element; `ofFn` is `Tensor.ofFn` with the same body. Every result bit-identical.

| case | size | `ofFn` | `ofFnK` | speed-up |
|---|---|---:|---:|---:|
| `2 · A[i, j]` | 64×64 | 2.20 | 0.32 | 6.8× |
| `2 · A[i, j]` | 1000×1000 | 2.22 | 0.35 | 6.3× |
| transpose | 1000×1000 | 2.26 | 0.64 | 3.6× |
| `det` minor | 101×101 | 2.76 | 0.41 | 6.7× |
| `det` minor | 4×4 | 4.38 | 10.63 | 0.41× |
| `ode` | 10⁶ | 0.70 | 0.52 | 1.3× |
| `lstm` cell | 10⁶ | 6.58 | 5.68 | 1.2× |
| any | 1 element | 30 ns | 110–240 ns | |

So: large launches over pair indices gain 3.5–7×; one-dimensional bodies gain little (their `ofFn` is already
a tight loop; `cell` is dominated by `exp`). **A launch had a fixed cost of about 100–200 ns** (the test of the
plan, building the parameter tuple and the buffers), which lost below ~10–100 elements.

**Fixed cost, 2026-11-22 (second commit).** `OfFnKernel` holds the launch itself (`result`, with
`result_eq : result = kernel.run params ins J`), and at `Float32`/`Float64` `compile_ofFn` writes there the
launch of the C on the operands (`X.launch<p>` of `@[kernel_extern]`: the straight-line test and one call; no
tuple, list or closure), wrapped by `Compile.ofLaunch` (a view as `J`); `Tensor.ofFnK` is `@[inline]`, so the
tuples of the structure are dead code. The buffers are passed as `AnyBuf.ofTensor (flatT x)`. Same machine:

| case | size | `ofFn` | `ofFnK` before | `ofFnK` now |
|---|---|---:|---:|---:|
| any | 1 element | 30 ns | 110–240 ns | 40–60 ns |
| `det` minor | 4×4 | 4.38 | 10.63 | 3.75 |
| `det` minor | 11×11 | 2.89 | 1.98 | 0.91 |
| `2 · A[i, j]` | 3×5 | 4.00 | 11.33 | 4.00 |
| `2 · A[i, j]` | 64×64 | 2.21 | 0.32 | 0.29 |

Break-even is now about 10–15 elements. What is left of the fixed cost: the straight-line test of the launch
(the integer bound and the bounds of the loads; both are known from the typed source and could go), the zero
fill of the fresh output, the call.

## Phase 2, first part: folds (2026-11-22)

* `let s := Fin.foldl n g init; b` with a scalar accumulator is `let mut acc := init; for i in [0:n] do
  acc := g acc i` (`Compile.Lemmas.foldl`), in the order of the fold, so the bits are the fold's. The loop variable
  is an index local (`int`, the position of `i : Fin n`); `n` may depend on the work item (`sum j.val …`).
* A fold inside an expression is made a `let` of the body first (`findFold?`, the same term up to `zeta`), and a
  fold behind definitions (`sum n f`) is unfolded to the fold first (`unfold?`).
* `@[kernel_rewrite]`: equations `lhs = rhs` that `compile_ofFn` applies first (`simp only` with them, `let`s
  kept); the translation is then proved through the equation. This is how a library hands its own loops to the
  translator (NumLeanAD's `sum`, over `for_all_fast`, needs `sum n f = Fin.foldl n (fun s i => s + f i) 0`).
* The body of a loop is a statement that sets the accumulator (`compileStmt`, lemmas `stmtRet`, `stmtLet`,
  `stmtFold`, `loopFold`): `let`s in it are locals, folds in it are nested loops. A `let` inside an expression is
  floated out first (`floatLet?`, the same term up to `zeta`; out of a loop when it does not use the loop's
  variables), and bodies are beta-reduced.
* Nested folds, `sum m fun j => let t := A[i, j]; t * sum n fun k => B[j, k] * t`: 5.9× faster than `ofFn` at
  100 × 100×100 (bit-identical; under load ~9, so absolute numbers of that run are ~1.5× higher).

Measurements (same machine, load ~7, median of 21, ns per element, bit-identical):

| case | size | `ofFn` | `ofFnK` | speed-up |
|---|---|---:|---:|---:|
| kmeans distances `Σ_l (P[i,l] − C[j,l])²` | 1000×50, d = 10 | 13.43 | 2.09 | 6.4× |
| kmeans distances | 10000×100, d = 64 | 122.59 | 13.23 | 9.3× |
| gmm `qTimesX` | d = 64 | 91.41 | 31.25 | 2.9× |
| gmm `qTimesX` | d = 1000 | 1386.71 | 479.64 | 2.9× |

## Phase 3: small tensors (2026-11-22)

* **Scalarized.** A small tensor of a literal shape is kept as its components: one scalar node per position `k`
  with the value `x.getFlat ⟨k, _⟩` (`compileSmallComp`; lemmas `stAdd`, `stSub`, `stNeg`, `stSMul`, `stConst`,
  `stOfFn1`, `stOfFn2`, `stIte`, `dot_eq_sumFn`). A read `x[k]` at a literal index translates the component `k`
  only. `dot` is the left-associated sum of `sumFn`, which is NumLean's `unrolledSum` up to 16 components, so the
  bits are the same. `cross₃` is unfolded (its `match` on the literal dimension reduces).
* **`let`s of small tensors** are one local `real[s]` of the kernel (`vofFn` of the components,
  `Lemmas.vofFn`), read by `comp` (`Lemmas.stVar`).
* **Small tensors as elements**: `KernelElem X R` (instances for `R` and `SmallTensor R s`) generalizes
  `OfFnKernel`/`Tensor.ofFnK` to `Tensor (SmallTensor R s) J`, a kernel of `real[s]` (`ElemKernel.runArr`). On the
  host the C runs through `ElemKernel.runArrHost` (the general launch, not the direct one: `@[kernel_extern]`'s
  direct launches are for outputs of reals only).
* **`prepare`**: the user's definitions in the body are inlined before the translation (not the known heads, not
  instances, projections, `match`es; not closed subterms, which are parameters), so their `let`s are `let`s of the
  kernel and shared, instead of substituted into every component.
* **Compile time.** ba's whole reprojection (`project` with `rodrigues`, `cross₃`, distortion) took ~15 s to
  translate; now 2.9 s: syntactic abstraction instead of `kabstract` (whose `isDefEq` unfolds a float's small tensor
  storage family), `isScalar` at reducible transparency, caches of the arities and heads of the step lemmas,
  `evalEq`, `getFlat` targets, `Fin` literals and the small-tensor lemmas built with `mkAppN` (no unification).
  The rest is `mkAppOptM` in `node` (1.4 s). The `@[kernel_extern]` handler runs without the heartbeat limit (its
  checks reduce the kernel).

Measurements (load ~3–6, ns per observation, bit-identical): ba reprojection error per observation (camera and
point by `i % (n + 1)`, not a `LookupMap`): 1000 obs 50.7 → 23.5 (2.2×), 100000 obs 51.9 → 22.3 (2.3×); 1 obs
370 → 920 and 10 obs 56 → 98 (the general launch costs ~0.9 µs).

## Phase 3, continued (2026-11-22)

* **Folds with a small accumulator**: the fold lemmas (`forLoop_foldl`, `loopFold`, `foldl`, `stmtFold`) take
  any accumulator type `σ`; a small accumulator is one local `real[s]`, and the body of the loop assigns a `vofFn`
  of the components (`compileStmt e k kind`, `Kind`, `kindOf?`, `valueOf`).
* `matVecMul`, `matMul`, `ddot`: nothing to add: `prepare` unfolds `unrolledSum` at the literal length to the
  explicit sum, which is the same order (bit for bit).

| case (ns per work item, bit-identical) | size | `ofFn` | `ofFnK` | speed-up |
|---|---|---:|---:|---:|
| `Σ_j w[j] • X[i, j, :]`, accumulator `R^⟦3⟧` | 10000, m = 4 | 27.6 | 2.5 | 11.0× |
| same | 10000, m = 32 | 85.3 | 13.9 | 6.2× |
| `matVecMul` 3×3 per item | 100000 | 22.0 | 2.5 | 8.7× |
| `cross₃ X[i] Y[i]`, `X Y : Tensor (R^⟦3⟧) (Fin n)` | 100000 | 22.2 | 1.9 | 11.8× |

* **Reads of captured tensors of small tensors** `x[t]`: the buffer is the flat storage `Tensor.flat (flatT x)`
  (reals, no copy), and component `k` is the load at `N * toFin t + k` (`Lemmas.stLoad`, through
  `getFlat_getElem_ofFlat`); so the direct launch still applies.

## Lookup maps (2026-11-22)

`plan/index-storage-plan` (LookupMap on `IndexArray`) merged into this branch (one conflict, the trusted
allow-list). `map.get i` is a load of an input buffer of integers `AnyBuf.ofLookupMap map`
(`Kernel/OfFn/Internal/Lookup.lean`): entries `table[j]`, range `[0, n]` (so `Kernel.bound` bounds every index
read through it), storage the table's 32-bit words read as `Int32` without a copy (`Buffer.asInt32`, for
`n ≤ 2 ^ 31`; beyond, 64-bit words that no compiled text reads, and the launch runs the semantics). Step lemma
`Compile.Lemmas.lookupGet`. A kernel with a buffer of integers has no launch on its operands (`Host.plainSig`):
it runs through `runHost`/`runArrHost`.

| case (ns per work item, bit-identical) | size | `ofFn` | `ofFnK` | speed-up |
|---|---|---:|---:|---:|
| ba reprojection, camera and point by `LookupMap` | 100000 | 30.8 | 19.0 | 1.6× |
| same | 1 | 80 | 590 | 0.14× (the general launch) |
| gather `X[obs.get i, j]` | 10⁶×3 | 1.41 | 0.79 | 1.8× |

Next for this: the launch on the operands with buffers of integers (`plainSig`, `addPlain` in `Host/Attr.lean`).

## Compile time (2026-11-22, second look)

Measured on ba's whole reprojection at `Float64` (one `ofFnK`): the translation and its proof take ~120–150 ms;
**`@[kernel_extern]`'s handler took ~1000 ms**, all native (the library is loaded as a plugin: precompiling changes
nothing here). Its parts at one scalar: the checks and analyses ~140 ms, the plan and the test text (elaborated from
generated Lean text, an `rfl` equation) ~125 ms, the two C texts and their externs ~195 ms, the launch on the
operands (`addPlain`) ~190 ms. Done: `Opts.only` (not in the attribute's syntax) compiles the code of one scalar
only; `compile_ofFn` asks for the scalar of the call: the handler 1000 → 650 ms per kernel, the benchmark module
(~25 `ofFnK`) 11.8 → 9.4 s. The rest is the attribute's design (generated Lean text, `rfl` checks); left for the
`kernel-backend` rework of the registration (`HasCode`).

## Next

0. Done: the direct launch for kernels of `real[s]` (`Host.plainSig` accepts an output of small arrays: its
   storage is a buffer of reals; `Compile.ofLaunchArr`, `ofLaunchArr_eq`). ba's reprojection, ns per observation:
   1 obs 190 → 140, 10 obs 57 → 38, 1000 obs 52.4 → 23.0. `lake test` passes (exit 0). Left: the rest of the
   compile time: see "Compile time" above (the translation is no longer the cost).
1. (Partly done.) The rest of the fixed cost: the run-time test (bounds known by typing), the zero fill. For
   tiny launches, a Lean-native lowering of the same IR.
2. Phase 2, rest: the launch on the operands for kernels with buffers of integers (`Host.plainSig`, `addPlain` in
   `Host/Attr.lean`; reads through a `LookupMap` work, through the general launch, see "Lookup maps"). The
   `@[kernel_rewrite]` equation of NumLeanAD's `sum` belongs in NumLeanAD.
3. Phase 3, rest: small tensors at non-literal indices (`comp` of an IR value), ranks above 2, small-tensor `let`s
   inside loop bodies (`compileStmt` substitutes them), vector loads (`loadv`) for the components of `x[t]`.
4. Done for `tanh` (`Lib.tanh`, `__builtin_tanh` on the host). The other `ROps` functions the same way when
   needed; other leaf index types (`Idx`, `FinHTuple`).
5. Phase 4: reverse mode of compiled kernels (with NumLeanAD's pattern kernels).
