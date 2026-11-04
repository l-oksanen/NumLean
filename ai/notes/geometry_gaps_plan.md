# Geometry gaps: step 0 of SciLeanGeometry (2026-11-02)

What the SciLeanGeometry predicate plan (`g1_predicates_plan.md`, in that repository) needs from
NumLean: generic cross product and permanent, elementwise min/max, exact scalars (`ℚ` and
`AdaptiveFloat`, Shewchuk's floating-point expansions) as `STensor` scalars, and a reusable
code-generation check and C-baseline harness. Source of the decisions: `~/Documents/PersonalManager/projects/SciLeanGeometry.md`.

Base: master at or after `c294301` (STensor v2, C3, C4 merged). Never `lake update`, never `lake clean`,
never build Mathlib (it is cached).

## Checked on master, 2026-11-03 (Lean `v4.35.0`, `e72a442`), updated after Phases 1 to 5

The facts below were checked on master before Phase 1; lines changed by Phase 1, 2, 3 or 4 say so, and
`### Phase 1 decisions`, `### Phase 2 decisions`, `### Phase 3 decisions` and `### Phase 4 decisions`
record the names. Phase 5 added the benchmark (`Benchmarks/AdaptiveFloatDetBenchmark.lean`) and
documentation, and no library API.

- `RingOps ℚ` and `LawfulRingOps ℚ` **already exist** (through Mathlib's field instance). Do not add
  them. `ToReal ℚ` did not exist; Phase 1 added it (`instToRealRat`, `toReal_rat` in
  `NumLean/Interfaces/ToReal.lean`).
- `STensor.det` (`Data/STensor/Det.lean`) needs only `Add Sub Mul Zero One`, is generic in `n`, and
  compiles to straight-line code up to `h(4, 4)`. `STensor.dot` exists. Phase 1 added the cross product
  (`Data/STensor/Cross.lean`), `perm` (`Perm.lean`) and elementwise `min`/`max`/`abs`
  (`Elementwise.lean`).
- `STensorOps` instances: `ℝ`, `Float32`, `Float64`, (Phase 1) `ℚ` through `instSTensorOpsRat`, and
  (Phase 4) `AdaptiveFloat F` through `instSTensorOpsAdaptiveFloat`
  (`STensor.packedOps (Array (AdaptiveFloat F))`).
  `STensor.Packed` is the fallback storage of the generated families and already has the laws of
  `read`/`ofFn`.
- EFTs (`Data/Scalars/IEEE/ErrorFree.lean`), generic in `[ROps F] [IEEEBinary F]`. `twoSum_spec` needs
  finiteness and the margin `2 |a|, 2 |b| ≤ maxFinite F`, no underflow hypothesis. `twoProd_spec` needs
  `a b = 0` or `exactProductBound F ≤ |a b|`, where `exactProductBound F = 2 ^ (emin F + 2 p - 1)`, so
  `2 ^ (-969)` at `Float64`. The grid vocabulary is `Mathlib/Rounding/ErrorFreeGrid.lean`.
- Phase 3 added `AdaptiveFloat F` (`NumLean/Data/Scalars/AdaptiveFloat/`) with `ofFloat`, `grow`, `eval`,
  `sign`, `Nonoverlapping`, the computable `isNonoverlapping`, and `grow_spec` (Shewchuk's Theorem 10, proved
  without a tie rule). The grid vocabulary (`OnGrid`, `BelowGrid`, `magSum`, `Nonoverlapping`) is in
  `Mathlib/Rounding/Nonoverlapping.lean`. Phase 4 builds on these; the owner settled the gradings on
  2026-11-04, see `## Phase 4`.
- Phase 4 added `sum`, `neg`, `sub`, `scale`, `mul`, `Within` (with `ProductExact`, `FitsMargin`,
  `GrowBudget`), `InputRange` with `SupportsDegree`, the scalar instances on `AdaptiveFloat F`, and the exact
  `det` and `perm` for every `n`; see `### Phase 4 decisions`.
- The rounding model breaks ties in any way (`IsNearestFloat`), so nothing here may assume
  round-to-even.
- Phase 2 replaced the old checks. IR checks: `NumLean/Meta/CodegenCheck.lean` (moved from
  `Tests/STensorIR.lean`). C and machine-code checks: `scripts/codegen_check.py`, with the specs in
  `Benchmarks/CBaseline/`; the two hard-wired scripts `Benchmarks/fmaCodeCheck.py` and
  `Benchmarks/doubleDoubleLoopCheck.py` are deleted. Pinned, load-gated C-baseline runs:
  `scripts/c_baseline.sh`; `Benchmarks/fmaBenchmark.sh` and `Benchmarks/doubleDoubleBenchmark.sh`
  remain.

## Design rules (fixed)

1. **Generic, specializations proved.** Generic in the dimension and in the scalar. A specific
   dimension is a proved specialization of the generic definition, not a second definition. As `det`,
   not `det2`/`det3`.
2. **One recipe for exact scalars.** `ℚ` and `AdaptiveFloat F` get their `STensorOps` from one definition
   (packed storage at every shape), not two copies. No generic instance on all scalars: the family is
   an `outParam`, and a fallback would be incoherent with the float families.
3. **`AdaptiveFloat` has no `LawfulRingOps`.** Representations are not unique, and exactness is conditional
   on the range. The exact statement is about `eval`, under the predicate of Phase 4. Do not state
   ring identities on `AdaptiveFloat F`.
4. **Float facts.** Order-independent facts only, except the named exact algorithms (`twoSum`,
   `twoProd`, Grow-Expansion), whose exact evaluation is what `-ffp-contract=off` is for. No identities
   on `+`/`*` at `F`.
5. **Run time.** No new boxing on the `Float64` path. The exact path may allocate but uses packed
   storage (`Buffer F`, not `Array F`). Check the generated C of every new hot operation.
6. **Reuse before define.** Search NumLean and Mathlib for each helper first (`Fin.foldl` sums,
   `unrolledAltSum`, `SignType`, `crossProduct`, 2^k scaling, a float-to-`ℚ` map). Duplicates are
   defects.
7. **Statements.** Named binders before the colon, shared binders in `variable`, full types in APIs,
   `x[i]`/`x[i, j]` with `Nat` indices as the simp normal form, `IsFinite x` rather than `= true`, named
   bound functions rather than inline arithmetic.
8. **No moves without a table.** A moved or renamed declaration is changed everywhere, with no alias,
   and recorded in `### Removed names`.
9. **No `expansion` in names** (owner, 2026-11-03). Shewchuk's floating-point expansion is the type
   `AdaptiveFloat F`, with namespace `AdaptiveFloat` (`grow`, `eval`, `sign`, `Within`, `ofFloat`), module
   `NumLean/Data/Scalars/AdaptiveFloat/` and docs under that name; the word clashes with too many other
   things. Name Shewchuk's expansions once in the module docstring so the concept stays searchable. Where
   a phase heading says `Expansion`, read `AdaptiveFloat`; Shewchuk's algorithm names (Grow-Expansion,
   Scale-Expansion) stay as references to the paper.

## Phase 1: Small tensor operations, exact scalars [done]

- **Cross product, generic.** The generalized cross product of `n` vectors in dimension `n + 1`: the
  vector of signed cofactors of the `n × (n + 1)` matrix, computed by the same `detUnrolled` minors as
  `det`, built on the component function so no minor `STensor` exists. Laws:
  `dot (cross v) w = det` of the matrix with rows `v` and `w`, under `[CommRing R]`, and orthogonality
  to each `v i`. Specialization: the binary form at `n = 2` equals Mathlib's `⨯₃` through `vecEquiv`,
  and at `Float64` is straight-line code (6 multiplications, 3 subtractions, one constructor, no
  closure), checked in the IR. The planner picks the name of the binary form; it must not create a
  second definition.
- **Permanent, generic.** `STensor.perm`: the Laplace recursion of `det` with every sign `+`, sharing
  the unrolling mechanism (`detFn`/`detStep`) rather than copying it, straight-line up to `h(4, 4)`.
  Law: at `ℝ` it is `∑ σ, ∏ i, A i (σ i)` (Mathlib's `Matrix.permanent` if available). It is the
  magnitude a determinant filter needs. Also elementwise `STensor.abs`.
- **Elementwise `min`, `max`.** On `STensor R s`, written once through `ofFn` with `[Min R]`/`[Max R]`
  or `ROps.min`/`ROps.max`, whichever the scalars actually provide. `@[simp]` laws in `x[i]` form. At
  floats, the finiteness and `toReal` facts from the exact `toReal_min`/`toReal_max`. NaN behaviour
  documented, not changed.
- **Exact family.** One definition of `STensorOps R (fun s => STensor.Packed Ks s.numel)` from
  `[ArrayType Ks R]`, using the `Packed` laws; instance at `ℚ`. `ToReal ℚ` (the cast, with `ofReal`
  through `ToReal.invFunOfZero`).
- **The bridge to `ℝ`.** `STensor.toReal` componentwise (reuse what `Convert.lean` has), and `det`,
  `perm`, `dot`, `cross` commute with a map preserving the ring operations
  (`toReal (det A) = det (A.toReal)` at `ℚ`, from one generic lemma). A correctly dyadic
  `toRat : F → ℚ` with `(toRat x : ℝ) = toReal x` for finite `x`, unless it already exists.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; a test computes `det` of
`h(3, 3)` and `h(5, 5)` at `ℚ` and checks exact values; `cross` matches `det` at `ℚ` and `ℝ`; IR checks
of binary `cross`, `perm` at `h(3, 3)`, `min` at `Float64` pass; axiom check standard only.

### Phase 1 decisions

Phase 1 is done: every item above is delivered and the exit criterion holds. Names as written; no name
was moved or removed (the only removals are the two test-local `ℚ` `STensorOps` instances, replaced by
the global one).

- **Cross.** The binary form is `cross₃` (`STensor R h(3)`), and `cross` takes `STensor R h(n, n + 1)`;
  both are applications of the one definition `crossFn`. The cofactor sign is `(-1)^(n + j)`, with
  `w` as the last row of the matrix in `dot_cross`; for `n ≥ 2` the odd sign is realized by swapping
  two columns of the minor (`swapFirstTwo`), so there is no `Float.neg` (one at `n = 1`). The
  statement vocabulary is `snocRow A w` (the rows of `A`, then `w`) and `row A i` (row `i` as a vector):
  `dot_cross : (cross A).dot w = (snocRow A w).det` under `[CommRing R]`, and
  `dot_cross_row : (cross A).dot (row A i) = 0`.
- **Permanent.** `perm` shares `detUnrolled` through `addAsSub` (`+` as the `Sub` of the Laplace
  recursion), so `permFn` is `detFn` at that `Sub`. A `sum` parameter on `detStep` was rejected: it
  would change `det`'s definitions and their laws for no gain. `Matrix.permanent_succ_row_zero` and
  `RingHom.map_permanent` (declared as `_root_.RingHom.map_permanent`, like Mathlib's
  `RingHom.map_det`) are in `NumLean/Mathlib/LinearAlgebra/Matrix/Permanent.lean`.
- **`min`/`max`/`abs`** use `ROps`, since only those carry `toReal_min`/`toReal_max` at floats and
  core's `Min Float` is not NaN-propagating; so they do not apply at `ℚ`, which has no `ROps`.
- **Exact family.** `ℚ` has no `ByteRepr`, so it stores in `Array ℚ` (`instSTensorOpsRat`, from the
  one definition `packedOps`).
- **Bridge to `ℝ`** (`NumLean/Data/STensor/Map.lean`). `STensor.map f x` is the componentwise map
  between families (`protected`), and `STensor.toReal` is `x.map ToReal.toReal` (also `protected`).
  The generic commutation lemmas `map_det`, `map_perm`, `map_dot` and `map_cross` are stated under
  `f : R →+* S` between `CommRing`s, with `matrixEquiv_map` and `vecEquiv_map` behind them;
  `matrixEquiv_map` is stated with `Matrix.map`, because `RingHom.mapMatrix` is square-only. The `ℚ`
  corollaries are one line each: `toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`.
- **`toRat`.** `IEEEBinary.toRat` reuses `bitsValue` (no new decoder) and `cast_toRat` holds with no
  finiteness hypothesis (`0` for NaN and `±∞`, like `toReal`); it is slow, for tests and cold paths.
- **Open items for later phases.** `NumLean/Interfaces/README.md` (around the exact-scalars remark) still
  says a test needing `ℚ` declares a module-local `STensorOps ℚ`; that is false now (`instSTensorOpsRat`),
  and Phase 5's docs item corrects it. The IR helper `countIn` is copied across the IR tests, and the
  test-local `hilbert` in two test files; Phase 2's IR API absorbs `countIn`. `Tests/STensorAxioms.lean`
  pins the Phase 1 laws with `#guard_axioms`; later phases add theirs there.

## Phase 2: The code-generation check library [done]

- **IR API.** Move `Tests/STensorIR.lean` to the public module
  `NumLean/Meta/CodegenCheck.lean`, importable downstream. Port its users; no alias. Keep
  `assertIRHas`, `assertIRLacks`, the `family` and `boxed` options. Add one named preset,
  `assertHotPath decl (allow := […])`, for the standard list: no `ctor_`, no `lean_alloc*`, no
  `box`/`unbox` of a float, no `app`/`pap`, no `Nat` arithmetic, with the listed cold calls allowed.
- **C API.** One script `scripts/codegen_check.py` replacing the hard-wired parts of
  `Benchmarks/fmaCodeCheck.py` and `Benchmarks/doubleDoubleLoopCheck.py` (both become configurations
  of it, or are deleted): input a generated `.c` and a spec (function-name regexes, forbidden calls,
  allowed cold calls). It checks: forbidden calls per function, allocation-free fast path, no libm
  `fma` call when `-mfma` is set, no fused instruction in machine code where the C has no `fma`. Exit
  code non-zero with the function and the offending line. Python stdlib only, run with `python3 -I`.
- **C-baseline harness.** `scripts/c_baseline.sh`, generalized from `Benchmarks/fmaBenchmark.sh`: pinned
  core, idle and load gate, alternating sides per round. Takes a Lean executable and a C executable
  speaking one line format (`kernel`, `n`, `ns_per_op`); C compiled with the flags Lean uses for C
  plus `-mfma -ffp-contract=off`. Reports the ratio per kernel, compares it with a budget file
  (`kernel`, `max_ratio`, `reason`), and appends one JSON line per run to `perf/kernels/<bench>.jsonl`.
  A budget failure is a non-zero exit; **it is never run from the workflow checks**, since parallel
  builds skew timings, and a phase records a run made on an idle machine or says it did not make one.
- **Worked example.** The STensor FEM and P2P benchmarks and the existing FMA benchmarks go through the
  harness and the C checker, so the library is exercised on real kernels before anything depends on it.
- **Docs.** One page `ai/skills/lean-performance/codegen-checks.md` (or the existing skill's layout): how
  a downstream package uses all three, including the required `-mfma -ffp-contract=off`.

**Exit criterion:** the moved IR tests pass; the C checker fails on a deliberately bad fixture function
and passes on the FMA and double-double loops; a test covers `assertHotPath`; one harness run recorded.

### Phase 2 decisions

Phase 2 is done: every item above is delivered and the exit criterion holds (item-by-item evidence at the
end of this section). The old scripts `Benchmarks/fmaCodeCheck.py` and `Benchmarks/doubleDoubleLoopCheck.py`
are deleted (rows in `### Removed names` below), not kept as aliases.

- **Final names.** `NumLean.CodegenCheck` (`NumLean/Meta/CodegenCheck.lean`): `containsStr`, `irOf`,
  `irDeclsOfFamily`, `irOfFamily`, `assertIRHas`, `assertIRLacks`, `countIn`, `hotPathViolations`,
  `assertHotPath`.
- **Namespace.** The IR helpers live in `NumLean.CodegenCheck` (module `NumLean/Meta/CodegenCheck.lean`),
  imported with `public import` and `public meta import`; its only import is
  `Lean.Compiler.IR.CompilerM`, so downstream packages need no Mathlib. `countIn` (default `family := true`,
  `boxed := false`) replaces the eight test-local copies.

- **C-baseline harness** (`scripts/c_baseline.sh`, `Benchmarks/CBaseline/c_baseline.h`; usage in the script
  header). `scripts/c_baseline.sh --bench NAME --lean 'CMD' (--c 'CMD' | --c-src FILE.c) --budget FILE
  [--rounds 8] [--cpu 11] [--out perf/kernels/NAME.jsonl]`. It is never run from workflow checks or tests
  of a phase (parallel builds skew timings); the self-test `Tests/CodegenFixtures/run.sh` uses fake sides
  and makes no measurement of value. A line with `gated: false` that a phase quotes must be flagged as
  ungated here, and the owner re-runs it on an idle machine when the numbers must be relied on.
  - *C side.* `--c-src` is compiled with `leanc -O3 -DNDEBUG -mfma -ffp-contract=off -o OUT FILE.c -lm`
    in a temporary directory outside the repository (never `.lake`). `leanc` is the toolchain's clang
    (23.1; the system clang is 18.1.3) with Lean's flags, but has no libc headers, so
    `Benchmarks/CBaseline/c_baseline.h` declares `printf`, `dprintf`, `malloc`, `free`, `strtoul`,
    `clock_gettime`, `fma`, `fmaf`, `sqrt` by hand and provides `now_ns()` and
    `print_line(kernel, n, ns_per_op)`.
  - *Line format.* Each side prints on stdout only lines `kernel n ns_per_op` (three whitespace-separated
    fields; `kernel` in `[A-Za-z0-9_.-]+`, `n` a positive integer, `ns_per_op` a decimal number);
    everything else goes to stderr. Any other stdout line, a non-zero exit status, an empty stdout, a
    repeated (`kernel`, `n`), or a set of (`kernel`, `n`) that differs between the sides or the rounds is
    an error.
  - *Budget format.* Lines `kernel max_ratio reason...` (`max_ratio` a positive number, the reason
    required); blank lines and `#` comments are allowed. A measured kernel without a budget line, or a
    budget line without a measurement, is an error.
  - *Rounds.* An even number of rounds (an odd one is an error), the sides alternate: Lean first on even
    rounds, C first on odd rounds, each pinned with `taskset -c CPU`. Before a round the gate waits for
    both threads of the core of CPU to be at most `GATE_BUSY` (default 3) percent busy over 3 s of
    `/proc/stat` and the 1-minute load below `GATE_LOAD` (default 6), for at most `GATE_TRIES` (default
    40) tries 10 s apart; `GATE_TRIES=0` skips the gate. A round whose gate never opens runs anyway,
    ungated. The per-kernel result is the median over the rounds of the per-round ratio lean/c, with the
    median ns of each side.
  - *Exit codes.* 0: every kernel within its `max_ratio`. 1: a budget failed; the JSON line is still
    appended, with `ok: false`. 2: bad usage or bad output (including budget mismatches); nothing is
    appended.
  - *JSON line* appended to `--out` (default `perf/kernels/NAME.jsonl`, directory created): `time` (UTC),
    `bench`, `commit`, `dirty` (true when the tree differs from HEAD outside `perf/kernels/`), `gated` (true exactly when every round passed the gate), `rounds`,
    `rounds_gated`, `cpu`, `load_max` (largest 1-minute load seen at a gate), `c_flags` (empty for
    `--c`), `lean_cmd`, `c_cmd` (for `--c-src` the compile command with `OUT` for the executable), `ok`,
    and `kernels`: objects `kernel`, `n`, `lean_ns`, `c_ns`, `ratio`, `max_ratio`, `ok`.

- **C checker** `scripts/codegen_check.py` (Python standard library only, run with `python3 -I`; usage and
  the spec format are in its docstring). Spec fields: top level `c`, `object`, `mfma` (default true),
  `machine` (default true), `groups`; per group `name`, `functions`, `exclude`, `scope` (`function` or
  `loop-body`), `forbidden`, `alloc_free`, `allowed_cold` (`call`, `max`, `reason`). Unknown keys are an
  error, and a group that selects no function fails. Exit codes 0, 1 (a check failed, reported as
  `<file>:<line>: <function> [<group>]: <what>: <source line>` on stderr) and 2 (bad usage, invalid spec,
  missing file or `objdump`). `alloc_free` (default true; false drops the always-forbidden `lean_alloc*`,
  `lean_mk_*`, `lean_box_float*`) was added beyond the plan, because the FMA benchmark's `map2P` loops
  build tuples and would otherwise fail the allocation-free check.
- **`Benchmarks/CBaseline/`.** `c_baseline.h` (hand-written prototypes, `now_ns`, `print_line`; Linux only);
  `fma.c`, `fma.budget`, `fma.spec.json`; `stensor_fem.c`, `stensor_fem.budget`, `stensor_fem.spec.json`;
  `stensor_p2p.c`, `stensor_p2p.budget`, `stensor_p2p.spec.json`; and `double_double.spec.json` only.
  The double-double loops go through the C checker, but they have no C baseline, no budget and no harness
  run (`Benchmarks/doubleDoubleBenchmark.sh` remains their timing).
- **`--lines` mode.** `fmaBenchmark --lines [n [runs]]`, `stensorFemBenchmark --lines [trials [n [reps
  [seed]]]]` and `stensorP2PBenchmark --lines [trials [n [reps [seed]]]]` print only the library side, as
  `kernel n ns_per_op` lines on stdout and `guard <kernel> <bits>` on stderr (equal bit for bit with the
  C side). The output without `--lines` is unchanged. The FEM and P2P input construction moved into
  `Inputs n` and `mkInputs`/`mkTensors n seed`, shared by both modes. The Lean command given to the
  harness must put `.lake/build/lib` on `LD_LIBRARY_PATH` (`env LD_LIBRARY_PATH=.lake/build/lib ...`).
- **Self-test.** `Tests/CodegenFixtures/run.sh` (with `loops.c`, `fused.c`, the specs, `fake_lean.sh`,
  `fake_c.c`, `fake.budget`) is a self-test of the C checker and the harness outside `lake build`; it
  exits 0 and prints ok lines. It makes no measurement of value.
- **Docs page** `ai/skills/lean-performance/codegen-checks.md` (linked from `NumLean/Interfaces/README.md`):
  a complete module snippet for the IR API (compiled with `lake env lean`), the spec format, the harness and
  the required `-mfma -ffp-contract=off`. Downstream use: the scripts are at
  `.lake/packages/NumLean/scripts/` (`python3 -I .lake/packages/NumLean/scripts/codegen_check.py ...`,
  `.lake/packages/NumLean/scripts/c_baseline.sh ...`), run from the downstream package's root. `--spec`,
  `--c`, `--object`, `--budget`, `--c-src`, `--out` and the spec's `c` are relative to the working
  directory, so `c` is the downstream package's own `.lake/build/ir/...c` and records land in its
  `perf/kernels/`. `--c-src` finds `c_baseline.h` from the script's own location, so a downstream C file
  only needs `#include "c_baseline.h"`. The shared library of the Lean side is under NumLean's own build
  directory (`LD_LIBRARY_PATH=.lake/packages/NumLean/.lake/build/lib`). **The downstream commands are
  untested** (no downstream package was built in Phase 2); the first real use, by SciLeanGeometry, must
  confirm them and fix the page.
- **Open points, not blocking.** `ai/skills/lean-performance/SKILL.md` has no pointer to the docs page yet.
  Whether `assertHotPath (allow := ["ctor_"])` also lifts a `reset` instruction was judged from the code only
  and is not tested; test it when a kernel needs it.
- **Owner's decision, 2026-11-04.** `allowedPaths` is extended to `scripts/codegen_check.py`,
  `scripts/c_baseline.sh`, `ai/skills/lean-performance/codegen-checks.md` and `perf/kernels/` (the plan
  text stays as written). The harness writes `gated: true|false` in each JSON line, a step runs it once,
  and an ungated line counts if it is flagged and the plan note says so; the owner re-runs on an idle
  machine when the numbers must be relied on.
- **Harness runs** (`GATE_TRIES=4`, `--rounds 8`, cpu 11, commit `8a7c47df69c83080e7fff28c7ca7005fd43c2231`,
  `dirty: false`, `c_flags` `-O3 -DNDEBUG -mfma -ffp-contract=off`, exit code 0 and `ok: true` on all
  three, values copied from the JSON lines). **All three runs were ungated (`gated: false`): the machine
  was busy, and the owner re-runs them on an idle machine when the numbers must be relied on.**
  - `perf/kernels/fma.jsonl`, 2026-11-04T08:01:26Z, `rounds_gated` 1/8, `load_max` 18.69. Ratio lean/c
    against `max_ratio`: `fma_map_f64` 2.007 / 2.2, `fma_chain_f64` 1.390 / 1.72, `two_sum_f64` 1.762 /
    2.32, `fast_two_sum_f64` 1.956 / 2.46, `two_prod_f64` 1.691 / 2.55, `fma_map_f32` 15.134 / 18.72,
    `fma_chain_f32` 4.511 / 6.04, `two_sum_f32` 10.220 / 14.54, `fast_two_sum_f32` 9.254 / 15.27,
    `two_prod_f32` 10.090 / 14.84.
  - `perf/kernels/stensor_fem.jsonl`, 2026-11-04T08:05:49Z, `rounds_gated` 4/8, `load_max` 14.7.
    `stensor_fem` (n = 4096): 29.44 ns against 22.50 ns, ratio 1.251 / 1.91.
  - `perf/kernels/stensor_p2p.jsonl`, 2026-11-04T08:11:38Z, `rounds_gated` 0/8, `load_max` 20.29.
    `stensor_p2p` (n = 4096): 16.86 ns against 12.13 ns, ratio 1.352 / 2.11.

  No line has `ok: false`, so there is no open budget failure. `Benchmarks/CBaseline/*.budget` are
  calibrations from ungated runs (1.5 times the measured ratio) and should be tightened after an
  idle-machine re-run. The large FMA `f32` ratios are a real property of the code, not a harness artefact:
  the Lean `Float32` path reads a `ByteArray` per element, while the C loops vectorise.
- **Exit criterion, item by item** (checked at the end of Phase 2).
  - *The moved IR tests pass:* `lake build NumLeanAll Tests` passes with no warning; 17 test modules
    (`Tests/CodegenCheck.lean` and the ported `STensor*` and `HasFlatReprOfFlatFn` tests) use
    `NumLean.CodegenCheck`, and `Tests/STensorIR.lean` no longer exists.
  - *The C checker fails on the bad fixture:* `bash Tests/CodegenFixtures/run.sh` exits 0 with 54 ok lines
    and no FAIL; among them the bad spec exits 1 and `bad_loop` and its offending line are named, as are
    `bad_call` and the over-limit `cold_alloc2`.
  - *It passes on the FMA and double-double loops:* `python3 -I scripts/codegen_check.py --spec
    Benchmarks/CBaseline/fma.spec.json` exits 0 over 55 functions, and `double_double.spec.json` exits 0
    over 11 functions (10 loops and 1 wrapper). `stensor_fem.spec.json` (3 functions) and
    `stensor_p2p.spec.json` (2 functions) also exit 0.
  - *A test covers `assertHotPath`:* `Tests/CodegenCheck.lean` (imported by `Tests.lean`) checks every
    category, `allow`, and the `_spec` and `_lam_` copies.
  - *One harness run recorded:* three, in `perf/kernels/{fma,stensor_fem,stensor_p2p}.jsonl` (above),
    all ungated.
  - *Worked example:* the FMA, FEM and P2P benchmarks went through both the C checker and the harness.
    The double-double loops went through the C checker only.

The removed names of this phase are in the plan-wide `### Removed names` (before `## For SciLeanGeometry G1`).

## Phase 3: Expansions, the invariant and Grow-Expansion [done]

Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates* (1997),
§2.4–2.6. Baseline and reading only; no external dependency. Module
`NumLean/Data/Scalars/AdaptiveFloat/`, next to `DoubleDouble/`, generic in `[ROps F] [IEEEBinary F]`.

- `AdaptiveFloat F`: packed components (`Buffer F`, or a storage parameter if `F` needs it), increasing
  magnitude, **zeros eliminated**.
- `eval : AdaptiveFloat F → ℝ`, the exact sum of `toReal` of the components.
- `Nonoverlapping`, stated on reals in the grid vocabulary: every component is a multiple of some
  `2 ^ k` with `|previous component| < 2 ^ k`. A `Prop`, and a computable check for tests.
- `AdaptiveFloat.ofFloat`, `AdaptiveFloat.grow e b` (Grow-Expansion, one `twoSum` per component).
- **The main theorem of the phase** (Shewchuk Theorem 10): `grow` preserves `eval + toReal b` exactly and
  `Nonoverlapping`, with zeros eliminated, under the `twoSum` margins. Only nonoverlapping: nothing that
  needs round-to-even (rule "ties in any way" above).
- **Sign theorem:** with `Nonoverlapping`, the partial sum below a component is smaller than it, so
  `sign (eval e) = sign (last component)`, and `eval e = 0` iff `e` is empty. `AdaptiveFloat.sign` is that
  read, returning Mathlib's `SignType`.

This is the hard proof of the plan. Everything in Phase 4 is built on `grow`, so that one proof carries
the whole invariant. If a step fails twice on the theorem, split it (nonoverlap of the error term,
carry bound, zero elimination) rather than weakening the statement.

**Exit criterion:** `grow` and sign theorems proved with standard axioms; a property test runs on random,
wide-exponent and cancelling inputs, comparing `eval` through `toRat` with `ℚ`.

### Phase 3 decisions

Phase 3 is done: every item above is delivered and the exit criterion holds (evidence at the end of this
section). No name contains `expansion` (plan rule 9); Shewchuk's expansion appears only in docstrings.

- **Final names and modules.**
  - `NumLean/Mathlib/Rounding/Nonoverlapping.lean` (`NumLean.Rounding`): `OnGrid`, `BelowGrid`, `magSum`,
    `Nonoverlapping` (structure: `ne_zero`, `isChain`), the grid lemmas (`OnGrid.add/sub/mono/two_zpow_le_abs`,
    `IsBinaryFloat.onGrid_emin`, `BelowGrid.abs_lt_abs`), `IsNearestFloat.onGrid`,
    `IsNearestFloat.belowGrid_of_add`, and the list facts `Nonoverlapping.magSum_lt_abs`, `abs_sum_lt_abs`,
    `sign_sum_append`, `sum_eq_zero_iff`, `belowGrid_cast_iff`, `nonoverlapping_map_cast_iff`.
  - `NumLean/Data/Scalars/IEEE/ErrorFree.lean`: `twoSum_isNearestFloat`, `abs_snd_twoSum_le_left/right`,
    `abs_fst_twoSum_le`, `onGrid_twoSum`, `belowGrid_twoSum` (hypotheses of `twoSum_spec`, no tie rule).
  - `NumLean/Data/Scalars/AdaptiveFloat/` (`NumLean.AdaptiveFloat`): `Basic` (the type, `values`, `eval`,
    `magSum`, `Nonoverlapping`, `evalRat`, `cast_evalRat`, `isNonzero`, `ofFloat`), `Grow` (`growList`,
    `grow.loop`, `grow`, `toList_grow`, `growBound`, `GrowMargin`, `growStep`, `sum_growList`,
    `nonoverlapping_growList`, `eval_grow`, `nonoverlapping_grow`, `grow_spec`), `Sign` (`sign`,
    `sign_eq_sign_eval`, `eval_eq_zero_iff`), `Check` (`isNonoverlapping`, `isNonoverlapping_iff`).
- **The type.** `AdaptiveFloat F` is a `Buffer F` under `[ByteRepr F n] [NeZero n]`: no storage parameter
  and no bundled invariant (`Nonoverlapping` is a separate `Prop`).
- **Zero elimination is part of `Nonoverlapping`** (`ne_zero`): `0` is on every grid, so a zero component
  would break the chain's meaning. Finiteness of the components follows from it, because `toReal` is `0`
  off finite values (`Nonoverlapping.isFinite`), so the "finite components" of Phase 4's `Within` is implied.
- **The margin** is `GrowMargin e b`: `2 * (|b| + 2 * magSum e) ≤ maxFinite F` (`growMargin_iff`). It makes
  every `twoSum` of the loop meet the margins of `twoSum_spec`. No hypothesis on `precision F` and no
  round-to-even is needed.
- **The zero test** is through `<` (`isNonzero x = decide (x < 0) || decide (0 < x)`), because `IEEEBinary`
  has no law for `==`; `-0` counts as zero.
- **`grow` is a safe loop**: a `USize` loop (`grow.loop`) whose only unverified part behind
  `implemented_by` is the bound `e.comps.size.toUSize` (`growCore` is the model, with a fallback branch for
  sizes `≥ USize.size`). `toList_grow` holds for all `e`, `b`.
- **The computable check** `isNonoverlapping` uses `Int.log 2 |x| + 1` on rationals rather than
  `padicValRat`; `isNonoverlapping_iff` has no hypothesis.
- **Code generation** (`Tests/AdaptiveFloatIR.lean`, `Benchmarks/CBaseline/adaptive_float.spec.json`):
  `assertHotPath ``growF64` with `allow` = `Nat.shiftRight`, `Nat.add` (entry, once), `Nat.div`, `Nat.mul`
  (`Buffer.push` offset work), `ByteArray.emptyWithCapacity` (entry, once); nothing about float box/unbox,
  `app`, `pap` or `ctor_`; `twoSum` is inlined (`assertIRLacks`). The C checker
  (`python3 -I scripts/codegen_check.py --spec Benchmarks/CBaseline/adaptive_float.spec.json`) selected 4
  functions, all `ok`, exit 0, when s7 ran it; the gate reviewer could not run it (permission denied), so
  the C check of `grow` rests on the s7 report and has not been repeated. `scripts/c_baseline.sh` was not
  run for `grow`.
- **Trusted code.** `growImpl` takes `mu.toNat = e.comps.size` (`mu = e.comps.size.toUSize`) as true through
  `lcProof`, because a buffer has fewer than `USize.size` elements; it is listed in the `lcProof` inventory
  of `NumLean/Interfaces/README.md` (fifteen files). The loop `grow.loop` is the verified part.
- **Open items for Phase 4.**
  - Grid preservation by `grow` is not stated (`onGrid_twoSum` is the lemma for it).
  - **`magSum (grow e b) ≤ magSum e + |b|` is false.** At `Float64`, `e = ofFloat 1.0` and
    `b = Float.ofBits 0x3FEFFFFFFFFFFFFF = 1 - 2^-53`: both have magnitude sum at most `2^0`, and
    `grow e b` is `[-2^-53, 2]`, nonoverlapping with the exact value `2 - 2^-53`, but its magnitude sum is
    `2 + 2^-53 > 2^1`. The cause is a tie that rounds up to `2`, leaving a negative error term. It is
    pinned by a `#guard` in `Tests/AdaptiveFloat.lean`. So the `sum` grading of Phase 4 (`Within`'s condition,
    magnitude sum at most `2 ^ U`, with exponent `max U₁ U₂ + 1`) **cannot be proved as written**: it needs an
    owner-approved change to the exponent or to the magnitude condition. The Phase 4 theorem statements are
    unchanged; the section carries a `Blocked` remark.
    *Settled by the owner's decision of 2026-11-04, recorded in `## Phase 4`; the bound is `magSum_grow_le`.*
  - **The one bound available today** is `magSum (grow e b) ≤ 3 * magSum e + |b|`: every dropped or kept error
    term has `|t| ≤ |x|` (`abs_snd_twoSum_le_right`) and the last carry has `|q| ≤ |b| + 2 * magSum e`
    (`growBound`, `abs_fst_twoSum_le`), with the exact sum from `sum_growList`. It is not yet stated in Lean.
    Iterated over the components of `f`, it costs a factor of 3 per component.
  - **The `mul` grading may have the same problem** (`Within (U₁ + U₂)` on the magnitude sum of a sum of
    scales built from `grow`); it was not checked. Check it before Phase 4 states it.
  - **Owner decision needed when Phase 4 starts:** change the exponent of the `sum` grading or the
    magnitude condition of `Within`. The options are the owner's; nothing here supports a particular
    exponent, and the factor 3 per component above rules out a fixed small increment for a multi-component
    `f` without a new argument. Do not start the `sum` and `mul` theorems before this is settled.
- **Exit criterion, item by item.**
  - *`grow` and sign theorems with standard axioms:* `Tests/STensorAxioms.lean` has `#guard_axioms` for
    `grow_spec`, `eval_grow`, `nonoverlapping_grow`, `toList_grow`, `sign_eq_sign_eval`, `eval_eq_zero_iff`,
    `cast_evalRat`, `isNonoverlapping_iff`, `eval_ofFloat`, `nonoverlapping_ofFloat`,
    `IsNearestFloat.onGrid`, `IsNearestFloat.belowGrid_of_add`, `Nonoverlapping.sign_sum_append`,
    `onGrid_twoSum`, `belowGrid_twoSum`; they are silent.
  - *The property test:* `Tests/AdaptiveFloat.lean`, at `Float` and `Float32`, four families folding `grow`
    from `empty` against an independent `ℚ` accumulator of `toRat`: `mid` (300 rows), `wide` (600 rows,
    exponents over the whole finite range, subnormals, stops on `GrowMargin`), `cancelAll` (300 rows, inputs
    then all negations, value collapses to empty) and `cancelComps` (300 rows, negations of current
    components). After every step it checks `evalRat`, `isNonoverlapping`, `size = 0 ↔ evalRat = 0` and
    `sign`, with `bad == 0` in each family and counting guards that the families are not vacuous.
  - *Build:* `lake build NumLeanAll Tests` was run at the end of this phase: it passes (3907 jobs) with no
    warning or error lines. None of the proof escapes that the project forbids was introduced.

## Phase 4: Expansion arithmetic as an `STensor` scalar [done]

- **Operations, all composed from `grow`.** `sum e f` (grow each component of `f`), `neg`, `sub`,
  `scale e b` (`twoProd` per component, grow both parts), `mul e f` (sum of scales). Deliberately not
  Fast-Expansion-Sum or Scale-Expansion: those need strong nonoverlap and round-to-even or their own
  proofs. They are later optimizations if the numbers ask for them. Add `compress` only if Phase 5's
  numbers ask for it. `sum empty f = f` is a fast path of `sum`, because the loop of `unrolledAltSum` at
  `n ≥ 17` starts with `0 + f 0` and the formula `n U + n² - 1` needs no extra `+2` there. All loops over
  components go through one helper `foldComps`, so no new `lcProof` file appears.
- **The validity predicate.** `AdaptiveFloat.Within (U g : ℤ) e`: finite components, `Nonoverlapping`, every
  component on the grid `2 ^ g`, magnitude sum at most `2 ^ U`. The grid is what makes `twoProd` exact:
  a nonzero product on the grid `2 ^ (g₁ + g₂)` is at least `2 ^ (g₁ + g₂)`, a magnitude condition
  `twoProd_spec` accepts.
- **Graded exactness theorems.** Owner's decision 2026-11-04, option A: `Within` keeps `magSum e ≤ 2 ^ U` and
  the exponents change. Option B is rejected (about 3 bits gained at the worst case do not justify the extra
  statement cost). The basis is `magSum_grow_le`, with `growFactor F = 1 + 2 ^ (3 - p)`. The one named side
  condition on the count is `GrowBudget F k`: at most `2 ^ (p - 4)` `grow` calls per operation, so
  `growFactor F ^ k ≤ 2`. Then:
  - `eval (sum e f) = eval e + eval f` in `Within (max U₁ U₂ + 2) (min g₁ g₂)`, under
    `FitsMargin F (max U₁ U₂ + 2)` and `GrowBudget F f.size`.
  - `eval (mul e f) = eval e * eval f` in `Within (U₁ + U₂ + 1) (g₁ + g₂)`, under `ProductExact F (g₁ + g₂)`,
    `FitsMargin F (U₁ + U₂ + 1)` and `GrowBudget F (4 * e.size * f.size + 1)`. `mul` makes at most
    `4 |e| |f|` calls; the `+ 1` pays for the split of a product, `|h| + |l| ≤ growFactor F * |a b|`.
  - Definitions: `ProductExact F g := emin F + 2 p - 1 ≤ g`; `FitsMargin F V := V + 2 < maxExponent + p`
    (so `2 ^ (V + 2) ≤ maxFinite F`); `GrowBudget F k := 16 * k ≤ 2 ^ p`.
- **`InputRange`.** `structure InputRange where gridExp, magExp : ℤ`;
  `ValidInput r x := IsFinite x ∧ |toReal x| ≤ 2 ^ r.magExp ∧ toReal x ∈ 2 ^ r.gridExp ℤ`; a computable
  check with its `iff`. `InputRange.SupportsDegree r F n` is the condition for an `n × n` determinant:
  grading `detMagExp r n = n U + n² - 1`, grid `n g`, with `0 ≤ U`, `g ≤ 0`, `ProductExact F (n g)`,
  `FitsMargin F (n U + n² - 1)` and `GrowBudget F (4 S² + 1)`, where `S = detSize r n = n (U - g) + n²`
  bounds the component count. At `Float64`: `n g ≥ -969` and `n U + n² - 1 ≤ 1021`; `g = -190`, `U = 190`
  supports `n ≤ 5` and not `n = 6`, so every normal float with `2 ^ (-138) ≤ |x| ≤ 2 ^ 190` and zero are
  valid. This formula holds for determinant shapes only. This lives in NumLean because it is the hypothesis
  of the exact scalar. G1 builds on it.
- **Scalar instances.** `Add Sub Neg Mul Zero One` on `AdaptiveFloat F`, `ToReal (AdaptiveFloat F)` with
  `toReal = eval`, `RingOps (AdaptiveFloat F)` if its data fields are cheap to give (record the decision if
  not; `det` does not need it). `STensorOps (AdaptiveFloat F)` from the recipe of Phase 1.
- **Exact determinant.** `matrixEquiv` needs `CommRing`, so the statement goes through the image in `ℝ`: for
  `A : STensor (AdaptiveFloat F) h(n, n)` with entries `Within U g` and `r.SupportsDegree F n`,
  `eval (det A) = Matrix.det (matrixEquiv A.toReal)`, and for `1 ≤ n`, `Within (n U + n² - 1) (n g) (det A)`.
  Proved by induction on the Laplace recursion `detFn`, once, for every `n`. Same for `perm` if it costs
  nothing extra.

**Exit criterion:** the theorems above with standard axioms; `det` at `AdaptiveFloat Float64` of `h(2, 2)` to
`h(5, 5)` agrees with `det` at `ℚ` through `toRat` on random, near-singular and exactly singular integer
and dyadic matrices; `ofFloat`, `sum`, `mul` round-trip; exact singular matrices give the empty `AdaptiveFloat`.

### Phase 4 decisions

- **Modules and names** (`NumLean/Data/Scalars/AdaptiveFloat/`, namespace `NumLean.AdaptiveFloat` unless said).
  - `Grow.lean`: `growFactor F = 1 + 2 ^ (3 - p)`, `growFactor_eq`, `magSum_grow_le`, `size_grow_le`,
    `onGrid_grow`, and `foldComps` (the one run-time loop over the packed components) with
    `foldComps_eq_foldl`.
  - `Within.lean`: `Within U g e`, the side conditions `ProductExact F g`, `FitsMargin F V`,
    `GrowBudget F k` (each decidable), `Within.size_le`, `within_empty`, `within_ofFloat`.
  - `Sum.lean`: `growAll`, `growAll_spec`, `sum`, `neg`, `sub`, `sum_bound`, `sum_spec`, `neg_spec`, `sub_spec`.
  - `Mul.lean`: `scale`, `scale_spec`, `mul`, `mul_bound`, `mul_spec`.
  - `InputRange.lean`: `InputRange`, `ValidInput`, `isValidInput` with `isValidInput_iff`, `detMagExp`,
    `detSize`, `SupportsDegree`, all in the namespace `NumLean.InputRange` (not `NumLean.AdaptiveFloat`); only
    `within_ofFloat_of_validInput` is in `NumLean.AdaptiveFloat`.
  - `Scalar.lean`: the instances `Zero One Add Neg Sub Mul`, `ToReal`, `NatCast`, `RingOps`, and
    `STensorOps (AdaptiveFloat F)` (`STensor.packedOps (Array (AdaptiveFloat F))`).
  - `Det.lean`: `altSum_spec`, `sumAll_spec`, `laplaceTerm_spec`, `detFn_spec`, `permFn_spec`,
    `EntriesWithin`, and on `STensor`: `within_det`, `eval_det`, `nonoverlapping_det`, `sign_det`,
    `size_det_eq_zero_iff`, `within_perm`, `eval_perm`, `nonoverlapping_perm`.
  - Elsewhere: `STensor.unrolledAltSum_induction` (`Data/STensor/Sum.lean`), `IEEEBinary.onGrid_twoProd`
    (`IEEE/ErrorFree.lean`), `Rounding.Nonoverlapping.length_le`, `Rounding.OnGrid.mul`,
    `Rounding.onGrid_cast_iff` and the negation lemmas (`Mathlib/Rounding/Nonoverlapping.lean`).
- **The owner's decision, option A (2026-11-04).** `Within` keeps `magSum e ≤ 2 ^ U`; the exponents change to
  `Within (max U₁ U₂ + 2) (min g₁ g₂)` for `sum` and `Within (U₁ + U₂ + 1) (g₁ + g₂)` for `mul`. Option B was
  rejected. `mul` makes at most `4 |e| |f|` `grow` calls, and the `+ 1` of its budget pays for the split of a
  product.
- **`magSum_grow_le`:** `magSum (grow e b) ≤ growFactor F * (magSum e + |b|)`. Proved by an invariant on the
  list model `growList` (induction generalizing the carry `q`, the sum `S` of the magnitudes kept so far and
  the bounds): the sum of the error terms kept plus `|q|` stays below `growFactor` times the magnitudes
  consumed, since each error term is at most `u |q'|` with `u = unitRoundoff F` (`growFactor_eq`:
  `1 + 8 u`).
- **Named side conditions:** `ProductExact F g := emin F + 2 p - 1 ≤ g`;
  `FitsMargin F V := V + 2 < maxExponent + p`; `GrowBudget F k := 16 * k ≤ 2 ^ p` (so
  `growFactor F ^ k ≤ 2`, `GrowBudget.growFactor_pow_le`). No raw arithmetic appears in a statement.
- **`sum`'s fast path** `if e.size = 0 then f else foldComps grow e f`: the loop of `unrolledAltSum` at
  `n ≥ 17` starts with `0 + f 0`, which without the fast path would copy `f` component by component, and
  the grading `n U + n² - 1` of `det` needs no extra `+2` for that step. `zero_add_eq` is the matching law,
  and `unrolledAltSum_induction` takes it as its hypothesis `hzero`.
- **`foldComps`** is the only new `lcProof` site (`foldCompsImpl`, `mu.toNat = e.comps.size`). It is in
  `Grow.lean`, which was already in the inventory, so the file list of `NumLean/Interfaces/README.md` is
  unchanged (the README names `foldCompsImpl`). `sum`, `neg`, `scale` and `mul` add none.
- **`RingOps (AdaptiveFloat F)`:** the data fields are given by Mathlib's recursors (`Nat.binCast`,
  `nsmulRec`, `npowRec`, `zsmulRec`, `Int.castDef`); the class has no laws. There is no `LawfulRingOps` and
  no ring identity: the operations are exact only on `Within` values.
- **The determinant statement goes through `matrixEquiv A.toReal`** (`eval_det : A.det.eval =
  (matrixEquiv A.toReal).det`), because `matrixEquiv` needs `CommRing`, which `AdaptiveFloat F` is not.
  `within_det` gives `Within (n U + n² - 1) (n g)` for `1 ≤ n`.
- **Code generation.** Run: the IR checks of `Tests/AdaptiveFloatIR.lean` for `growF64`, `sumF64`, `negF64`,
  `scaleF64`, `mulF64` (`assertHotPath` with minimal, commented allow lists, plus non-vacuity checks) and
  `detF64₃` (no float box or unbox in its family); and `python3 -I scripts/codegen_check.py --spec
  Benchmarks/CBaseline/adaptive_float.spec.json`, which exited 0 (groups for grow, sum, neg, scale, mul).
  Not run in this phase: `scripts/c_baseline.sh`, no machine-code timing, and no IR hot-path check of the
  whole `det` (it allocates the entries).
- **`SupportsDegree` is for determinant shapes only.** The formula `n U + n² - 1` is the grading of the
  Laplace expansion; other expression trees grade themselves. See `## For SciLeanGeometry G1`.
- **Open items for Phase 5.**
  - Numbers: component counts and timings of `det` at `AdaptiveFloat Float64`, `h(2, 2)` to `h(4, 4)`.
  - Decide `compress` and the faster sums on those numbers.
  - The `Float64` range of `SupportsDegree` is small (`n ≤ 5` at `g = -190`, `U = 190`); G1 sets its own
    ranges.
  - README: exact scalars, why there is no lawful ring (the text of `Scalar.lean`), the `instSTensorOpsRat`
    remark, and the final-names list of `## For SciLeanGeometry G1`.
  - Fix the module docstring of `Sum.lean`: it describes only `growAll`, not `sum`, `neg`, `sub` and their
    theorems.
  - Fix the comment near `Tests/AdaptiveFloat.lean:547` (the `SupportsDegree` examples): the margin is
    `974 + 2 < maxExponent + p = 971 + 53 = 1024`, not `1024 + 53`; the `decide` proofs are unaffected.
  - Run `scripts/codegen_check.py --spec Benchmarks/CBaseline/adaptive_float.spec.json` again (not rerun at
    the gate, the command was denied; the C-level check of the Phase 4 kernels rests on the run of step 10).
- **Exit criterion, item by item.**
  - *The theorems with standard axioms:* `Tests/STensorAxioms.lean` has `#guard_axioms` for
    `magSum_grow_le`, `growAll_spec`, `sum_spec`, `neg_spec`, `sub_spec`, `scale_spec`, `mul_spec`,
    `foldComps_eq_foldl`, `onGrid_grow`, `Within.size_le`, `detFn_spec`, `within_det`, `eval_det`,
    `nonoverlapping_det`, `sign_det`, `size_det_eq_zero_iff`, `within_perm`, `eval_perm`,
    `unrolledAltSum_induction`, `onGrid_twoProd`, `isValidInput_iff`, `within_ofFloat_of_validInput`; they are
    silent.
  - *`det` against `ℚ`:* `Tests/AdaptiveFloatDet.lean` (imported by `Tests.lean`) compares `det` at
    `STensor (AdaptiveFloat Float) h(n, n)`, n = 2..5, with `det` at `ℚ` of the `toRat` of the entries,
    through `evalRat`: random integer (20 rows per size), random dyadic (20), wide-exponent entries in
    `⟨-190, 190⟩` (8), near-singular (integer, dyadic, wide) and exactly singular (repeated row, zero row,
    a linear combination of rows). After each row it checks `isValidInput` of the inputs, `isNonoverlapping`,
    `sign`, `size = 0 ↔ value = 0`, the magnitude bound `2 ^ detMagExp` and the grid `2 ^ (n g)`, with
    counting guards that the families are not vacuous.
  - *Round trips:* the same module checks `ofFloat` on 200 random floats and special values, and `sum`,
    `sub`, `mul` against `ℚ` on 40 pairs of multi-component expansions; `sub e e` and `sum e (neg e)` have
    size 0.
  - *Exact singular matrices give the empty value:* the singular families have `size = 0` and a zero `ℚ`
    determinant in every row (counting guards).
  - *Build:* `lake build NumLeanAll Tests` passes (3914 jobs) with no warning or error lines. A search of
    `NumLean` and `Tests` finds none of the proof escapes that the program rejects added by this phase; the
    only occurrences are the negative tests of `Tests/Audit.lean` and `Tests/ExactnessAxioms.lean`, which
    exist to check that the audit flags them. No declaration name contains `expansion` (rule 9); the word
    occurs in docstrings only.

## Phase 5: Numbers and documentation [done]

- **Benchmark `det` at `AdaptiveFloat Float64`** against `det` at `ℚ`, `h(2, 2)` to `h(4, 4)`, worst case and
  typical, reporting component counts. Report only; G1 sets the budgets.
- **Decide `compress`** and the faster sums on those numbers. Add `compress` if component counts blow up
  in the `h(4, 4)` case, with `eval` and `Nonoverlapping` preserved. Otherwise record why not.
- **Docs.** `NumLean/Interfaces/README.md`: exact scalars, why `AdaptiveFloat` has no lawful ring; correct
  the remark (around lines 470-471) that a test needing `ℚ` declares a module-local `STensorOps ℚ`, now
  false (`instSTensorOpsRat`). Module docs
  with the map of theorems. `### Removed names` table. § For SciLeanGeometry G1: the final names of
  everything the G1 plan uses (`cross`, `perm`, `abs`, `toReal`, `toRat`, `AdaptiveFloat.*`, `InputRange`,
  `ValidInput`, `SupportsDegree`, `assertHotPath`, `codegen_check.py`, `c_baseline.sh`).

**Exit criterion:** `lake build NumLeanAll Tests` and `lake exe tests` pass with no new warnings; no
`sorry`/`axiom`/`native_decide`; numbers recorded here; § For SciLeanGeometry G1 complete.

### Phase 5 numbers

Command (commit `144aaa8`, defaults: 64 matrices per family, 20 passes, 11 trials, seed 1):
`env LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/adaptiveFloatDetBenchmark`

**Gated.** Before the run I waited with the gate of `scripts/c_baseline.sh` (both threads of the core of
cpu 11, i.e. cpu 10-11, at most 3 percent busy over 3 s, 1-minute load below 6): tries 0, 1, 2 had
load 6.78, 6.27, 5.26 with both threads at 0 percent; the gate opened at try 2. Load at the start of the
run `5.26 9.88 8.15`, at its end `4.92 9.65 8.10`. The run printed `all checks passed` and exited 0.
Component counts are deterministic; only the two timing columns depend on load.

```
family        n  M    szmin  szmean   szmax  refmean  refmax regmean  regmax detSize limit  AF ns/det   Q ns/det    Q/AF
int10         2  64   1      1.00     1      1.00     1      1.00     1      24      4      141.21      608.15      4.31
int10         3  64   1      1.00     1      1.00     1      1.00     1      39      24     625.90      2819.69     4.51
int10         4  64   1      1.00     1      1.00     1      1.00     1      56      192    1780.64     9711.88     5.45
dyad30        2  64   1      2.34     3      1.92     2      1.92     2      64      4      196.03      1186.40     6.05
dyad30        3  64   2      2.56     3      2.00     2      2.00     2      99      24     1168.44     6556.68     5.61
dyad30        4  64   3      4.19     6      3.00     3      3.00     3      136     192    5132.51     24264.58    4.73
full53        2  64   2      2.41     3      2.08     3      2.03     3      110     4      205.10      2192.16     10.69
full53        3  64   3      4.11     5      3.02     4      3.00     3      168     24     1492.41     10895.43    7.30
full53        4  64   4      6.52     8      4.02     5      4.00     4      228     192    8180.62     35742.38    4.37
wide          2  64   3      3.97     4      4.17     9      3.70     4      764     4      208.26      2153.15     10.34
wide          3  64   9      14.97    19     10.19    15     9.69     14     1149    24     3301.86     11334.52    3.43
wide          4  64   25     40.45    59     15.92    21     15.66    20     1536    192    35880.53    40309.30    1.12
nearFull      2  64   2      2.00     2      1.00     1      1.00     1      110     4      194.13      2256.47     11.62
nearFull      3  64   2      3.27     5      2.06     3      2.00     2      168     24     1473.56     10554.55    7.16
nearFull      4  64   3      5.31     7      3.00     3      3.00     3      228     192    8101.93     35494.05    4.38
nearWide      2  64   2      2.00     2      1.00     1      1.00     1      764     4      188.84      2124.91     11.25
nearWide      3  64   3      6.47     11     4.55     11     3.75     4      1149    24     3145.87     11135.77    3.54
nearWide      4  64   10     26.11    43     10.22    16     9.86     15     1536    192    34553.46    39864.91    1.15
singularWide  2  64   0      0.00     0      0.00     0      0.00     0      764     4      168.04      2042.22     12.15
singularWide  3  64   0      0.00     0      0.00     0      0.00     0      1149    24     2821.89     10866.76    3.85
singularWide  4  64   0      0.00     0      0.00     0      0.00     0      1536    192    33019.51    39632.95    1.20
```

`size` = components of the exact determinant (min, mean, max); `ref` = 53-bit windows greedily covering the
numerator's set bits (not a proved minimum); `reg` = size after regrowing largest first; `detSize` =
`InputRange.detSize`; `limit` = structural limit 4, 24, 192; timings in ns per `det` plus sign, `Q/AF` above 1
means `AdaptiveFloat` is faster.

### Phase 5 decisions

**Blow-up criterion for `compress`** (the plan left it open): on some family at `h(4, 4)`, the mean `size`
exceeds 4 times the mean reference count, or the largest `size` exceeds 96 (half of the structural limit 192).

**Applied to the `h(4, 4)` rows.** Largest mean ratio `size/ref`: `wide` 40.45 / 15.92 = 2.54, `nearWide`
26.11 / 10.22 = 2.55, the others at most 1.77 (`dyad30` 4.19 / 3.00 = 1.40, `full53` 6.52 / 4.02 = 1.62,
`nearFull` 5.31 / 3.00 = 1.77); all below 4. Largest `size`: `wide` 59, `nearWide` 43, below 96.
The criterion is not met.

**`compress` is not added.** Reasons, each against the numbers:
- The worst measured size is 59 components against 192 (structural limit) and `detSize` 1536 (components
  are bounded by the bit range, not by `detSize`); the worst mean ratio to the reference is 2.55.
- `AdaptiveFloat.sign` reads one component, so a predicate needs no compression of its result.
- `STensor.det` goes through the generic `+` and `*`, so a standalone `compress` would not shrink the minors
  without changing `sum` or `mul` and their gradings.
- If a later number asks for it, largest-first regrowth `growAll empty e.toList.reverse` (the regrown
  column: mean 15.66, max 20 on `wide` at `h(4, 4)`, close to the reference) has `eval` and `Nonoverlapping`
  from `growAll_spec`.
- These numbers cover float entries in determinant shapes only; G2's higher-degree expressions must measure
  their own.

**Faster sums (Fast-Expansion-Sum, Scale-Expansion) are not added.** `AdaptiveFloat` is already faster than
`ℚ` on every family: `Q/AF` between 1.12 (`wide`, `h(4, 4)`) and 12.15; sizes are at most 59 at `h(4, 4)`.
Plan rule 'ties in any way' applies: they need strong nonoverlap and round-to-even, or their own proofs.
G1's measurement phase owns the budgets of the exact path.

**Open item for the owner.** The margin over `ℚ` is thin on the wide-range `h(4, 4)` families (`wide` 1.12,
`nearWide` 1.15, `singularWide` 1.20, one gated run); `AdaptiveFloat` is not slower, but nothing was done
about it.

**Exit criterion, item by item.**

- *`lake build NumLeanAll Tests`*: `Build completed successfully (3914 jobs).` No `warning` line in the
  output (the modules were already built, so this is the replay of the final tree, not a fresh compile of
  Mathlib; no warning was added by Phase 5).
- *`lake exe tests`*: exit 0, 271 lines of output ending in `tests done!`; no line contains `fail` or `error`.
- *C checker on the adaptive-float kernels*: after `lake build Tests`,
  `python3 -I scripts/codegen_check.py --spec Benchmarks/CBaseline/adaptive_float.spec.json` exits 0 (every
  listed function `ok`, e.g. `adaptive float neg/scale/mul at Float64`). This closes the open item of Phase 4,
  which was not rerun at its gate.
- *No proof escapes*: a search of `NumLean`, `Tests` and `Benchmarks` for the escape keywords (the
  placeholder-proof term, the postulate declaration, and the native-code decision tactic) finds hits only in
  `Tests/Audit.lean` and `Tests/ExactnessAxioms.lean`, the negative tests that check the audit flags them
  (a witness theorem proved by the native-code decision tactic, and docstrings).
- *Numbers recorded*: `### Phase 5 numbers`, a gated run; decisions above.
- *`## For SciLeanGeometry G1` complete*: the final names and the translation notes are there.

**What stays open.**

- `ai/skills/lean-performance/SKILL.md` has no pointer to `codegen-checks.md` (the path is outside the
  allowed paths of this plan).
- No `scripts/c_baseline.sh` run of the `AdaptiveFloat` kernels: there is no C side, and the budgets are G1's.
- The `### Phase 5 numbers` run was gated, so its timings need no rerun for gating; the three Phase 2
  records in `perf/kernels/` are ungated, and the owner reruns them on an idle machine when they must be relied on.
- The downstream commands of Phase 2 (a C check or harness run from another package) are untested.
- That `assertHotPath (allow := ["ctor_"])` also lifts a `reset` instruction is judged from the code only,
  untested.
- The opening of `### Exact scalars` in `NumLean/Interfaces/README.md` says both scalars make `cross` exact;
  at `AdaptiveFloat` only `det` and `perm` have theorems and tests, `cross` has neither (it is generic in
  `Add Sub Mul`, so it runs, but nothing states its exactness). Either add the statement or narrow the sentence.
- The gate reran the build only; the benchmark binary and `lake exe tests` were not rerun there (the recorded
  exit 0 of `lake exe tests` stands, later changes touched the plan note only).

### Removed names

Checked against `git diff --name-status --diff-filter=DR 2cce0a1 HEAD` (`2cce0a1` is the commit before
Phase 1: three files deleted, no renames) and against `git diff 2cce0a1 HEAD -- NumLean` (no declaration
removed). No `NumLean/` declaration was moved or removed: everything below is in `Tests/`,
`Benchmarks/` or is a new name that replaces a test-local copy.

| Old | New |
| --- | --- |
| `Tests/STensorIR.lean` | `NumLean/Meta/CodegenCheck.lean` |
| `NumLean.Tests.STensorIR.*` (`containsStr`, `irOf`, `irOfFamily`, `assertIRHas`, `assertIRLacks`) | `NumLean.CodegenCheck.*` |
| `Benchmarks/fmaCodeCheck.py` | `scripts/codegen_check.py` with `Benchmarks/CBaseline/fma.spec.json` |
| `Benchmarks/doubleDoubleLoopCheck.py` | `scripts/codegen_check.py` with `Benchmarks/CBaseline/double_double.spec.json` |
| test-local `local instance : STensorOps ℚ (fun s => FinHTuple s → ℚ)` (`Tests/STensorDet.lean`, `Tests/STensorEquiv.lean`) | `NumLean.STensor.instSTensorOpsRat` (in `NumLean/Data/STensor/Exact.lean`) |
| test-local `meta def countIn` (`Tests/STensorDet.lean`, `STensorLinAlg.lean`, `STensorLinAlgExit.lean`, `STensorSet.lean`, `STensorSum.lean`) | `NumLean.CodegenCheck.countIn` |

## For SciLeanGeometry G1

The final names (all resolved with `#check` against the tree of Phase 5). Already fixed:

- The formula `n U + n² - 1` of `InputRange.SupportsDegree` holds for determinant shapes only, so G2 grades
  its own expression trees.
- The manager's estimate on its shapes: `orient3` on 4 TPI points is `27 U + 146`, with range `U - g` about
  68. This is not proved.

**Final names.** All are in `namespace NumLean`; the prefixes below are relative to it.

- *Tensor operations* (`STensor.`): `cross`, `cross₃`, `dot_cross`, `dot_cross_row`, `vecEquiv_cross₃`,
  `snocRow`, `row`, `perm`, `perm_eq_sum_prod`, `perm_eq_permanent`, `det`, `dot`, `matrixEquiv`,
  `vecEquiv`, `toEuclidean`; the protected elementwise `STensor.min`, `max`, `abs` with `getElem_min`,
  `getElem_max`, `getElem_abs` (and the `_nat`, `_nat₂` forms) and the float facts `isFinite_getElem_min`,
  `toReal_getElem_min` (likewise `max`, `abs`).
- *Bridge to `ℝ` and `ℚ`*: `STensor.map`, `STensor.toReal`, `STensor.map_det`, `STensor.toReal_det`,
  `STensor.toReal_perm`, `STensor.toReal_dot`, `STensor.toReal_cross`, `IEEEBinary.toRat`,
  `IEEEBinary.cast_toRat`, `instToRealRat`, `STensor.instSTensorOpsRat`.
- *`AdaptiveFloat.`*: the type `AdaptiveFloat F`, `ofFloat`, `eval`, `evalRat`, `cast_evalRat`, `size`,
  `sign`, `sign_eq_sign_eval`, `eval_eq_zero_iff`, `grow`, `grow_spec`, `sum`, `neg`, `sub`, `scale`, `mul`
  with `sum_spec`, `neg_spec`, `sub_spec`, `scale_spec`, `mul_spec`; the predicates `Nonoverlapping`,
  `isNonoverlapping` (slow check), `Within`, `ProductExact`, `FitsMargin`, `GrowBudget`, `EntriesWithin`;
  `within_ofFloat_of_validInput`; the determinant `within_det`, `eval_det`, `nonoverlapping_det`,
  `sign_det`, `size_det_eq_zero_iff` and the permanent `within_perm`, `eval_perm`, `nonoverlapping_perm`.
- *`InputRange`*: the structure with fields `gridExp` and `magExp` (so a range is `⟨g, U⟩`),
  `InputRange.ValidInput`, `isValidInput`, `isValidInput_iff`, `validInput_zero`,
  `validInput_of_two_zpow_le_abs`, `detMagExp`, `detSize`, `SupportsDegree`, `supportsDegree_iff`.
- *Checks*: `NumLean.CodegenCheck.assertHotPath`, `hotPathViolations`, `assertIRHas`, `assertIRLacks`,
  `countIn` (`NumLean/Meta/CodegenCheck.lean`); `scripts/codegen_check.py`, `scripts/c_baseline.sh`,
  `Benchmarks/CBaseline/c_baseline.h`, `ai/skills/lean-performance/codegen-checks.md`. The downstream
  commands (a C check or harness run from another package) are untested.
- *Float kernels G1 mentions*: `IEEEBinary.fastTwoSum`, `IEEEBinary.twoSum`, `IEEEBinary.twoProd`, the
  `fma` field of the class `IEEEBinary`, `IEEEBinary.twoPow`, `IEEEBinary.scaleB`,
  `Rounding.IsRoundingModel`, `Rounding.gamma`.

**What the G1 note must translate** (`~/Documents/PersonalManager/notes/scileangeometry_g1_predicates_plan.md`,
outside this repository):

- `Expansion F` and `Expansion.sign` are `AdaptiveFloat F` and `AdaptiveFloat.sign`.
- `InputRange.standard` and `ValidPoint` do not exist here; they are G1's own, on `InputRange.ValidInput`.
  `SupportsDegree` at `⟨-190, 190⟩` holds up to degree 5 and is closed by `decide`, as in
  `Tests/AdaptiveFloatDet.lean`.
- The toolchain is v4.35.0, not the v4.34.1 of that note.
- `min`, `max`, `abs` need `ROps`, so they do not apply at `ℚ`.
- `-mfma -ffp-contract=off` is required on every target.
- The measured costs are in `### Phase 5 numbers`; the budgets are G1's.

## After the merge (not part of this plan)

Push master to GitHub through `scripts/scilean-git.sh`. G1 pins that commit. The speed center's report
(`PersonalManager/scripts/speedcenter/`) learns to read `perf/kernels/*.jsonl`: the manager does that,
it is outside this repository.
