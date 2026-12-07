# NumLean

A Lean 4 library of typed numerical arrays (`Tensor`, written `R^[n]`, `R^[m, n]`) over packed storage, with linear
algebra written once for every scalar `R`: run it at `Float64`, `Float32`, `Complex64`, …, prove it at `ℝ` and `ℂ`,
and relate the two by a-priori rounding bounds. At the float scalars on the host the tensor operations run C that the
kernel language (`NumLean/Kernel/`) generates and compiles.

## Where to read

- `docs/STRUCTURE.md`: the file map of `NumLean/`, one line per folder and tier-1 file (generated).
- `docs/design/overview.md`: the naming convention, how the class families fit together, indices, sparse formats,
  kernels and backends, and the layout (the three tiers).
- `docs/design/kernels.md`: the kernel language, its decisions and its open items; `docs/design/host-jit.md`: the JIT
  of the host; `docs/design/platform.md`: the platform of a scalar.
- `docs/design/algebra.md`: the algebra operation classes and the Mathlib bridges.
- `docs/design/finite-precision.md`: what the rounding bounds state and which facts about floats are allowed.
- `docs/TRUSTED.md`: the trusted run-time code by group, with the tests that pin it.
- `docs/README.md`: building, using NumLean from another Lake project, threads, tuning.
- `docs/performance/`: measurements of the host and of a device; `docs/migrations/`: renames for downstream packages.
- `docs/skills/`: how-tos for agents: `code-structure` (where code goes, with a rubric to check a folder against),
  `numlean-performance` (fast run-time code; checking that a kernel compiles as intended), `lean-performance`
  (slow elaboration), `isomorphic-types` (APIs between isomorphic and injective types).

## Conventions

- Where code goes: API files hold functions, theorems go in `XLemmas.lean` under the namespace `T.Lemmas`, proofs
  in `Internal/`. The reference layout is `NumLean/Tensor/`; the rules are `docs/skills/code-structure/SKILL.md`.
- Every module starts with a docstring whose `#` heading is its line in `docs/STRUCTURE.md`. After adding, moving or
  renaming a module: `scripts/lint-layout.sh --structure > docs/STRUCTURE.md`. `scripts/lint-layout.sh` reports file
  sizes, long proofs and missing docstrings.
- Style: write full types, do not make class bundles `abbrev`s, put `@[hierarchy_graph ...]` on new classes, and use
  `module`, `public import` and `@[expose]` like the neighbouring files.
- Two routes to the same class are checked at the transparency of instance unification,
  `with_reducible_and_instances rfl`, not plain `rfl` (`Tests/Algebra/VectorSpaceDiamonds.lean`).
- A storage and a scalar have one instance of `TensorRingOps`. At `Float32` and `Float64` it is the dispatch between
  the generic loops and the compiled kernels (`NumLean/Kernel/Host/Auto.lean`), which promises the rounding laws
  only; below that file there is none at the real floats. A test or benchmark of the generic loops names
  `instTensorRingOpsOfArrayType` (`Tests/Scalar/FloatTensorRingOpsDiamonds.lean`).
- `NumLean/Kernel/` is the kernel language only, above `Tensor/` and `Interface/`; the tree of an element-wise map
  (`MapExpr`, `compile_map`) is in `NumLean/Interface/MapExpr/`.
- Trusted run-time code (`extern`, `implemented_by`, `unsafe`, …) states its assumption in its docstring and is
  listed in `scripts/trusted_sites.txt`: `python3 -I scripts/check_trusted.py` checks it, `--write` regenerates it.
- Builds: `lake build` (the library), `lake build Tests`; under `#eval` the compiled code of the library runs, as in
  a program.
