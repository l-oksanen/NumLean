# Cleanup C5c: names (2026-11-13)

Third of five C5 cleanup plans (order and purpose: see `cleanup_c5_removal_plan.md`). This note changes public
names, once, before downstream projects port to the kernel stack and the new GEMM API. **No behaviour change, no
new declarations, no file moves** (those are `cleanup_c5_layout_plan.md`).

The inventory is `ai/notes/cleanup_c5_findings.md`. Naming rules: `NumLean/Interfaces/README.md` (lines 1–18),
Mathlib's theorem naming, dot notation, no history words.

Base: master with `cleanup_c5_dedup_plan.md` merged. Never `lake update`, never `lake clean`, never build Mathlib.

## Owner decisions (2026-11-13, fixed)

Recommended by the manager and confirmed by the owner. Stop with a decision question only where a phase says so.

1. **`get_tensor*` → `getElem_tensor*`** (A8): statements about `x[idx]` are named `getElem_…`, as in core and
   Mathlib and as the `Vector.*` level already does. Includes `TensorKernelOps.get_tensorMap`, `get_tensorZip`,
   `get_tensorMap_id` and the complex twins.
2. **`tensorGemvNew`/`tensorGemmNew` keep their names** (A7; 290 occurrences, and no clearly better name). The
   class docstring says in its first sentence that `New` means "writes into a fresh output".
3. **Group/Ring/Field classes move from `NumLean.Interfaces.Algebra` into `NumLean`** (S7), where every other
   class is. The `export` and the `open Interfaces.Algebra` lines go.
4. **`Scalars/*/Kernel.lean` → `CNames.lean`** (they hold the C name tables; "kernel" names three unrelated things,
   K11).
5. **The global lexicographic `LT`/`LE` on `α × β` are removed** (H14; decision V-(a) of C4, not carried out).
   The orders on products are the explicit ones: `<ˡ`/`≤ˡ` (`LexOrder`), `<ᶜ`/`≤ᶜ` (`ColexOrder`) and the
   elementwise order; Mathlib's `Prod.instLE` is pointwise and disagrees with the installed instance. The order
   of the linearization of an `IndexType` is stated as `toFin i < toFin j`.

6. **`STensor` → `SmallTensor`** (owner, 2026-11-13): "S" reads as "sparse", and sparse tensors are planned (they
   will get spelled-out names of their own). "Small" needs no explanation; "static" would. `STensorOps` →
   `SmallTensorOps`, and every identifier, file and directory that carries the name follows.

## Rules

1. **Rename, no alias.** No `@[deprecated]` alias and no shim; downstream is fixed by hand at its next pin bump
   from the table of Phase 5.
2. One rename family per step, done with search-and-replace over `NumLean/`, `Tests/`, `Benchmarks/` and the
   README files, then built. Docstrings and comments follow the new name.
3. Statements, proofs and generated code do not change (tests, IR tests, `scripts/codegen_check.py` unchanged).
4. A name not listed here that is found to break the naming rules is recorded under `## More names` for the
   owner, not renamed.

## Phase 1: Entry lemmas and small names [done]

Workflow-step-build: changed

- Decision 1: `get_tensor*` → `getElem_tensor*` at the class and `ArrayType` levels (about 75 occurrences), and
  the kernel twins. The four spellings A8 lists become one scheme: `getElem_tensorX` at an index,
  `getElem_tensorX_eval` at `ymap i`; `atLayout_tensorX` stays where the statement is about `atLayout`.
- Decision 2: the docstring.
- Decision 4: `Scalars/*/Kernel.lean` → `CNames.lean` (`scripts/mv`).
- Test files named after something else than their subject (K11: `Tests/TensorKernel.lean` tests `Tensor.map`,
  and the others the entry lists): `scripts/mv` to the subject's name; `lakefile.lean` and `Tests.lean` follow.
- Small names: `twoProd_hunder`; `mul_aux_0…3` (G12) get names that say what they state; `instROpsOfRCLikeReal`;
  `Fin.equivZeroRange` and `FinHTuple.equivZeroRange` have opposite directions under one name (H5): the names
  show the direction; `DoubleDouble.toReal` and `AdaptiveFloat.eval` are the same notion (G12): one name; binder
  names `R Rs` and `K Ks` used for the same roles in the kernel files (K8): one convention per role.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; no occurrence of an old name in the
repository (search, `ai/notes/` excepted); tests unchanged.

### Done (Phase 1)

Old → new (input for Phase 5):

| Old | New |
|---|---|
| `TensorRingOps.get_tensorAxpy`, `get_tensorAxpySelf`, `get_tensorScal`, `get_tensorMul`, `get_tensorGer`, `get_tensorAxpy_id`, `get_tensorScal_id`, `get_tensorMul_id`, `get_tensorGemv`, `get_tensorGemm`, `get_tensorGemvNew`, `get_tensorGemmNew` | `TensorRingOps.getElem_tensorAxpy`, …, `getElem_tensorGemmNew` (same suffixes) |
| `ArrayType.get_tensorGemvNew_eq_foldl`, `get_tensorGemmNew_eq_foldl` | `ArrayType.getElem_tensorGemvNew_eq_foldl`, `getElem_tensorGemmNew_eq_foldl` |
| `TensorKernelOps.get_tensorMap`, `get_tensorZip`, `get_tensorMap_id`, `get_tensorZip_id` | `TensorKernelOps.getElem_tensorMap`, `getElem_tensorZip`, `getElem_tensorMap_id`, `getElem_tensorZip_id` |
| `ComplexTensorKernelOps.get_tensorMap`, `get_tensorZip`, `get_tensorMap_id`, `get_tensorZip_id` | `ComplexTensorKernelOps.getElem_tensorMap`, … (same four) |
| `NumLean.Data.Scalars.{Float64,Float32,Complex64,Complex32}.Kernel` | `NumLean.Data.Scalars.{Float64,Float32,Complex64,Complex32}.CNames` |
| `Tests.TensorKernel`, `NumLean.Tests.TensorKernel` | `Tests.TensorMapEval`, `NumLean.Tests.TensorMapEval` |
| `Tests.ComplexTensorKernel`, `NumLean.Tests.ComplexTensorKernel` | `Tests.ComplexTensorMapEval`, `NumLean.Tests.ComplexTensorMapEval` |
| `AdaptiveFloat.twoProd_hunder` | `AdaptiveFloat.mul_eq_zero_or_exactProductBound_le_of_onGrid` |
| `instROpsOfRCLikeReal`, `instLawfulROpsOfRCLikeReal` | `instROpsReal`, `instLawfulROpsReal` |
| `FinHTuple.equivZeroRange` | `FinHTuple.zeroRangeEquiv` |
| `DoubleDouble.toReal`, `DoubleDouble.toReal_ofFloat` | `DoubleDouble.eval`, `DoubleDouble.eval_ofFloat` |

`TensorRingOps` docstring: its first sentence now says that the suffix `New` means "writes into a fresh output";
`tensorGemvNew` and `tensorGemmNew` keep their names.
Binders in `NumLean/Data/Tensor/MaxEntry.lean`: `R Rs` → `K Ks`.

Settled choices:

- The renamed modules are not in `lakefile.lean`; `Tests.lean`, the umbrellas (`NumLean.lean`,
  `Scalars/Float64.lean`, `Float32.lean`), the two `KernelExpr` tests and `scripts/fix-imports.sh` (`HAND_KEPT`:
  "omits Complex32.CNames", "omits Complex64.CNames") follow. `scripts/mv` misses `public import` lines: after a
  move, grep for the old module name and fix those by hand.
- `get_tensor_elem_tactic*` (the tactics) keep their names: they are tactics, not entry lemmas (the Phase 5 table does not list them).
- `Eval` test names (`TensorMapEval`, `ComplexTensorMapEval`): these files are bit-equality run-time tests of the
  user API, named after their subject like `Float64TensorAlgebraEval`; `TensorMap`/`ComplexTensorMap` (which test
  `compile_kernel`) and `TensorKernel{Buffer,Coherence,IR,Layouts}` (class-level tests) keep their names.
- `eval` rather than `toReal` for `DoubleDouble`: `AdaptiveFloat.eval` has about 80 uses, the `eval_*` family and
  the bridge `toReal_eq_eval`, while `DoubleDouble.toReal` had no downstream users and had to be `protected` to
  avoid shadowing `NumLean.toReal`.
- `Fin.equivZeroRange` keeps its name: its source type is the namespace and its target is in the name, the
  pattern of Mathlib's `Fin.equivSubtype`; `FinHTuple.zeroRangeEquiv` now matches `zeroRangeEquivFin` and
  `zeroRangeEquivNatRange` (target in the name, source implied).
- Binder convention in the kernel files: `K`/`Ks` is the element scalar of the tensor and its storage, `R` is the real
  scalar (real sort of complex kernels, result of `mapMax`/`mapSum`); `MaxEntry.lean` was the only file that used
  `R Rs` for the element scalar. Outside the kernel files `R Rs` stays the library-wide real-scalar convention.
- `mul_aux_0…3` (G12) were already renamed in C5b Phase 4 s11, to `Rounding.dwTimesDW3_bound_tl0`, `_tl1`,
  `_cl2`, `_cl3` and `dwTimesDW3_bound_final`; nothing was left to do here.

## More names

Not renamed (Rule 4, for the owner):

- `Vector.getElem_tensorGemv_eq_foldl` and `Vector.getElem_tensorGemm_eq_foldl` are stated at `ymap i` /
  `cmap (b.prod (i.prod j))` but have no `_eval`.
- `Vector.getElem_tensorGemvNew_eq_foldl` and `Vector.getElem_tensorGemmNew_eq_foldl` are not listed: they are
  stated at the row-major position of the fresh output (`FinHTupleMap.rowMajorMap …`), not at `ymap i`, like
  `TensorRingOps.getElem_tensorGemvNew`, so they fit the scheme.

## Phase 2: Algebra classes in namespace `NumLean` [done]

Workflow-step-build: changed

- Decision 3: the 15 classes of `Interfaces/Algebra/{Group,Ring,Field}` are declared in `NumLean`; the `export` in
  `Interfaces/Algebra.lean` and every `open Interfaces.Algebra` (57 files mention the namespace) go; qualified
  names such as `NumLean.Interfaces.Algebra.LawfulMonoidOps.mul_comm` become `LawfulMonoidOps.mul_comm`.
- Check for clashes with Mathlib names that become visible once the namespace is flat (`NumLean.Algebra…`,
  instance names). A clash that needs more than a local qualification: stop with a decision question.
- Instance names that carried the namespace (`instAddGroupOpsProd`, `instAxpyProd`, …) keep their last component.

**Exit criterion:** builds with no new warnings; `Interfaces.Algebra` occurs nowhere as a namespace; tests
unchanged; `Tests/BridgeRoundTrip.lean` unchanged.

### Done (Phase 2)

Old → new (input for Phase 5): every `NumLean.Interfaces.Algebra.X` is now `NumLean.X`, for the 15 classes
`AddMonoidOps … LawfulFieldOps` of `Interfaces/Algebra/{Group,Ring,Field}` and for their members and theorems
(`LawfulMonoidOps.mul_comm`, `FieldOps.toRatCast`, `AddMonoidOps.nsmul`, …). The bridge and Prod instances keep
their names (`instAxpyProd`, …); only their namespace changed.

- The 9 files declare in `NumLean` directly (no `namespace Interfaces`/`Algebra`). `NumLean/Interfaces/Algebra.lean`
  is now only the aggregator imports (no `export`, no namespace block).
- `open Interfaces.Algebra` in all its forms (`open … in`, `open … Interfaces Algebra`) and every qualified
  `Interfaces.Algebra.X` name are gone from `NumLean/` and `Tests/`; outside `import` module paths and `ai/notes/`
  `Interfaces.Algebra` appears nowhere (README files included). The module paths are unchanged (no file moves).
- Clash check: none of the 15 class names exists at the root or in Mathlib; they resolve exactly as the old `export`
  aliases did, and the clean build rules out duplicate instance names. `NumLean.Algebra.Deriving` predates this
  phase and is untouched.
- Five test files changed, only in `open` lines or in a name's qualifier; no test statement changed.
  **Exception to the exit criterion:** `Tests/BridgeRoundTrip.lean` lost the token `NumLean.Interfaces.Algebra` from
  its 8 `open` lines, because opening a namespace that no longer exists is an error; its examples are unchanged.
- `lake build NumLeanAll Tests`: 3965 jobs, no errors, no warnings.

## Phase 3: Orders on products [done]

- Decision 5: remove `instLT`, `instLE` on `α × β` and `lt_mk`, `le_mk` from `Data/Prod/Order.lean`. Every use
  site of `<`/`≤` on a product that meant the lexicographic order says so (`<ˡ`, `≤ˡ`); one that meant the
  position in the linearization uses `toFin`.
- The module docstring of `Data/Prod/Order.lean` says which orders exist and that none is the default; the
  "WARNING: importing this file installs…" comment goes.
- **Stop rule:** if more than about 30 use sites need a change, or a run-time path (a loop bound, a `Decidable`
  instance in compiled code) depends on the removed instances, stop with a decision question and the list of
  sites before changing them.

**Exit criterion:** builds with no new warnings; `example : LT (ℕ × ℕ)` resolves to Mathlib's or core's instance
only (a test states which); tests and IR tests unchanged.

### Done (Phase 3)

Removed (input for Phase 5): `NumLean.Prod.instLT`, `NumLean.Prod.instLE` → use `<ˡ`/`≤ˡ` (or `toFin i < toFin j`
for the position in the linearization); `NumLean.Prod.lt_mk`, `NumLean.Prod.le_mk` → `NumLean.Prod.lexLT_mk`,
`NumLean.Prod.lexLE_mk`.

- Use sites changed: none. The stop rule was not triggered; no run-time path depended on the instances.
- Test: `Tests/OrderInstances.lean` (imports `NumLean`) pins `LT (ℕ × ℕ)` to `Prod.instPreorder.toLT` and
  `LE (ℕ × ℕ)` to `Prod.instLE_mathlib`, by `rfl` examples and `#guard_msgs` on `#synth`.
- `Data/Prod/Order.lean` now has a module docstring: the three explicit orders (lex `<ˡ`/`≤ˡ`, colex `<ᶜ`/`≤ᶜ`,
  elementwise `<ₑ`/`≤ₑ`), none the default, and `toFin i < toFin j` for the position in the linearization; the
  "WARNING: importing this file installs…" comment is gone. `NumLean/Interfaces/README.md` gained one sentence saying
  the same.
- Checked on the compiled environment: no declaration of `NumLean.*` or `Tests.*` refers to Mathlib's
  `Prod.instLE_mathlib`, `Prod.instPreorder` or `Prod.instPartialOrder`, so no theorem or `Decidable`/loop path
  switched from the lexicographic to the componentwise order. IR tests untouched; no new definitions.
- `lake build NumLeanAll Tests`: 3965 jobs, no errors, no warnings.
- Downstream warning: `<`/`≤` on a product of `ℕ`, `ℤ`, … still type-checks downstream but now means Mathlib's
  componentwise order. Phase 5 must flag this in the table, and downstream must search for such uses by hand.

## Phase 4: `STensor` → `SmallTensor` [done]

Workflow-step-build: changed

- Decision 6: the type `STensor` → `SmallTensor`, the class `STensorOps` → `SmallTensorOps`, and with them every
  declaration, namespace, instance name, macro and attribute that contains the name (`generate_stensor_family` →
  `generate_small_tensor_family`, `Tests/STensor*.lean` → `Tests/SmallTensor*.lean`, `Data/STensor/` →
  `Data/SmallTensor/`, with `scripts/mv`). In running text "STensor" becomes "small tensor" or `SmallTensor`.
- Names where `STensor` is one component among others keep their shape: `STensor.matrixEquiv` →
  `SmallTensor.matrixEquiv`, `toSTensor` → `toSmallTensor`.
- About 1,400 occurrences in 61 files. Generated code is unchanged up to symbol names: the IR tests' expected
  output is updated for the names only, and the diff of each such file is names only.

**Exit criterion:** builds with no new warnings; `STensor` occurs nowhere in the repository outside `ai/notes/`
(search, case-sensitive, also `stensor`); tests pass; STensor benchmarks build.

### Done (Phase 4)

Old → new (input for Phase 5):

- `NumLean.STensor` (type and namespace, every `STensor.X`) → `NumLean.SmallTensor`;
- `STensorOps` (and its fields) → `SmallTensorOps`;
- `NumLean.STensor.Float64` / `Float32` and their `instSTensorOps` → `NumLean.SmallTensor.Float64` / `Float32` and
  `instSmallTensorOps`;
- `instSTensorOpsRat`, `instSTensorOpsAdaptiveFloat` → `instSmallTensorOpsRat`, `instSmallTensorOpsAdaptiveFloat`;
- `generate_stensor_family`, `generate_stensor_flat_writer` → `generate_small_tensor_family`,
  `generate_small_tensor_flat_writer`;
- the modules `NumLean.Data.STensor[.*]` → `NumLean.Data.SmallTensor[.*]`;
- `Tests.STensor*` → `Tests.SmallTensor*`;
- the exes `stensorFemBenchmark`, `stensorP2PBenchmark` → `smallTensorFemBenchmark`, `smallTensorP2PBenchmark`;
- the bench and kernel labels `stensor_fem`, `stensor_p2p` → `small_tensor_fem`, `small_tensor_p2p`;
- downstream rule: replace `STensor` → `SmallTensor` and `generate_stensor_` → `generate_small_tensor_`.

Settled choices:

- The notes `ai/notes/stensor_plan.md` and `stensor_v2_plan.md` keep their names; pointers to them from code and docs
  read "the small-tensor v2 plan in `ai/notes/`".
- The two perf records were renamed with their names rewritten and their numbers, times and commits kept.
- The codegen specs were checked against the new mangled names.
- Lines were not rewrapped.
- The `NumLean/Interfaces/README.md` lines for these names were updated in this phase (names, articles, the plan
  pointer), so Phase 5's README item needs no further `SmallTensor` edit.

Open (not blocking; for a later prose pass): two docstrings in `Benchmarks/SmallTensor/FemQuad.lean` (lines 35 and
306) still say "an `SmallTensor`"; they should say "a". The per-file names-only diffs against the old files were
not run (neither by the steps nor by the gate); the evidence is the build, the tests, the codegen spec checks and
the empty search.

Build: `lake build NumLeanAll Tests smallTensorFemBenchmark smallTensorP2PBenchmark adaptiveFloatDetBenchmark`: 7652
jobs, no errors, no warnings; `lake test` passes. A search for `STensor`/`stensor` outside `ai/notes/` finds nothing.

## Phase 5: Downstream table

- `## Downstream renames` in this note: every public name changed by this plan and by the removal and dedup plans
  (old → new, or "removed, use …"), in a form that can be applied with search-and-replace. `STensor` → `SmallTensor` is one line of the
  table (about 1,400 occurrences each in SciLeanFMM and SciLeanAMR, 8 in SciLeanFEM). For Phase 2 the
  24 downstream lines of S7 are listed with their files (SciLeanFEM, SciLean; from the finding, rechecked by a
  read-only search of the downstream repositories). The Phase 2 rule is one line: `Interfaces.Algebra.X` → `X`
  (drop the qualifier, and delete `open … Interfaces.Algebra`); see `### Done (Phase 2)`.
- `NumLean/Interfaces/README.md`: the names it lists follow (the README's restructuring is the docs plan's).
- No downstream edits in this plan.

**Exit criterion:** the table is complete (every old name of the table is absent from NumLean; every new name
exists).
