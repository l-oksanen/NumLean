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

## Phase 5: Downstream table [done]

- `## Downstream renames` in this note: every public name changed by this plan and by the removal and dedup plans
  (old → new, or "removed, use …"), in a form that can be applied with search-and-replace. `STensor` → `SmallTensor` is one line of the
  table (729 occurrences in SciLeanFMM, 348 in NumLeanSparse, 18 in SciLeanFEM, 4 in SciLeanGeometry, none elsewhere; see
  `#### Phase 4: occurrence counts`). For Phase 2 the 26 downstream lines are listed with their files (S7's 24 in SciLean,
  SciLeanFEM and NumLeanOpenCL, plus 2 in NumLeanSparse; the 2 NumLeanSpecialFunctions docstring lines name that repository's own
  modules and stay). The Phase 2 rule is one line: `Interfaces.Algebra.X` → `X` (drop the qualifier, and delete
  `open … Interfaces.Algebra`; the pasteable perl form is in the Phase 2 row of `### Names plan (C5c)`); see `### Done (Phase 2)`.
- `NumLean/Interfaces/README.md`: the names it lists follow (the README's restructuring is the docs plan's); the one stale
  name, `Complex32/Kernel.lean` → `Complex32/CNames.lean`, is fixed.
- No downstream edits in this plan.

**Exit criterion:** the table is complete (every old name of the table is absent from NumLean; every new name
exists).

## Downstream renames

Read-only search of the downstream repositories, checked on 2026-11-14; no downstream file is changed by this plan.

### How to apply

Repositories searched, with their HEAD commit:

| Repository | HEAD |
|---|---|
| `~/scilean/SciLean` | `37a44bc` |
| `~/scilean/SciLeanFEM` | `6faac9a` |
| `~/scilean/SciLeanFMM` | `f0e4c85` |
| `~/scilean/SciLeanAMR` | `05b7b6e` |
| `~/scilean/SciLeanGeometry` | `62df507` |
| `~/scilean/NumLeanOpenCL` | `e70f0e3` |
| `~/scilean/NumLeanSparse` | `ee566a1` |
| `~/scilean/NumLeanSpecialFunctions` | `ae689d4` |
| `~/scilean/SciLeanPPL` | `548b0f9` |
| `~/Documents/sympert` | `1ddd69b` |

Search used (per repository `$R`; the `Downstream` column is its result for the pattern of the row):

```
grep -rnE '<pattern>' --include='*.lean' --include='*.md' --include='*.toml' \
  --exclude-dir='.lake*' --exclude-dir=.agentcall --exclude-dir=.git "$R"
```

Order of application:

1. First the lines marked "removed": fixed by hand (there is no one-to-one replacement).
2. Then the renames, in any order.
3. The `STensor` → `SmallTensor` rule last, because removed `STensor.X` names must be found under their old spelling.

The `import` lines of `NumLean.Interfaces.Algebra.*` modules do not change: the module paths are unchanged (Phase 2 moved
no file). Uses by dot notation (`x.toReal` on a `DoubleDouble`, `e.equivZeroRange` on a `FinHTuple` equivalence) are not
found by a search; the downstream build finds them.

### Names plan (C5c)

`Search → replace` is a regex (`grep -E`/`perl`, `$1` is the first group) or a literal. `Downstream` is `repo: lines`
or `—` (no hit in the ten repositories).

| Old | New | Search → replace | Downstream |
|---|---|---|---|
| *Phase 1* | | | |
| `NumLean.TensorRingOps.get_tensorX` (`X` = `Axpy`, `AxpySelf`, `Scal`, `Mul`, `Ger`, `Gemv`, `Gemm`, `GemvNew`, `GemmNew`, with the suffixes `_id`), `NumLean.ArrayType.get_tensorGemvNew_eq_foldl`, `get_tensorGemmNew_eq_foldl`, `NumLean.TensorKernelOps.get_tensorX` and `NumLean.ComplexTensorKernelOps.get_tensorX` (`X` = `Map`, `Zip`, with `_id`) | `getElem_tensorX` (same owner, same suffix) | `\bget_tensor(Axpy\|AxpySelf\|Scal\|Mul\|Ger\|Gemv\|Gemm\|GemvNew\|GemmNew\|Map\|Zip)` → `getElem_tensor$1`. The tactic `get_tensor_elem_tactic` (and `get_tensor_elem_tactic*`) keeps its name: the regex does not match it | sympert: `Sympert/Internal/Spec/Kernels.lean:12,128,152,197,222,375` (`get_tensorMul`, `get_tensorMul_id`, `get_tensorGemm`); `NUMLEAN_GAPS.md:185,210,225,226` (prose about `get_tensorGemm`, `get_tensorGemmNew`; lines 255 and 311 name `get_tensorGemmBatched`, `get_tensorGemmBatchedSel`, which are proposals and not NumLean names: the regex also matches them, leave them) |
| `NumLean.Data.Scalars.Float64.Kernel` | `NumLean.Data.Scalars.Float64.CNames` | `Scalars\.Float64\.Kernel\b` → `Scalars.Float64.CNames` (and the path `Float64/Kernel.lean` → `Float64/CNames.lean`) | — |
| `NumLean.Data.Scalars.Float32.Kernel` | `NumLean.Data.Scalars.Float32.CNames` | `Scalars\.Float32\.Kernel\b` → `Scalars.Float32.CNames` | — |
| `NumLean.Data.Scalars.Complex64.Kernel` | `NumLean.Data.Scalars.Complex64.CNames` | `Scalars\.Complex64\.Kernel\b` → `Scalars.Complex64.CNames` | — |
| `NumLean.Data.Scalars.Complex32.Kernel` | `NumLean.Data.Scalars.Complex32.CNames` | `Scalars\.Complex32\.Kernel\b` → `Scalars.Complex32.CNames` | — |
| `Tests.TensorKernel`, `NumLean.Tests.TensorKernel` | `Tests.TensorMapEval`, `NumLean.Tests.TensorMapEval` | `\b(NumLean\.)?Tests\.TensorKernel\b` → `$1Tests.TensorMapEval` (leave `TensorKernel{Buffer,Coherence,IR,Layouts}` alone) | — |
| `Tests.ComplexTensorKernel`, `NumLean.Tests.ComplexTensorKernel` | `Tests.ComplexTensorMapEval`, `NumLean.Tests.ComplexTensorMapEval` | `\b(NumLean\.)?Tests\.ComplexTensorKernel\b` → `$1Tests.ComplexTensorMapEval` | — |
| `NumLean.AdaptiveFloat.twoProd_hunder` | `NumLean.AdaptiveFloat.mul_eq_zero_or_exactProductBound_le_of_onGrid` | `\btwoProd_hunder\b` → `mul_eq_zero_or_exactProductBound_le_of_onGrid` | — |
| `NumLean.instROpsOfRCLikeReal` | `NumLean.instROpsReal` | `\binstROpsOfRCLikeReal\b` → `instROpsReal` | SciLeanFMM: `ai/notes/fmm_laplace3d_refinement_plan.md:448` (prose) |
| `NumLean.instLawfulROpsOfRCLikeReal` | `NumLean.instLawfulROpsReal` | `\binstLawfulROpsOfRCLikeReal\b` → `instLawfulROpsReal` | — |
| `NumLean.FinHTuple.equivZeroRange` | `NumLean.FinHTuple.zeroRangeEquiv` | `\bFinHTuple\.equivZeroRange\b` → `FinHTuple.zeroRangeEquiv`, qualified only: `Fin.equivZeroRange` keeps its name, so do not replace the bare `equivZeroRange` | — (a use as `e.equivZeroRange` is found by the build) |
| `NumLean.DoubleDouble.toReal` | `NumLean.DoubleDouble.eval` | `\bDoubleDouble\.toReal\b` → `DoubleDouble.eval` | — (`x.toReal` on a `DoubleDouble` is found by the build; the two files that mention `DoubleDouble`, in NumLeanSpecialFunctions, do not use `toReal`) |
| `NumLean.DoubleDouble.toReal_ofFloat` | `NumLean.DoubleDouble.eval_ofFloat` | `\bDoubleDouble\.toReal_ofFloat\b` → `DoubleDouble.eval_ofFloat` | — |
| *Phase 2* | | | |
| `NumLean.Interfaces.Algebra.X` for every `X` of the 15 classes `AddMonoidOps … LawfulFieldOps` and their members and theorems (`LawfulMonoidOps.mul_comm`, `AddMonoidOps.nsmul`, `AddGroupOps.zsmul`, `FieldOps.toRatCast`, the `instAddGroupOpsProd`, `instAxpyProd` instances, …) | `NumLean.X` | the qualifier, on non-`import` lines only: `perl -pi -e 's/(?<![\w.])(NumLean\.)?Interfaces\.Algebra\.(?=[A-Za-z_])/$1/g unless /^\s*(public\s+\|meta\s+)*import\b/'` (the lookbehind keeps the repo's own module paths such as `NumLeanSpecialFunctions.Interfaces.Algebra.*` out; or apply the replacement only to the 26 lines of `#### Phase 2: the downstream lines`); `open` lines, by hand or: `open NumLean.Interfaces.Algebra` → delete the line; `open NumLean NumLean.Interfaces.Algebra` → `open NumLean`; `open Tensor Interfaces.Algebra` → `open Tensor`; `open NumLean.Interfaces.Algebra (instAddGroupOpsProd instAxpyProd)` → `open NumLean (instAddGroupOpsProd instAxpyProd)`; `open NumLean.Interfaces.Algebra IndexType` → `open NumLean IndexType`; `open Interfaces.Algebra` → delete the line. `import` lines keep their module paths | the 26 lines of `#### Phase 2: the downstream lines` |
| *Phase 3* | | | |
| `NumLean.Prod.instLT`, `NumLean.Prod.instLE` (`<`, `≤` on `α × β` as the lexicographic order): **removed** | use `<ˡ`/`≤ˡ`, or `toFin i < toFin j` for the position in the linearization | by hand. **Warning:** `<`/`≤` on a product of `ℕ`, `ℤ`, … still type-checks but now means Mathlib's componentwise order, so the build does not find a use that meant the lexicographic order: search for `<`/`≤` on products by hand | not searchable |
| `NumLean.Prod.lt_mk` | `NumLean.Prod.lexLT_mk` | `\bProd\.lt_mk\b` → `Prod.lexLT_mk` | — |
| `NumLean.Prod.le_mk` | `NumLean.Prod.lexLE_mk` | `\bProd\.le_mk\b` → `Prod.lexLE_mk` | — |
| *Phase 4 (apply last)* | | | |
| `NumLean.STensor` (type and namespace, every `STensor.X`), `STensorOps` and its fields, `NumLean.STensor.Float64`/`Float32`, `instSTensorOps`, `instSTensorOpsRat`, `instSTensorOpsAdaptiveFloat` (declared inside the namespaces: `NumLean.SmallTensor.Float64.instSmallTensorOps`, `NumLean.SmallTensor.Float32.instSmallTensorOps`, `NumLean.SmallTensor.instSmallTensorOpsRat`, `NumLean.SmallTensor.instSmallTensorOpsAdaptiveFloat`), `toSTensor` (no such declaration existed in `612b185` or before Phase 4; the rule is harmless), the modules `NumLean.Data.STensor[.*]` and `Tests.STensor*` | `SmallTensor`, `SmallTensorOps`, `instSmallTensorOps`, `instSmallTensorOpsRat`, `instSmallTensorOpsAdaptiveFloat`, `toSmallTensor`, `NumLean.Data.SmallTensor[.*]`, `Tests.SmallTensor*` | `STensor` → `SmallTensor` (case-sensitive; a path `Data/STensor` → `Data/SmallTensor` is covered by the same rule) | SciLeanFMM 729, NumLeanSparse 348, SciLeanFEM 18, SciLeanGeometry 4, SciLeanAMR 0 (counts below) |
| `generate_stensor_family`, `generate_stensor_flat_writer` | `generate_small_tensor_family`, `generate_small_tensor_flat_writer` | `generate_stensor_` → `generate_small_tensor_` | NumLeanSparse: `NUMLEAN_GAPS.md` (1 line, `generate_stensor_flat_writer`) |
| exes `stensorFemBenchmark`, `stensorP2PBenchmark`; bench and kernel labels `stensor_fem`, `stensor_p2p` | `smallTensorFemBenchmark`, `smallTensorP2PBenchmark`; `small_tensor_fem`, `small_tensor_p2p` | `stensorFemBenchmark` → `smallTensorFemBenchmark`; `stensorP2PBenchmark` → `smallTensorP2PBenchmark`; `stensor_fem` → `small_tensor_fem`; `stensor_p2p` → `small_tensor_p2p` | — |

The notes `ai/notes/stensor_plan.md` and `stensor_v2_plan.md` keep their names: the case-sensitive rule above does not touch
`stensor_plan.md`/`stensor_v2_plan.md` (lowercase), but do not apply a case-insensitive replace.

#### Phase 2: the downstream lines

`grep -rn 'Interfaces\.Algebra'` in the ten repositories, without the `import` lines, gives 28 lines: 26 to change and 2 docstring lines
of NumLeanSpecialFunctions (`Interfaces/Algebra/RCLike/Basic.lean:7,12`), which mention only module paths and must not be touched: `NumLeanSpecialFunctions.Interfaces.Algebra.*` are that repository's own modules, not NumLean's, and the docstring names `NumLean.Interfaces.Algebra.RCLike.Basic` as a module path. Of the 26,
the finding's 24 are those of SciLean, SciLeanFEM and NumLeanOpenCL; NumLeanSparse (2 lines) is new.

SciLean (3):

- `SciLean/Quadrature/Internal/Spec/RoundingNatCast.lean:16`: `open NumLean NumLean.Interfaces.Algebra`
- `SciLeanTests/ValuesGeneral.lean:128`: `open NumLean.Interfaces.Algebra`
- `SciLeanTests/Generalization/Probe.lean:27`: `open NumLean.Interfaces.Algebra (instAddGroupOpsProd instAxpyProd)`

SciLeanFEM (4):

- `SciLeanFEM/Space/Basic.lean:223`: `  nsmul n u := ⟨Interfaces.Algebra.AddMonoidOps.nsmul n u.coeffs⟩`
- `SciLeanFEM/Space/Basic.lean:226`: `  zsmul n u := ⟨Interfaces.Algebra.AddGroupOps.zsmul n u.coeffs⟩`
- `SciLeanFEMTests/Impl/Space.lean:271`: `example : n • u = ⟨Interfaces.Algebra.AddMonoidOps.nsmul n u.coeffs⟩ := by`
- `SciLeanFEMTests/Impl/Space.lean:295`: `    ⟨fun z u => ⟨Interfaces.Algebra.AddGroupOps.zsmul z u.coeffs⟩⟩ := by`

NumLeanOpenCL (17; the first column is the path under `NumLeanOpenCL/` or `Tests/`):

- `Tests/OpenCLTests/RingInstance.lean:79`: `open NumLean Tensor Interfaces.Algebra`
- `Tests/OpenCLTests/ScalarAlgebra.lean:19`: `open NumLean NumLean.Interfaces.Algebra`
- `NumLeanOpenCL/Data/Ring/Admissible.lean:37`, `Scatter.lean:34`, `Gemm.lean:31`, `Elementwise.lean:56`, `Gemv.lean:30`,
  `Laws.lean:34`, `Reduce.lean:38`, `Basic.lean:27`, `Rounding.lean:29`, `LawsReduce.lean:29`: `open Tensor Interfaces.Algebra`
- `NumLeanOpenCL/Data/Ring/Instances.lean:35`: `open Interfaces.Algebra`
- `NumLeanOpenCL/Data/Scalar/Float32Algebra.lean:27`, `Complex32Algebra.lean:30`, `Complex64Algebra.lean:30`,
  `Float64Algebra.lean:27`: `open NumLean.Interfaces.Algebra`

NumLeanSparse (2):

- `NumLeanSparse/Internal/SparseVector/Dot.lean:26`: `open NumLean.Interfaces.Algebra IndexType`
- `NumLeanSparse/Internal/SparseVector/Algebra.lean:22`: `open NumLean.Interfaces.Algebra`

#### Phase 4: occurrence counts

`grep -rhoi stensor <repo> (same includes and excludes) | wc -l`: these replace the estimates of the phase text.

| Repository | Count |
|---|---|
| SciLeanFMM | 729 |
| NumLeanSparse | 348 |
| SciLeanFEM | 18 |
| SciLeanGeometry | 4 |
| SciLean, SciLeanAMR, NumLeanOpenCL, NumLeanSpecialFunctions, SciLeanPPL, sympert | 0 |

The case-insensitive count includes names that are not NumLean's, which the case-sensitive rule treats as follows:

- `pointsTensor` in SciLeanFEM (`SciLeanFEMTests/Impl/Symbolic.lean`, 2 hits): a false match (`poin`**`tsTensor`**); the rule does not touch it.
- Lowercase own identifiers, not touched by the case-sensitive rule (rename by hand if wanted): SciLeanFMM `stensorChildCenter`
  (and `_eq_octChildCenter`, `_normalized`), `stensorPoints`, `stensorTree`, `stensorDecisions`, `stensorBuilt`,
  `stensorTopDown`, `stensorRadii`, `stensorPlan`; NumLeanSparse `getElem_sum_stensor`, `Internal.getElem_sum_stensor`.
- Own identifiers that contain `STensor` and are renamed by the rule (consistent, but they are not NumLean's):
  SciLeanFMM `FMM.Impl.instInhabitedSTensor`, `instCellPointSTensor`, `section STensorPoint`, `keyChecksSTensor`, the file
  `STensorFmmMigration.lean`.
- Note names kept: SciLeanFMM and NumLeanSparse mention `stensor_plan.md`/`stensor_v2_plan.md` (lowercase, unchanged).

### Removal and dedup plans (C5a, C5b)

Sources: `cleanup_c5_removal_plan.md` (Phase 1 and Phase 2, the `**Done**` lines) and `cleanup_c5_dedup_plan.md` (`## Totals`,
*Removed*, and the per-phase `**Public names that disappeared**`). The removal plan gives short names only: each is resolved
to its fully qualified name from the code before the plans (`git show 612b185:<file>`, `git diff 612b185 edbe1a6 -- NumLean`
for the removal plan, `git diff edbe1a6 d69a530 -- NumLean` for the dedup plan; read-only), and every removed declaration
below is absent from `NumLean`, `Tests` and `Benchmarks` at the current HEAD (checked by comparing the declaration lists of
`612b185`, `edbe1a6`, `d69a530` and HEAD; the fields, attributes, syntax kinds and files by search). Same table format and same search as `### Names plan (C5c)`; apply these lines before the
Names-plan renames, and before the `STensor` rule: a removed `STensor.X` is written under its old spelling, as it was when it
was removed.

The re-search (2026-11-14, ten repositories above) looked for the qualified name and for the last component (whole word). The
removal and dedup plans found no use; the re-search finds four, all recorded in the `Downstream` column:
`HasFlatRepr.block_add_le` (NumLeanSparse, 7 lines, a use the earlier searches did not see), `STensor.mul_add_lt`
(NumLeanSparse, 3 code and docstring lines plus 1 prose line; one use is unqualified, inside `namespace STensor`, and is found
only by the whole-word search `\bmul_add_lt\b`), `get_tensorGemm_rowMajor` (sympert, prose) and the moved `FinHTuple.ofEntry`
(NumLeanOpenCL, still imported through the old module). Matches that are
not NumLean's are not counted: SciLeanFMM's own `abbrev Idx (p : ℕ)` (`SciLeanFMM/Theory/Laplace3D/*`, not `NumLean.Idx`),
Lean's `MessageData.joinSep` (NumLeanSpecialFunctions `Audit.lean:52`, not `FinHTuple.Pretty.joinSep`), the `swapSliceSelf`
operations of `TensorType` (NumLeanOpenCL, not the removed `Vector.swapSlice`), SciLeanFEM's and NumLeanSpecialFunctions'
`*_real` lemmas, `HTuple.Range.mem_iff_le_lt` (NumLeanOpenCL, which stays) and `TensorIndexTypeOfRank.tensorEquiv`
(NumLeanSparse `Internal/Compressed/Segment.lean:87`, a field that stays). Last components such as `fold`, `modify`, `point`,
`real`, `layout`, `merge`, `Valid`, `check` match thousands of unrelated lines, so for those rows `Downstream` is the result of
the qualified search (`HTuple.fold`, `Layout.point`, …); a use by dot notation (`x.fold`, `i.toIdx`, `e.joinEquiv`) is found
by the downstream build, not by a search.

| Old | New | Search → replace | Downstream |
|---|---|---|---|
| *Removal plan, Phase 1* | | | |
| `Tests.VectorRangeIterators` (module and namespace), `Tests.VectorRangeIterators.Rank3` | `Tests.HTupleRangeRank3`, `Tests.HTupleRangeRank3.Rank3` | `\bTests\.VectorRangeIterators\b` → `Tests.HTupleRangeRank3` (and the path `Tests/VectorRangeIterators.lean` → `Tests/HTupleRangeRank3.lean`) | — |
| the `lean_lib` targets `Tests.TensorIndexRangeIterators`, `Tests.TensorIndexIteratorCompiler` (no source file); the root files `Pasted image.png`, `ProbeRowMajor.lean`, `importignore` | removed, no replacement | `TensorIndexRangeIterators\|TensorIndexIteratorCompiler\|ProbeRowMajor\|importignore` | — |
| the 57 per-suite copies of the test helpers `check`, `rand`, `mkFloat`, `s1`, `injective_s1`, `at0`, `injective_rank0`, `refOffsets`, `offsets`, namely `NumLean.Tests.S.h` for `S`: `h` = Axpy: `check`; BatchConjMatMul: `check`; Complex32Tensor: `check`; Complex64Buffer: `check`; Complex64NativeKernels: `rand`; Complex64TensorAlgebraEval: `check`; ComplexFunctions: `check`; ComplexPow: `check`; ComplexTensorKernelLayouts: `injective_s1`, `offsets`, `rand`, `refOffsets`, `s1`; CopySliceContiguous: `at0`, `check`, `injective_rank0`; Float64TensorAlgebraEval: `check`; FloatLiterals: `check`; GemmBatchConj: `check`, `rand`; IntegerTensors: `check`; InverseTrig: `check`; LayoutWalkKernels: `at0`, `check`, `injective_rank0`, `injective_s1`, `mkFloat`, `rand`, `refOffsets`, `s1`; MachinePrec: `check`; MatMulNoFill: `check`, `rand`; RankZeroKernels: `at0`, `check`, `injective_rank0`, `mkFloat`, `rand`; RealFunctions: `check`; RealOnComplexEval: `check`, `rand`; ScalarRoundingEval: `check`; SliceRangeOps: `check`, `rand`; TensorKernelBuffer: `injective_s1`, `mkFloat`, `rand`, `s1`; TensorKernelLayouts: `at0`, `injective_rank0`, `injective_s1`, `mkFloat`, `offsets`, `rand`, `refOffsets`, `s1`; ViewMatMul: `check` | `NumLean.Tests.Util.h` (one copy of each; a suite whose helper had a different body keeps its own) | `NumLean\.Tests\.(?!Util\.)[A-Z]\w*\.(check\|rand\|mkFloat\|s1\|injective_s1\|at0\|injective_rank0\|refOffsets\|offsets)\b` → `NumLean.Tests.Util.$1` (test-internal) | — |
| *Removal plan, Phase 2: H2, H7, H11* | | | |
| `NumLean.Idx` (structure) and its four anonymous `LT`, `LE`, `BEq`, `DecidableEq` instances, `NumLean.instOfNatIdx`, `NumLean.Idx.decLt`, `NumLean.Idx.decLe`, `NumLean.Idx.coeToUSize`, `NumLean.Idx.coeToNat`, `Fin.toIdx`, `NumLean.Idx.val_inj`, `val_toIdx`, `toFin`, `toFin_val`, `toIdx_toFin`, `toFin_toIdx`, `toNat_toIdx_of_lt`, `equivFin`, `elim0`, `toNat_merge`, `merge_div`, `merge_mod`, `merge`, `divIdx`, `modIdx`, `modIdx_merge`, `divIdx_merge`, `merge_divIdx_modIdx`, `inl`, `inr`, `val_inl`, `toNat_inr`, `sub_inr`, `sumEncode`, `sumDecode`, `sumDecode_encode`, `sumEncode_decode` (all `NumLean.Idx.*`; the module `NumLean.Data.Idx`) | removed, no replacement (dead code, no `IndexType` instance) | `NumLean\.Idx\b\|\bFin\.toIdx\b\|\binstOfNatIdx\b\|Data\.Idx\b` | — (SciLeanFMM's `Idx p` in `Theory/Laplace3D/{Matrix,Symmetry}.lean` is its own `abbrev`) |
| `NumLean.Fold.finViewInt`, `NumLean.Fold.finViewRcoProd`, `NumLean.Fold.finViewZeroHTuple` | `NumLean.Fold.FinRangeView.ofEntries (xs := <range>)` | `\bfinView(Int\|RcoProd\|ZeroHTuple)\b` → by hand (`Fold.finViewInt lo hi` → `Fold.FinRangeView.ofEntries (xs := (lo...hi : Std.Rco Int))`; the `Nat × Nat` and `HTuple` ranges need a `DecidableEq {a // a ∈ xs}` instance) | — |
| `NumLean.Fold.fold_int_eq_fin_foldl`, `NumLean.Fold.fold_rco_prod_eq_fin_foldl`, `NumLean.Fold.fold_zeroHTuple_eq_fin_foldl` | `NumLean.Fold.fold_eq_fin_foldl_of_entries (xs := <range>)` | `\bfold_(int\|rco_prod\|zeroHTuple)_eq_fin_foldl\b` → by hand | — |
| the grind attributes `get_tensor_elem` (`@[get_tensor_elem =>]`, `attribute [get_tensor_elem =>] not_le_toScalar_of_mem`; `register_grind_attr` of `NumLean.HTuple.Range`) and `grind_prod_order` (`@[…, grind_prod_order =]`, `register_grind_attr` in `NumLean.Data.Prod.OrderInit`); the module `NumLean.Data.Prod.OrderInit` | removed, no replacement: the lemmas keep their `grind =` tags, and nothing consumed the attributes. This is not the tactic `get_tensor_elem_tactic`, which keeps its name (nor `grind_htuple_order`) | `\bget_tensor_elem\b\|\bgrind_prod_order\b\|Prod\.OrderInit` (`\b` does not match `get_tensor_elem_tactic`: `_` is a word character) | — |
| *Removal plan, Phase 2: H9, H10* | | | |
| `NumLean.FinHTupleMap.compCast`, `NumLean.FinHTupleMap.eval_compCast`, `NumLean.FinHTupleMap.simpCast`, `NumLean.HTupleMap.simpCast`, `NumLean.HTupleMap.joinEquiv` (`NumLean.HTuple.joinEquiv` stays), `NumLean.FinHTupleMap.invFun_evalFin_lt_src`, `NumLean.FinHTupleMap.eval_invFun`, `NumLean.FinHTupleMap.mem_rangeNat_rowMajorIndex_of_eq`, `NumLean.FinHTupleMap.rangeNatInv_rowMajorIndex_of_eq` | removed, no replacement (dead code) | `\b(compCast\|eval_compCast\|simpCast\|invFun_evalFin_lt_src\|eval_invFun\|mem_rangeNat_rowMajorIndex_of_eq\|rangeNatInv_rowMajorIndex_of_eq)\b\|\bHTupleMap\.joinEquiv\b` | — |
| `NumLean.HTuple.fold`, `NumLean.HTuple.modify`, `NumLean.HTuple.eraseProfile` (`HTuple.basis`, `HTuple.getAddMonoidHom`, `HTuple.Range.fold` stay) | removed, no replacement (dead code) | `\bHTuple\.(fold\|modify\|eraseProfile)\b` | — |
| `NumLean.HTuple.Range.instMembershipRciHTuple`, `NumLean.HTuple.Range.instMembershipRocHTuple`, `NumLean.HTuple.Range.instMembershipRooHTuple`, `NumLean.HTuple.Range.instMembershipRoiHTuple`, `NumLean.HTuple.Range.instMembershipRicHTuple`, `NumLean.HTuple.Range.instMembershipRioHTuple`, `NumLean.HTuple.Range.instMembershipRiiHTuple` (the `Membership` instances for `Rci`, `Roc`, `Roo`, `Roi`, `Ric`, `Rio`, `Rii` on `HTuple`), `NumLean.HTuple.Range.mem_rci_iff`, `NumLean.HTuple.Range.mem_roc_iff`, `NumLean.HTuple.Range.mem_roo_iff`, `NumLean.HTuple.Range.mem_roi_iff`, `NumLean.HTuple.Range.mem_ric_iff`, `NumLean.HTuple.Range.mem_rio_iff`, `NumLean.HTuple.Range.mem_rii_iff` (`instMembershipRccHTuple`, `instMembershipRcoHTuple` and `mem_rcc_iff` stay) | removed, no replacement (dead code) | `\bmem_r(ci\|oc\|oo\|oi\|ic\|io\|ii)_iff\b\|\binstMembershipR(ci\|oc\|oo\|oi\|ic\|io\|ii)HTuple\b`; an `x ∈ (a<...b)`-style use of the removed ranges is not searchable (the build finds it) | — |
| *Removal plan, Phase 2: T4, T7* | | | |
| `NumLean.TensorIndexTypeOfRank.layout`, `NumLean.TensorIndexTypeOfRank.compact_layout`, `NumLean.TensorIndexTypeOfRank.layout_eval_tensorEquiv_eq_toFin` (the class fields; `tensorEquiv` stays), `NumLean.Tensor.Layout.Compact` | removed, no replacement (an instance no longer fills the three fields) | `\bcompact_layout\b\|\blayout_eval_tensorEquiv_eq_toFin\b\|\bLayout\.Compact\b\|\bTensorIndexTypeOfRank\.layout\b` | — (NumLeanSparse `Internal/Compressed/Segment.lean:87` mentions the kept `TensorIndexTypeOfRank.tensorEquiv`) |
| `NumLean.TensorIndexType.indexTypeOfShape_indexType`, `NumLean.TensorIndexType.indexTypeOfShape_tensorIndexType` (the wrapper instances; the recursive defs `indexTypeOfShapeIndexType`/`indexTypeOfShapeTensorIndexType` are now the instances) | removed, no replacement (instance resolution finds the instances) | `\bindexTypeOfShape_(indexType\|tensorIndexType)\b` | — |
| `NumLean.Tensor.Layout.point`, `NumLean.Tensor.Layout.rowMajor_leaf_eq_id`, `NumLean.Vector.swapSlice`, `NumLean.IndexType.enum_complete`, `NumLean.HasFlatRepr.Deriving.mkFieldLengthSum`, `NumLean.Tensor.Bucketed.toRagged_segment_key`, `NumLean.Tensor.Ragged.segmentIndex_in_range`, `NumLean.Tensor.copyInto_def`, `NumLean.Tensor.flat_uset`, `NumLean.Tensor.size_uset_data` (the commented-out field in `Interfaces/TensorType.lean` is not a name) | removed, no replacement (dead code) | `\bLayout\.point\b\|\browMajor_leaf_eq_id\b\|\bVector\.swapSlice\b\|\benum_complete\b\|\bmkFieldLengthSum\b\|\btoRagged_segment_key\b\|\bsegmentIndex_in_range\b\|\bcopyInto_def\b\|\bflat_uset\b\|\bsize_uset_data\b` | — (`swapSliceSelf` is another name) |
| *Removal plan, Phase 2: A3, K6, G14, S15* | | | |
| `NumLean.TensorRingOps.get_tensorGer_rowMajor`, `NumLean.TensorRingOps.get_tensorGemv_rowMajor`, `NumLean.TensorRingOps.get_tensorGemm_rowMajor` (the Names-plan rename `get_tensorX` → `getElem_tensorX` does not apply: they are removed; the private `Tensor.dot_def` of `VMul.lean` too) | removed, no replacement | `\bget_tensor(Ger\|Gemv\|Gemm)_rowMajor\b` | sympert: `NUMLEAN_GAPS.md:225` (prose, in a list with `View.getElem_matMul_toView`) |
| `NumLean.Vector.tensorProd`, `NumLean.Vector.tensorDiv`, `NumLean.Vector.tensorInv`, `NumLean.Vector.getElem_tensorDiv`, `NumLean.Vector.getElem_tensorInv` | removed, no replacement (dead code) | `\bVector\.tensor(Prod\|Div\|Inv)\b\|\bgetElem_tensor(Div\|Inv)\b` | — |
| `NumLean.IsKernel.eval_eq`, `NumLean.IsComplexKernel.eval_eq`, `NumLean.IsRealKernel.eval_eq`, `NumLean.isComplexKernel₂_iff` | removed, no replacement | `\bIs(Complex\|Real)?Kernel\.eval_eq\b\|\bisComplexKernel₂_iff\b` | — |
| `NumLean.STensor.get_real`, `NumLean.STensor.ofFn_real`, `NumLean.STensor.const_real` (the nine `*_real` statements of `STensor/RealSpec.lean` stay) | removed, no replacement | `\bSTensor\.(get\|ofFn\|const)_real\b` (before the `STensor` rule) | — |
| `NumLean.STensor.getElem_fin_eq_get`, `NumLean.STensor.getElem_nat_eq_get`, `NumLean.STensor.getElem_fin₂_eq_get`, `NumLean.STensor.getElem_nat₂_eq_get` (`getElem_eq_get` stays) | removed, no replacement (`getElem_eq_get`) | `\bSTensor\.getElem_(fin\|nat)₂?_eq_get\b` (before the `STensor` rule) | — |
| `NumLean.AdaptiveFloat.growBound_nonneg`, `NumLean.AdaptiveFloat.isFinite_of_mem_growList`, `NumLean.AdaptiveFloat.within_one`, `NumLean.IEEEBinary.abs_snd_twoSum_le_left`, `NumLean.Rounding.SumTree.numLeaves`, `NumLean.Rounding.SumTree.numLeaves_eq` | removed, no replacement (dead code) | `\b(growBound_nonneg\|isFinite_of_mem_growList\|within_one\|abs_snd_twoSum_le_left\|SumTree\.numLeaves\|SumTree\.numLeaves_eq)\b` | — |
| `NumLean.ratCast_fieldOps_real`, `NumLean.nnratCast_fieldOps_real`, `NumLean.ofScientific_fieldOps_real` | `rfl` (they are now `example`s in `Tests/FastLiterals.lean`) | `\b(ratCast\|nnratCast\|ofScientific)_fieldOps_real\b` → `rfl` | — |
| `UInt64.equivFin`, `NumLean.Rounding.IsRoundingModel.real`, `NumLean.norm_eq_toReal_rnorm` (`AdjointSpace.fderivInnerCLM` stays) | removed, no replacement | `\bUInt64\.equivFin\b\|\bIsRoundingModel\.real\b\|\bnorm_eq_toReal_rnorm\b` | — |
| *Dedup plan, Phase 1* | | | |
| `NumLean.HTuple.Range.Valid`, `NumLean.HTuple.Range.valid_iff_le_lt` | removed; the membership lemmas `HTuple.Range.mem_iff_le_lt`, `mem_prod_iff`, `mem_leaf_iff` say the same | `\bRange\.Valid\b\|\bvalid_iff_le_lt\b` → by hand | — |
| `NumLean.HTuple.Range.mem_iff_Valid` | `NumLean.HTuple.Range.mem_zero_iff_lt` | `\bmem_iff_Valid\b` → `mem_zero_iff_lt` | — |
| `NumLean.HTuple.Range.mem_rco_iff` | `NumLean.HTuple.Range.mem_iff_le_lt` | `\bmem_rco_iff\b` → `mem_iff_le_lt` | — |
| `NumLean.mem_rcoNativeEntries` | `NumLean.LawfulRcoNativeStep.mem_entries` (the class field, same statement) | `\bmem_rcoNativeEntries\b` → `LawfulRcoNativeStep.mem_entries` | — |
| `NumLean.FinHTuple.Pretty.joinSep` | `String.intercalate` (same argument order: separator, list) | `\bPretty\.joinSep\b` → `String.intercalate` (not Lean's `MessageData.joinSep`) | — |
| `NumLean.Tensor.swapLayout m n` | `NumLean.Tensor.Layout.swap h(n) h(m)` (arguments reversed, a `Shape` each) | `\bswapLayout\b` → by hand (`swapLayout m n` becomes `Layout.swap h(n) h(m)`) | — |
| `NumLean.STensor.mul_add_lt`, `NumLean.TBounds.row_lt`, `NumLean.TBounds.row_next_le`, `NumLean.HasFlatRepr.block_add_lt` | `Nat.mul_add_lt_mul_of_lt_of_lt_right` (`i < n → j < w → i * w + j < n * w`; `block_add_lt` took `t = n * nX` first: `hs ▸ …`) | `\b(STensor\.mul_add_lt\|TBounds\.row_lt\|HasFlatRepr\.block_add_lt)\b` and `\bTBounds\.row_next_le\b` → by hand (`row_next_le` → `Nat.mul_add_le_mul_of_lt`); also the whole word `\bmul_add_lt\b` (`STensor.mul_add_lt ha hb` → `Nat.mul_add_lt_mul_of_lt_of_lt_right ha hb`): an unqualified use inside `namespace STensor` is found only by this search | NumLeanSparse: `NumLeanSparse/Internal/BlockMatrixProduct/Expand.lean:67` (`STensor.mul_add_lt ha hb`); `NumLeanSparse/Internal/BlockMatrixProduct/Layout.lean:35` (unqualified `mul_add_lt ha hb` inside `namespace STensor`) and `:30` (docstring naming `STensor.mul_add_lt`); `ai/notes/sparse_first_pass_plan.md:740` (prose, the name in a list) |
| `NumLean.HasFlatRepr.block_add_le` (`hs : t = n * nX`, `hi : i < n` ⊢ `i * nX + nX ≤ t`) | `Nat.mul_add_le_mul_of_lt (n := nX) hi`, i.e. `Nat.mul_add_le_mul_of_lt _ hi`, after `subst hs` or as `hs ▸ …`; with `hs := rfl` the call is `Nat.mul_add_le_mul_of_lt _ hi` (checked on the statement in a scratch file) | `HasFlatRepr\.block_add_le rfl ` → `Nat.mul_add_le_mul_of_lt _ ` | NumLeanSparse: `NumLeanSparse/Internal/Gather/Kernels.lean:56`; `NumLeanSparse/Internal/SparseVector/Kernels.lean:134,136,244`; `NumLeanSparse/Internal/SparseVector/Merge.lean:84`; `NumLeanSparse/Internal/CooTensor/Kernels.lean:55,57` |
| `NumLean.Tensor.offset_add_width_le_nI_mul`, `NumLean.Tensor.index_lt_size` (dedup Phase 3) | removed; `Tensor.lt_size_data` and the `Nat.mul_add_le_mul_of_lt`, `Nat.mul_add_lt_mul_of_lt_of_lt_right` lemmas of `Mathlib/Data/Nat/Block.lean` | `\b(offset_add_width_le_nI_mul\|Tensor\.index_lt_size)\b` → by hand | — |
| `NumLean.FinHTupleMap.indexFun_invFun_eq` (dedup Phase 3) | `Function.invFun_eq` (Mathlib; the removed lemma restated it with an unused hypothesis) | `\bindexFun_invFun_eq\b` → by hand | — |
| *Dedup plan, Phase 2* | | | |
| `NumLean.ArrayType.complexTensorMap`, `complexTensorZip`, `complexTensorMapMax`, `complexTensorMapSum`, `complexTensorMapImpl`, `complexTensorZipImpl`, `complexTensorMapMaxImpl`, `complexTensorMapSumImpl` | `NumLean.ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`, `tensorMapSum`, `tensorMapImpl`, `tensorZipImpl`, `tensorMapMaxImpl`, `tensorMapSumImpl` (generic in the scalar type) | `\bArrayType\.complexTensor(Map\|Zip\|MapMax\|MapSum)(Impl)?\b` → `ArrayType.tensor$1$2`, then drop the arguments `k params hk` (see the next section) | — |
| `NumLean.KernelExpr.collectParams`, `NumLean.collectComplexKernelParams` | `NumLean.KernelExpr.collectKernelParams` (new signature: `types counts params kinds vars e sortIdx`, by hand) | `\bKernelExpr\.collectParams\b\|\bcollectComplexKernelParams\b` → `KernelExpr.collectKernelParams`, by hand | — |
| `NumLean.complexKernelParam?`, `NumLean.throwComplexKernelUnsupported` (at `NumLean`, not `NumLean.KernelExpr`) | `NumLean.KernelExpr.kernelParam?`, `NumLean.KernelExpr.throwKernelUnsupported` (the module `NumLean.Interfaces.Kernel.CompileMeta`) | `\bcomplexKernelParam\?` → `KernelExpr.kernelParam?`; `\bthrowComplexKernelUnsupported\b` → `KernelExpr.throwKernelUnsupported` | — |
| `NumLean.ArrayType.tensorGemv_conj_eq`, `NumLean.ArrayType.tensorGemm_conj_eq`, `NumLean.ArrayType.tensorGemvNew_conj_eq`, `NumLean.ArrayType.tensorGemmNew_conj_eq`, `NumLean.ArrayType.tensorGemvNew_eq_tensorGemv`, `NumLean.ArrayType.tensorGemmNew_eq_tensorGemm` | the statement of the same name in `NumLean.TensorRingOps` (`TensorRingOps.tensorGemv_conj_eq`, …; decision 4 of the dedup plan) | `\bArrayType\.(tensorGem[mv](New)?_conj_eq\|tensorGem[mv]New_eq_tensorGem[mv])\b` → `TensorRingOps.$1` | — |
| *Dedup plan, Phase 3* | | | |
| `NumLean.Tensor.SliceNotation.ShapeTree`, `ShapeTree.toTerm`, `ShapeTree.ofIndexShape`, `shapeTreeOfIndexType?`, `sourceShapeTreeOf`, `profileOfExpr?`, `elabKnownRank`, `leafHTupleStx`, `prodHTupleStx`, `mkNatLit` (use core `Syntax.mkNatLit`), the field `SliceOut.profile`; `NumLean.Tensor.getExpectedTensorType` (private) | removed, internal (meta code of the slice notation); surface syntax unchanged | `\b(ShapeTree\|shapeTreeOfIndexType\?\|sourceShapeTreeOf\|profileOfExpr\?\|elabKnownRank\|leafHTupleStx\|prodHTupleStx\|SliceOut)\b\|SliceNotation\.mkNatLit` | — |
| `NumLean.Meta.ForAll.doForAllFast` (syntax kind), `NumLean.Meta.ForAll.expandDoForAllFast`, `NumLean.Meta.ForAll.inferForAllFastControlInfo`, `NumLean.Meta.ForAll.elabDoForAllFast` | removed, internal; the surface syntax `for_all_fast` is unchanged (`for_all` and `for_all_fast` share one parser `forAllKeyword` and one `doForAll`) | `\bdoForAllFast\b\|\b(expandDoForAllFast\|inferForAllFastControlInfo\|elabDoForAllFast)\b` | — |
| *Dedup plan, Phase 4* | | | |
| `NumLean.AdaptiveFloat.GrowAllSpec`, `NumLean.AdaptiveFloat.SumSpec`, `NumLean.AdaptiveFloat.ScaleSpec`, `NumLean.AdaptiveFloat.MulSpec`, `NumLean.AdaptiveFloat.MulInvariant` | `NumLean.AdaptiveFloat.ExactResult g value bound maxSize s` (same field names and order) | `\bAdaptiveFloat\.(GrowAllSpec\|SumSpec\|ScaleSpec\|MulSpec\|MulInvariant)\b` → `AdaptiveFloat.ExactResult`, then the arguments by hand | — |
| `NumLean.STensor.Generate.genConstLemma` | removed, internal (meta code of the generator: the rank-1 branch of `genShapeLemma`); generated declarations unchanged | `\bgenConstLemma\b` (before the `STensor` rule) | — |

Module lines:

| Old | New | Search → replace | Downstream |
|---|---|---|---|
| `NumLean.Data.Idx` | removed, no replacement (see `NumLean.Idx` above) | `NumLean\.Data\.Idx\b` | — |
| `NumLean.Data.Prod.OrderInit` | removed, no replacement | `NumLean\.Data\.Prod\.OrderInit\b` | — |
| `NumLean.Data.ArrayType.ComplexTensorKernel` | `NumLean.Data.ArrayType.TensorKernel` | `NumLean\.Data\.ArrayType\.ComplexTensorKernel\b` → `NumLean.Data.ArrayType.TensorKernel` (an `import` line changes here, unlike Phase 2 of the Names plan; the umbrella `import NumLean` needs no change; the module `NumLean.Interfaces.ComplexTensorKernel`, the class `ComplexTensorKernelOps`, is another module and stays) | — |
| `Tests.VectorRangeIterators` (test module) | `Tests.HTupleRangeRank3` | the row of Phase 1 above | — |

*Same name, changed signature or statement* (the old text no longer type-checks; the build finds it):

- `NumLean.ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`, `tensorMapSum` and their `*Impl`, `NumLean.Buffer.tensorMap`,
  `tensorZip` (and their `*Impl`): the tree arguments `k params hk` are removed; `tensorMapMax` is generic in `{R} [ROps R]` and
  `tensorMapSum` in `{R} [Add R] [Zero R]`. The class methods of `TensorKernelOps` and `ComplexTensorKernelOps` are unchanged.
  Downstream: — (no use in the ten repositories; NumLeanSparse mentions `TensorKernelOps` only in
  `ai/notes/sparse_first_pass_plan.md:65`).
- `NumLean.Tensor.Bucketed.certificate_iff` and `linearCertificate_iff` now read `Tables … ∧ …`;
  `NumLean.Tensor.Bucketed.Certificate` and `LinearCertificate` `extends Tables` (new `Bucketed.Tables`, `tables_iff`,
  `decideTables`; field names and projections such as `valid.offsets_size` are unchanged). Downstream: — (NumLeanSparse
  `NUMLEAN_GAPS.md:357` names `Bucketed.Certificate` in prose only).
- `NumLean.Tensor.SliceNotation.buildSlice` takes an `IndexShape` and runs in `TermElabM` (meta code). Downstream: —.
- The G1 `ExactResult` conclusions: `NumLean.AdaptiveFloat.growAll_spec`, `sum_bound`, `scale_spec`, `mul_bound` conclude with
  `ExactResult g value bound maxSize s`; `NumLean.AdaptiveFloat.mulInvariant_step`, `mulInvariant_mulFold` take `{V : ℝ}` and
  `hacc : ExactResult (g₁ + g₂) V _ _ acc` and conclude with `ExactResult` (no `∧ … .eval = …` conjunct). Downstream: —.
- The G11 `OnGrid` statements, same meaning (`OnGrid k x` unfolds to `∃ K : ℤ, x = K * 2 ^ k`):
  `NumLean.Rounding.IsBinaryFloat.exists_eq_int_mul_two_zpow_emin`, `IsBinaryFloat.exists_eq_int_mul_of_le_abs`,
  `abs_sub_le_of_lattice`, `eq_zero_or_two_zpow_le_abs_of_lattice`, `isNearestFloat_of_lattice`,
  `isBinaryFloat_of_lattice_emin`, `IsBinaryFloat.exists_eq_int_mul_of_two_zpow_le`, `IsBinaryFloat.exists_eq_int_mul_max`,
  `accurateDWPlusDW_lattice`, `accurateDWPlusDW_exact_of_lattice`. A caller that destructs the existential still works
  (`OnGrid` unfolds); one that builds it with `⟨K, h⟩` works too. Downstream: NumLeanSpecialFunctions uses three of them, `exists_eq_int_mul_two_zpow_emin`,
  `exists_eq_int_mul_of_le_abs` (both as `obtain ⟨K, hK⟩ := h.exists_eq_int_mul_…`, which still destructs) and
  `isNearestFloat_of_lattice` (applied with `(t := …)`); this note does not build that repository, its own build decides. Files
  under `NumLeanSpecialFunctions/NumLeanSpecialFunctions/`: `Mathlib/Rounding/DoubleRounding.lean:86`,
  `Mathlib/Rounding/ErrorFreeGrid.lean:29`, `Mathlib/Rounding/Faithful.lean:163,196,200,214,216`,
  `SpecialFunctions/Internal/Float32/Exp/Thresholds.lean:37`, `…/Float32/Log/Laws.lean:115,138`,
  `…/Float64/Exp/Monotone.lean:256,257,766`, `…/Float64/Exp/Reduction.lean:331,332`, `…/Float64/Exp/Thresholds.lean:58`,
  `…/Float64/Log/Laws.lean:98,121`, `…/Float64/Log/Poly.lean:166`, `…/Float64/Log/Reduction.lean:86`; and
  `NumLeanSpecialFunctions/NumLeanSpecialFunctionsTests/Faithful.lean:45,91,104`.

*Moved, same name* (checked with scratch files outside the repository, run with `lake env lean`, each importing the old module and
`#check`ing the name at HEAD):

| Name | Old module → new module | Does the old import still provide it? | Downstream |
|---|---|---|---|
| `NumLean.FinHTuple.ofEntry` | `NumLean.Data.FinHTuple.Fold` → `NumLean.Data.FinHTuple.Basic` | yes (`import NumLean.Data.FinHTuple.Fold` elaborates `#check @NumLean.FinHTuple.ofEntry`) | NumLeanOpenCL: `NumLeanOpenCL/Spec/ReduceSum.lean:131`; `NumLeanOpenCL/Spec/Reduce.lean:341,352,353`; `NumLeanOpenCL/Data/Ring/LawsReduce.lean:44,45`; `ai/notes/opencl_backend_plan.md:2537,2538` (prose); no change needed |
| `NumLean.Tensor.getElem_reindex_of_fin`, `NumLean.Tensor.getElem_reindex_to_fin` | `NumLean.Data.Tensor.Map` → `NumLean.Data.Tensor.Reshape` (now for every element type) | yes (`import NumLean.Data.Tensor.Map`) | — |
| `NumLean.instComplexTensorKernelOpsOfArrayType`, `NumLean.instLawfulComplexTensorKernelOpsOfArrayType` | `NumLean.Data.ArrayType.ComplexTensorKernel` (deleted) → `NumLean.Data.ArrayType.TensorKernel` | no: the module is gone; import `NumLean.Data.ArrayType.TensorKernel` (an `import NumLean` is unaffected) | — |
| `NumLean.KernelExpr.isKernelLiteral`, `NumLean.KernelExpr.collectParamsOfTypes`, `NumLean.KernelExpr.assignParamVector` (meta) | `NumLean.Interfaces.Kernel.Compile` → `NumLean.Interfaces.Kernel.CompileMeta` | yes (`import NumLean.Interfaces.Kernel.Compile`) | — |
| `NumLean.Rounding.OnGrid`, `OnGrid.zero`, `OnGrid.neg`, `OnGrid.add`, `OnGrid.sub`, `OnGrid.mul`, `OnGrid.mono` | `NumLean.Mathlib.Rounding.Nonoverlapping` → `NumLean.Mathlib.Rounding.BinaryFormat` | yes (`import NumLean.Mathlib.Rounding.Nonoverlapping`; `OnGrid.two_zpow_le_abs` stays in `Nonoverlapping`) | — |

`NumLean.Tensor.lt_size_data` also moved, earlier in its file (same module, nothing to import).

The private removals need nothing downstream: the ten `_fin` lemmas of `Equiv.lean` and `BatchConjMatMul.lean`
(`getElem_matVecMul_fin`, `getElem_vecMatMul_fin`, `getElem_matMul_fin`, `getElem_gemmOut_fin`, …), the `IndexLemmas` section of
`MatrixRounding.lean`, `Tensor.getExpectedTensorType` (the plan's `Notation.getExpectedTensorType`), the private
`DoubleDouble.mulF_aux_t`/`mulF_aux_e`, `mul_aux_0..3`, `mul_aux_final` and `u_pow_le` (now the public
`Rounding.dwTimesFP3_bound_*`, `dwTimesDW3_bound_*`), the private copy of `getElem_nat_reindex` in `ViewMatMul.lean`
(`Tensor.getElem_nat_reindex` is now the one public statement), `VMul.dot_def`, and the private `eval_unitBatch_prod`,
`toReal_star'`, `rnorm_eq_norm` (`SmallTensor.rnorm_eq_norm` is another declaration and stays),
`zero_elementwiseLE_nat`, `neg_neg_exact`. They are private: no other repository can name them.

### Done (Phase 5)

The table of `## Downstream renames` is checked against the compiled environment and the old tree. No NumLean source changed in
this step.

Commands (from the worktree; the scratch files stay outside the repository):

- `lake env lean /tmp/c5_phase5_check.lean`: imports `NumLeanAll`, `NumLean.Data.Scalars.Complex64.NativeKernels`,
  `NumLean.Data.ByteRepr.Native`, `NumLean.Data.Scalars.FastLiterals` and `Tests`; one `run_cmd` over `getEnv`.
  Result: 201 old declaration names absent, 16 old namespaces/prefixes with no declaration (`NumLean.STensor`,
  `NumLean.Interfaces.Algebra`, `NumLean.Tests.TensorKernel`, `NumLean.Tests.ComplexTensorKernel`, `NumLean.Idx`,
  `NumLean.Tests.VectorRangeIterators`, the removed per-suite test helpers, …), 106 new names present (the 15 algebra classes at
  `NumLean.X`, the `getElem_tensor*` family, `SmallTensor`, `SmallTensorOps`, the four `instSmallTensorOps*`, the replacements
  of the "removed, use …" lines, the moved names), and `NumLean.SmallTensor`, `NumLean.SmallTensor.Float64`,
  `NumLean.TensorRingOps` have declarations. No constant name contains `STensor`. 0 problems. The first run found two
  mistakes of the scratch list, not of the table: `instComplexTensorKernelOpsOfArrayType` (moved, same name) was listed as old,
  and the four instances live inside the namespaces `NumLean.SmallTensor.…`; the table row now says so.
- Files: absent: `NumLean/Data/Scalars/*/Kernel.lean`, `NumLean/Data/STensor[.lean]`, `Tests/TensorKernel.lean`,
  `Tests/ComplexTensorKernel.lean`, `Tests/VectorRangeIterators.lean`, `Tests/TensorIndexRangeIterators.lean`,
  `Tests/TensorIndexIteratorCompiler.lean`, `NumLean/Data/Idx.lean`, `NumLean/Data/Prod/OrderInit.lean`,
  `NumLean/Data/ArrayType/ComplexTensorKernel.lean`, `ProbeRowMajor.lean`, `importignore`, `Pasted image.png`, no
  `Tests/STensor*`. Present: the four `CNames.lean`, `NumLean/Data/SmallTensor[.lean]`, `Tests/TensorMapEval.lean`,
  `Tests/ComplexTensorMapEval.lean`, `Tests/HTupleRangeRank3.lean`, `Tests/Util.lean`,
  `NumLean/Data/ArrayType/TensorKernel.lean`.
- Grind attributes: `register_grind_attr`/`register_simp_attr` occur once in `NumLean` and `Tests`
  (`register_grind_attr grind_htuple_order`); `get_tensor_elem` and `grind_prod_order` are not registered.
- Completeness: every declaration (`theorem`, `lemma`, `def`, `abbrev`, `structure`, `class`, `inductive`, `instance <name>`,
  `opaque`) of the 347 files of `NumLean/` at `612b185`, resolved to its qualified name through `namespace`/`section`/`end`,
  was looked up in the environment (name, or with `STensor` → `SmallTensor`). 469 did not resolve: 122 are `private` (the
  private sentence), the other 347 were matched against the table by qualified name or owner and last component. All are in the
  table, in the Phase 2 rule (`Interfaces.Algebra.*`), or are scanner artifacts (words after `instance` or `class` in docstrings
  and comments, the `$…` names of quoted syntax in `STensor/Generate.lean`, declarations whose namespace the scanner lost
  but which exist at HEAD: `HTuple.*` of `Data/HTuple/Basic.lean`, `Tensor.walk1`, `walk2Rec`, `walk2Then` of `LayoutWalk.lean`,
  `SmallTensor.*` of `STensor/Map.lean`). Nothing was added to the table.
- READMEs: `README.md`, `NumLean/Interfaces/README.md`, `NumLean/Interfaces/Algebra/README.md`, `perf/README.md` searched for
  every old name of the table (qualified and `Owner.last`, the `get_tensor*` regex, `STensor`/`stensor`,
  `Interfaces.Algebra`, the old module paths): no hit except the stay-names `get_tensor_elem_tactic` (line 258) and the class
  `ComplexTensorKernelOps` with its module `NumLean/Interfaces/ComplexTensorKernel.lean` (line 639, a module that stays). The
  only stale name, `Complex32/Kernel.lean`, was fixed in step s1.
- `lake build NumLeanAll Tests`: succeeds, no new warnings.

Downstream commits searched: SciLean `37a44bc`, SciLeanFEM `6faac9a`, SciLeanFMM `f0e4c85`, SciLeanAMR `05b7b6e`,
SciLeanGeometry `62df507`, NumLeanOpenCL `e70f0e3`, NumLeanSparse `ee566a1`, NumLeanSpecialFunctions `ae689d4`, SciLeanPPL
`548b0f9`, sympert `1ddd69b`.

Differences from the phase text's estimates:

- `STensor` occurrences (`grep -rhoi stensor`): SciLeanFMM 729 and SciLeanAMR 0 (the text said about 1,400 each), SciLeanFEM 18
  (text: 8; 2 are the false match `pointsTensor`), NumLeanSparse 348, SciLeanGeometry 4, the others 0.
- S7's 24 downstream `Interfaces.Algebra` lines are SciLean 3 + SciLeanFEM 4 + NumLeanOpenCL 17; NumLeanSparse adds 2, so 26
  lines change (the 2 NumLeanSpecialFunctions docstring lines name module paths and stay).
- The removal and dedup plans found no downstream use; the re-search finds uses of `HasFlatRepr.block_add_le`,
  `STensor.mul_add_lt`, `get_tensorGemm_rowMajor` and the moved `FinHTuple.ofEntry`.
