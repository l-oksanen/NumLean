# Cleanup C5d: file layout (2026-11-13)

Fourth of five C5 cleanup plans (order and purpose: see `cleanup_c5_removal_plan.md`). This note moves
declarations into files whose names say what they hold, so that a human who opens a folder sees what the library
offers. **It moves text. It changes no declaration name, no statement, no proof and no behaviour.**

The inventory is `ai/notes/cleanup_c5_findings.md`. Each of its sections K, A, T, G, S, H ends with a
**"Proposed target layout"** tree: that tree is the target of the matching phase below, with the corrections
listed there. Line numbers are as of `612b185` and have drifted; go by declaration names.

Base: master with `cleanup_c5_names_plan.md` merged. No other plan runs on NumLean while this one does (every
other branch would conflict with the moves). Never `lake update`, never `lake clean`, never build Mathlib.

## Layout rules (fixed)

1. **A human file shows what is offered.** `Topic.lean` holds the definitions (real definitions, not comments
   that point elsewhere), `TopicSpec.lean` the statements a user cites. Long proofs, loop invariants, unsafe
   run-time bodies and proof toolkits go under an `Internal/` directory next to them. `Internal/` is hidden from
   the reader only: it stays importable and reusable.
2. **Size.** A human file has one topic and at most about 300 lines; no file outside `Internal/` and outside
   generated code stays over 400. Do not create files under about 40 lines unless they are a class of their
   own; merge fragments of one topic.
3. **Layers.** `Interfaces/` holds classes, their notation and laws derived from the class alone. Instances for
   concrete types and implementations go to `Data/`. Pure mathematics with no NumLean type goes to
   `NumLean/Mathlib/` under the path Mathlib would use. Tactic and elaborator code goes to `Tactic/` or `Meta/`.
   A generic layer never imports its instances.
4. **Moves with the tool.** Whole files move with `NumLean/scripts/mv` (it fixes the imports). A split is: new
   file, cut and paste of whole declarations in their original order, imports. `variable` lines, `open`s,
   `namespace`s and attributes travel with the declarations so that every elaborated declaration is unchanged.
5. **No shims.** No re-export file left at an old path. Downstream imports only `NumLean`, except
   `NumLean.Data.Scalars.IEEE.ErrorFree` and `NumLean.Mathlib.Rounding.ErrorFreeGrid` (SciLean): if one of these
   two paths changes, record it under `## Downstream imports`.
6. **Umbrellas are generated.** After each phase run `scripts/fix-imports.sh` (repaired in the removal plan):
   every umbrella lists exactly the modules of its directory, and `NumLean.lean`/`NumLeanAll.lean` reach every
   module that is not test-only.
7. **Every new or moved-into file starts with a module docstring** of two to five lines: what the file offers
   and, for an `Internal/` file, which human file it serves. No history ("moved from", "was in").
8. **Kept by owner decision** (decision 1 of the removal plan): profile refinement, the `.enum` iterator,
   `Fold/{Commute,RangeEquiv,Embedding,Filter}`, `BijectiveView`, `HasFlatRepr.Lawful*`, the C printers, the
   `*_real` statements, `AdjointSpace/Submodule`. They move with their topic (the trees say where "if kept").
   The target trees were written before the decisions: where a tree says "deleted" for one of these, it stays.
9. **Not in scope:** generic bodies for the complex scalar functions (`Data/Scalars/Complex/Functions.lean` in
   the S tree), the View-product redefinition, the kernel-tree merge, any rename of a declaration. A name the
   tree changes (a file's declarations renamed, not only moved) is skipped and recorded under `## Names left`.
10. A move that cannot be made without changing a declaration (an import cycle, a `private` used across the
    cut, a `variable` that would change a signature) is solved by placing the cut elsewhere; if no cut works,
    the file stays whole and is recorded under `## Not split`.

Each phase records in this note the tree it produced (directory listing with one line per file).

## Phase 1: Layers

Workflow-step-build: changed

- **Instances out of `Interfaces/`** (T3, S13, S5): the `Array` instance of `ArrayType`
  (`Interfaces/ArrayType.lean`) → `Data/ArrayType/Array.lean`; the product instance, `Uninitialized` and `roundUp`
  of `Interfaces/ByteRepr.lean` → `Data/ByteRepr/`; the scalar/unit/prod/sigma instances of `HasFlatRepr` →
  `Interfaces/HasFlatRepr/Instances/` as in the T tree; the instances in `Interfaces/IndexType.lean` and
  `Interfaces/TensorIndexType.lean` → `…/Instances.lean`; the order instances for the 12 scalar types
  (`Interfaces/Order.lean`) → `Data/Scalars/Order.lean`; the ℝ instances of `RCLike/Lawful.lean` →
  `Data/Scalars/Real/`.
- **Classes out of `Data/`**: `IndexTypeOfShape` (`Data/Tensor/Reshape.lean`) → `Interfaces/TensorIndexType.lean`.
- **Tactic code** (K15, H12): `Interfaces/Kernel/{Register,Compile,ComplexCompile}` stay under
  `Interfaces/Kernel/Compile/` as in the K tree (they are part of the kernel interface) but split by K3;
  `get_tensor_elem_tactic` and its `macro_rules`, spread over three `Data` files, → `Tactic/GetTensorElem.lean`.
- **`Data/Sigma.lean`** (H15) → `Meta/Deriving/Algebra/SigmaOps.lean`.
- **Generic layer imports instances** (S4, G8): `IEEE/OfBits.lean` keeps the generic part, the `Float64`/`Float32`
  parts go to `Float64/OfBits.lean`, `Float32/OfBits.lean`; `AdaptiveFloat/{Scalar,Det}` stop importing STensor:
  every `STensorOps` instance lives under `Data/STensor/Scalars/`, the exact-determinant theorems under
  `Data/STensor/`.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; no file under `Interfaces/` declares an
instance for a concrete scalar or container type (search; the exceptions, if any, are listed with the reason);
tests, IR tests and `scripts/codegen_check.py` unchanged.

## Phase 2: Scalars, IEEE layer, algebra classes

Workflow-step-build: changed

Target: the S tree and the scalar part of the G tree. Corrections: no `Complex/Functions.lean` (rule 9); the
`CNames.lean` files already exist (names plan).

- `IEEE/Binary.lean` (1106 lines) → the class (about 180 lines) and `Constants`, `StandardModel`, `Grid`, `TwoPow`,
  `Fma`, `ExactOps`, `RoundingFamily`, `Literals`; `IEEE/Model/` for everything in namespace
  `Float.Model.UnpackedFloat` (S3).
- `roundToIntMagic` out of `IEEE/ErrorFree.lean` into `IEEE/RoundToInt.lean`; the `twoProd` facts of
  `AdaptiveFloat/Mul.lean` into `ErrorFree.lean`; `isNonzero`/`signOf` → `IEEE/Compare.lean` (G13).
- `RCLike/Basic.lean` (550) → `RCOps.lean`, `ROps.lean`, `ScalarOf.lean` (S5).
- `Interfaces/Algebra/**`: 26 files → the flat files of the S tree (`Group`, `Ring`, `Field`, `Module`, `Axpy`,
  `VMul` (was `MatrixOps`), `Equiv`, `Normed`, `AlgebraOps`, `RNormLawful`, `RCOps`, `ROps`, `ScalarOf`,
  `Bridge/*`): a class file holds the `XOps` and `LawfulXOps` classes, `Bridge/X.lean` the Mathlib instances
  (S6). `Rounding/Elem.lean` → `ElementaryFn.lean`.
- `Data/Scalars/Real/{ComplexModel,RealModel}` do not match their contents → `Real/` and `Complex/` as in the tree
  (S14). Per-scalar `HasFlatRepr` + model files → `Storage.lean` (S17).
- `AdaptiveFloat/Grow.lean` (593), `Mul.lean` (488): definitions and statements, at most about 150 lines each, with
  `Internal/{GrowList,ScaleParts,MulFold}` (G9). `DoubleDouble/Mul.lean` likewise (G12).

**Exit criterion:** as Phase 1; no file over 400 lines under `Data/Scalars/` and `Interfaces/Algebra/` outside
`Internal/` and `IEEE/Model/`; the tree recorded.

## Phase 3: HTuple, FinHTuple, Fold, Meta, Algorithms

Workflow-step-build: changed

Target: the H tree. Corrections: `Refines.lean`, `Range/Enum.lean`, `RangeEquiv`, `Commute`, `Embedding`, `Filter`
exist (rule 8); `Data/Idx.lean` is gone (removal plan); `Prod/Order.lean` is as the names plan left it.

- `HTuple/Basic.lean` (958) → `Profile`, `Basic`, `Notation`, `Index`, `Layout` + `LayoutSpec`; `Order.lean` (671) →
  `Order`, `Range` and `Range/{ForIn,Fold,ForAllIn,Enum}`; long inductions under `HTuple/Internal/` (H10).
- `FinHTupleMap.lean` (902) → structure and eval lemmas, `FinHTupleMap/Injective.lean`, `FinHTupleMap/Range.lean`
  (H9).
- `Interfaces/Fold/Lemmas.lean` → `Scatter.lean`; the scatter proof under `Fold/Internal/` (H17).
- `Algorithms/LogSumExp.lean` (924) → definitions (about 130 lines), `LogSumExpSpec.lean`,
  `Internal/LogSumExp/{Naive,Shifted}.lean` (H13).
- `Meta/HierarchyGraph`, `Meta/Visualize` as in the tree, if the split needs no change of declarations.

**Exit criterion:** as Phase 1; no file over 400 lines in these directories outside `Internal/`; the tree
recorded.

## Phase 4: Tensor data and storage

Workflow-step-build: changed

Target: the T tree. Corrections: `BijectiveView` and `HasFlatRepr/Lawful.lean` stay with their content (rule 8).

- `Buffer/InPlace.lean` (896) + `Buffer/Ops.lean` (640) → `Set`, `Grow`, `CopyRange`, `OfFn`, `Map`, `OfFnBlocks` with
  the loops and their invariants under `Buffer/Internal/` (T5).
- `Tensor/Basic.lean` (493) → `Basic` (about 200 lines), `Flat`, `Convert`, `AtLayout` (T2). `Tensor/{Rank,Index}` →
  `Shape.lean`; `Lookup` + `Gather` → `Gather.lean` (T14).
- `Tensor/View.lean` (664) → `View/{Basic,Copy,Linear,MatMul}` (T1, A9).
- `Notation.lean` (362) + `SliceNotation.lean` (333) → `Notation/…`; the `x[i, j]` macros now in
  `Interfaces/SetElem.lean` go there (T11).
- `Bucket.lean` (429), `NDArray.lean` (313): statements in the human file, proofs under `Tensor/Internal/`; the 20
  declarations written `NDArray.foo` after `end NDArray` go inside the namespace (T9, T12; the elaborated names do
  not change).
- `Tensor/LayoutWalk.lean` and `ArrayType/StridedTensorType.lean` are unsafe run-time bodies →
  `ArrayType/Internal/` (T8). `Vector/TensorType*` are reference specifications → `Vector/Spec/` (T13).

**Exit criterion:** as Phase 1; no file over 400 lines under `Data/Tensor/`, `Data/Buffer/`, `Data/ArrayType/`,
`Data/Vector/` outside `Internal/`; the tree recorded.

## Phase 5: Tensor algebra and kernels

Workflow-step-build: changed

Target: the A and K trees. Corrections: `ArrayType/ComplexTensorKernel.lean` is already gone and
`Internal/ProductEntries.lean` exists (dedup plan); `CExpr.lean`/`ComplexCExpr.lean` stay (rule 8); entry lemmas
are already named `getElem_…` (names plan).

- `Interfaces/TensorAlgebra.lean` (666) → the two classes (about 240 lines) + `TensorAlgebra/Entries.lean`;
  `val_toFin_finHTuple` goes next to `finHTuple_toFin_eq_equivFin` in `Interfaces/TensorIndexType.lean` under its
  present name (A4; its rename is recorded under `## Names left`).
- `Tensor/Algebra/Lawful.lean` (659) → `Module.lean`, `Normed.lean`, `ToRn.lean` (A11).
- `Tensor/Algebra/VMul.lean` → `Products.lean` + `ProductsSpec.lean`; `Equiv.lean` keeps only the equivalences;
  `BatchConjMatMul.lean` dissolves into the two; `Rounding.lean` → `NormRounding.lean`, `MatrixRounding.lean` →
  `ProductsRounding.lean`, `ComplexModel.lean` → `RealImag.lean`; the View products as in the tree (A10, A15).
- `Vector/TensorAlgebra/{Core,Lemmas}` → `Vector/TensorAlgebra.lean` (definitions) + `TensorAlgebra/Entries.lean`
  (A14). `Interfaces/Rounding/{RCOpsNorm,RCOpsLoop}` are proof toolkits →
  `Rounding/Internal/Complex{Scalar,Loop}Bounds.lean` (A17).
- `Complex64/TensorAlgebra.lean` + `NativeTensorAlgebra.lean` → one file (A12).
- `Kernel/Compile.lean` (417) → `Compile/{Meta,Rules,ComplexRules,Tactic}`; the real file no longer imports the
  complex predicates (K3). `Tensor/{Map,ComplexMap,MaxEntry}` → `Topic` + `TopicSpec` (+ `Internal/MaxEntry`)
  (K4, K8). `StridedTensorKernel.lean` imports only what it uses (K9).

**Exit criterion:** as Phase 1; no file over 400 lines under `Data/Tensor/Algebra/`, `Interfaces/Kernel/`,
`Interfaces/Rounding/` outside `Internal/`; the kernel-map and GEMM benchmarks build and run; the tree recorded.

## Phase 6: STensor

Workflow-step-build: changed

Target: the STensor part of the G tree. Corrections: the nine `*_real` statements stay in `RealSpec.lean`
(rule 8).

- Topic files as in the tree: `Module`, `LinAlgSpec`, `DetSpec`, `Inv`, `CrossSpec`, `packedOps` into `Packed`, the
  ℚ instance into `Scalars/Rat` (G7). `Index.lean` holds the index helpers and the bridge lemmas of the dedup plan
  (G4).
- `Generate.lean` (577) keeps the family generator; the flat-writer generator goes next to its one user
  (`HasFlatRepr.lean`), the unrolled-sum generator next to `Sum.lean` (G6).
- The dated profiling table in `STensor/Float64.lean` is the docs plan's.

**Exit criterion:** as Phase 1; no file over 400 lines under `Data/STensor/` except `Generate.lean` if the
generator cannot be cut; the STensor tests and IR tests unchanged; the tree recorded.

## Phase 7: Tests, umbrellas, file map

- **`Tests/`** (R4): the 138 flat files go into directories by area (`Tests/Tensor/`, `Tests/STensor/`,
  `Tests/Kernel/`, `Tests/Scalars/`, `Tests/HTuple/`, `Tests/Fold/`, `Tests/Notation/`, `Tests/IR/`, …) with
  `scripts/mv`; `lakefile.lean` and `Tests.lean` follow; `lake test` runs the same tests as before (compare the
  list).
- **Umbrellas** (K13, A15, T15, H16, S19): generated for every directory (rule 6); the hand-kept ones that
  disagree with their directory are replaced. A module that is deliberately in no umbrella is listed in the
  script with the reason.
- **File map**: `AGENTS.md` at the repository root gets the final tree, one line per directory and per human
  file (generated from the module docstrings where possible). The README files do not get file maps.
- This note: `## Not split`, `## Names left`, `## Downstream imports`, and the counts (files over 400 lines,
  files under 40 lines, before and after).

**Exit criterion:** `lake build NumLeanAll Tests` and `lake test` with no new warnings; benchmarks build;
`scripts/fix-imports.sh` leaves the tree unchanged; no file over 400 lines outside `Internal/`, `IEEE/Model/` and
the recorded exceptions; the downstream repositories still build against this branch with only the import
changes of `## Downstream imports` (gate snapshot), or the reason they cannot be checked is recorded.
