# Cleanup C4: NumLean-wide sweep (2026-10-24)

Owner decision of 2026-10-22 (Tomáš): NumLean's cleanup lane is C1 → G2a/G2b → C2 → G1 → C3 (all
merged) → **C4 (this note)**, one PR each. C4 applies the findings of a NumLean-wide review against the
owner's principles: remove dead code, merge duplicates, put laws and lemmas where they belong, make
statements readable, and fix names. It adds no new features.

This note is the brief for every step; read it fully before touching code. The inventory is
`ai/notes/numlean_sweep_findings.md` (IDs `S…`, `T…`, `I…`, `V…`, `M…`, line numbers as of `fe103be`).
Read the finding before working on it, and **verify it**: the reviewers did not build anything, and
a finding that turns out wrong is recorded as such in this note, not forced through. Read also
`NumLean/Interfaces/README.md`. Never `lake update`, never `lake clean`, never build Mathlib (it is
cached). STensor v2 (`stensor_v2_plan.md`, `Data/STensor/`) and special functions step 3
(`special_functions_step3_plan.md`, mostly new `Mathlib/PolyApprox/` files) may run in parallel and
are out of scope here; if either merges while this plan runs, follow master and leave their new files
alone.

## Owner decisions (2026-10-24, fixed)

These override the "Fix:" text and the questions in the findings file.

1. **Dead code.** Delete `Mathlib/Calculus.lean` + `Mathlib/Calculus/TDeriv.lean`,
   `Mathlib/FiberedAddTorsor/` (+ umbrella), `Mathlib/IsContinuousLinearMap.lean`,
   `Meta/ForAll/RcoNat.lean`, `Misc/CuTe*` (with its visualizer and test), `Misc/VerifiedTensor.lean`,
   the `hr[…]` notation (`HTuple/RangeNotation.lean` and `RangeParts`), `HTuple/RangeIteratorSpec.lean`
   (and what only it uses, V3/V8). **Keep** `Mathlib/AdjointSpace/{Basic,Adjoint,Calculus,Submodule}`
   and `Tactic/ApplyRuleSets/` (cleanups inside them are fine: M18, M27, M30). No downstream repo
   uses any deleted module (checked 2026-10-24). Git history keeps the code; no archive copies.
2. **Loops.** One `RcoNativeStep` (in `Interfaces/Fold`), with its laws proved once generically (core's
   `Std.Rco` lemmas where they fit, M11/I17). `for_all_fast` stays as a thin fast path on top of it;
   `for_all`/`for_all_fast` share one parameterised elaborator (M10). The runtime loop classes leave the
   `Meta` namespace (M28); only the `do`-elaborator stays in `Meta/`. HTuple: `Fold` + `ForInProfile`
   are canonical; `FoldProfile` and `Data/Vector/RangeIterator.lean` are deleted **unless** a benchmark
   shows they win, in which case record the numbers and ask before keeping them.
3. **`Lawful*` classes stay as they are.** `LawfulSetElem`, `LawfulFold`, `LawfulRcoNativeStep`, the
   `HasFlatRepr.Lawful*` family and the `toReal 0 / 1 / neg` laws follow core Lean's `Lawful*`
   convention and are **not** merged into the data classes or renamed. Rejected: I4, I9, T1, the
   rename part of I10. Still in scope: Lawful classes that **repeat each other's fields** (I1, I2, I3),
   empty classes (I7), and dropping I10's unused `[RingOps K] [LawfulModuleOps K X]` binders.
4. **Per-type scalar code: logic generic, binding tables kept.** Deduplicate logic: S4 (one RealAction,
   Complex64's native kernels via `implemented_by`), S5 (`exactFloor`… via one `ofUnpacked` helper),
   S7 (`ofScientific`/`pow10`), S8 (`sub` lemmas from `add` via `sub = add ∘ neg` in the **model**;
   no runtime change), S9, S14, T18, T19. The per-type instance blocks (`Float64/Float32/Complex64/
   Complex32 Algebra.lean`, the `IEEEBinary` instance fields) stay as plain per-type binding tables:
   no macro, no builder (S6 rejected; the "generic IEEEBinary instance builder" leftover rejected).
   Inside a table, only drop what is derivable (S2 `machinePrec`, S11 `Axpy.ofSMulAdd`, S12 aliases).
5. **`Float64` everywhere** in NumLean code (S25): `abbrev Float64 := Float` stays and every NumLean
   signature, instance head and docstring says `Float64` (pairs with `Float32`, `Complex64`). The
   folder stays `Float64/`.
6. **Keep `Fin (nI * nX)`** for `flat`/`flatEquiv`/`toRn` (T6 rejected); the `* 1` casts may be hidden
   behind named lemmas/layouts where that shortens statements, no re-indexing.
7. **Keep `*ᵥ`** for all three tensor products (T31 rejected).

Defaults set by the manager (the owner did not decide them; change one only with a recorded reason,
or stop with a decision question if the default turns out wrong):

- T12: `Tensor` matmul is primary; `View` versions are defined from it / proved equal once.
- I5: delete `NormedRingOps`/`NormedFieldOps` (pure synonyms) and use `[RNorm K R] [RingOps K]`; add the
  diamond tests of I6 either way.
- I11: `NormedAlgebraOps` → `AlgebraOps`.
- V-decision (a), `Prod/Order.lean` global lexicographic `LE/LT (α × β)`: remove the global instance,
  use the explicit `LexOrder` wrapper as the HTuple orders do. If a user needs the lex order by
  instance, stop and ask.
- M-Q3: keep the `realAtan2`/`realCbrt`/`realRound`/`complexSqrt` names (no `Real.`/`Complex.` names
  that may clash with Mathlib), but fix their lemma names (`realAtan2_of_pos`, `realCbrt_pow_three`,
  M29) and prove `realAtan2 y x = Complex.arg ⟨x, y⟩` (M14).
- S1/S-decision (c): `cellIndex` stays in `ROps` (LinearInterp uses it); one generic
  `IEEEBinary.cellIndex`, per-type defs deleted; `cellIndex_eq_clamp_floor` moves to
  `Interfaces/Rounding/ROps.lean` (M7).
- M6/M26: `NumLean/Rounding/` (the example algorithms `linearInterp`, `logSumExp`, `softmax`) becomes
  `NumLean/Algorithms/`, the operations move to the `Tensor` namespace (`x.softmax`).
- I29 (Interfaces imports Data): out of scope except moving `RealModel`/`ComplexModel` if it is cheap;
  record the remaining inversions.
- Optional, only if time permits at the end of Phase 7: `IsNaN` Prop, M31 (`tbounds` lemmas).

## Rules (fixed)

1. **No transitional code.** Old names are deleted, not deprecated or aliased; every user in NumLean,
   `Tests/` and `Benchmarks/` moves in the same step. Downstream repos are not edited; they get the
   removed/renamed table (Phase 7).
2. **No behaviour change at run time.** Codegen-relevant code (instances, `implemented_by`, kernels,
   loops) keeps its compiled form; follow the fast-path rules (instances stay inline-able, no `Nat.mod`
   folding, `USize` via `implemented_by` + `lcProof`). Every phase that touches run-time code runs the
   listed benchmarks before and after; a regression above noise stops the step.
3. **Float facts:** only order-independent facts (exactness, error bounds, NaN/finiteness), as in the
   rounding plan, rule 1. Deduplicating the model (S8, S9) changes proofs, not definitions.
4. **Readable statements:** `let`-named constants, Mathlib images (`‖x.toRn‖`, `toRealVec`,
   `matrixEquiv`), `IsFinite`, `R^[n]` not `R^[Fin n]`, no `(R := R) (K := R)` in statements.
5. **Naming:** standalone type names, operations in the type's namespace with dot notation, unbundled
   function primary, bundled `…ₗ`/`…Hom`/`…Equiv`, no `foo`/`Foo` twins, no history words (`Old`,
   `New`, `V2`, `Classical`, `Impl` as a layer word), Mathlib-style theorem names from the def names.
6. **Lean style:** named binders before `:`, shared binders in `variable` sections, `match` in bodies,
   `for` loops over hand-written recursion where measured equally fast, no defs that only name a
   literal, no `abbrev` for API/callback types.
7. **Layout:** generic `Nat`/`Int`/`List`/`USize`/`Real` facts go to `NumLean/Mathlib/…` under their
   namespace (check Mathlib/core first and use theirs); `example`s and instance checks go to `Tests/`;
   moves use `scripts/mv` (it rewrites only lines starting with `import`; fix `public import` lines by
   hand).
8. **0 new `sorry`, axioms, `native_decide`.** `#print axioms`/`#guard_axioms` guards stay green.
9. Each phase records its decisions, rejected findings (with the reason) and moved/renamed names in
   this note under "Phase n decisions".
10. `public section` (tested in Phase 1): a file has one `@[expose] public section` line where its
    definitions must unfold in importing modules; a second plain `public section` after it does not
    reset exposure, so do not add one. An `@[expose]` body cannot use a `private` lemma.

## Benchmarks (run before and after, per phase where listed)

`Blas1FixedCostBenchmark`, `ShortRowBenchmark`, `ForAllBenchmark`, `FloorBenchmark`,
`FmaBenchmark`, `DoubleDoubleBenchmark`, `Complex64GemvBenchmark`, `BucketBenchmark`,
`TensorOpsBenchmark`, `CopySliceBenchmark`, `BufferBenchmark`. `FloatArrayTensorBenchmark` and
`ForAllBenchmark` did not compile before C4; they build and link again (Phase 3, s1), so they are part
of the benchmarks.

## Phase 1: Removal: dead code, scratch, stale text [done]

- Owner decision 1 deletions (M1 minus the kept files, M3 incl. `ForAllSimple`, V3, V15, V20 dead
  parts, V21, the `hr[…]` part of V22, T23, M16, M8's unused aliases/wrappers).
- Scratch and debris: I25, V20 commented-out blocks, T24, the editor backups (`*~`, `#*#` in
  `NumLean/` and `Benchmarks/`; list the exact files first, delete only those), tracked
  `ProbeRowMajor.lean` (V24).
- `example`s and instance checks out of library files into `Tests/` (S16, I26 → one
  `Tests/BridgeRoundTrip.lean`, V22, the `example`s in RealModel/SetElem).
- Stale or wrong docstrings and history words: S15, I24, I27, T24, V24, M8 (`RewriteBy` namespace
  `SciLean` → `NumLean`, the TBounds module doc, `import Mathlib.Tactic` → what it needs), the
  `Tensor/Algebra/Rounding.lean:23` "`re a = a`" docstring, S10 (delete the three Bits files,
  `toNat_one_append` → `IEEE/Pack.lean`), S19 (scalar folder layout), empty/vague files of I27.
- Gate: full build, all tests, the deleted modules gone from `NumLean.lean`, grep shows no
  reference to a deleted declaration.
- Status: done (gate passed 2026-10-25). Two items are left to the owner, not to a later phase: the
  gitignored editor backups and the tracked `ProbeRowMajor.lean` (see "Phase 1: other decisions and
  open items").

## Phase 1 decisions [done]

Removed:

- `NumLean/Mathlib/Calculus.lean`, `NumLean/Mathlib/Calculus/TDeriv.lean` (dead SciLean port: `HasTDerivAt`, `tderiv`).
- `NumLean/Mathlib/FiberedAddTorsor.lean` and `FiberedAddTorsor/{Basic,Discrete,MProd,Prod,Topology}.lean` (the `FiberedAddTorsor` classes and instances).
- `NumLean/Mathlib/IsContinuousLinearMap.lean` (`IsContinuousLinearMap` with its `fun x =>L[R]` notation).
- `NumLean/Misc/CuTe.lean`, `NumLean/Misc/CuTe/Visualize.lean`, `NumLean/Misc/VerifiedTensor.lean` (the directory `NumLean/Misc/` is gone; namespaces `NumLean.Cute` and `CuteVis`; no archive copy, git history has the plan text of VerifiedTensor).
- `NumLean/Meta/ForAll/RcoNat.lean` (the Nat-only loop backend superseded by `RcoNative.lean`) and its line in `NumLean.lean`: `rcoNatEntries`, `rcoNatEntriesFrom`, `mem_rcoNatEntries`, `mem_rcoNatEntriesFrom`, `forAllInRcoNatLoop` and `forAllInRcoNatMProd{2..6}Loop` with their `_eq_foldl` theorems, and the `instForAllIn'RcoNat*` / `instLawfulForAllIn'RcoNat*` instances (the `default_instance`s on `Std.Rco Nat` that only the umbrella `NumLean` registered).
- The class `ForAllSimple` and its `attribute` line in `Meta/ForAll/Basic.lean` (no instances, no users). The `LawfulRcoNativeStep` docstring now names the `ForAllIn'`/`LawfulForAllIn'` instances.
- `NumLean/Data/HTuple/RangeNotation.lean` and its imports in `NumLean.lean` and `Data/HTuple.lean` (owner decision 1, V22): the `hr[shape](axes)` term notation (`hRangeNotation`, `elabHRangeNotation`), `RangePartsStx`, `RangeParts`, `mkRangePartsStx`, `elabRangeParts`, `inferHTupleNatProfile`, the `HTuple` meta helpers (`HTuple.TermStx`, `mkNatLit`, `mkProfileStx`, `mkTupleStx`, `htupleLeafTerms`, `shapeDims?`, `dimAtStx`, `normalizeBoundStx`, `axisBoundsStx`, `inputAtStx`, `axisValueStx`, `mkAxisValueStx`, `mkEmbedStx`) and its `Examples` section (the `hr` equalities and the `hr` membership examples). The syntax category `hrange_axis` with its five rules moved verbatim to the top of `Data/Tensor/SliceNotation.lean`. The two membership examples without `hr` moved to `Tests/HTupleGetElemTactic.lean`. `Data/HTuple.lean` now imports `HTuple.GetElemTactic` itself (RangeNotation re-exported it; `FinHTupleMap` needs `get_tensor_elem_tactic`).
- `NumLean/Data/HTuple/RangeIteratorSpec.lean` and its line in `NumLean.lean` (V3): the instance-less class `HTuple.Range.LawfulForInProfile` with its two commented-out placeholder instances, and `Std.Do.Spec.forIn'_rco_htuple`. In `Data/HTuple/Range.lean` the list model only it used: `HTuple.Range.toList`, `toList_leaf`, `toList_unit`, `toList_prod`, `Range.length_toList`, `Range.mem_of_mem_toList` (`card`, `card_*`, `linearIndex*` stay; `HTuple.toList`/`HTuple.length_toList` are different declarations and stay). Tests now use `HTuple.Range.card`. V8's `Range.toList` part is done, so Phase 3 keeps only `FoldProfile` / `Data/Vector/RangeIterator.lean` from V8.
- V20 dead code: `NumLean/Data/Vector/TensorType/CopySlice.lean` (entirely commented out, with an unfinished proof; `Data/Vector.lean` now imports the live `TensorType.CopyGather` instead); in `Data/FinHTuple/FinHTupleMap.lean` the commented-out `cast'`, `simpCast'`, `ext`, `evalToFinHTuple_val`, `getElem_val` blocks; the commented-out `tensorProd_eq_prod` in `Data/Vector/TensorAlgebra/Lemmas.lean` and the commented-out `Mul Profile` instance in `Data/HTuple/Basic.lean`. The `GetElem (FinHTupleMap src dst) (HTuple Nat p) (FinHTuple dst)` instance stays, with a docstring instead of the todo, together with `getElem_val` and `getElem_isLt`: it has real users, `f[i]'hi` in `Tests/HTupleCoercions.lean` (lines 189 to 206). The `CoeFun (HTupleMap Nat p q)` instance stays too, with a docstring instead of the todo.
- T23 dead Tensor code: `NumLean/Data/Tensor/FinIndex.lean` (`Tensor.FinIndex`) and `NumLean/Data/Tensor/Ops.lean` (empty re-export; `Interfaces/RealModel.lean` imports `Data.Tensor.Algebra.Lawful` directly); in `Data/Tensor/Layout.lean` `Layout.Compact.injective`, `Layout.row`, `Layout.col`; in `Data/Tensor/SliceNotation.lean` `shapeTreeOfTerm`, `shapeTreeOfExpr?`, `shapeTreeOfExpr`, the unused parameter `_shape` of `sourceShapeTreeOf` and `_dim` of `rangeLenStx`; in `Data/Tensor/Basic.lean` `Tensor.extComp`, `Tensor.size_eq_card`, `Tensor.get_ofVector` (`getElem_ofVector` is now proved directly); in `Data/Tensor/Ragged.lean` `Ragged.segment_access`; in `Data/Tensor/Algebra/Lawful.lean` the private `toReal_ofReal'` and `toReal_rnorm_scalar` (with the then empty `LawfulScalar` section); in `Data/Tensor/Lookup.lean` `LookupMap.table_size_eq` (replaced by `attribute [simp] LookupMap.table_size`). `size_data_of_shape_eq` in `Data/Tensor/NDArray.lean` could not be made private (the module is `@[expose] public section`, so the exposed body of `NDArray.toTensor?` cannot refer to a private lemma); its three-line proof is inlined into `NDArray.toTensor?` and the lemma is gone. `Layout.Compact` stays: the grep showed a user, the field `compact_layout : layout.Compact` of `TensorIndexTypeOfRank` in `Interfaces/TensorIndexType.lean`. The doneWhen pattern `toReal_ofReal.\b` also matches the live `toReal_ofReal` lemmas of `ToReal`/`LawfulROps`, which stay.
- M8 Meta cleanup: `rewriteByConv` in `Meta/RewriteBy.lean` (the namespace is now `NumLean`, the typo and the stale `-- import Mathlib` comment are fixed, the two error messages name `rewrite_by`); the commented-out `unexpandFoldFold` in `Meta/ForAll/Notation.lean`; `Visualize.str`, `Visualize.obj`, `Visualizer.toRpc` (inlined into `Visualizable.toRpc`) and `Visualizer.javascriptFor` in `Meta/Visualize/Basic.lean`; `Visualize.HighRankLayoutVis` in `Meta/Visualize/Visualizers.lean`; `generateHierarchyGraph` and `generateHierarchyGraphJson` in `Meta/HierarchyGraph.lean` (the `…WithTags` versions stay).
- Hand-written JSON encoder of the hierarchy graph in `Meta/HierarchyGraph.lean` (M16): `edgeKindJson`, `nameJson`, `nameArrayJson`, `classNodeJson`, `classEdgeJson`, `instanceEdgeJson`, `hierarchyGraphJson`. `generateHierarchyGraphJsonWithTags`, `#hierarchy_graph_json` and `#visualize_hierarchy_graph` use `Lean.toJson` of the derived instances, as the `Visualizer Visualize.HierarchyGraph` instance already did, so `priority?` is now a number everywhere (it was a string in the hand-written encoder); `js/visualize.js` reads neither `priority?` nor `tag?`. The syntax name of `#hierarchy_graph_json` is now `printHierarchyGraphCmd`. Meta/non-meta split needed: the five structures (`HierarchyEdgeKind`, `HierarchyClassNode`, `HierarchyClassEdge`, `HierarchyInstanceEdge`, `HierarchyGraph`) moved to the new `NumLean/Meta/HierarchyGraph/Types.lean`, imported by `HierarchyGraph.lean` with `public import` and `public meta import`, because the `meta` elaborators cannot use the derived `ToJson` instances of their own module.
- `Visualize.javascriptMeta` and the appended `/* numlean-visualize-v50 */` tags (the file has its own `const VERSION = 'numlean-visualize-v50'`). One definition `Visualize.javascript` (one `include_str` of `js/visualize.js`) lives in the new `NumLean/Meta/Visualize/JavaScript.lean`, which `Visualize/Basic.lean` imports with `public import` and `public meta import` (the `@[widget_module] meta def Component` cannot use a non-meta def of its own module). Both new modules are in `NumLean.lean` and `NumLean/Meta.lean`.
- `Tactic/TBounds.lean` (M8): module doc rewritten (what `tbounds` proves, its `get_elem_tactic_extensible` registration, `Tests/TBounds.lean` as its spec); `public import Mathlib.Tactic` replaced by `Mathlib.Tactic.GCongr`, `Mathlib.Tactic.Linarith` and `Mathlib.Tactic.Ring`. Files that got new imports because they inherited them through TBounds: `Interfaces/HasFlatRepr/Lawful.lean` (`Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Analysis.InnerProductSpace.Basic`, `Mathlib.Analysis.RCLike.Basic`: `∑`, `RCLike`, `Inner R R`). No other file needed one (`Data/HTuple/Basic.lean` and `Data/Vector/RangeIterator.lean` still import all of `Mathlib.Tactic` themselves, not part of this step).
- I25 scratch in `Interfaces`: in `RealModel.lean` the scratch `hhihi` (`AddGroup (Tensor R (Fin 10 × Fin 10))`), the todo note, the stray file-level `variable` and the six `example`s (they moved to `Tests/RealModel.lean`, section `GenericModel`); the import `Data.Tensor.Algebra.Lawful` moved from `RealModel.lean` to `ComplexModel.lean`, the file that needs it (the `Axpy K (K^[n])` instance); in `SetElem.lean` the commented-out `attribute [simp]` lines, the commented-out `x[i,j,k]` elaborator, the commented-out `+=` macros and `#check`s, and `initialize registerTraceClass `getElem_notation` (only the commented code used it); in `Fold/Filter.lean` the commented-out `foldl_get_eq_foldl_filter_affectors'` (ended in an unfinished proof); in `Algebra/RCLike/Basic.lean` the commented-out `decLL`/`decLE` fields of `ROps`.
- I26 / V22 Prod part: all bridge round-trip and defeq `example`s moved verbatim out of the library into the new `Tests/BridgeRoundTrip.lean` (one section per source file, imported by `Tests.lean`): `Interfaces/Algebra/{Group,Ring,Field,NormedGroup,NormedRing,NormedField,NormedAlgebra,RCLike}/Lawful.lean`, `Interfaces/Module/Lawful.lean`, `Interfaces/ToReal.lean` and the Prod diamonds of `Data/Prod/Algebra/{Group,Ring}.lean`. The sections of the files that sat in `namespace Bridge` open `NumLean.Bridge`, the others do not, as in the sources. One duplicate of `Tests/RNormBridge.lean` was dropped (`rclikeOfRCOps ℝ = inferInstance`). The two instance checks of `ComplexModel.lean` (`K^[m, n]`, `Axpy K (K^[n])`) moved to `Tests/ComplexModel.lean` (section `Instances`). All moved examples build unchanged in the test context.
- S16 / V22 HTuple part: `example`s moved unchanged from library files into tests: `Data/Scalars/Integers.lean` (4) and `Data/Scalars/UInt8/Algebra.lean` (`SemiringOps UInt8`) to `Tests/IntegerTensors.lean`; `Data/Scalars/Real/RealModel.lean` (4 normed/inner-product instance checks on `Tensor ℝ (Fin 3)`/`Tensor ℂ (Fin 3)`) to `Tests/TensorNormedInstances.lean`; `Data/Scalars/Complex32/RealAction.lean` (2) and `Complex32/Algebra.lean` (`RCOps Float32 Complex32`) to `Tests/Complex32Tensor.lean`; `Data/Scalars/Complex64/TensorAlgebra.lean` (2 instance-selection checks) to `Tests/Complex64TensorAlgebraEval.lean`; `Data/Scalars/FastLiterals.lean` (4 diamond checks) to `Tests/FastLiterals.lean`; `Data/HTuple/Algebra.lean` (the `SMul Int` and `npow` regression examples, their doc comments now plain comments) to `Tests/VectorSpaceDiamonds.lean`. Removed module: `NumLean/Data/Scalars/UInt8/Algebra.lean` (its only content was the moved example), with its lines in `Data/Scalars/UInt8.lean` and `NumLean.lean`. All moved examples build in their test files unchanged (no instance selection changed).
- S10 Bits files: `NumLean/Data/Scalars/IEEE/Bits.lean`, `Float64/Bits.lean` and `Float32/Bits.lean` (with their lines in `NumLean.lean`, `Float64.lean`, `Float32.lean`, `IEEE.lean`). Removed names: `Float.toBits_injective` and `Float32.toBits_injective` (replaced by Batteries' `Float.toBits_inj`/`Float32.toBits_inj`), `Float.Model.ofBits_toBits` and `Float32.Model.ofBits_toBits` (no NumLean user; Batteries has `Float.ofBits_toBits`/`Float32.ofBits_toBits`). `Float.Model.UnpackedFloat.toNat_one_append` moved to `IEEE/Pack.lean`, which now imports `Init.Data.Float.Model.Float` and `Batteries.Data.Float.Lemmas` itself; `IEEE/OfBits.lean` imports `IEEE.Pack` and `ByteRepr/Lemmas.lean` imports `Batteries.Data.Float.Lemmas` instead of the Bits files. `Tests/BatteriesCompat.lean` states injectivity with `Float.toBits_inj` and drops the `Float.Model.ofBits_toBits` example; `Tests/Audit.lean` checks `toNat_one_append` instead of `Float.toBits_injective`. `Interfaces/README.md` is updated.
- Scalar folder layout (S19). Deleted `Data/Scalars/UInt8.lean`, `UInt8/Basic.lean`, `UInt8/HasFlatRepr.lean` (their `NatCast`/`OfNat`/`SemiringOps UInt8` instances and `HasDefaultFlatRepr UInt8 (Buffer UInt8)` are now at the top of `Data/Scalars/Integers.lean`, unchanged) and `Float32/Basic.lean` (it only re-exported `FastLiterals`; `Float32/{Algebra,Floor,Fma,HasFlatRepr}` import `Scalars.FastLiterals`). New `Real/HasFlatRepr.lean` holds `HasDefaultFlatRepr ℝ (Array ℝ)` (was in the umbrella `Real.lean`) and `instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ)` (was in `Real/ComplexModel.lean`).
- Umbrellas are complete: every `X/*.lean` (recursively) is imported by `X.lean` for `Float64`, `Float32`, `Complex32`, `Complex64` (with `NativeKernels`, `TensorAlgebra`, `Impl/TensorAlgebra`), `Real`, `IEEE` (with `OfBits`) and `DoubleDouble`; `Data/Scalars.lean` imports the seven scalar umbrellas plus `Integers`, `FastLiterals`, `FmaNative`. To avoid cycles, `Real/ComplexModel`, `Real/RealModel` and `Data/Tensor/Algebra/Equiv` import `Real/Algebra` and `Real/HasFlatRepr` instead of the `Real` umbrella, and `Float64/Rounding`, `Float32/Rounding` import `IEEE.Binary` instead of the `IEEE` umbrella (`IEEE/OfBits` imports them). No module under `Data/Scalars` or `Data/Tensor` imports the `Real` or `IEEE` umbrella. No test needed narrower imports; `NumLean.lean` lists `Real.HasFlatRepr` and no longer lists the deleted modules.
- S15 / T24 / `Rounding.lean:23` docstrings and comments (no declaration changed): the `Complex*/RealAction.lean` docs now say the real action has no rounding law yet and point to `Complex*/Rounding.lean` (`LawfulRoundingRCOps`) and `Complex*/TensorRounding.lean` (`LawfulRoundingComplexTensorRingOps`), as do the `Complex*/Basic.lean` docs of the `OfScientific` instances; history words removed from `Real/ComplexModel.lean` ('hierarchy cleanup A7') and `IEEE/OfBits.lean` (LeanSpecialFunctions); the `rnorm_error_le` bullet of `Tensor/Algebra/Rounding.lean` cites the class law `ROps.re_eq` instead of 're a = a'; `Tensor/View.lean` lost the todo, the commented notation sketches and the 'maybe call this copy' comment; typos fixed in `Tensor/View.lean` and `Tensor/Algebra/Ops.lean`.
- I24 / I27 docs and empty files: the `IndexType` docstring now describes `toFin`/`fromFin` and the unconditional inverse laws. Removed module: `NumLean/Interfaces/Module/Basic.lean` (only a comment; its explanation, no `ModuleOps` because the operation is `SMul K X`, is now the module docstring of `Interfaces/Module.lean`; `Module/Lawful.lean` imports `Mathlib.Algebra.Module.Basic` itself). `Interfaces/Algebra/RNorm.lean` lost the `export` that repeated `Interfaces/Algebra.lean` and the `Field` import that existed only for it, and `class RNorm` has a docstring; `NormedGroup/Basic.lean`, which got the exported names through it, imports `NumLean.Interfaces.Algebra` instead. `VMul` carries the matrix-multiplication docstring (the `*ᵥ` notation is unchanged); typos fixed. The empty heading `### The specification storage` of `ArrayType.lean` is gone.
- Doubled `public section`: 13 files (`Interfaces/Fold/{Basic,Commute,Embedding,Fin,RangeIso,RcoNative}`, `Meta/ForAll/{Basic,HTuple,Notation,RcoNative}`, `Data/HTuple/Fold`, `Data/Prod/{Fold,Order}`) had `@[expose] public section` followed by a plain `public section`. Tested with a two-module scratch project: a nested plain `public section` does NOT reset exposure (the body of a `def` in `@[expose] public section` followed by `public section` is still unfolded by `rfl` in an importing module), so the second line was redundant and is removed; the remaining line is `@[expose] public section`.
- V24 docstrings: `Data/Vector/TensorType.lean` (own docstrings for `copySliceSelf`, `swapSlice`, `swapSliceSelf` and the `getElem_*SliceSelf` lemmas, 'slice' for 'splice'), `FinHTupleMap.Bijective`, 'For every' in two `FinHTupleMap` docstrings, the `rowMajorMap`/`colMajorMap` lemma docstrings, and `section Lexicographic` in `HTuple/Order.lean` now ends before the `Range` part (an empty `section Elementwise` was dropped). Removed the unused `{m}` binder of `Vector.getElem_copySliceSelf` (its one caller in `Interfaces/TensorType.lean` passed `(m := n)`). Removed `set_option linter.unusedVariables false` from `Data/Vector/TensorType.lean` and `Data/Vector/TensorAlgebra/Core.lean`; the unused hypothesis binders it uncovered are now prefixed with `_` (`_h`, `_hdst`, `_hxmap`, `_hymap`, `_hamap`, `_hcmap`, `_hmap'`, ...), a rename of binder names only.
- Kept (decision 1): `Mathlib/AdjointSpace/{Basic,Adjoint,Calculus,Submodule}`.

`Tests/Visualize.lean` keeps only the generic `#visualize` examples on `NumLean.Meta.Visualize` (LaTeX values, `prodBox`, arrays, `animation`, `scene3D`); the CuTe layouts, `CuteVis.*`, `highRankLayout` and the `HTuple.Profile`/`Shape` visualizations are removed.

C comparison for the RcoNat deletion (generated C of the benchmarks that import the `NumLean` umbrella, before vs after; `Benchmarks/ShortRowBenchmark.c`, `Benchmarks/Blas1FixedCostBenchmark.c`):

- `ShortRowBenchmark.c`: byte-identical.
- `Blas1FixedCostBenchmark.c`: the `for_all` loops over `Std.Rco Nat` (in `lbfgsDirectionFlat` and the specialisations in `benchLbfgs`) now resolve to `forAllInRcoNativeLoop`/`forAllInRcoNativeMProd2Loop` instead of `forAllInRcoNat*`. All 432 generated functions match after renaming `RcoNat`/`RcoNative` and the SSA numbers, except the generic, unspecialised `lbfgsDirection___redArg` (never called by the benchmark's timed code, which uses the `benchLbfgs_spec__0` copy): it passes the two static closures of `instRcoNativeStepNat` and `Nat.decLt` to the generic loop, as any non-specialised `Std.Rco Nat` loop does. So no specialised loop changed.
- Benchmark, since one generic call site differs: `blas1FixedCostBenchmark`, old and new binary alternating (6 rounds, order flipped each round), pinned to CPU 11, load 12 to 22 (the machine was busy, the absolute times vary by up to 5x between runs). `lbfgsDirection` operation/reference ratio per run, old: m=5 1.22, 1.23, 1.37, 1.09, 1.33, 1.86; m=10 1.10, 1.08, 1.16, 1.15, 1.33, 1.28. New: m=5 1.22, 1.21, 1.22, 1.21, 1.45, 1.46; m=10 1.19, 1.08, 1.14, 1.09, 1.38, 1.41. The two series overlap (best-trial minima: old 652 / 1069 ns, new 453 / 780 ns for m=5 / m=10); no regression beyond noise. The other rows of the benchmark do not run these loops.

### Phase 1: removed and moved names (old → new), for Phase 7's table

| Old | New |
| --- | --- |
| `NumLean.Mathlib.{Calculus, Calculus.TDeriv, FiberedAddTorsor{,.Basic,.Discrete,.MProd,.Prod,.Topology}, IsContinuousLinearMap}` (`HasTDerivAt`, `tderiv`, `FiberedAddTorsor`, `IsContinuousLinearMap`, `fun x =>L[R]`) | deleted |
| `NumLean.Misc.{CuTe, CuTe.Visualize, VerifiedTensor}` (`NumLean.Cute.*`, `CuteVis.*`) | deleted |
| `NumLean.Meta.ForAll.RcoNat` (`rcoNatEntries(From)`, `mem_rcoNatEntries(From)`, `forAllInRcoNat*Loop`, `instForAllIn'RcoNat*`, `instLawfulForAllIn'RcoNat*`), `ForAllSimple` | deleted (`RcoNative` is the Nat loop backend) |
| `NumLean.Data.HTuple.RangeNotation` (`hr[…]`, `RangeParts`, HTuple meta helpers) | deleted; `hrange_axis` syntax category moved to `Data/Tensor/SliceNotation.lean` |
| `NumLean.Data.HTuple.RangeIteratorSpec` (`HTuple.Range.LawfulForInProfile`, `Std.Do.Spec.forIn'_rco_htuple`) | deleted |
| `HTuple.Range.toList`, `toList_leaf`, `toList_unit`, `toList_prod`, `length_toList`, `mem_of_mem_toList` | deleted (tests use `HTuple.Range.card`) |
| `NumLean.Data.Vector.TensorType.CopySlice` (all commented out) | deleted; `Data/Vector.lean` imports `TensorType.CopyGather` |
| `NumLean.Data.Tensor.{FinIndex, Ops}` (`Tensor.FinIndex`) | deleted (`Interfaces/RealModel.lean` no longer needs `Ops`) |
| `Layout.Compact.injective`, `Layout.row`, `Layout.col`, `shapeTreeOfTerm`, `shapeTreeOfExpr?`, `shapeTreeOfExpr`, `Tensor.extComp`, `Tensor.size_eq_card`, `Tensor.get_ofVector`, `Ragged.segment_access`, `LookupMap.table_size_eq` | deleted (`table_size_eq` → `attribute [simp] LookupMap.table_size`; `getElem_ofVector` is proved directly) |
| `size_data_of_shape_eq` (`NDArray.lean`) | deleted, proof inlined into `NDArray.toTensor?` |
| `rewriteByConv`, namespace `SciLean` of `Meta/RewriteBy.lean` | deleted / `NumLean` |
| `Visualize.str`, `Visualize.obj`, `Visualizer.toRpc`, `Visualizer.javascriptFor`, `Visualize.HighRankLayoutVis`, `generateHierarchyGraph`, `generateHierarchyGraphJson` | deleted (`Visualizer.toRpc` inlined into `Visualizable.toRpc`) |
| `edgeKindJson`, `nameJson`, `nameArrayJson`, `classNodeJson`, `classEdgeJson`, `instanceEdgeJson`, `hierarchyGraphJson`, `Visualize.javascriptMeta` | deleted (`Lean.toJson`, `Visualize.javascript`); hierarchy graph structures moved to `Meta/HierarchyGraph/Types.lean`, `Visualize.javascript` to `Meta/Visualize/JavaScript.lean`; `hierarchyGraphJsonCmd` → `printHierarchyGraphCmd` |
| `hhihi` and the `RealModel.lean` examples; bridge round-trip and defeq examples of `Interfaces/Algebra/*/Lawful.lean`, `Interfaces/Module/Lawful.lean`, `ToReal.lean`, `Data/Prod/Algebra/{Group,Ring}.lean`; scalar and `HTuple` examples | deleted / moved to `Tests/RealModel.lean`, `Tests/BridgeRoundTrip.lean`, `Tests/ComplexModel.lean`, `Tests/IntegerTensors.lean`, `Tests/TensorNormedInstances.lean`, `Tests/Complex32Tensor.lean`, `Tests/Complex64TensorAlgebraEval.lean`, `Tests/FastLiterals.lean`, `Tests/VectorSpaceDiamonds.lean` |
| `NumLean.Data.Scalars.{IEEE,Float64,Float32}.Bits` (`Float.toBits_injective`, `Float32.toBits_injective`, `Float.Model.ofBits_toBits`, `Float32.Model.ofBits_toBits`) | deleted (Batteries: `Float.toBits_inj`, `Float32.toBits_inj`, `Float.ofBits_toBits`, `Float32.ofBits_toBits`); `toNat_one_append` → `IEEE/Pack.lean` |
| `NumLean.Data.Scalars.UInt8{,.Algebra,.Basic,.HasFlatRepr}`, `Float32.Basic` | deleted; the `UInt8` instances are in `Data/Scalars/Integers.lean`; new `Data/Scalars/Real/HasFlatRepr.lean` |
| `NumLean.Interfaces.Module.Basic` | deleted (docstring in `Interfaces/Module.lean`) |
| `export` and `Field` import of `Interfaces/Algebra/RNorm.lean` | deleted (`NormedGroup/Basic.lean` imports `Interfaces.Algebra`) |
| `getElem_copySliceSelf {m}` binder; unused-variable binders of `Vector/TensorType.lean` and `Vector/TensorAlgebra/Core.lean` | removed / renamed `_h…` |
| decLL/decLE fields (commented out), `registerTraceClass `getElem_notation` | deleted |

### Phase 1: other decisions and open items

- Editor backups: `git ls-files` shows no tracked `*~` or `#*#` file and the worktree has none. The 78 backups (for example `NumLean/Data/Scalars/Complex32/#Algebra.lean#`, `Benchmarks/#ForAllBenchmark.lean#`) exist only, gitignored, in the owner's checkout, so no commit can remove them. The owner deletes them there with `find NumLean Benchmarks \( -name '*~' -o -name '#*#' \) -print -delete`.
- `ProbeRowMajor.lean` (V24) is tracked at the repository root, outside the files this program may change, and imports the nonexistent `Tests.FloatArrayTensorBenchmark`. The owner removes it with `git rm ProbeRowMajor.lean` in the PR.
- Findings that turned out partly wrong or were adapted: `Visualizer.toRpc` was used (inlined into `Visualizable.toRpc`, not just deleted); `hrange_axis` was kept (moved into `SliceNotation.lean`); `Layout.Compact` was kept, because it is the field type of `TensorIndexTypeOfRank.compact_layout` (only `Layout.Compact.injective`, `Layout.row`, `Layout.col` were dead); the `GetElem (FinHTupleMap …)` instance was kept (users: `f[i]'hi` in `Tests/HTupleCoercions.lean`); `size_data_of_shape_eq` could not become private (`@[expose]` bodies cannot use private lemmas) and was inlined; the doubled `public section` was in 13 files, not 6, and a nested plain `public section` does not reset `@[expose]` (tested), so the second line was dropped; `Interfaces/Module/Lawful.lean`, not `Interfaces/Algebra/Module/Lawful.lean`, held the module bridge example; the `toReal_ofReal` alternative of the step-7 grep matches live lemmas; the `SciLean` alternative of the step-8 grep matches README text, docstrings and test comments, none a namespace; `Real/ComplexModel.lean`, `Real/RealModel.lean` and `Tensor/Algebra/Equiv.lean` import `Real/Algebra`/`Real/HasFlatRepr` instead of the `Real` umbrella to avoid cycles; `Data/HTuple/Basic.lean` and `Data/Vector/RangeIterator.lean` still import all of `Mathlib.Tactic` (not part of Phase 1).
- `Benchmarks/FloatArrayTensorBenchmark` and `Benchmarks/ForAllBenchmark` still do not build; Phase 1 did not touch them (they use neither a deleted module nor a deleted declaration).
- Gate (2026-10-25): `lake build NumLeanAll Tests` (3790 jobs) and `lake exe tests` pass; no error or warning line in the build log; `NumLean.lean` lists every module under `NumLean/` and no absent one; every `NumLean`/`Tests`/`Benchmarks` import in `NumLean.lean`, `Tests.lean`, `Tests/` and `Benchmarks/` resolves to a file; the grep for the removed names over `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` and `NumLean/Interfaces/README.md` finds only the kept `Layout.Compact`.

## Phase 2: Class hierarchy and law placement (algebraic ops) [done]
Workflow-step-build: changed

Status: all items below are done (2026-10-25) and the gate review passed; see `## Phase 2 decisions`. Open items for later phases are the last bullet of that section.

- Field repetition between law classes: I1 (normed tiers extend each other), I2, I3
  (`LawfulDivInvMonoidOps`), then V2, V11, V12 fall out; I22 (fields restated as theorems → `@[simp]`
  on the fields). Done.
- Classes: I5 + I6 (diamond tests for `RNorm ℂ ℝ`, `NormedFieldOps ℝ ℝ` (now `FieldOps ℝ`), `LE ℝ`,
  `NatPow ℝ`, `Pow ℝ ℤ`), I7, I8 (dead multiplicative normed hierarchy, incl. the Prod instances), I11,
  I21 (one RCLike builder), I10 binders only. Done.
- Laws threaded as hypotheses: V1, M17 (use `LawfulRNormInner`), T2 (`star_zero`, `re`/`toReal` as
  additive homs, `map_sum`). Done (V1/M17 by deletion).
- Scalars: S2, S3, S11, S12, S13 (check the `NatCast UInt8` diamond with Mathlib; the `UInt8`
  instances now sit at the top of `Data/Scalars/Integers.lean`, `UInt8/` is gone), M30. Done.
- Gate: full build, tests (incl. `Tests/VectorSpaceDiamonds.lean` extended), `#assert_no_instance`
  bridge regression test green. Done.

## Phase 2 decisions [done]

- I3: new class `LawfulDivInvMonoidOps K [GroupOps K] : Prop extends LawfulMonoidOps K` (Mathlib's
  `DivInvMonoid` analogue) in `Interfaces/Algebra/Group/Basic.lean` holds `div_eq_mul_inv`,
  `zpow_zero`, `zpow_succ`, `zpow_neg`. `LawfulGroupOps` extends it and keeps only `inv_mul_cancel`
  (false in a field at `0`); `LawfulFieldOps` extends `LawfulRingOps K, LawfulDivInvMonoidOps K`.
- I22: deleted twins of class fields: `TensorScatterAddOps.toVector_tensorScatterAdd` (field
  `LawfulTensorScatterAddOps.toVector_tensorScatterAdd` is now `@[simp]`), `ArrayType.get_eq_getElem`
  (use `get_eq`), `FinRangeView.toFin_fromFin_apply`, `FinRangeView.fromFin_toFin_apply` (the fields are
  now `@[simp]`), `FinRangeView.entries_eq_finRange` (use `FinRangeView.entries_eq`), `LawfulFold.entries`
  (use `NumLean.entries`).
- I7: deleted the empty classes `Size` (with the `toSize := ⟨⟩` lines of the `IndexType` instances)
  and `DefaultIndexOfRank`. `LawfulRealModel` is merged into `LawfulRealModelOps` (no `semiOutParam`
  was needed); `instLawfulRealModelReal` is renamed `instLawfulRealModelOpsReal`. `TensorIndexTypeOfRank`
  (rank is an input) and `TensorIndexType` (rank and shape are `outParam`s) both stay, documented.
- I10 (binders only, no rename): `HasFlatRepr.LawfulAddMonoidOps` and `HasFlatRepr.LawfulAddGroupOps` no
  longer take `[LawfulModuleOps K X]` (nor do their scalar instances, so they no longer require
  `LawfulModuleOps`; not checked for `Float`/`Float32` by an instance-resolution example). `[RingOps K]`
  is kept: it supplies `Zero/Add/Neg/Sub/SMul K K` to the parents `LawfulZero`, `LawfulAdd`,
  `LawfulSMul`, `LawfulSub`, `LawfulNeg`. The users in `Data/Tensor/Algebra/Lawful.lean`
  and `Tests/TypeclassPerformance.lean` needed no change.
- M30: `HasAdjoint` now has the explicit annotation `: Prop`. Whether it was a `Prop` before (by
  inference) is unchecked: the `#check @HasAdjoint` was not run.
- S3: the order of `RCOps Real Complex` uses Prop equality (`z.im = w.im`), no `==`.
- S12: deleted `ratToFloat` and `ratToFloat32`; the `NNRatCast`/`RatCast` instances use
  `Float.ofRat`/`Float32.ofRat` directly.
- S13: the `NatCast UInt8` diamond was not real (Mathlib has no global `NatCast UInt8`), so this is
  deduplication only: `OfNat UInt8` comes from core's `UInt8.instOfNat`, `NatCast UInt8` is
  `attribute [instance] UInt8.natCast`; `Tests/VectorSpaceDiamonds.lean` checks both.
- S11: the six scalar `Axpy K K` instances (`Float`, `Float32`, `Complex64`, `Complex32`, `ℝ`, `ℂ`) are
  now `Axpy.ofSMulAdd K K`, and `LawfulAxpy ℝ ℝ`/`ℂ ℂ` are `Axpy.lawfulAxpy_ofSMulAdd`. The fused
  `Axpy Float Complex64`/`Axpy Float32 Complex32` stay. `Tests/AxpyCompiler.lean` (new, in `Tests.lean`)
  checks the final IR of generic `Axpy.axpy` at `Float`, `Float32` and `Float × Float`: only
  `Float.mul`/`Float.add`, no `Axpy` dictionary, no `box` (except the pair fields of the `Prod` case).
  It passed on the hand-written instances and still passes after the change, so rule 2 was not needed:
  `Axpy.ofSMulAdd` is not `@[inline]`. `Tests/Axpy.lean` has `rfl` checks that the six instances
  compute `a * x + y`, i.e. `•` at these types is `Mul.toSMul`.
- I1/I7/I8 (normed group tier): deleted `LawfulNormedAddMonoidOps` (empty `extends`), the whole
  multiplicative normed tier `NormedMonoidOps`, `LawfulNormedMonoidOps`, `NormedGroupOps`,
  `LawfulNormedGroupOps` (no consumer; the `Prod` instances and `Tests/BridgeRoundTrip.lean` use are
  ported in later steps) and their bridges `instLawfulNormedAddMonoidOpsOfNormedAddCommGroup`,
  `instNormedMonoidOpsOfNormedCommGroup`, `instLawfulNormedMonoidOpsOfNormedCommGroup`,
  `instNormedGroupOpsOfNormedCommGroup`, `instLawfulNormedGroupOpsOfNormedCommGroup`,
  `Bridge.metricSpaceOfRNorm'`, `Bridge.rnorm_div_eq_rnorm_inv_mul`, `Bridge.instNormedCommGroupOfOps`.
  The data bundles `NormedAddMonoidOps`/`NormedAddGroupOps` stay: they have Tensor, Prod and
  Mathlib-bridge instances and serve as binder shorthands. `LawfulNormedAddGroupOps` is now stated on
  the unbundled ops, `{R : outParam} (E) [RNorm E R] [AddGroupOps E] [ToReal R] : Prop extends
  LawfulAddGroupOps E`, so the ring and field tiers over `[RNorm K R] [RingOps K]` can extend it;
  `Bridge.metricSpaceOfRNorm` and `Bridge.rnorm_sub_eq_rnorm_neg_add` take the class instead of the four
  norm laws, and `instLawfulNormedAddGroupOpsOfNormedAddCommGroup` proves only the four norm fields.
- I1/I5 (ring and field tiers): deleted the data classes `NormedRingOps` and `NormedFieldOps` with
  their `attribute [instance 200]` lines, their priority-50 blanket instances `[RNorm K R] [RingOps K]`
  / `[RNorm K R] [FieldOps K]`, and the Mathlib data instances `instNormedRingOpsOfNormedCommRing`
  and `instNormedFieldOpsOfNormedField` (`RNorm K ℝ` at Mathlib types now comes from
  `instNormedAddGroupOpsOfNormedAddCommGroup`). `LawfulNormedRingOps` / `LawfulNormedFieldOps` are
  unbundled (`[RNorm K R] [RingOps K]` / `[FieldOps K]`) and extend `LawfulNormedAddGroupOps K,
  LawfulRingOps K` / `LawfulNormedRingOps K, LawfulFieldOps K`, each with only its new law
  (`rnorm_mul_le`, `rnorm_mul`); `rnorm_zero`, `rnorm_neg`, `rnorm_add_le`,
  `eq_zero_of_rnorm_eq_zero` live in `LawfulNormedAddGroupOps` only. The Mathlib instances give just the
  new field; the bridges `instNormedCommRingOfOps`/`instNormedFieldOfOps` use `metricSpaceOfRNorm`.
  `LawfulNormedFieldOps ℝ/ℂ`, `LawfulNormedRingOps ℝ` and `LawfulNormedAddGroupOps ℂ` resolve by
  `inferInstance`.
- I11/I2 (algebra tier): `NormedAlgebraOps` is renamed `AlgebraOps` (the action and `algebraMap`, no
  norm), `LawfulNormedAlgebraOps` is renamed `LawfulAlgebraOps` and now extends `LawfulModuleOps R A`
  over `[RNorm R RR] [FieldOps R] [RNorm A RA] [RingOps A] [AlgebraOps R A]`; it keeps only the
  algebra-map laws, `smul_def`, `smul_commutes` and `rnorm_smul_le` (the six module laws are only in
  `LawfulModuleOps`). Instances: `instNormedAlgebraOpsOfNormedAlgebra` → `instAlgebraOpsOfNormedAlgebra`,
  `instLawfulNormedAlgebraOpsOfNormedAlgebra` → `instLawfulAlgebraOpsOfNormedAlgebra` (the module
  parent is found by `instLawfulModuleOpsOfModule`). The bridges keep their names `Bridge.instAlgebraOfOps`
  and `Bridge.instNormedAlgebraOfOps`. The file paths stay (`NormedAlgebra/` still holds the
  `NormedAlgebra` bridge). In `instNormedAlgebraOfOps` the `outParam`s must be passed
  (`LawfulAlgebraOps.rnorm_smul_le (RR := RR) (RA := RA)`), else the goal in Mathlib's `‖·‖` does not
  synthesise the class.
- I11/S2 (RCOps interface part): `RCOps R K [FieldOps R]` now extends `FieldOps K, RNorm K R,
  AlgebraOps R K, Star K, BEq K` (was `NormedFieldOps R K, NormedAlgebraOps R K, …`), with
  `attribute [instance 200] RCOps.toFieldOps RCOps.toRNorm RCOps.toAlgebraOps RCOps.toStar RCOps.toBEq`.
  `LawfulRCOps` still extends `LawfulNormedFieldOps K` (binders now come from the unbundled tier).
  `machinePrec : R` moved from `RCOps` to `ROps` (a property of the real scalar, so complex instances
  cannot drift; `ROps.machinePrec` keeps its name); `instRCOpsOfRCLike` lost `machinePrec := 0`, which
  `instROpsOfRCLikeReal` now sets. Deleted `LawfulRCOps.machinePrec_nonneg` (unused;
  `LawfulROps.toReal_machinePrec` implies it for exact models) and
  `norm_eq_toReal_rnorm_of_rclike` (unused twin of `norm_eq_toReal_rnorm`, which covers `RCLike K` by
  `rfl`). `rclikeOfRCOps` takes `[LawfulAlgebraOps ℝ K]` and uses `AlgebraOps.algebraMap`. The two
  RCLike builders were merged in the I21 entry below (`inferRCLike` is gone). The
  `Interfaces/Algebra/README.md` mentions of `NormedFieldOps` and of `machinePrec` on `RCOps` were
  updated.
- I5/I7/I8/V11/V12 (Prod normed instances): deleted `instNormedMonoidOpsProd`, `instNormedGroupOpsProd`,
  `instLawfulNormedAddMonoidOpsProd`, `instNormedRingOpsProd` (the priority race it settled is gone with
  `NormedRingOps`), and `Data/Prod/Algebra/NormedField.lean` with `instNormedFieldOpsProd` (its imports
  in `Data/Prod.lean` and `NumLean.lean` too); the point that `LawfulNormedFieldOps` never holds on a
  product is now in the `NormedRing.lean` docstring. `instNormedAddMonoidOpsProd` and
  `instNormedAddGroupOpsProd` stay (data bundles). `instLawfulNormedAddGroupOpsProd` is stated over
  `[RNorm A R] [AddGroupOps A] …` and holds the four norm-law proofs once;
  `instLawfulNormedRingOpsProd` is stated over `[RNorm A R] [RingOps A] …` with
  `toLawfulNormedAddGroupOps := inferInstance` and `__ := (inferInstance : LawfulRingOps (A × B))`
  and proves only `rnorm_mul_le` (`toLawfulRingOps := inferInstance` does not work: `LawfulRingOps`
  is not a subobject parent of `LawfulNormedRingOps`, it overlaps the group tier). The Prod
  `LawfulRingOps` instance takes `toLawfulSemiringOps := inferInstance` and lists only the seven ring
  fields (the five group ones through the `LawfulAddGroupOps (A × B)` projections).
- T2 (`star_zero`, additive homs): `LawfulRCOps.star_zero` (a theorem from `star_add`, not an `RCOps`
  field: complex floats break it, `star 0 = make 0 (-0)`), `LawfulRCOps.starAddMonoidHom : K →+ K` and
  `LawfulRCOps.reAddMonoidHom : K →+ ℝ` (`z ↦ toReal (re z)`), each with an `@[simp]` apply lemma, over
  the bridged additive structure of `K`. `Data/Tensor/Algebra/Lawful.lean` lost the private
  `star_zero'`, `star_sum'`, `reK_sum` and the inline `hmap` of `toReal_inner`: `star_inner` and
  `toReal_re_inner_self` use `map_sum` with the two new homs, `toReal_inner` uses
  `map_sum LawfulROps.toRealHom` (no new hom there). Nothing else in `Data/Tensor` needed a change:
  `Data.Tensor` builds.
- S2: `machinePrec` is set only in the `ROps` instances (`Float`, `Float32`; `ℝ` gets `0` from
  `instROpsOfRCLikeReal`), no longer in any `RCOps` instance table.
- V1, M17: resolved by deletion, not restating: `toReal_rnorm_prod_sq` and `toReal_rnorm_prod_eq_norm₂`
  took `toReal (rnorm a) ^ 2 = re ⟪a, a⟫` of each component as hypotheses, a law in the wrong place;
  the law is the class `LawfulRNormInner`, and `instLawfulRNormInnerProd` already proves it for
  products. Tests use `LawfulRNormInner.rnorm_eq_norm₂`.
- I21 (one RCLike builder): `inferRCLike` is deleted; `rclikeOfRCOps (K) {R} [ROps R] [ToReal R]
  [LawfulROps R] [RCOps R K] [LawfulRCOps K] [LawfulAlgebraOps R K] : RCLike K` (`RCLike/Lawful.lean`)
  covers both real (`K := R`) and complex scalars. The normed field is `Bridge.instNormedFieldOfOps`;
  `algebraMap ℝ K r = AlgebraOps.algebraMap (ToReal.ofReal r)` and `r • x = (ToReal.ofReal r : R) • x`
  (the `AlgebraOps` action, written through `AlgebraOps.toSMul` so that `K := R` does not pick
  `Mul.toSMul`). New `LawfulROps.ofRealHom : ℝ →+* R` (`RCLike/Basic.lean`, the inverse of
  `toRealHom`) gives the ring-hom laws of `ToReal.ofReal`. At `K := R` the algebra laws come from the
  new instance `instLawfulAlgebraOpsOfLawfulROps : LawfulAlgebraOps R R` (from `ROps.smul_eq_mul`,
  `ROps.algebraMap_eq` and the bridged field and norm laws). `Tensor.instInnerProductSpace` uses
  `rclikeOfRCOps K`. A scratch check confirmed that `rclikeOfRCOps ℝ = (inferInstance : RCLike ℝ)`
  holds by `with_reducible_and_instances rfl`, that the `toNorm`/`toField`/`re` round trips for
  `[RCLike K]` hold by `rfl`, and that the `InnerProductSpace ℝ (ℝ^[I])` agreement holds by
  `with_reducible_and_instances rfl`. The tests use `rclikeOfRCOps`.
- Tests and benchmarks ported (`NumLeanAll` already built after the library steps). `lake build
  NumLeanAll Tests` builds, no new warnings; `complex64GemvBenchmark` and `blas1FixedCostBenchmark`
  build. `NormedAlgebraOps.algebraMap` → `AlgebraOps.algebraMap` (`Tests/Complex32Tensor`,
  `RealOnComplexEval`, `VectorSpaceDiamonds`, `Benchmarks/Complex64GemvBenchmark`);
  `toNormedAlgebraOps.toSMul` → `toAlgebraOps.toSMul`; `RCOps.toNormedFieldOps` → `RCOps.toFieldOps`
  (`TypeclassPerformance`); `inferRCLike` → `rclikeOfRCOps` (`BridgeRoundTrip`, `ToReal`,
  `TensorNormedInstances`); the two `instNormedCommGroupOfOps` round trips are gone (I8);
  `InstanceSearchBoundary` uses `[RNorm K R] [FieldOps K]`; `MachinePrec` reads `ROps.machinePrec` and
  its two complex rows (and the `RCOps ℝ ℂ` one) are gone, one constant per real scalar. In
  `VectorSpaceDiamonds` the `NormedRingOps ℝ (ℝ × ℝ)` route checks became `RNorm (ℝ × ℝ) ℝ =
  instRNormProd` plus a `RingOps (ℝ × ℝ)` route check (`toAdd` is the `Prod` one), and the
  `ProdInnerNorm` section uses `LawfulRNormInner.rnorm_eq_norm₂` (the `tensor_toReal_rnorm_sq_*`
  helpers are deleted); `Tests/AdjointSpace` does the same. Every rfl and `#assert_no_instance` check
  is kept, none needed to be weakened.
- I6 (scalar instance paths): `Tests/VectorSpaceDiamonds.lean` has a new section "Scalar instance
  paths at ℝ and ℂ", all by `with_reducible_and_instances rfl`: `RNorm ℂ ℝ` and `RNorm ℝ ℝ` against
  `RCOps.toRNorm`, `instRCOpsOfRCLike.toRNorm` and the normed-group bridge; `FieldOps ℝ` against
  `ROps.toFieldOps`, `instRCOpsOfRCLike.toFieldOps` and `instFieldOpsOfField`; `LE ℝ`/`LT ℝ` against
  `ROps.instLE`/`instLT` and `Real.instLE`/`instLT`; `Pow ℝ ℕ`, `Pow ℝ ℤ`, `SMul ℕ ℝ`, `SMul ℤ ℝ`
  (the instance search result and the `NatPow`/`GroupOps`/`AddMonoidOps`/`AddGroupOps`-derived
  instance) against Mathlib's `NPow.toPow`, `ZPow.toPow`, `NSMul.toSMul`, `ZSMul.toSMul` (the former
  `Monoid.Pow` etc. are renamed in this Mathlib). Every check passed at once: there is no diamond, so
  no priority was changed. `Tests/ScalarCompareCompiler.lean` still passes and the `NoNormBridge`
  `#assert_no_instance` checks are green. (`#synth SMul ℕ ℝ` finds the ops-derived instance first,
  `Pow ℝ ℕ` finds Mathlib's; both agree with Mathlib's at instance transparency.)

- Summary of the phase's design decisions: the data bundles `NormedAddMonoidOps`/`NormedAddGroupOps`
  stay, but the law tiers are unbundled (`LawfulNormedAddGroupOps` over `[RNorm E R] [AddGroupOps E]`,
  `LawfulNormedRingOps` over `[RNorm K R] [RingOps K]`, `LawfulNormedFieldOps` over `[RNorm K R]
  [FieldOps K]`), each extending the previous tier and stating only its new law; the multiplicative
  tier and `NormedRingOps`/`NormedFieldOps` are gone. `machinePrec` lives in `ROps` only.
  `LawfulRealModelOps` is the merged name of `LawfulRealModel`. V1/M17 were resolved by deletion.
  The `NormedAlgebra/` file paths are kept (`NormedAlgebra/Lawful.lean` still holds the
  `NormedAlgebra` bridge, next to the new `AlgebraOps`). The I6 diamond tests all passed, so no
  priority was changed.
- Findings that were wrong or adapted: I10's `[RingOps K]` binder is needed (it supplies `Zero`, `Add`,
  `Neg`, `Sub`, `SMul K K` to the parents) and stays, only the `LawfulModuleOps` binder went; S13 was
  not a real diamond (Mathlib has no global `NatCast UInt8`), the change is deduplication; `toLawfulRingOps := inferInstance` and
  `toLawfulAddGroupOps := inferInstance` are rejected where a class overlaps another parent, so those
  instances use `__ := …` or list the non-overlapping fields; the I6 Mathlib names in the plan
  (`Monoid.Pow`, …) are `NPow.toPow`, `ZPow.toPow`, `NSMul.toSMul`, `ZSMul.toSMul` in this Mathlib;
  `ROps.instLE` is not hit first by `#synth LE ℝ` under `import NumLean` alone (`Real.instLE` is), both
  agree at instance transparency.
- Gate (2026-10-25): `lake build NumLeanAll Tests` (3790 jobs) and `lake exe tests` pass, no error or
  warning line; `complex64GemvBenchmark` and `blas1FixedCostBenchmark` build; `NumLean.lean` lists every
  module under `NumLean/` and no absent one (`Data/Prod/Algebra/NormedField.lean` is gone); the grep
  for the removed names over `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` and
  `NumLean/Interfaces/README.md` finds nothing but unrelated names (`List.get_eq_getElem`,
  `LawfulRcoNativeStep.entries_eq_finRange`, `Bridge.metricSpaceOfRNorm`, `LawfulRCOps.star_zero`).
- Open items left by the Phase 2 gate, for Phase 7's sweep (none blocking): the comment in the `LE ℝ`
  check of `Tests/VectorSpaceDiamonds.lean` says `ROps.instLE` is tried first, but `#synth` finds
  `Real.instLE` first (fix the comment); a few new lines are over 100 columns (the `LawfulFieldOps`
  header, one line of `Interfaces/Algebra/README.md`); the `#check @HasAdjoint` for M30 and a `Float`
  instance-resolution example for I10 were not run (the `: Prop` annotation and the dropped binder are
  in, `Tests.TypeclassPerformance` builds).

### Phase 2: removed and moved names (old → new), for Phase 7's table

| Old | New |
| --- | --- |
| `LawfulGroupOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}`, `LawfulFieldOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}` | `LawfulDivInvMonoidOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}` (new class, parent of both) |
| `TensorScatterAddOps.toVector_tensorScatterAdd` | `LawfulTensorScatterAddOps.toVector_tensorScatterAdd` (`@[simp]` field) |
| `ArrayType.get_eq_getElem` | `ArrayType.get_eq` |
| `FinRangeView.toFin_fromFin_apply`, `FinRangeView.fromFin_toFin_apply`, `FinRangeView.entries_eq_finRange` | the fields `FinRangeView.toFin_fromFin`, `fromFin_toFin` (`@[simp]`), `FinRangeView.entries_eq` |
| `LawfulFold.entries` | `NumLean.entries` |
| `Size`, `IndexType.toSize` (`toSize := ⟨⟩`), `DefaultIndexOfRank` | deleted |
| `LawfulRealModel`, `instLawfulRealModelReal` | `LawfulRealModelOps`, `instLawfulRealModelOpsReal` |
| `[LawfulModuleOps K X]` binder of `HasFlatRepr.LawfulAddMonoidOps`, `HasFlatRepr.LawfulAddGroupOps` and their scalar instances | removed |
| `ratToFloat`, `ratToFloat32` | `Float.ofRat`, `Float32.ofRat` |
| own `OfNat UInt8`, `NatCast UInt8` instances | core `UInt8.instOfNat`; `attribute [instance] UInt8.natCast` |
| hand-written `Axpy K K` instances at `Float`, `Float32`, `Complex64`, `Complex32`, `ℝ`, `ℂ`, `LawfulAxpy ℝ ℝ`/`ℂ ℂ` | `Axpy.ofSMulAdd K K`, `Axpy.lawfulAxpy_ofSMulAdd` |
| `LawfulNormedAddMonoidOps`, `NormedMonoidOps`, `LawfulNormedMonoidOps`, `NormedGroupOps`, `LawfulNormedGroupOps` | deleted |
| `instLawfulNormedAddMonoidOpsOfNormedAddCommGroup`, `instNormedMonoidOpsOfNormedCommGroup`, `instLawfulNormedMonoidOpsOfNormedCommGroup`, `instNormedGroupOpsOfNormedCommGroup`, `instLawfulNormedGroupOpsOfNormedCommGroup`, `Bridge.metricSpaceOfRNorm'`, `Bridge.rnorm_div_eq_rnorm_inv_mul`, `Bridge.instNormedCommGroupOfOps` | deleted |
| `LawfulNormedAddGroupOps E [NormedAddGroupOps R E]` | `LawfulNormedAddGroupOps E [RNorm E R] [AddGroupOps E]` (binder shorthand `[NormedAddGroupOps R E]` still works) |
| `Bridge.metricSpaceOfRNorm` (four norm-law hypotheses), `Bridge.rnorm_sub_eq_rnorm_neg_add` (`rnorm_neg` hypothesis) | the same names, taking `[LawfulNormedAddGroupOps E]` |
| `NormedRingOps R K`, `NormedFieldOps R K`, their `attribute [instance 200]` lines and priority-50 blanket instances | deleted; binders `[RNorm K R] [RingOps K]` / `[RNorm K R] [FieldOps K]` |
| `instNormedRingOpsOfNormedCommRing`, `instNormedFieldOpsOfNormedField` | deleted (`RNorm K ℝ` from `instNormedAddGroupOpsOfNormedAddCommGroup`) |
| `LawfulNormedRingOps K [NormedRingOps R K]`, `LawfulNormedFieldOps K [NormedFieldOps R K]` (each with its own copy of the four norm laws) | `LawfulNormedRingOps K [RNorm K R] [RingOps K]` (extends `LawfulNormedAddGroupOps K, LawfulRingOps K`, only `rnorm_mul_le`), `LawfulNormedFieldOps K [RNorm K R] [FieldOps K]` (only `rnorm_mul`) |
| `NormedAlgebraOps`, `NormedAlgebraOps.algebraMap`, `NormedAlgebraOps.toSMul`, `LawfulNormedAlgebraOps` | `AlgebraOps`, `AlgebraOps.algebraMap`, `AlgebraOps.toSMul`, `LawfulAlgebraOps` (extends `LawfulModuleOps`; the six module fields are in `LawfulModuleOps` only) |
| `instNormedAlgebraOpsOfNormedAlgebra`, `instLawfulNormedAlgebraOpsOfNormedAlgebra` | `instAlgebraOpsOfNormedAlgebra`, `instLawfulAlgebraOpsOfNormedAlgebra` |
| `RCOps.toNormedFieldOps`, `RCOps.toNormedAlgebraOps` (parents `NormedFieldOps R K`, `NormedAlgebraOps R K`) | `RCOps.toFieldOps`, `RCOps.toRNorm`, `RCOps.toAlgebraOps` |
| `RCOps.machinePrec`, `LawfulRCOps.machinePrec_nonneg` | `ROps.machinePrec` (no complex row); `machinePrec_nonneg` deleted (`LawfulROps.toReal_machinePrec`) |
| `norm_eq_toReal_rnorm_of_rclike` | `norm_eq_toReal_rnorm` |
| `inferRCLike`, the `RCOps ℝ K` builder `rclikeOfRCOps` | one `rclikeOfRCOps (K) {R} [ROps R] … [LawfulAlgebraOps R K]`; new `LawfulROps.ofRealHom`, `instLawfulAlgebraOpsOfLawfulROps` |
| `instNormedMonoidOpsProd`, `instNormedGroupOpsProd`, `instLawfulNormedAddMonoidOpsProd`, `instNormedRingOpsProd`, `NumLean.Data.Prod.Algebra.NormedField` (`instNormedFieldOpsProd`) | deleted |
| `instLawfulNormedAddGroupOpsProd [NormedAddGroupOps R A] …`, `instLawfulNormedRingOpsProd [NormedRingOps R A] …` (own norm-law proofs) | the same names over `[RNorm A R] [AddGroupOps A]` / `[RNorm A R] [RingOps A]`; the ring one proves only `rnorm_mul_le` |
| `toReal_rnorm_prod_sq` (`Data/Prod/Algebra/Inner.lean`), `toReal_rnorm_prod_eq_norm₂` (`Mathlib/AdjointSpace/Basic.lean`) | deleted (`LawfulRNormInner.rnorm_eq_norm₂`) |
| private `star_zero'`, `star_sum'`, `reK_sum`, inline `hmap` of `toReal_inner` (`Data/Tensor/Algebra/Lawful.lean`) | `LawfulRCOps.star_zero`, `LawfulRCOps.starAddMonoidHom`, `LawfulRCOps.reAddMonoidHom`, `map_sum`, `LawfulROps.toRealHom` |
| tests `tensor_toReal_rnorm_sq_{real,real',complex,complex'}`, the `instNormedCommGroupOfOps` round trips, the `RCOps.machinePrec` complex rows | deleted |

## Phase 3: Loops and iteration
Workflow-step-build: changed

- Owner decision 2: M9, M11, M12, M10, M28, M4 (fast path kept), I16, I17 (`USize` gets its lawful
  instance from the generic proof), V8 (only `FoldProfile` and `Data/Vector/RangeIterator.lean` are
  left: `RcoNat`, `ForAllSimple`, `RangeIteratorSpec` and `HTuple.Range.toList` went in Phase 1; the
  Nat loop backend is `RcoNative` alone, so M11/I17 generalise from it), V9.
- Fold-file duplicates and style: I15, I18, I19 (the Fold/List items), I20, I23, I30, I34, V19, the
  Fold/Prod/HTuple-iterator parts of V30.
- Benchmarks: `Blas1FixedCost`, `ShortRow`, `ForAll`, `TensorOps` before/after; `for_all_fast` and
  `for_all` on the same loop must compile to the same code as before (check the C/IR of one loop each).
- Gate: full build, tests (`Tests/ForAllNotation.lean`, `Tests/VectorRangeIterators.lean` or its
  replacement), benchmark table in this note.

## Phase 3 decisions

### s1: baseline before any library change (2026-10-25)

**Baseline commit.** The commit of step `phase-3/s1` (find it with `git log --grep 'phase-3/s1'`); it
changes only this note, so the library is exactly `9b3ef14` (Phase 2 gate). The final step rebuilds it
with `git archive <that commit> | tar -x` in a scratch directory (symlink `.lake/packages`, copy an
existing `.lake/build`; see the benchmarking notes in Phase 1/2) and reruns the four benchmarks below
the same way, interleaved with the new build, to get the before/after table.

**Build status.** All five executables (`blas1FixedCostBenchmark`, `shortRowBenchmark`,
`forAllBenchmark`, `tensorOpsBenchmark`, `floatArrayTensorBenchmark`) build and link at `9b3ef14`
without any source or lakefile change (the earlier note that `ForAllBenchmark` and
`FloatArrayTensorBenchmark` do not compile is out of date). `forAllBenchmark` and `shortRowBenchmark`
have no `moreLinkLibs := #[libNumLeanNative]` and still link and run. The three that link
`libNumLeanNative` need `LD_LIBRARY_PATH=.lake/build/lib` when the binary is started directly
(`lake exe` sets it).

**Method.** Machine: i7-1280P (12th Gen), governor `powersave`, 18 CPUs visible, laptop shared with
other workflows and a browser. Each run: the executable started alone, `taskset -c 11`, right after a
gate that waits until CPUs 10 and 11 together are at least 90 % idle over 3 s (the owner's Chrome keeps
CPU 10 at 5-40 %, so the 97 % used in Phase 1 never opened) and the 1-minute load is below 6;
`/usr/bin/time` wall/user/sys per run. 4 rounds, each round runs the five executables once, the order
alternates per round (blas1, shortRow, tensorOps, forAll, floatArray, then reversed). Gate values at
start: idle 91.6-97.7 %, load 1.7-5.7 (two runs above 3.5: floatArrayTensor round 4 at 5.7 and forAll
round 4 at 5.0), load after each run 1.7-5.0. No suspend during the runs (`journalctl` shows none; wall ≈ user in
every run).

Wall time per run in s (rounds 1-4): blas1FixedCost 9.60 / 9.80 / 9.34 / 9.39; shortRow 2.87 / 2.65 /
2.50 / 2.80; tensorOps 26.05 / 25.81 / 25.75 / 25.94; forAll 107.55 / 105.64 / 108.75 / 107.64;
floatArrayTensor 17.74 / 18.30 / 19.76 / 16.46 (user time within 0.5 s of wall everywhere).

Tables: one row per benchmark row; each cell is `median / minimum / spread` over the 4 runs of the
value the benchmark prints for that row, spread = (max − min) / median. The values are the ones in the
benchmark's own time columns (best trial of the run for `blas1FixedCost` and `shortRow`; median of 7
trials and minimum of 7 for `tensorOps`; per-run time for `forAll` and `floatArrayTensor`). Checksums
agree between the compared rows in every run. The wide spreads of 15-25 % at the same rows in all
rounds are the P-core clock moving with the package power (see the Phase 1 notes); the ratio columns
of `blas1FixedCost` and `shortRow` are far steadier (1-6 %) and are the ones to compare in the final
step, together with the same-run rows of `forAll` (`for_all` against `direct nested`/`tail recursive`).

#### Blas1FixedCost (ns per call, best trial; ratio = op / hand-written USize loop)

| row | op ns median / min / spread | ref ns median / min / spread | ratio median / min / spread |
|---|---|---|---|
| 2, x + y | 9.35 / 8.9 / 5% | 5.5 / 5.4 / 2% | 1.71 / 1.65 / 4% |
| 2, a • x | 7.95 / 7.7 / 5% | 5.95 / 5.8 / 3% | 1.33 / 1.32 / 2% |
| 2, Axpy.axpy a x y | 8.65 / 8.6 / 1% | 5.45 / 5.4 / 2% | 1.58 / 1.55 / 4% |
| 2, inner Float x y | 11.25 / 8.8 / 23% | 9.2 / 7.3 / 23% | 1.22 / 1.21 / 2% |
| 16, x + y | 26.4 / 21.7 / 22% | 25.8 / 21.4 / 21% | 1.02 / 1.01 / 2% |
| 16, a • x | 27.65 / 21.9 / 22% | 18.45 / 14.9 / 21% | 1.49 / 1.48 / 2% |
| 16, Axpy.axpy a x y | 29.6 / 23.8 / 21% | 26.4 / 21 / 22% | 1.125 / 1.12 / 1% |
| 16, inner Float x y | 20.3 / 16.6 / 21% | 13.85 / 11.2 / 21% | 1.475 / 1.47 / 1% |
| 4096, x + y | 5447 / 4445 / 20% | 5408 / 4360 / 21% | 1.005 / 1 / 2% |
| 4096, a • x | 4036 / 4002 / 4% | 4221 / 4094 / 5% | 0.965 / 0.94 / 4% |
| 4096, Axpy.axpy a x y | 5411 / 5258 / 5% | 5335 / 5269 / 4% | 1.01 / 1 / 2% |
| 4096, inner Float x y | 5229 / 4368 / 21% | 5204 / 4402 / 20% | 1.005 / 0.99 / 2% |
| 1000000, x + y | 1.394e+06 / 1.203e+06 / 15% | 1.399e+06 / 1.201e+06 / 15% | 1 / 1 / 0% |
| 1000000, a • x | 1.029e+06 / 8.887e+05 / 17% | 1.05e+06 / 8.844e+05 / 17% | 0.995 / 0.97 / 3% |
| 1000000, Axpy.axpy a x y | 1.395e+06 / 1.185e+06 / 16% | 1.395e+06 / 1.184e+06 / 16% | 1.005 / 0.99 / 2% |
| 1000000, inner Float x y | 1.345e+06 / 1.162e+06 / 14% | 1.337e+06 / 1.164e+06 / 14% | 1 / 1 / 1% |
| Float^[2], x + y | 7.25 / 5.9 / 21% | 5.25 / 4.2 / 23% | 1.395 / 1.37 / 3% |
| Float^[2], a • x | 6.05 / 4.9 / 21% | 5.95 / 4.8 / 22% | 1.015 / 1.01 / 1% |
| Float^[2], Axpy.axpy a x y | 7.25 / 5.8 / 22% | 5.3 / 4.2 / 23% | 1.38 / 1.36 / 3% |
| Float^[2], inner Float x y | 10.2 / 9.4 / 17% | 5.35 / 5 / 13% | 1.895 / 1.88 / 4% |
| Float^[2], lbfgsDirection m=5 | 372.1 / 300 / 23% | 301.5 / 247.8 / 24% | 1.22 / 1.21 / 2% |
| Float^[2], lbfgsDirection m=10 | 679.2 / 554.9 / 22% | 614 / 501.3 / 21% | 1.11 / 1.08 / 5% |

#### ShortRow (ns per cell, best of 16 trials; `ref` = hand-written loop of the same run)

| row | ns/cell median / min / spread | ref ns/cell median / min / spread | ratio median / min / spread |
|---|---|---|---|
| (a) for_all_fast USize, 1 acc, w=8 | 1.34 / 1.27 / 5% | 1.34 / 1.26 / 6% | 1 / 1 / 1% |
| (c) for_all USize, 1 acc, w=8 | 1.34 / 1.27 / 5% | 1.34 / 1.26 / 6% | 1 / 1 / 1% |
| (e) for_all_fast UInt64, 1 acc, w=8 | 1.85 / 1.75 / 9% | 1.34 / 1.26 / 6% | 1.385 / 1.38 / 4% |
| (b) for_all_fast USize, acc + ys, w=8 | 7.755 / 7.58 / 4% | 3.68 / 3.52 / 5% | 2.115 / 2.07 / 6% |
| (d) for_all USize, acc + ys, w=8 | 23.86 / 23.34 / 3% | 3.635 / 3.52 / 4% | 6.55 / 6.51 / 3% |
| (f) for_all_fast UInt64, acc + ys, w=8 | 8.425 / 8.25 / 2% | 3.68 / 3.68 / 1% | 2.275 / 2.24 / 3% |
| (a) for_all_fast USize, 1 acc, w=16 | 1.34 / 1.31 / 2% | 1.34 / 1.27 / 5% | 1 / 1 / 3% |
| (c) for_all USize, 1 acc, w=16 | 1.34 / 1.26 / 6% | 1.34 / 1.26 / 6% | 1 / 1 / 0% |
| (e) for_all_fast UInt64, 1 acc, w=16 | 1.58 / 1.49 / 6% | 1.305 / 1.26 / 6% | 1.19 / 1.19 / 4% |
| (b) for_all_fast USize, acc + ys, w=16 | 4.635 / 4.56 / 4% | 2.885 / 2.77 / 6% | 1.6 / 1.56 / 9% |
| (d) for_all USize, acc + ys, w=16 | 19.73 / 17.48 / 12% | 2.835 / 2.65 / 8% | 6.91 / 6.61 / 6% |
| (f) for_all_fast UInt64, acc + ys, w=16 | 4.965 / 4 / 23% | 2.86 / 2.35 / 20% | 1.725 / 1.68 / 6% |
| (a) for_all_fast USize, 1 acc, w=128 | 1.34 / 1.16 / 13% | 1.315 / 1.12 / 17% | 1.015 / 1 / 4% |
| (c) for_all USize, 1 acc, w=128 | 1.3 / 1.06 / 22% | 1.3 / 1.06 / 22% | 1 / 1 / 0% |
| (e) for_all_fast UInt64, 1 acc, w=128 | 1.33 / 1.06 / 23% | 1.3 / 1.06 / 22% | 1.02 / 1 / 2% |
| (b) for_all_fast USize, acc + ys, w=128 | 2.605 / 2.17 / 17% | 2.31 / 1.89 / 19% | 1.13 / 1.12 / 3% |
| (d) for_all USize, acc + ys, w=128 | 15.85 / 13.87 / 16% | 2.275 / 1.91 / 18% | 7.01 / 6.96 / 4% |
| (f) for_all_fast UInt64, acc + ys, w=128 | 2.64 / 2.1 / 21% | 2.295 / 1.85 / 20% | 1.145 / 1.13 / 3% |

#### ForAll (ms per run, 1 000 000 cells)

| row | ms/run median / min / spread |
|---|---|
| tail recursive, 0...n, Nat | 6.176 / 5.397 / 19% |
| tail recursive [Buffer Float], 0...n, Nat | 6.175 / 5.391 / 20% |
| direct for, 0...n, Nat | 71.65 / 65.35 / 10% |
| direct for [Buffer Float], 0...n, Nat | 70.48 / 64.58 / 9% |
| for_all, 0...n, Nat | 69.56 / 66.13 / 9% |
| for_all [Buffer Float], 0...n, Nat | 70.76 / 66.93 / 9% |
| tail recursive, 0...n, UInt64 | 2.726 / 2.548 / 8% |
| tail recursive [Buffer Float], 0...n, UInt64 | 2.721 / 2.54 / 8% |
| direct for, 0...n, UInt64 | 71.33 / 66.19 / 9% |
| direct for [Buffer Float], 0...n, UInt64 | 70.89 / 66.43 / 9% |
| for_all, 0...n, UInt64 | 71.94 / 68.86 / 7% |
| for_all [Buffer Float], 0...n, UInt64 | 70.83 / 66.95 / 8% |
| tail recursive, 0...h(n,n,n), Nat | 11.15 / 10.05 / 16% |
| tail recursive [Buffer Float], 0...h(n,n,n), Nat | 11.34 / 10.15 / 17% |
| direct nested, 0...h(n,n,n), Nat | 74.49 / 70.27 / 7% |
| direct nested [Buffer Float], 0...h(n,n,n), Nat | 72.49 / 68.01 / 9% |
| for_all, 0...h(n,n,n), Nat | 184.9 / 180.4 / 4% |
| for_all [Buffer Float], 0...h(n,n,n), Nat | 184.7 / 180.1 / 5% |
| tail recursive, 0...h(n,n,n), UInt64 | 2.735 / 2.687 / 3% |
| tail recursive [Buffer Float], 0...h(n,n,n), UInt64 | 2.737 / 2.675 / 3% |
| direct nested, 0...h(n,n,n), UInt64 | 72.1 / 68.02 / 8% |
| direct nested [Buffer Float], 0...h(n,n,n), UInt64 | 71.73 / 67.57 / 8% |
| for_all, 0...h(n,n,n), UInt64 | 190.9 / 187.7 / 8% |
| for_all [Buffer Float], 0...h(n,n,n), UInt64 | 189.3 / 186.8 / 8% |

#### TensorOps (µs per repetition batch; `median us` and `min us` are the benchmark's two columns)

| row | median us median / min / spread | min us median / min / spread |
|---|---|---|
| Float Tensor.ofFn, n=4096 | 28.57 / 25.16 / 13% | 28.11 / 23.74 / 17% |
| Float sum x[i], n=4096 | 13.53 / 13.19 / 6% | 13.08 / 12.86 / 7% |
| Float set x[i] := v, n=4096 | 13.46 / 12.83 / 5% | 13.3 / 12.66 / 6% |
| Float x + y, n=4096 | 5.559 / 5.358 / 4% | 5.488 / 5.283 / 5% |
| Float a • x, n=4096 | 4.177 / 4.103 / 2% | 4.139 / 4.048 / 3% |
| Float Axpy.axpy a x y, n=4096 | 5.542 / 5.458 / 3% | 5.467 / 5.356 / 4% |
| Float inner Float x y, n=4096 | 5.508 / 5.491 / 1% | 5.441 / 5.328 / 3% |
| Float32 sum x[i], n=4096 | 14.26 / 12.64 / 12% | 14.06 / 11.91 / 17% |
| Float32 set x[i] := v, n=4096 | 13.85 / 13.64 / 3% | 13.63 / 11.69 / 17% |
| Complex64 sum x[i], n=4096 | 12.36 / 10.42 / 16% | 12.25 / 10.23 / 17% |
| Complex64 set x[i] := v, n=4096 | 13.14 / 11.6 / 20% | 12.75 / 11.29 / 22% |
| Complex64 x + y, n=4096 | 10.15 / 8.452 / 18% | 8.406 / 8.268 / 23% |
| Complex64 c • x, n=4096 | 7.363 / 6.283 / 17% | 6.806 / 6.109 / 21% |
| Float Tensor.ofFn, n=1000000 | 7109 / 5995 / 16% | 6687 / 5766 / 20% |
| Float sum x[i], n=1000000 | 3222 / 2837 / 19% | 3110 / 2806 / 21% |
| Float set x[i] := v, n=1000000 | 2996 / 2866 / 20% | 2858 / 2790 / 23% |
| Float x + y, n=1000000 | 1241 / 1224 / 17% | 1214 / 1188 / 17% |
| Float a • x, n=1000000 | 940.3 / 917.2 / 17% | 921.5 / 896.9 / 15% |
| Float Axpy.axpy a x y, n=1000000 | 1241 / 1220 / 17% | 1212 / 1190 / 18% |
| Float inner Float x y, n=1000000 | 1174 / 1159 / 19% | 1162 / 1137 / 19% |
| Float32 sum x[i], n=1000000 | 3236 / 2806 / 21% | 3099 / 2782 / 20% |
| Float32 set x[i] := v, n=1000000 | 3421 / 2738 / 20% | 3349 / 2703 / 21% |
| Complex64 sum x[i], n=1000000 | 3135 / 2760 / 13% | 3096 / 2599 / 17% |
| Complex64 set x[i] := v, n=1000000 | 3446 / 2971 / 15% | 3204 / 2915 / 17% |
| Complex64 x + y, n=1000000 | 2846 / 2655 / 14% | 2801 / 2634 / 12% |
| Complex64 c • x, n=1000000 | 2041 / 1787 / 13% | 2011 / 1734 / 14% |
| Float matVecMul, n=256 | 72.78 / 61.42 / 17% | 71.71 / 60.61 / 18% |
| Float matMul, n=128 | 3073 / 2604 / 17% | 3025 / 2511 / 20% |

#### FloatArrayTensor (ms per run; only the rows of the FoldProfile/Vector comparison are used for the decision)

| row | ms/run median / min / spread |
|---|---|
| matmul direct nested loops | 62 / 61.06 / 3% |
| matmul direct nested loops [Buffer Float] | 62.57 / 60.99 / 5% |
| matmul HTuple range | 61.37 / 61.25 / 2% |
| matmul HTuple range [Buffer Float] | 63.09 / 54.03 / 16% |
| dense inner3 direct nested loops | 1.844 / 1.677 / 15% |
| dense inner3 direct nested loops [Buffer Float] | 1.922 / 1.625 / 17% |
| dense inner3 direct UInt64 uget loops | 0.2744 / 0.2174 / 27% |
| dense inner3 direct UInt64 uget loops [Buffer Float] | 0.2699 / 0.2331 / 18% |
| dense inner3 HTuple range | 4.107 / 3.975 / 6% |
| dense inner3 HTuple range [Buffer Float] | 3.986 / 3.932 / 5% |
| dense inner3 HTuple enum range | 4.458 / 4.272 / 6% |
| dense inner3 HTuple enum range [Buffer Float] | 4.383 / 4.336 / 2% |
| dense inner3 HTuple UInt64 uget range | 2.726 / 2.369 / 14% |
| dense inner3 HTuple UInt64 uget range [Buffer Float] | 2.759 / 2.396 / 13% |
| dense inner3 HTuple UInt64 foldRange uget | 0.2714 / 0.2255 / 19% |
| dense inner3 HTuple UInt64 foldRange uget [Buffer Float] | 0.2688 / 0.2379 / 16% |
| dense inner3 HTuple UInt64 for_all uget | 26.34 / 24.27 / 12% |
| dense inner3 HTuple UInt64 for_all uget [Buffer Float] | 25.91 / 22.62 / 26% |
| dense inner3 HTuple UInt64 foldStepRange uget | 2.757 / 2.684 / 9% |
| dense inner3 HTuple UInt64 foldStepRange uget [Buffer Float] | 2.827 / 2.701 / 6% |
| dense inner3 HTuple UInt64 shape direct uget | 0.2661 / 0.2632 / 2% |
| dense inner3 HTuple UInt64 shape direct uget [Buffer Float] | 0.2665 / 0.2662 / 0% |
| dense inner3 Vector range | 43.77 / 36.8 / 21% |
| dense inner3 Vector range [Buffer Float] | 43.68 / 36.78 / 22% |
| dense inner3 Vector enum range | 43.84 / 42.9 / 7% |
| dense inner3 Vector enum range [Buffer Float] | 44.17 / 42.5 / 56% |

### s1: owner decision 2, `FoldProfile` and `Data/Vector/RangeIterator.lean` against the canonical `Fold` + `ForInProfile`

Same-process rows of `floatArrayTensorBenchmark`, dense inner product over 96×64×32 (FloatArray and
`[Buffer Float]` variants); ratio A / B per run (below 1: A is faster), runs 1-4:

| pair (A / B) | variant | run 1 | run 2 | run 3 | run 4 | median |
|---|---|---|---|---|---|---|
| foldRange uget (FoldProfile) / for_all uget (Fold) | FloatArray | 0.010 | 0.008 | 0.011 | 0.011 | 0.010 |
| foldRange uget (FoldProfile) / for_all uget (Fold) | [Buffer Float] | 0.010 | 0.008 | 0.011 | 0.012 | 0.011 |
| foldRange uget (FoldProfile) / uget range (ForInProfile) | FloatArray | 0.099 | 0.095 | 0.101 | 0.100 | 0.099 |
| foldRange uget (FoldProfile) / uget range (ForInProfile) | [Buffer Float] | 0.097 | 0.099 | 0.102 | 0.098 | 0.098 |
| Vector range / HTuple range | FloatArray | 10.118 | 10.777 | 11.448 | 9.258 | 10.448 |
| Vector range / HTuple range | [Buffer Float] | 10.325 | 11.189 | 11.790 | 9.213 | 10.757 |
| Vector enum range / HTuple enum range | FloatArray | 9.467 | 10.456 | 10.383 | 9.536 | 9.960 |
| Vector enum range / HTuple enum range | [Buffer Float] | 9.777 | 10.467 | 15.386 | 9.656 | 10.122 |

Reading of the rows:

- `HTuple UInt64 foldRange uget` is `HTuple.Range.foldRange` (**FoldProfile**). It runs at 0.27 ms,
  the speed of the hand-written `direct UInt64 uget loops` (0.27 ms) and of `shape direct uget`
  (0.27 ms).
- `HTuple UInt64 uget range` is the **ForInProfile** `for … in 0...shape` loop: 2.7 ms, the same as
  `foldStepRange` (2.7 ms), ten times slower than FoldProfile (paired ratio 0.095-0.102 in all 4 runs,
  both storage types).
- `HTuple UInt64 for_all uget` is the **Fold** path (`for_all` over the same shape, `HTuple.Fold`):
  26 ms, about a hundred times slower than FoldProfile (paired ratio 0.008-0.012).
- `Vector range` and `Vector enum range` (`Data/Vector/RangeIterator.lean`) are about ten times
  *slower* than `HTuple range` / `HTuple enum range` (ratios 9.2-15.4 in all runs): they do not win.

**Verdict: FoldProfile wins; `Data/Vector/RangeIterator.lean` does not.** The condition of owner
decision 2 (a row consistently faster than its counterpart beyond noise, paired ratio below about
0.95 in most runs) holds for FoldProfile in every run (0.095-0.102 against ForInProfile, 0.008-0.012
against Fold, both storage types). The numbers (0.27 ms FoldProfile, 2.7 ms ForInProfile, 26 ms Fold,
hand-written loop 0.27 ms) were put to the owner, who decided (2026-10-25, option A):

- `FoldProfile` (`HTuple.Range.foldRange`) is **kept** as the fast HTuple loop. It is documented as the
  way to loop over an HTuple range in hot code; `Fold` and `ForInProfile` stay the canonical forms for
  proofs and generic code.
- s7 deletes only `Data/Vector/RangeIterator.lean` and its tests (the Vector range iterators are ten
  times slower than the HTuple ones: they do not win).

### s2: one `RcoNativeStep` (M9, I16)

Removed from `NumLean/Meta/ForAll/RcoNative.lean` (namespace `NumLean.Meta.ForAll`), all duplicates of
`NumLean/Interfaces/Fold/RcoNative.lean` (namespace `NumLean`), which the file now imports:
`Meta.ForAll.RcoNativeStep`, `rcoNativeEntriesFrom`, `rcoNativeEntries`, the Meta-only
`LawfulRcoNativeStep` (fields `card`, `entryEquiv`, `entries_eq_finRange`; the Interfaces class has
`mem_entries`, `entries_nodup`) and `mem_rcoNativeEntries`, `UInt64.toNat_add_one_of_lt`,
`USize.toNat_add_one_of_lt`, `instRcoNativeStep{Nat,Int,UInt64,USize}`, the private
`rcoNativeEntriesFrom_{nat,int,uint64}_{ge,nodup,mem}` / `rcoNativeEntries_{nat,int,uint64}_{nodup,mem}`,
`instLawfulRcoNativeStep{Nat,Int,UInt64}`, and `forAllInRcoNativeLoop` with
`forAllInRcoNativeLoop_eq_foldl` (verbatim copies of `foldRcoNativeLoop` / `foldRcoNativeLoop_eq_foldl`).
`instForAllIn'RcoNative` runs `foldRcoNativeLoop`, `instLawfulForAllIn'RcoNative` uses
`foldRcoNativeLoop_eq_foldl`; `forAllInRcoNativeMProd{2..6}Loop`, their `_eq_foldl` theorems and all
instances and attributes stay, now over `NumLean.RcoNativeStep` / `NumLean.rcoNativeEntries(From)` /
`NumLean.mem_rcoNativeEntries`. Docstrings updated (module doc, `Interfaces/README.md`, `Tests/ForAllNotation.lean`,
`Benchmarks/ShortRowBenchmark.lean`). `USize` still has no `LawfulRcoNativeStep` instance (I17).

C comparison (`lake env lean -c before.c Tests/ForAllNotation.lean` before the edit, `after.c` after
`lake build NumLean.Meta.ForAll Tests.ForAllNotation`; the 126 vs 117 functions compared per name with
`forAllInRcoNativeLoop` → `foldRcoNativeLoop`, `Meta_ForAll_instRcoNativeStep` → `instRcoNativeStep` and
SSA numbers normalised). Every function is identical (`sumUSize`, `sumCountUSize`, `sumCountSquaresUSize`,
`sumUInt64Bounds`, `forAllUSizeSum`, `forAllUSizeSumCount` and their specialised loops
`foldRcoNativeLoop___at_…_spec__0___redArg` / `forAllInRcoNativeMProd{2,3}Loop___at_…`), with one
consequence of the merge: the `for_all` (Fold) and `for_all_fast` (ForAllIn') loops of the same
element type used to get one specialisation each, with identical bodies; both are now the same
function, so the compiler emits one specialisation per type and the other call sites call it
(`forAllUSizeSum` calls `…sumUSize_spec__0___redArg`, `sumUInt64Fast` and `sumUInt64Bounds` call
`…sumUInt64_spec__0___redArg`; 9 specialised functions and one closed-term initialiser fewer). The
bodies of each merged pair were equal before the change too (checked after normalisation).

### s3: enumeration laws proved once (M11, I17)

- `RcoNativeStep` (`Interfaces/Fold/RcoNative.lean`) gets two Prop fields that hold for every
  instance: `lt_next : i < j → i < next i` and `next_le_of_lt : i < j → next i ≤ j` (nothing strictly
  between `i` and `next i`). Both are stated without the range (`{i j : α}`), which is all the proofs
  need. `instRcoNativeStep{Nat,Int,UInt64,USize}` prove them (`omega`; UInt64/USize through
  `toNat_add_one_of_lt`). Data fields, the other laws and the binders of the class and of
  `foldRcoNativeLoop` are unchanged.
- Generic proofs over core's `[Std.IsLinearOrder α] [Std.LawfulOrderLT α]` (core has them for `Nat`,
  `Int`, `UInt64`, `USize`; no Mathlib `LinearOrder`): new public `rcoNativeEntriesFrom_ge`,
  `rcoNativeEntriesFrom_nodup`, `rcoNativeEntriesFrom_mem` (by the recursion of `rcoNativeEntriesFrom`
  with the `measure` of the class) and one `instLawfulRcoNativeStep : LawfulRcoNativeStep α`. The class
  keeps its two fields (owner decision 3). I did not go through `Std.Rco.toList` /
  `Std.Rco.nodup_toList`: the direct induction is as short and needs no bridge between
  `rcoNativeEntries` and core's iterator.
- Deleted: the 15 private per-type theorems `rcoNativeEntriesFrom_{nat,int,uint64}_{ge,nodup,mem}`,
  `rcoNativeEntries_{nat,int,uint64}_{nodup,mem}` and `instLawfulRcoNativeStep{Nat,Int,UInt64}`. Kept:
  `rcoNativeEntriesFrom_nat_map_val`, `rcoNativeEntries_nat_map_val`, `rcoNativeEntries_zero_nat_map_val`;
  `finEquivZeroRange` now follows them. `USize` is lawful now (`Tests/ForAllNotation.lean`,
  `NestedInstanceCheck`: `LawfulRcoNativeStep USize`, `LawfulFold (Std.Rco USize) USize _`,
  `LawfulForAllIn' (Std.Rco USize) USize Nat _`).
- C of `Tests/ForAllNotation.lean` (`lake env lean -c`, before and after): the files are identical up
  to SSA numbering (117 functions, none differs).

### s4: runtime loop classes leave `Meta` (M28, M4)

Moved, every name losing its `Meta.ForAll` component (old → new):

| Old | New |
| --- | --- |
| `NumLean.Meta.ForAll.ForAllIn'`, `LawfulForAllIn'` (`Meta/ForAll/Basic.lean`) | `NumLean.ForAllIn'`, `NumLean.LawfulForAllIn'` in the new `Interfaces/Fold/ForAllIn.lean` |
| `NumLean.Meta.ForAll.forAllInRcoNativeMProd{2..6}Loop`, `…_eq_foldl`, `instForAllIn'RcoNative{,MProd2..6}`, `instLawfulForAllIn'RcoNative{,MProd2..6}` (`Meta/ForAll/RcoNative.lean`) | the same names in `NumLean`, same file `Interfaces/Fold/ForAllIn.lean`, same attributes and `default_instance` priorities |
| `NumLean.Meta.ForAll.ForAllInProfile`, `LawfulForAllInProfile` and the leaf/prod/`Std.Rco (HTuple α p)` instances (`Meta/ForAll/HTuple.lean`) | `NumLean.ForAllInProfile`, `NumLean.LawfulForAllInProfile`, same instances, in the new `Data/HTuple/ForAllIn.lean` |
| `NumLean.Meta.ForAll.ForAllIn` (unprimed) and its instance from `ForAllIn'` | deleted (no user) |
| `NumLean/Meta/ForAll/{Basic,RcoNative,HTuple}.lean` | deleted |

`Meta/ForAll/Notation.lean` (namespace `NumLean.Meta.ForAll`, the syntax kinds `doForAll`,
`doForAllFast`) imports `Interfaces.Fold` and `for_all_fast` elaborates to `NumLean.ForAllIn'.forAllIn'`.
`Meta/ForAll.lean` re-exports `Interfaces.Fold`, `Data.HTuple.Fold`, `Data.HTuple.ForAllIn` and the
notation. `Interfaces/Fold.lean` imports `Fold.ForAllIn`, `Data/HTuple.lean` imports
`HTuple.ForAllIn`; `NumLean.lean` lists the two new modules and no longer the three deleted ones. The
module docstring of `ForAllIn.lean` states the fast path (M4): the state type is a class parameter, so
`MProd` states get arity loops with unboxed components, and a one-component state runs
`foldRcoNativeLoop`, the same loop as `for_all`. Benchmarks `ShortRowBenchmark` and `ForAllBenchmark`
no longer `open Meta.ForAll` (they used none of its names); tests use `NumLean.ForAllIn'` /
`NumLean.LawfulForAllIn'`.

C of `Tests/ForAllNotation.lean` before (end of s3) and after: all 117 functions are identical once
the `Meta_ForAll_` component of the symbol names is dropped and SSA numbers are normalised; the only
other differences are the order of the `extern` declarations at the top of the file and the module
initialiser names.

### s5: `MProd` arity loops generated once (M12)

- The arity loops are needed (M12's first branch). Check: a scratch file importing `NumLean` with
  `attribute [-instance] instForAllIn'RcoNativeMProd2 instLawfulForAllIn'RcoNativeMProd2`, compiled
  with `lake env lean -c`, so that `sumCountUSize` (`Tests/ForAllNotation.lean`) and a copy of
  ShortRow's `rowFastB` run their `MProd` state through `foldRcoNativeLoop`. Both loops then take the
  state as one `lean_object*`, read it with `lean_ctor_get`, test `lean_is_exclusive` and rebuild it
  each iteration (reuse or `lean_alloc_ctor(0, 2, 0)`); in `rowFastB` the `Float` component is
  `lean_unbox_float`/`lean_box_float`ed each iteration, i.e. a heap allocation per cell. With the
  arity loop, `forAllInRcoNativeMProd2Loop___at___…rowFastB…` takes `double v_b, lean_object* v_g`
  and `…sumCountUSize…` takes `v_b, v_g` separately, with no constructor in the loop. The same
  difference is visible in the library build between `rowFastB` and `rowAllB` (its `for_all` twin).
- `Interfaces/Fold/ForAllIn.lean` has one command macro, `rco_native_mprod_loop n` (`2 ≤ n ≤ 6`,
  `set_option hygiene false`, so binder names are those of the hand-written code). It is defined and
  used in the same module (the module system allows it), so no `Meta/ForAll/MProdLoops.lean`. For
  each `n` it emits `forAllInRcoNativeMProd{n}Loop` (signature, body, `termination_by`/`decreasing_by`
  and attributes as before), the new theorem
  `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop : loop … b₁ … bₙ f = foldRcoNativeLoop … (MProd.mk b₁ (… bₙ)) f`,
  `instForAllIn'RcoNativeMProd{n}` and `instLawfulForAllIn'RcoNativeMProd{n}` (`default_instance
  (n - 1) * 100`), whose `forAllIn'_eq_foldl` is the theorem followed by `foldRcoNativeLoop_eq_foldl`.
  Invoked for `n = 2 … 6`.
- Deleted: `forAllInRcoNativeMProd{2..6}Loop_eq_foldl` (old → new: `…_eq_foldRcoNativeLoop`, then
  `foldRcoNativeLoop_eq_foldl`).
- C before and after: `Tests/ForAllNotation.c` (before the new tests were added) and
  `Benchmarks/ShortRowBenchmark.c` are byte-identical (`cmp`), which covers `sumCountUSize`,
  `sumCountSquaresUSize`, `sumCountUInt64Bounds`, `sumCountSquaresUInt64Bounds`, `rowFastB`,
  `rowFast64B` and their loops. With the new tests added, the 87 function definitions of the old
  `ForAllNotation.c` are unchanged up to SSA numbering.
- Tests: `powerSums5USize` and `powerSums6UInt64` in `Tests/ForAllNotation.lean`, `for_all_fast` with
  5 and 6 mutable variables (the `MProd5`/`MProd6` loops), with `#guard`s.

### s6: one elaborator for `for_all` and `for_all_fast` (M10)

`Meta/ForAll/Notation.lean` (286 → 205 lines): one pattern expansion `expandForAllPattern` (a hole or
a non-identifier pattern becomes a fresh identifier plus a `match`) used by the two `@[macro]`s, one
control-info function `forAllControlInfo (keyword)` used by the two handlers, and one
`elabDoForAllCore (keyword) (target) …` holding the former body; `elabDoForAll` passes
`"for_all"`/`NumLean.Fold.fold`, `elabDoForAllFast` passes `"for_all_fast"`/`NumLean.ForAllIn'.forAllIn'`.
The two `syntax` declarations and their kinds are unchanged, error messages name the keyword, and
the docstrings of the syntaxes say the backend (`for_all` → `Fold.fold`, lawful through `LawfulFold`;
`for_all_fast` → `ForAllIn'.forAllIn'`, arity loops for `MProd` states).

Deviation from the step text, which asked for four one-line control-info wrappers: the two
`@[builtin_doElem_control_info]` handlers are gone. A builtin handler must be a non-`meta` `def`, a
`meta` function cannot be called from it and the other way round (checked: "`X` not marked `meta`"
in both directions), so sharing the body would need a separate module. The builtin variants only take
effect when the module is part of the Lean executable itself; for the imported `NumLean` module the
`@[doElem_control_info]` handlers are what the elaborator uses, so nothing changed (all guards and the
C are unchanged). The two remaining handlers are three-line wrappers of `forAllControlInfo`.

Tests (`Tests/ForAllNotation.lean`, added before the change and passing unchanged after it):
`#guard_msgs` checks of the elaborated term of a `for_all_fast` loop with one and with two mutable
variables (`ForAllIn'.forAllIn' … ⟨sum, count⟩`), and the `break` and `return` errors of `for_all` and
`for_all_fast`. C of `Tests/ForAllNotation.lean` before and after: byte-identical (`cmp`).

### s7: `Data/Vector/RangeIterator.lean` deleted, `FoldProfile` kept (V8, V9, V30 iterator part)

Following the owner's answer to s1 (option A), `FoldProfile` and `HTuple.Range.foldRange` stay: the
docstring of `FoldProfile` now names them the fast HTuple loop for hot code (0.27 ms against 2.7 ms for
`ForInProfile` and 26 ms for `Fold` on the rank-3 benchmark; hand loop 0.27 ms); `Fold` and
`ForInProfile` stay canonical for proofs and generic code.

Removed names (all of `NumLean/Data/Vector/RangeIterator.lean`, with its imports in `Data/Vector.lean`
and `NumLean.lean`): `Vector.Range.cons`, `head_cons`, `tail_cons`, `Valid`, `instMembershipRcoVector`,
the `forInLeafStep` copy, `ForInRank`, `instForIn'RcoVector`, `forInRange`, `card`, `linearIndex`,
`Enum`, `Enum.Valid`, `instMembershipEnum`, `instForIn'Enum`, `forInEnum`, `instHasEnumRcoVector`.
`Tests/VectorRangeIterators.lean` keeps the four Vector order examples and checks the rank-3
`HTuple Nat` range and its `.enum` (8 iterations each) instead. `FloatArrayTensorBenchmark` lost the
Vector rows and `vector_tail_head3`, `vector_tail_tail_head3`, `vector3_bounds`,
`inner3VectorRange*`, `inner3VectorEnumRange*` (also the `Buf` variants).

V30: the iterator binders of `HTuple/RangeIterator.lean` are one `variable` block shared by
`forInLeafStep`, `forInRange`, `foldRange` and `instForIn'RcoHTuple` (statements unchanged; the class
methods keep their own binders).

### s8: Fold lemma cleanups (I15, I19 Fold/List items)

Renamed: `List.foldl_eq_of_perm_of_nodup_pairwise_commutes` →
`List.foldl_eq_of_perm_of_pairwise_commutes_distinct`, without the unused `(_hnodup : entries.Nodup)`;
its callers `LawfulFold.fold_eq_foldl_perm_of_pairwise_commutes` and `RangeEquiv.fold_eq_of_pairwise_commutes`
drop the argument. Deleted: `Fold.List.Perm.of_nodup_of_forall_mem_iff` (`RangeEquiv.ofSubtypeEquivAll`
uses `(List.perm_ext_iff_of_nodup _ _).2`), `List.subtype_ext_of_map_val_eq` (the two uses in `Fold/Fin.lean`
are `List.map_injective_iff.2 Subtype.val_injective`), private `map_finRange_add_eq_range'`
(`finViewNat.entries_eq` uses `List.range'_eq_map_range` and Batteries' `List.map_coe_finRange_eq_range`),
and the user-less `NumLean.List.foldl_append_singleton`, `foldl_append_singleton_nil`,
`flatten_map_singleton`.

### s9: copies inside the Fold files (I20 without `fold_ext`)

- New `NumLean/Mathlib/Data/List/Fold.lean` (root namespace `List`, in `NumLean.lean`, imported by
  `Fold/Lemmas.lean`, `Fold/Fin.lean`, `Fold/Embedding.lean`). Neither core nor Mathlib has the
  statement (core: `List.sum_eq_foldl`, Mathlib: `List.prod_eq_foldl`, both only for `init = 0`/`1`),
  so it holds `@[to_additive] List.foldl_mul_eq_mul_prod` (additive form `List.foldl_add_eq_add_sum`)
  and `List.foldl_guarded_eq_filterMap`
  (`xs.foldl (fun acc a => if h : p a then g (k a h) acc else acc) init =
  (xs.filterMap fun a => if h : p a then some (k a h) else none).foldl (fun acc b => g b acc) init`).
- Deleted: the private `Fold.List.foldl_add_eq_add_sum` of `Lemmas.lean` and of `Fin.lean`, the private
  `Fold.List.foldl_mul_eq_mul_prod`, the public `Fold.foldl_guarded_eq_filterMap` (`Lemmas.lean`, no
  user) and the private `RangeMonoEmbedding.foldl_guarded_eq_filterMap` (`Embedding.lean`;
  `fold_eq_guarded` instantiates the general lemma with `p b := e.guard b.1 b.2`,
  `k b h := e.invFun b.1 b.2 h`, `g a acc := f a.1 a.2 acc`).
- `FinRangeView.prod_entries_eq_fin_prod` and `fold_eq_fin_prod` carry `@[to_additive]`; the
  hand-written `sum_entries_eq_fin_sum` and `fold_eq_fin_sum` are deleted and generated under the same
  names (`to_additive` translated both without help).
- Deleted `Fold.finViewZeroNat`, `Fold.fold_zeroNat_eq_fin_foldl` and `rcoNativeEntries_zero_nat_map_val`
  (no user left; `finViewNat` uses `rcoNativeEntries_nat_map_val`). `Tests/FoldFin.lean` uses
  `finViewNat 0 n`: `fromFin i = 0 + i`, so the examples that were `rfl` are now `simp [Fold.finViewNat]`
  (`size = n` stays `rfl`).

### s10: `fold_ext` derived from `fold_getElem_setElem_ext` (I20, `fold_ext` part)

`Fold.fold_ext` (`Interfaces/Fold/Lemmas.lean`) keeps its statement (so `fold_layout_ext` and its users
are untouched) and is now proved from `fold_getElem_setElem_ext` at `σ := Vector α n`, index type
`Fin n` (`imap' i hi := ⟨imap i hi, himap i hi⟩`, injective by `himap'`, `hvalid` is `Fin.isLt`),
followed by `Classical.choose = invFun` by injectivity. The proof is about 35 lines instead of about
100 (`Lemmas.lean`: 268 → 209 lines). The `Fin n` index needed a lawful instance: new generic
`instance [GetElem cont Nat elem dom] [SetElem cont Nat elem dom] [LawfulSetElem cont Nat] :
LawfulSetElem cont (Fin n)` in `Interfaces/SetElem.lean`, next to the `SetElem cont (Fin n)` instance
(the `valid` predicates of core's `GetElem cont (Fin n)` and that instance agree, so the two laws are
the `Nat` laws at `i.1`, `j.1`).

### s11: `FinRangeView` stores an `Equiv` (I30)

`Fold.FinRangeView xs` (`Interfaces/Fold/Fin.lean`) had the fields `size`, `fromFin`, `mem_fromFin`,
`toFin`, `toFin_fromFin`, `fromFin_toFin`, `entries_eq`; it now has `size : Nat`,
`equiv : {a // a ∈ xs} ≃ Fin size` and `entries_eq : entries xs = (List.finRange size).map equiv.symm`.
`fromFin i := (view.equiv.symm i).1`, `mem_fromFin`, `toFin a h := view.equiv ⟨a, h⟩` are definitions
and theorems of the namespace, `toFin_fromFin` and `fromFin_toFin` are `@[simp]` theorems. Removed:
`FinRangeView.rangeIsoFin` (it is `view.equiv`; no user). `ofEntries` and `finViewNat` are ported
(`finViewNat`'s `equiv` has `invFun i := ⟨lo + i, _⟩`, so `(finViewNat lo hi).size = hi - lo` and
`.fromFin i = lo + i` still hold by `rfl`); `finViewInt`, `finViewRcoProd` and `finViewZeroHTuple`
are `ofEntries` and needed no change, nor did the theorem statements. `Tests/FoldFin.lean`: the
examples that unfolded `finViewNat 0 n` with `simp [Fold.finViewNat]` also unfold `fromFin`
(`simp [Fold.finViewNat, Fold.FinRangeView.fromFin]`, one `rfl` for the `Equiv` coercion).

### s12: RangeIso/Embedding binders (I34)

`RangeEquiv`, `RangeIso`, `RangeEmbedding` and `RangeMonoEmbedding` take only `[FoldEntries]` instance
binders; `[Fold]`/`[LawfulFold]` remain only on `RangeEquiv.ofSubtypeEquivAll`,
`RangeEquiv.fold_eq_of_pairwise_commutes`, `RangeIso.fold_eq` and `RangeMonoEmbedding.fold_eq_guarded`.
The 6-line binder header is a `variable` block in `RangeIso.lean` and `Embedding.lean` (the result type of
the two fold theorems is renamed `γ` → `δ`, since `γ` is the third range's element type). Two facts about
`variable`: an instance-implicit variable is only included when its outParams are mentioned, so
`RangeEmbedding` (whose fields never mention `entries`) takes its two `FoldEntries` binders explicitly and
the later declarations `include` them (`omit iσ in` for `refl`); and because `RangeEquiv` no longer carries
`Fold`, the universe of `Fold` in `ofSubtypeEquivAll` is not determined by its type, so
`zeroRangeRangeEquivFin` (`Data/FinHTuple/Fold.lean`) passes it explicitly (`.{0, 0, 0, 0, 0, 0}`).

### s13: restated and duplicated Fold lemmas (V19)

- Deleted: `fold_htuple_outer_inner_eq_prod` (`Data/HTuple/Fold.lean`, the `.symm` of the `rfl` lemma
  `fold_htuple_prod_eq_outer_inner`), `fold_rco_outer_inner_eq_prod` (`Data/Prod/Fold.lean`, unused,
  with its stray `--`), `tensorScatterAdd_eq_orderedFold` and `tensorScatterContributionSum_eq_finsetSum`
  (`Data/Vector/TensorScatter.lean`, unused `rfl` restatements).
- `Fold.mem_prodEntries` and `Fold.prodEntries_nodup` are public and take the factors' facts as
  hypotheses (`∀ a, a ∈ entries xs`, `(entries xs).Nodup`) instead of `LawfulFold` instances; the Prod
  `LawfulFold` instance passes `LawfulFold.mem_entries` / `entries_nodup`.
- HTuple: new `htupleProdEquiv` (the pairing `{(i₀, i₁) // …} ≃ {.prod i₀ i₁ // …}` that was inlined in
  `htupleProdRangeIso`) and `foldHTupleEntries_prod`: the entries of a product HTuple range are
  `(Fold.prodEntries r₀ r₁).map (htupleProdEquiv …)` (the 15-line script, now once, from
  `entries_htuple_prod`, which lost its unused `Fold`/`LawfulFold` binders). The prod cases of
  `mem_foldHTupleEntries` and `foldHTupleEntries_nodup` are 5 and 3 lines from `Fold.mem_prodEntries` /
  `Fold.prodEntries_nodup` with the induction hypotheses on the factors' `foldHTupleEntries`.
  `htupleProdRangeIso` is `Fold.RangeIso.ofSubtypeEquiv (htupleProdEquiv …) (foldHTupleEntries_prod …)`
  (that constructor is V19's `RangeIso.mk'`, no new one), now with only the `FoldEntries` binder.
  `HTuple/Fold.lean`: 317 → 263 lines.

### s14: `variable` sections in the Prod and HTuple fold files (V30)

`Data/Prod/Fold.lean`: `variable {α β} [Membership …]` for the file (also on `instMembershipRcoProd`),
then `[FoldEntries …]` from `prodEntries`, `[Fold …]` from `instFoldRcoProd`, `[LawfulFold …]` from
`instLawfulFoldRcoProd`, so each declaration gets the binders it had, except that
`fold_rco_prod_eq_outer_inner` (a `rfl` proof) no longer carries the unused `LawfulFold` binders.

`Data/HTuple/Fold.lean`: `variable {α} [LE α] [LT α]`, then `[FoldEntries]`, `[Fold]`, `[LawfulFold]` in
sections; declarations were reordered so that every section holds the declarations that need exactly
those binders (`htupleProdEquiv`, then the `FoldEntries` ones, then the `Fold` ones, then the
`LawfulFold` ones). Signature change: **no declaration in this file takes `[DecidableLT α]` any more**
(none used it; the HTuple membership and `Std.Rco` instances do not need it), and
`fold_htuple_prod_eq_outer_inner` also lost its unused `LawfulFold` binder. Users that have
`DecidableLT` in scope still elaborate (`lake build NumLeanAll Tests` passes).

`Data/HTuple/ForAllIn.lean`: `variable {α β} [LE α] [LT α] [DecidableLT α]` after the two classes (their
parameters stay explicit); the six instances keep their binders.

### s15: order wrappers without copy-paste (I18)

`Interfaces/Order.lean` (368 → 206 lines):

- The three copies of `linearOrderOf`/`ltOf`/`leOf` are one generic `@[reducible]` set
  `linearOrderOfVal`, `ltOfVal`, `leOfVal` (parameterised by the wrapper type constructor and its
  `val`, with injectivity for the linear order); `LexOrder.linearOrderOf` etc. are one-liners on them,
  still `@[reducible]` with `x ≤ y` unfolding to `x.val ≤ y.val`. The three structures got `@[ext]`
  (new `LexOrder.ext`, `ext_iff`, …) for the injectivity argument.
- The 13 scalar types × 12 instance lines are two local macros, `wrapper_linear_orders Nat Int` and
  `wrapper_orders UInt8 UInt16 UInt32 UInt64 USize Int8 Int16 Int32 Int64 Float Float32`, emitting the
  same instance syntax as before (`set_option hygiene false`, so the auto-generated instance names
  are unchanged). No global `[LT α] : LT (LexOrder α)` instance.
- Deleted the unused `NumLean.List.lexLT`, `lexLE`, `colexLT`, `colexLE`, `elementwiseLT`,
  `elementwiseLE` (grep: no user; the `<ˡ`, `≤ˡ`, … notations use `NumLean.lexLT` etc., which stay).
- Instance resolution unchanged: the sorted list of all `NumLean.inst*` constants with their types in
  `Interfaces.Order` is identical before and after (160 instances; only `linearOrderOf._proof_*` and the new
  `ext` lemmas differ). `Tests/TupleOrderNotation.lean` gets five instance checks for generated scalar
  instances (`DecidableLT (ColexOrder UInt16)`, `LinearOrder (LexOrder Int)`, …) and four evaluation
  examples; the HTuple order tests and `Tests/VectorRangeIterators.lean` pass unchanged. The goal's
  "about 250 lines shorter" came out as 162: the generic block and the two macros take about 50 lines.

### s16: one tuple-index helper (I23)

`Interfaces/SetElem.lean`: the `items` loop over `tupleIndexStxToTerm` + `mkTuple` was in the four index
macros (`xs[i, j, …]`, `]?`, `]!`, `]'h`) and in the grouped-index case of `tupleIndexStxToTerm`; it is now
`private meta def tupleIndexTerm (i) (is)`, mutually recursive with `tupleIndexStxToTerm`, used by all
five. Syntax, priorities and expansions unchanged.

## Phase 4: Scalars: generic logic, names, layout
Workflow-step-build: changed

- Owner decisions 4 and 5: S4 (+S30), S5, S7, S8, S9, S14, T18, T19; S25 (`Float64` everywhere).
- S1 (+ M7's `cellIndex_eq_clamp_floor`), S17, S18 (+ the `Impl/` layer-word folders, also
  `Data/ArrayType/Impl/`), S20, S21, S22, S23, S24 (Mathlib's `npowBinRec`/`zpowRec`, closes the
  `log(n)` TODOs), S26 (`*_exact` → `toReal_*`, with the `LawfulRoundingROps` field names), S27, S28,
  S29, S31.
- Benchmarks: `Floor`, `Fma`, `DoubleDouble`, `Complex64Gemv`, `TensorOps` (the real action).
- Gate: full build, tests, `fmaCodeCheck.py`/`doubleDoubleLoopCheck.py` still pass, `#guard_axioms`.

## Phase 5: Tensor, ArrayType, Buffer, ByteRepr
Workflow-step-build: changed

- Readability: T3 (certificates as structures), T27 (`Buffer.getNat!`-style name), T22, T33 (Bucket,
  Lookup, Ragged; one step per file group), T4, T5, T8, T9, T28, T29.
- Duplicates: T10 (`writeBlock` → `copyRange`), T11, T12 (defaults: Tensor primary), T13, T14, T15
  (one norm/inner formula per fact; merge `AdjointSpace.lean`/`LawfulRNorm.lean` into `Lawful.lean`),
  T16 + T17 (one `Nat` block-arithmetic file and one `USize` file in `NumLean/Mathlib/`, cross-slice:
  `blockComponent_lt`, `ArrayType.div_lt_of_lt_mul'`, the `toNat_add_one_of_lt` copies), T20, T21.
- Layout, names, style: T7 together with M23 (`foldl_max_spec`: `let m`, one place), T25, T26, T30,
  T32, T34, T35; the known leftover `sum_fromFin`/`card_index` → public `IndexType` lemmas used by
  `MatrixRounding.lean` and `Equiv.lean`. T6-lite only per decision 6.
- Benchmarks: `Bucket`, `TensorOps`, `CopySlice`, `Buffer`, `Complex64Gemv`.
- Gate: full build, tests, benchmarks.

## Phase 6: Interfaces, Vector, HTuple, FinHTuple, Prod: statements and vocabulary
Workflow-step-build: changed

- Statements: I13 + V5 (one sum form over the index type, `∑ i : FinHTuple shape, xs[xmap i]`; the
  `Fin numel` twins go private or away, also in the 18 rounding law fields), V6 (no `by …` bound
  proofs inside statements), I12, I14, V7.
- Duplicates and vocabulary: V10 (pointwise algebra by transfer along `get`; codegen unchanged), V13,
  V14, V16, V17, V18, V4, V25 (`inner_eq_sum`), V26, I31, I32, I19 (remaining Mathlib/core
  duplicates).
- Layout and naming: I28, V23, I33, V27, V28 (`HTuple.inner` → a conventional name), V29, the rest of
  V30, I35 (low priority).
- Gate: full build, tests, `TensorOps`/`ShortRow` benchmarks (V10, V13 touch ops).

## Phase 7: Mathlib layer, algorithms, leftovers, docs
Workflow-step-build: changed

- M5 (both inner-product instances side by side in NumLean-owned files; no layer inversion), M6 + M26
  (`NumLean/Algorithms/`, `Tensor` namespace), M7, M13 (`sumLeaves` → `eval`), M14, M15, M18, M19,
  M27, M29.
- LogSumExp/LinearInterp statements: M21, M22, M24 (`Real.logSumExp`, `Real.softmax` reference
  functions), M25.
- Known leftovers: raw `loopUnderflow` spellings (`Tensor/Algebra/Rounding.lean:55`,
  `RCOpsLoop.lean:124-133`, `dotLoop`), `LinearInterp.lean:139` (`le_gamma`), let-named `S`/`T` in
  `Kernels.lean:95` and `Loop.lean:131`, `Nat.log2_bounds` (use `Nat.log2_eq_iff`), `sg` →
  `SignType.sign`.
- Docs: `NumLean/Interfaces/README.md` and module docstrings reflect the new layout; this note gets
  the **removed/renamed-names table** (old → new, per phase; Phase 1's table is already in "Phase 1:
  removed and moved names", continue it per phase and merge) and a **downstream section**: for each of
  SciLeanFMM, SciLeanFEM, SciLean, SciLeanAMR, SciLeanPPL, LeanSpecialFunctions, NumLeanOpenCL the
  occurrences of removed/renamed names (grep), with the replacement. Do not edit those repos.
- Open from Phase 2 (see `## Phase 2 decisions`): fix the `LE ℝ` comment in
  `Tests/VectorSpaceDiamonds.lean`, re-wrap the >100-column lines (`LawfulFieldOps` header,
  `Interfaces/Algebra/README.md`), and optionally run `#check @HasAdjoint` and a `Float`
  `HasFlatRepr.LawfulAdd*Ops` resolution example.
- Open from Phase 1, for the PR description: the owner runs `git rm ProbeRowMajor.lean` and deletes the
  78 gitignored editor backups in the owner's checkout; `FloatArrayTensorBenchmark`/`ForAllBenchmark`
  still do not build unless a phase fixed them; Phase 1 did not build `Benchmarks/`, so the final
  benchmark run also checks that every other benchmark compiles.
- Gate: full build, all tests, all benchmarks of the list (final table: before C4 vs after), 0 new
  `sorry`/axioms, every finding ID accounted for in this note (done / rejected with reason / moved to a
  named follow-up).
