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
   shows they win, in which case record the numbers and ask before keeping them. Settled (owner,
   2026-10-25, after the Phase 3 s1 numbers): **`FoldProfile` (`HTuple.Range.foldRange`) is kept** as the
   fast HTuple loop (0.27 ms against 2.7 ms `ForInProfile` and 26 ms `Fold`; hand loop 0.27 ms) and is
   the way to loop over an HTuple range in hot code; `Fold` and `ForInProfile` stay canonical for proofs
   and generic code. `Data/Vector/RangeIterator.lean` and its tests are deleted (ten times slower than
   the HTuple iterators).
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

- T12: `Tensor` matmul is primary; `View` versions are proved equal once in exact arithmetic
  (`ViewMatMul.lean`); no float equation (owner decision (A), 2026-10-28, Phase 5 `### s25`).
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
   No file under `NumLean/Mathlib/` imports a NumLean module outside `NumLean.Mathlib` (Phase 7 `### s1`; the
   two `Inner` instances are in `Mathlib/Analysis/InnerProductSpace/ProdPi.lean`).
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
of the benchmarks. Phase 3 before/after numbers (`Blas1FixedCost`, `ShortRow`, `TensorOps`, `ForAll`)
are in `## Phase 3 decisions` (s1, s17); the machine's run-to-run noise there (10-30 % on `TensorOps` and
`ForAll` between 4-round runs, ratios inside one run 1-6 %) is the reference for "above noise".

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
- I26 / V22 Prod part: all bridge round-trip and defeq `example`s moved verbatim out of the library into the new `Tests/BridgeRoundTrip.lean` (one section per source file, imported by `Tests.lean`): `Interfaces/Algebra/{Group,Ring,Field,NormedGroup,NormedRing,NormedField,NormedAlgebra,RCLike}/Lawful.lean`, `Interfaces/Module/Lawful.lean` (moved to `Interfaces/Algebra/Module.lean` in review round 1), `Interfaces/ToReal.lean` and the Prod diamonds of `Data/Prod/Algebra/{Group,Ring}.lean`. The sections of the files that sat in `namespace Bridge` open `NumLean.Bridge`, the others do not, as in the sources. One duplicate of `Tests/RNormBridge.lean` was dropped (`rclikeOfRCOps ℝ = inferInstance`). The two instance checks of `ComplexModel.lean` (`K^[m, n]`, `Axpy K (K^[n])`) moved to `Tests/ComplexModel.lean` (section `Instances`). All moved examples build unchanged in the test context.
- S16 / V22 HTuple part: `example`s moved unchanged from library files into tests: `Data/Scalars/Integers.lean` (4) and `Data/Scalars/UInt8/Algebra.lean` (`SemiringOps UInt8`) to `Tests/IntegerTensors.lean`; `Data/Scalars/Real/RealModel.lean` (4 normed/inner-product instance checks on `Tensor ℝ (Fin 3)`/`Tensor ℂ (Fin 3)`) to `Tests/TensorNormedInstances.lean`; `Data/Scalars/Complex32/RealAction.lean` (2) and `Complex32/Algebra.lean` (`RCOps Float32 Complex32`) to `Tests/Complex32Tensor.lean`; `Data/Scalars/Complex64/TensorAlgebra.lean` (2 instance-selection checks) to `Tests/Complex64TensorAlgebraEval.lean`; `Data/Scalars/FastLiterals.lean` (4 diamond checks) to `Tests/FastLiterals.lean`; `Data/HTuple/Algebra.lean` (the `SMul Int` and `npow` regression examples, their doc comments now plain comments) to `Tests/VectorSpaceDiamonds.lean`. Removed module: `NumLean/Data/Scalars/UInt8/Algebra.lean` (its only content was the moved example), with its lines in `Data/Scalars/UInt8.lean` and `NumLean.lean`. All moved examples build in their test files unchanged (no instance selection changed).
- S10 Bits files: `NumLean/Data/Scalars/IEEE/Bits.lean`, `Float64/Bits.lean` and `Float32/Bits.lean` (with their lines in `NumLean.lean`, `Float64.lean`, `Float32.lean`, `IEEE.lean`). Removed names: `Float.toBits_injective` and `Float32.toBits_injective` (replaced by Batteries' `Float.toBits_inj`/`Float32.toBits_inj`), `Float.Model.ofBits_toBits` and `Float32.Model.ofBits_toBits` (no NumLean user; Batteries has `Float.ofBits_toBits`/`Float32.ofBits_toBits`). `Float.Model.UnpackedFloat.toNat_one_append` moved to `IEEE/Pack.lean`, which now imports `Init.Data.Float.Model.Float` and `Batteries.Data.Float.Lemmas` itself; `IEEE/OfBits.lean` imports `IEEE.Pack` and `ByteRepr/Lemmas.lean` imports `Batteries.Data.Float.Lemmas` instead of the Bits files. `Tests/BatteriesCompat.lean` states injectivity with `Float.toBits_inj` and drops the `Float.Model.ofBits_toBits` example; `Tests/Audit.lean` checks `toNat_one_append` instead of `Float.toBits_injective`. `Interfaces/README.md` is updated.
- Scalar folder layout (S19). Deleted `Data/Scalars/UInt8.lean`, `UInt8/Basic.lean`, `UInt8/HasFlatRepr.lean` (their `NatCast`/`OfNat`/`SemiringOps UInt8` instances and `HasDefaultFlatRepr UInt8 (Buffer UInt8)` are now at the top of `Data/Scalars/Integers.lean`, unchanged) and `Float32/Basic.lean` (it only re-exported `FastLiterals`; `Float32/{Algebra,Floor,Fma,HasFlatRepr}` import `Scalars.FastLiterals`). New `Real/HasFlatRepr.lean` holds `HasDefaultFlatRepr ℝ (Array ℝ)` (was in the umbrella `Real.lean`) and `instHasDefaultFlatReprComplex : HasDefaultFlatRepr ℂ (Array ℂ)` (was in `Real/ComplexModel.lean`).
- Umbrellas are complete: every `X/*.lean` (recursively) is imported by `X.lean` for `Float64`, `Float32`, `Complex32`, `Complex64` (with `NativeKernels`, `TensorAlgebra`, `Impl/TensorAlgebra`), `Real`, `IEEE` (with `OfBits`) and `DoubleDouble`; `Data/Scalars.lean` imports the seven scalar umbrellas plus `Integers`, `FastLiterals`, `FmaNative`. To avoid cycles, `Real/ComplexModel`, `Real/RealModel` and `Data/Tensor/Algebra/Equiv` import `Real/Algebra` and `Real/HasFlatRepr` instead of the `Real` umbrella, and `Float64/Rounding`, `Float32/Rounding` import `IEEE.Binary` instead of the `IEEE` umbrella (`IEEE/OfBits` imports them). No module under `Data/Scalars` or `Data/Tensor` imports the `Real` or `IEEE` umbrella. No test needed narrower imports; `NumLean.lean` lists `Real.HasFlatRepr` and no longer lists the deleted modules.
- S15 / T24 / `Rounding.lean:23` docstrings and comments (no declaration changed): the `Complex*/RealAction.lean` docs now say the real action has no rounding law yet and point to `Complex*/Rounding.lean` (`LawfulRoundingRCOps`) and `Complex*/TensorRounding.lean` (`LawfulRoundingComplexTensorRingOps`), as do the `Complex*/Basic.lean` docs of the `OfScientific` instances; history words removed from `Real/ComplexModel.lean` ('hierarchy cleanup A7') and `IEEE/OfBits.lean` (LeanSpecialFunctions); the `rnorm_error_le` bullet of `Tensor/Algebra/Rounding.lean` cites the class law `ROps.re_eq` instead of 're a = a'; `Tensor/View.lean` lost the todo, the commented notation sketches and the 'maybe call this copy' comment; typos fixed in `Tensor/View.lean` and `Tensor/Algebra/Ops.lean`.
- I24 / I27 docs and empty files: the `IndexType` docstring now describes `toFin`/`fromFin` and the unconditional inverse laws. Removed module: `NumLean/Interfaces/Module/Basic.lean` (only a comment; its explanation, no `ModuleOps` because the operation is `SMul K X`, is now the module docstring of `Interfaces/Module.lean` (moved to `Interfaces/Algebra/Module.lean` in review round 1); `Module/Lawful.lean` imports `Mathlib.Algebra.Module.Basic` itself). `Interfaces/Algebra/RNorm.lean` lost the `export` that repeated `Interfaces/Algebra.lean` and the `Field` import that existed only for it, and `class RNorm` has a docstring; `NormedGroup/Basic.lean`, which got the exported names through it, imports `NumLean.Interfaces.Algebra` instead. `VMul` carries the matrix-multiplication docstring (the `*ᵥ` notation is unchanged); typos fixed. The empty heading `### The specification storage` of `ArrayType.lean` is gone.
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
| `hhihi` and the `RealModel.lean` examples; bridge round-trip and defeq examples of `Interfaces/Algebra/*/Lawful.lean`, `Interfaces/Algebra/Module.lean` (was `Interfaces/Module/Lawful.lean`), `ToReal.lean`, `Data/Prod/Algebra/{Group,Ring}.lean`; scalar and `HTuple` examples | deleted / moved to `Tests/RealModel.lean`, `Tests/BridgeRoundTrip.lean`, `Tests/ComplexModel.lean`, `Tests/IntegerTensors.lean`, `Tests/TensorNormedInstances.lean`, `Tests/Complex32Tensor.lean`, `Tests/Complex64TensorAlgebraEval.lean`, `Tests/FastLiterals.lean`, `Tests/VectorSpaceDiamonds.lean` |
| `NumLean.Data.Scalars.{IEEE,Float64,Float32}.Bits` (`Float.toBits_injective`, `Float32.toBits_injective`, `Float.Model.ofBits_toBits`, `Float32.Model.ofBits_toBits`) | deleted (Batteries: `Float.toBits_inj`, `Float32.toBits_inj`, `Float.ofBits_toBits`, `Float32.ofBits_toBits`); `toNat_one_append` → `IEEE/Pack.lean` |
| `NumLean.Data.Scalars.UInt8{,.Algebra,.Basic,.HasFlatRepr}`, `Float32.Basic` | deleted; the `UInt8` instances are in `Data/Scalars/Integers.lean`; new `Data/Scalars/Real/HasFlatRepr.lean` |
| `NumLean.Interfaces.Module.Basic` | deleted (docstring now in `Interfaces/Algebra/Module.lean`) |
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

## Phase 3: Loops and iteration [done]
Workflow-step-build: changed

Status: all items are done (2026-10-25) and the gate review passed; see `## Phase 3 decisions`.
Open items for later phases are the last bullet of that section.

- Owner decision 2: M9, M11, M12, M10, M28, M4 (fast path kept), I16, I17 (`USize` gets its lawful
  instance from the generic proof), V8 (only `FoldProfile` and `Data/Vector/RangeIterator.lean` were
  left: `RcoNat`, `ForAllSimple`, `RangeIteratorSpec` and `HTuple.Range.toList` went in Phase 1; the
  Nat loop backend is `RcoNative` alone, so M11/I17 generalise from it; the benchmark decided for
  keeping `FoldProfile`, s1), V9.
- Fold-file duplicates and style: I15, I18, I19 (the Fold/List items), I20, I23, I30, I34, V19, the
  Fold/Prod/HTuple-iterator parts of V30.
- Benchmarks: `Blas1FixedCost`, `ShortRow`, `ForAll`, `TensorOps` before/after; `for_all_fast` and
  `for_all` on the same loop must compile to the same code as before (check the C/IR of one loop each).
- Gate: full build, tests (`Tests/ForAllNotation.lean`, `Tests/VectorRangeIterators.lean` or its
  replacement), benchmark table in this note.

## Phase 3 decisions [done]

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

### s17: Phase 3 close-out

#### Benchmarks after (old = baseline `c006dea`, new = this worktree)

**Method.** The baseline `c006dea` (library `9b3ef14`) was extracted with `git archive c006dea | tar -x` into
`/tmp/s17/base` (outside the repository), `.lake/packages` symlinked to the shared `packages`, a copy of this
worktree's `.lake/build` so that only the changed modules recompiled (`lake build --no-build Mathlib` said
"up-to-date"; Mathlib was not rebuilt). `blas1FixedCostBenchmark`, `shortRowBenchmark`, `forAllBenchmark` and
`tensorOpsBenchmark` were built there and here; `libNumLeanNative.so` of both trees is byte-identical
(`sha256sum`). 4 rounds; in each round every benchmark is run old and new back to back, the pair order
alternates per round (odd rounds old first, even rounds new first), pinned with `taskset -c 11`, each run
started after a gate (CPUs 10 and 11 together at least 90 % idle over 3 s: observed 90.1-100 %, and 1-minute
load below 10 (below 6 in Phase 1, but the machine did not reach it for several minutes: observed 3.0-9.6,
mostly 3-6)). `/usr/bin/time` wall/user/sys per run are in the first column group below. The laptop's
P-core clock drifts between runs (the same binary needs 51 to 94 s for `forAllBenchmark`), so the pairs are
the evidence, not the absolute values. Wall time per run in s (rounds 1-4, old / new): blas1FixedCost
9.77/10.88, 10.04/10.20, 10.43/9.36, 10.45/10.50; shortRow 1.10/1.48, 2.05/1.67, 1.32/1.26, 1.28/1.32;
tensorOps 12.24/12.19, 14.77/17.17, 11.44/11.36, 11.71/13.11; forAll 51.7/56.6, 74.2/61.4, 53.6/93.7,
60.4/69.3 (user ≈ wall, except one `forAllBenchmark` run: 93.7 s wall, 89.4 s user).

Cells: `median / minimum` over the 4 runs of the printed value; paired = per-round new/old (below 1: new is
faster), median over the rounds with (min-max). `ref` is the benchmark's hand-written loop of the same run,
the same code in both trees, so its paired ratio measures the noise of the pairing itself.

##### Blas1FixedCost (ns per call, best trial)

| row | op ns old med / min | op ns new med / min | op ns paired new/old med (min-max) | ref ns old med / min | ref ns new med / min | ref ns paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| 2 x + y | 4.3 / 3.6 | 4.35 / 3.5 | 0.996 (0.96-1.06) | 2.5 / 2.1 | 2.65 / 2.1 | 1.034 (0.97-1.10) |
| 2 a • x | 3.7 / 3.1 | 3.8 / 3.1 | 1.028 (1.00-1.06) | 2.7 / 2.2 | 2.8 / 2.2 | 1.030 (1.00-1.04) |
| 2 Axpy.axpy a x y | 4.1 / 3.4 | 4.15 / 3.3 | 0.985 (0.91-1.03) | 2.6 / 2.2 | 2.7 / 2.1 | 0.994 (0.91-1.05) |
| 2 inner Float x y | 5 / 4.3 | 5.1 / 4.2 | 0.992 (0.98-1.05) | 4.1 / 3.3 | 4.1 / 3.4 | 1.021 (0.97-1.06) |
| 16 x + y | 13.65 / 11.4 | 13.35 / 11.9 | 1.035 (0.92-1.08) | 13.35 / 11.1 | 12.8 / 11.1 | 1.005 (0.90-1.08) |
| 16 a • x | 13.2 / 11 | 12.85 / 11.5 | 1.031 (0.94-1.05) | 8.95 / 7.4 | 8.6 / 7.7 | 0.980 (0.92-1.07) |
| 16 Axpy.axpy a x y | 15.4 / 12.6 | 15.1 / 13.4 | 1.040 (0.94-1.06) | 13.45 / 11.2 | 12.85 / 11.5 | 1.018 (0.92-1.04) |
| 16 inner Float x y | 10.45 / 8.4 | 10.05 / 8.9 | 1.016 (0.95-1.07) | 7.1 / 5.2 | 6.45 / 5.5 | 0.986 (0.85-1.08) |
| 4096 x + y | 2662 / 2186 | 2590 / 2276 | 1.009 (0.96-1.06) | 2713 / 2168 | 2569 / 2236 | 0.994 (0.92-1.07) |
| 4096 a • x | 2021 / 1651 | 1900 / 1720 | 1.018 (0.88-1.07) | 2069 / 1661 | 1951 / 1745 | 0.999 (0.87-1.09) |
| 4096 Axpy.axpy a x y | 2650 / 2185 | 2514 / 2271 | 0.938 (0.88-1.08) | 2633 / 2187 | 2503 / 2282 | 0.956 (0.90-1.07) |
| 4096 inner Float x y | 2349 / 1910 | 2133 / 2017 | 0.990 (0.81-1.06) | 2324 / 1897 | 2129 / 2006 | 1.003 (0.81-1.06) |
| 1000000 x + y | 6.755e+05 / 5.649e+05 | 6.461e+05 / 5.762e+05 | 1.002 (0.91-1.02) | 6.636e+05 / 5.601e+05 | 6.448e+05 / 5.82e+05 | 1.013 (0.94-1.04) |
| 1000000 a • x | 4.775e+05 / 4.438e+05 | 4.66e+05 / 4.208e+05 | 0.967 (0.78-1.06) | 4.885e+05 / 4.369e+05 | 4.687e+05 / 4.197e+05 | 0.977 (0.76-1.02) |
| 1000000 Axpy.axpy a x y | 6.504e+05 / 5.927e+05 | 6.839e+05 / 5.918e+05 | 1.012 (0.93-1.15) | 6.56e+05 / 5.91e+05 | 6.885e+05 / 5.889e+05 | 0.991 (0.92-1.17) |
| 1000000 inner Float x y | 6.047e+05 / 4.921e+05 | 5.992e+05 / 5.405e+05 | 1.014 (0.78-1.30) | 6.044e+05 / 4.939e+05 | 6.087e+05 / 5.303e+05 | 1.004 (0.80-1.33) |
| Float^[2] x + y | 3.65 / 3 | 3.45 / 2.9 | 0.953 (0.83-1.17) | 2.55 / 2 | 2.5 / 2.1 | 0.977 (0.83-1.25) |
| Float^[2] a • x | 2.8 / 2.4 | 2.75 / 2.5 | 1.036 (0.82-1.13) | 2.75 / 2.3 | 2.55 / 2.3 | 1.000 (0.79-1.04) |
| Float^[2] Axpy.axpy a x y | 3.35 / 2.9 | 3.15 / 2.9 | 1.000 (0.89-1.00) | 2.4 / 2 | 2.25 / 2 | 1.000 (0.86-1.05) |
| Float^[2] inner Float x y | 5.5 / 4.4 | 4.8 / 4.4 | 0.947 (0.77-1.02) | 2.85 / 2.1 | 2.45 / 2.2 | 0.943 (0.77-1.05) |
| Float^[2] lbfgsDirection m=5 | 203.6 / 168.5 | 186.9 / 173.6 | 1.015 (0.83-1.03) | 162.1 / 136.4 | 151.8 / 139.9 | 1.018 (0.84-1.05) |
| Float^[2] lbfgsDirection m=10 | 362.4 / 302.3 | 343.4 / 310.5 | 0.990 (0.90-1.04) | 323.5 / 263.9 | 310.5 / 274.8 | 1.004 (0.92-1.05) |

##### ShortRow (ns per cell, best of 16 trials)

| row | ns/cell old med / min | ns/cell new med / min | ns/cell paired new/old med (min-max) | ref ns/cell old med / min | ref ns/cell new med / min | ref ns/cell paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| (a) for_all_fast USize, 1 acc 8 | 0.53 / 0.43 | 0.49 / 0.43 | 0.929 (0.75-1.02) | 0.53 / 0.43 | 0.49 / 0.43 | 0.929 (0.74-1.02) |
| (c) for_all USize, 1 acc 8 | 0.545 / 0.43 | 0.48 / 0.44 | 0.894 (0.75-1.02) | 0.545 / 0.43 | 0.475 / 0.43 | 0.883 (0.74-1.00) |
| (e) for_all_fast UInt64, 1 acc 8 | 0.75 / 0.59 | 0.69 / 0.64 | 0.936 (0.72-1.08) | 0.55 / 0.45 | 0.505 / 0.47 | 0.934 (0.72-1.04) |
| (b) for_all_fast USize, acc + ys 8 | 3.61 / 3.25 | 3.775 / 3.3 | 1.019 (0.80-1.07) | 1.67 / 1.52 | 1.83 / 1.57 | 1.031 (0.85-1.17) |
| (d) for_all USize, acc + ys 8 | 10.94 / 9.94 | 11.91 / 10.39 | 1.022 (0.77-1.20) | 1.68 / 1.48 | 1.87 / 1.52 | 1.016 (0.78-1.24) |
| (f) for_all_fast UInt64, acc + ys 8 | 3.875 / 3.48 | 4.29 / 3.78 | 1.049 (0.85-1.22) | 1.725 / 1.5 | 1.83 / 1.56 | 0.988 (0.82-1.21) |
| (a) for_all_fast USize, 1 acc 16 | 0.6 / 0.46 | 0.58 / 0.48 | 0.931 (0.75-1.19) | 0.6 / 0.46 | 0.58 / 0.48 | 0.931 (0.78-1.19) |
| (c) for_all USize, 1 acc 16 | 0.585 / 0.44 | 0.575 / 0.46 | 0.926 (0.74-1.27) | 0.585 / 0.44 | 0.57 / 0.46 | 0.919 (0.73-1.27) |
| (e) for_all_fast UInt64, 1 acc 16 | 0.69 / 0.52 | 0.63 / 0.54 | 0.889 (0.72-1.23) | 0.585 / 0.44 | 0.52 / 0.46 | 0.888 (0.71-1.18) |
| (b) for_all_fast USize, acc + ys 16 | 2.22 / 2 | 2.345 / 2.09 | 0.996 (0.73-1.19) | 1.385 / 1.18 | 1.39 / 1.24 | 0.969 (0.70-1.14) |
| (d) for_all USize, acc + ys 16 | 8.87 / 8.15 | 9.89 / 8.65 | 1.040 (0.84-1.23) | 1.32 / 1.18 | 1.44 / 1.22 | 0.995 (0.81-1.25) |
| (f) for_all_fast UInt64, acc + ys 16 | 2.315 / 2.12 | 2.61 / 2.22 | 1.040 (0.81-1.24) | 1.325 / 1.16 | 1.44 / 1.26 | 1.016 (0.77-1.26) |
| (a) for_all_fast USize, 1 acc 128 | 0.55 / 0.46 | 0.56 / 0.49 | 0.969 (0.78-1.21) | 0.55 / 0.46 | 0.56 / 0.49 | 0.969 (0.76-1.21) |
| (c) for_all USize, 1 acc 128 | 0.525 / 0.43 | 0.53 / 0.45 | 0.925 (0.74-1.30) | 0.535 / 0.43 | 0.53 / 0.45 | 0.912 (0.74-1.30) |
| (e) for_all_fast UInt64, 1 acc 128 | 0.535 / 0.44 | 0.54 / 0.46 | 0.918 (0.76-1.31) | 0.525 / 0.43 | 0.52 / 0.45 | 0.909 (0.76-1.30) |
| (b) for_all_fast USize, acc + ys 128 | 1.1 / 1 | 1.11 / 1 | 0.949 (0.75-1.14) | 0.975 / 0.86 | 0.955 / 0.92 | 0.969 (0.76-1.11) |
| (d) for_all USize, acc + ys 128 | 7.16 / 6.57 | 7.855 / 7.05 | 1.046 (0.77-1.19) | 1.02 / 0.94 | 1.115 / 0.98 | 1.030 (0.79-1.18) |
| (f) for_all_fast UInt64, acc + ys 128 | 1.145 / 1.03 | 1.23 / 1.07 | 1.019 (0.84-1.16) | 0.995 / 0.91 | 1.065 / 0.95 | 1.022 (0.83-1.15) |

##### TensorOps (µs per batch; 4 rounds)

| row | median us old med / min | median us new med / min | median us paired new/old med (min-max) | min us old med / min | min us new med / min | min us paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| Float Tensor.ofFn 4096 | 13.48 / 12.54 | 13.86 / 11.72 | 1.036 (0.93-1.14) | 13.26 / 12.38 | 13.15 / 11.48 | 0.997 (0.91-1.09) |
| Float sum x[i] 4096 | 5.876 / 5.199 | 5.333 / 4.976 | 0.984 (0.82-1.23) | 5.625 / 5.181 | 5.29 / 4.956 | 0.993 (0.86-1.27) |
| Float set x[i] := v 4096 | 6.304 / 5.825 | 6.066 / 5.616 | 1.021 (0.86-1.34) | 6.135 / 5.733 | 5.996 / 5.534 | 1.018 (0.88-1.34) |
| Float x + y 4096 | 2.771 / 2.459 | 2.662 / 2.251 | 0.993 (0.85-1.31) | 2.553 / 2.428 | 2.538 / 2.236 | 1.012 (0.89-1.25) |
| Float a • x 4096 | 2.046 / 1.867 | 2.05 / 1.713 | 1.017 (0.88-1.14) | 1.92 / 1.839 | 2.044 / 1.706 | 1.069 (0.91-1.23) |
| Float Axpy.axpy a x y 4096 | 2.582 / 2.514 | 2.771 / 2.289 | 0.956 (0.90-1.24) | 2.561 / 2.459 | 2.752 / 2.285 | 0.969 (0.90-1.26) |
| Float inner Float x y 4096 | 2.572 / 2.251 | 2.585 / 2.03 | 1.012 (0.85-1.11) | 2.3 / 2.2 | 2.548 / 2.017 | 0.941 (0.92-1.26) |
| Float32 sum x[i] 4096 | 6.362 / 5.53 | 6.392 / 5.225 | 0.944 (0.87-1.13) | 5.474 / 5.349 | 6.173 / 5.031 | 0.949 (0.92-1.34) |
| Float32 set x[i] := v 4096 | 5.937 / 5.827 | 6.066 / 5.67 | 1.039 (0.94-1.12) | 5.876 / 5.718 | 6.003 / 5.66 | 1.030 (0.95-1.07) |
| Complex64 sum x[i] 4096 | 5.098 / 5.018 | 5.308 / 5.158 | 1.056 (1.00-1.09) | 5.067 / 4.976 | 5.235 / 4.943 | 1.048 (0.97-1.08) |
| Complex64 set x[i] := v 4096 | 6.239 / 6.053 | 6.576 / 6.12 | 1.054 (1.01-1.23) | 6.194 / 6.025 | 6.456 / 6.096 | 1.043 (1.01-1.07) |
| Complex64 x + y 4096 | 4.497 / 4.41 | 5.071 / 4.58 | 1.128 (1.04-1.19) | 4.47 / 4.379 | 4.887 / 4.515 | 1.094 (1.03-1.14) |
| Complex64 c • x 4096 | 3.306 / 3.229 | 3.792 / 3.345 | 1.147 (1.04-1.25) | 3.277 / 3.214 | 3.744 / 3.281 | 1.121 (1.02-1.16) |
| Float Tensor.ofFn 1000000 | 3102 / 3032 | 3502 / 3035 | 1.108 (0.99-1.15) | 3073 / 3023 | 3461 / 2989 | 1.101 (0.98-1.15) |
| Float sum x[i] 1000000 | 1271 / 1245 | 1460 / 1395 | 1.110 (1.02-1.20) | 1250 / 1226 | 1425 / 1278 | 1.073 (1.02-1.18) |
| Float set x[i] := v 1000000 | 1463 / 1437 | 1690 / 1643 | 1.138 (0.99-1.18) | 1437 / 1420 | 1631 / 1575 | 1.098 (1.00-1.18) |
| Float x + y 1000000 | 621.7 / 610.4 | 685.6 / 678.1 | 1.115 (1.09-1.22) | 597.4 / 587.9 | 671.1 / 656.6 | 1.127 (1.11-1.20) |
| Float a • x 1000000 | 463.9 / 456.6 | 535.8 / 503.4 | 1.155 (1.10-1.22) | 458.2 / 445.8 | 519.4 / 497.4 | 1.139 (1.10-1.17) |
| Float Axpy.axpy a x y 1000000 | 623.9 / 611.9 | 705.6 / 668 | 1.138 (1.08-1.21) | 604.5 / 582.9 | 696.1 / 645.1 | 1.123 (1.10-1.16) |
| Float inner Float x y 1000000 | 515.7 / 512.7 | 665.3 / 537.7 | 1.290 (1.05-1.36) | 507.4 / 483.1 | 638.9 / 531.2 | 1.277 (1.04-1.35) |
| Float32 sum x[i] 1000000 | 1290 / 1287 | 1499 / 1348 | 1.162 (1.05-1.29) | 1282 / 1274 | 1440 / 1335 | 1.124 (1.05-1.21) |
| Float32 set x[i] := v 1000000 | 1408 / 1393 | 1654 / 1513 | 1.131 (1.08-1.24) | 1387 / 1375 | 1574 / 1489 | 1.106 (1.08-1.16) |
| Complex64 sum x[i] 1000000 | 1264 / 1240 | 1671 / 1424 | 1.246 (1.13-1.39) | 1244 / 1227 | 1477 / 1381 | 1.189 (1.11-1.27) |
| Complex64 set x[i] := v 1000000 | 1491 / 1473 | 1702 / 1646 | 1.122 (1.11-1.17) | 1457 / 1434 | 1669 / 1608 | 1.109 (1.11-1.20) |
| Complex64 x + y 1000000 | 1577 / 1512 | 1752 / 1674 | 1.138 (1.06-1.38) | 1535 / 1503 | 1728 / 1661 | 1.141 (1.08-1.26) |
| Complex64 c • x 1000000 | 903.9 / 890.3 | 1027 / 976.6 | 1.142 (1.09-1.51) | 867 / 862.4 | 987.1 / 942.8 | 1.144 (1.08-1.40) |
| Float matVecMul 256 | 29.44 / 29.14 | 35.38 / 34.52 | 1.205 (1.16-1.21) | 29.11 / 28.68 | 34.39 / 33.18 | 1.184 (1.12-1.20) |
| Float matMul 128 | 1295 / 1270 | 1473 / 1416 | 1.150 (1.09-1.22) | 1251 / 1233 | 1454 / 1375 | 1.162 (1.11-1.22) |

##### ForAll (ms per run, 1 000 000 cells)

| row | ms/run old med / min | ms/run new med / min | ms/run paired new/old med (min-max) |
|---|---|---|---|
| tail recursive 0...n Nat | 2.775 / 2.305 | 3.074 / 2.495 | 1.028 (0.89-1.37) |
| tail recursive [Buffer Float] 0...n Nat | 2.78 / 2.305 | 3.079 / 2.49 | 1.025 (0.89-1.37) |
| direct for 0...n Nat | 35.08 / 32.35 | 39.12 / 35.59 | 1.033 (0.96-1.35) |
| direct for [Buffer Float] 0...n Nat | 34.78 / 32.08 | 38.5 / 34.55 | 1.018 (0.96-1.34) |
| for_all 0...n Nat | 35.94 / 34.31 | 39.65 / 36.1 | 1.045 (0.98-1.24) |
| for_all [Buffer Float] 0...n Nat | 36.37 / 34.78 | 40.09 / 36.37 | 1.046 (0.98-1.24) |
| tail recursive 0...n UInt64 | 1.191 / 0.9626 | 1.464 / 0.9767 | 1.050 (0.95-1.64) |
| tail recursive [Buffer Float] 0...n UInt64 | 1.19 / 0.963 | 1.465 / 0.9732 | 1.049 (0.95-1.64) |
| direct for 0...n UInt64 | 36.79 / 32.86 | 41 / 34.94 | 1.083 (1.03-1.21) |
| direct for [Buffer Float] 0...n UInt64 | 36.7 / 32.73 | 40.56 / 34.63 | 1.075 (1.02-1.20) |
| for_all 0...n UInt64 | 37.11 / 33.26 | 38.78 / 35.61 | 1.067 (1.01-1.08) |
| for_all [Buffer Float] 0...n UInt64 | 36.58 / 32.86 | 38.37 / 35.35 | 1.073 (1.02-1.08) |
| tail recursive 0...h(n,n,n) Nat | 5.101 / 4.539 | 6.011 / 4.768 | 1.303 (0.84-1.46) |
| tail recursive [Buffer Float] 0...h(n,n,n) Nat | 5.214 / 4.647 | 6.169 / 4.888 | 1.304 (0.84-1.47) |
| direct nested 0...h(n,n,n) Nat | 37.29 / 35.2 | 42.23 / 39.49 | 1.164 (1.01-1.21) |
| direct nested [Buffer Float] 0...h(n,n,n) Nat | 36.64 / 34.79 | 40.95 / 38.15 | 1.146 (1.00-1.19) |
| for_all 0...h(n,n,n) Nat | 94.88 / 87.15 | 120 / 91.82 | 1.177 (0.69-2.78) |
| for_all [Buffer Float] 0...h(n,n,n) Nat | 94.94 / 86.67 | 120.8 / 91.96 | 1.189 (0.69-2.75) |
| tail recursive 0...h(n,n,n) UInt64 | 1.227 / 1.205 | 1.52 / 1.266 | 1.131 (0.59-2.17) |
| tail recursive [Buffer Float] 0...h(n,n,n) UInt64 | 1.23 / 1.203 | 1.521 / 1.268 | 1.132 (0.58-2.16) |
| direct nested 0...h(n,n,n) UInt64 | 36.83 / 33.71 | 44.43 / 37.56 | 1.107 (0.63-2.04) |
| direct nested [Buffer Float] 0...h(n,n,n) UInt64 | 36.57 / 33.55 | 44.85 / 37.92 | 1.125 (0.64-2.04) |
| for_all 0...h(n,n,n) UInt64 | 95.88 / 93.05 | 110.9 / 95.59 | 1.161 (0.58-2.26) |
| for_all [Buffer Float] 0...h(n,n,n) UInt64 | 95.49 / 92.69 | 110.5 / 94.91 | 1.160 (0.59-2.30) |

**Verdict.** No regression in Blas1FixedCost and ShortRow: the paired medians are inside the band of the `ref`
rows (0.9-1.05, with single rounds from 0.7 to 1.3), and the op/ref ratios agree (for example
`lbfgsDirection` m=5/m=10 op/ref about 1.2/1.1 old and new, `for_all_fast` acc+ys 1.6-2.3, `for_all` acc+ys 6.3-7.0,
the known gap of the `for_all` path with a `Float` in an `MProd` state, unchanged). TensorOps and ForAll
need a remark: the 4-round table shows the new binary 10-30 % slower on the 1 000 000-element rows of TensorOps
and on the nested rows of ForAll, including the hand-written `tail recursive`/`direct` rows of the ForAll
benchmark, whose code did not change. Three checks say this is not the code:

- The C of the four benchmark modules (`.lake/build/ir/Benchmarks/*.c`, baseline against now, with the symbol
  renames `NumLean_Meta_ForAll_` → `NumLean_` and `forAllInRcoNativeLoop` → `foldRcoNativeLoop` and SSA numbers
  normalised): `ForAllBenchmark` 309 functions, `Blas1FixedCostBenchmark` 434 and `TensorOpsBenchmark` 357 are
  identical function by function; `ShortRowBenchmark`: see the C comparison below. `libNumLeanNative.so` is
  byte-identical, so the kernels behind `x + y` etc. are the same machine code in both runs.
- The 4096-element TensorOps rows, which run the same kernels in cache, are equal (paired 0.94-1.05 for Float,
  up to 1.15 only for the Complex64 rows that the same noise moves), and the slow-down is only on the rows
  of 8 MB operands, where earlier benchmarking on this machine found huge-page placement of the allocation (allocation
  policy, not code) moving TLB-bound kernels by about 10 %.
- A repeat of TensorOps alone, 8 rounds, old/new alternating, same gate and pinning, shows no difference:

| row | median us old med / min | median us new med / min | paired new/old of median us: median (min-max) | new min / old min |
|---|---|---|---|---|
| Float Tensor.ofFn 4096 | 14.2 / 11.61 | 14.69 / 11.42 | 1.002 (0.93-1.17) | 0.983 |
| Float sum x[i] 4096 | 5.892 / 4.954 | 6.617 / 5.224 | 1.109 (0.96-1.42) | 1.054 |
| Float set x[i] := v 4096 | 6.714 / 5.523 | 6.846 / 5.881 | 1.057 (0.91-1.08) | 1.065 |
| Float x + y 4096 | 2.764 / 2.275 | 2.832 / 2.339 | 0.979 (0.87-1.07) | 1.028 |
| Float a • x 4096 | 2.096 / 1.724 | 2.149 / 1.79 | 1.041 (0.87-1.08) | 1.038 |
| Float Axpy.axpy a x y 4096 | 2.909 / 2.312 | 2.904 / 2.337 | 1.017 (0.89-1.07) | 1.011 |
| Float inner Float x y 4096 | 2.729 / 2.021 | 2.73 / 2.037 | 1.018 (0.83-1.19) | 1.008 |
| Float32 sum x[i] 4096 | 6.259 / 5.046 | 7.509 / 5.078 | 1.045 (1.01-1.25) | 1.006 |
| Float32 set x[i] := v 4096 | 7.155 / 5.497 | 7.42 / 5.528 | 0.994 (0.82-1.09) | 1.006 |
| Complex64 sum x[i] 4096 | 5.758 / 4.776 | 6.209 / 4.794 | 0.996 (0.86-1.24) | 1.004 |
| Complex64 set x[i] := v 4096 | 7.398 / 5.776 | 7.31 / 5.926 | 0.957 (0.57-2.03) | 1.026 |
| Complex64 x + y 4096 | 5.581 / 4.209 | 5.322 / 4.502 | 0.951 (0.73-2.68) | 1.070 |
| Complex64 c • x 4096 | 3.956 / 3.175 | 4.039 / 3.228 | 0.996 (0.78-2.94) | 1.017 |
| Float Tensor.ofFn 1000000 | 3783 / 3125 | 3543 / 3047 | 0.972 (0.83-4.76) | 0.975 |
| Float sum x[i] 1000000 | 1753 / 1261 | 1665 / 1309 | 1.015 (0.77-3.18) | 1.038 |
| Float set x[i] := v 1000000 | 1776 / 1441 | 1729 / 1479 | 0.990 (0.87-3.26) | 1.026 |
| Float x + y 1000000 | 768 / 603.3 | 743.8 / 599.1 | 0.966 (0.88-4.92) | 0.993 |
| Float a • x 1000000 | 546.4 / 463.5 | 541.7 / 478.2 | 1.055 (0.75-4.07) | 1.032 |
| Float Axpy.axpy a x y 1000000 | 726.2 / 616.7 | 737.2 / 610.9 | 1.005 (0.81-4.04) | 0.991 |
| Float inner Float x y 1000000 | 633.7 / 515.2 | 627.4 / 500.8 | 1.032 (0.66-4.54) | 0.972 |
| Float32 sum x[i] 1000000 | 1527 / 1293 | 1677 / 1246 | 0.905 (0.70-2.81) | 0.964 |
| Float32 set x[i] := v 1000000 | 1624 / 1421 | 1731 / 1382 | 0.957 (0.89-4.24) | 0.972 |
| Complex64 sum x[i] 1000000 | 1611 / 1256 | 1595 / 1237 | 0.933 (0.76-4.60) | 0.985 |
| Complex64 set x[i] := v 1000000 | 1698 / 1475 | 1696 / 1452 | 1.003 (0.82-5.10) | 0.985 |
| Complex64 x + y 1000000 | 1769 / 1573 | 1792 / 1507 | 0.988 (0.74-3.82) | 0.958 |
| Complex64 c • x 1000000 | 1048 / 885.9 | 1099 / 871.7 | 0.979 (0.56-7.86) | 0.984 |
| Float matVecMul 256 | 37.69 / 29.55 | 37.79 / 28.98 | 0.958 (0.79-3.28) | 0.981 |
| Float matMul 128 | 1508 / 1269 | 1660 / 1246 | 0.977 (0.77-3.32) | 0.982 |

  (Round 1 had one 2.5x outlier run of the new binary: wall 28 s against 13 s, the medians and minima above
  are not affected by it; the paired min-max range shows it.)

So there is no reproducible regression; the 4-round TensorOps/ForAll excess is placement/clock noise of this
machine. The method above (`git archive c006dea` into a scratch directory) reproduces the baseline for a rerun.

#### C comparison of `rowFastB` and `rowAllB` (ShortRowBenchmark)

`.lake/build/ir/Benchmarks/ShortRowBenchmark.c` of the baseline (`NumLean_Meta_ForAll_` → `NumLean_`,
`forAllInRcoNativeLoop` → `foldRcoNativeLoop`, SSA numbers normalised) against now: the functions `rowFastB`
(`for_all_fast`, `MProd2` state) and `rowAllB` (`for_all`, same body), their `___boxed` variants, their
specialised loops (`forAllInRcoNativeMProd2Loop___at_…rowFastB_spec__1`,
`foldRcoNativeLoop___at_…rowAllB_spec__0`, `Buffer.setBangImpl___at_…rowFastB_spec__0`) and all other common
functions (192 in the new file) are identical (script: split into functions, rename, compare text). The only difference between
the files is that the baseline has four extra functions,
`foldRcoNativeLoop___at_…rowAll_spec__0{,___boxed,___redArg,___redArg___boxed}`, the `for_all` loop of row (c)
with one `Float` accumulator; it is now the same function as the `for_all_fast` loop of row (a),
`…rowFast_spec__0`, which has an identical body (checked after renaming), so the compiler emits one copy
(s2). `Tests/ForAllNotation.c`: see s2-s6, byte-identical across s5/s6.

#### Gate checks

- `lake build NumLeanAll Tests` passes (3789 jobs), no `warning:` or `error:` line in the whole log. `lake
  exe tests` passes ("tests done!") after one fix: the four `break`/`return` error tests that s6 added to
  `Tests/ForAllNotation.lean` were `def … : Nat := …`, which are closed constants whose initialiser runs the elaboration-error placeholder when the test
  executable starts (a runtime panic from `_init_…breakInForAll`); they are
  `example : Nat := …` now, the `#guard_msgs` still pass.
- `NumLean.lean` lists every module under `NumLean/` and no absent one; every `NumLean`/`Tests`/`Benchmarks`
  import in `NumLean/`, `Tests/` and `Benchmarks/` resolves to a file.
- Grep over `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean`, `NumLean/Interfaces/README.md` for
  every name removed or moved in Phase 3 (the table below): empty, except file names
  `…/ForAllIn.lean` in docstrings.
- `ls NumLean/Meta/ForAll` shows `Notation.lean` only.
- Benchmark state: `ForAllBenchmark` and `FloatArrayTensorBenchmark` build and run (s1); `FloatArrayTensorBenchmark`
  lost the Vector rows in s7, the FoldProfile rows stay.

### Phase 3: removed and moved names (old → new), for Phase 7's table

| Old | New |
| --- | --- |
| `NumLean.Meta.ForAll.RcoNativeStep`, `rcoNativeEntriesFrom`, `rcoNativeEntries`, `LawfulRcoNativeStep`, `mem_rcoNativeEntries`, `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`, `instRcoNativeStep{Nat,Int,UInt64,USize}` (copies in `Meta/ForAll/RcoNative.lean`) | deleted; the `NumLean.*` versions of `Interfaces/Fold/RcoNative.lean` are the only ones. The Meta `LawfulRcoNativeStep` fields (`card`, `entryEquiv`, `entries_eq_finRange`) are gone |
| `forAllInRcoNativeLoop`, `forAllInRcoNativeLoop_eq_foldl` | deleted; `foldRcoNativeLoop`, `foldRcoNativeLoop_eq_foldl` (`Interfaces/Fold/RcoNative.lean`) |
| `rcoNativeEntriesFrom_{nat,int,uint64}_{ge,nodup,mem}`, `rcoNativeEntries_{nat,int,uint64}_{nodup,mem}` (private), `instLawfulRcoNativeStep{Nat,Int,UInt64}` | `rcoNativeEntriesFrom_ge`, `rcoNativeEntriesFrom_nodup`, `rcoNativeEntriesFrom_mem`, `instLawfulRcoNativeStep` (generic over `Std.IsLinearOrder`, `Std.LawfulOrderLT`; `USize` is lawful now) |
| `rcoNativeEntries_zero_nat_map_val`, `Fold.finViewZeroNat`, `Fold.fold_zeroNat_eq_fin_foldl` | deleted (`rcoNativeEntries_nat_map_val`, `finViewNat 0 n`, `fold_nat_eq_fin_foldl 0 n`) |
| `RcoNativeStep` fields | new fields `lt_next`, `next_le_of_lt` |
| `NumLean.Meta.ForAll.ForAllIn'`, `LawfulForAllIn'` | `NumLean.ForAllIn'`, `NumLean.LawfulForAllIn'` (`Interfaces/Fold/ForAllIn.lean`) |
| `NumLean.Meta.ForAll.ForAllIn` (unprimed) and its instance | deleted (no user) |
| `NumLean.Meta.ForAll.forAllInRcoNativeMProd{2..6}Loop`, `instForAllIn'RcoNative{,MProd2..6}`, `instLawfulForAllIn'RcoNative{,MProd2..6}` | same names in `NumLean` (`Interfaces/Fold/ForAllIn.lean`; the loops, instances and `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop` are generated by `rco_native_mprod_loop n`) |
| `forAllInRcoNativeMProd{2..6}Loop_eq_foldl` | `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop` (+ `foldRcoNativeLoop_eq_foldl`) |
| `NumLean.Meta.ForAll.ForAllInProfile`, `LawfulForAllInProfile` and their instances | `NumLean.ForAllInProfile`, `NumLean.LawfulForAllInProfile` (`Data/HTuple/ForAllIn.lean`) |
| `NumLean/Meta/ForAll/{Basic,RcoNative,HTuple}.lean` | `Interfaces/Fold/ForAllIn.lean`, `Data/HTuple/ForAllIn.lean` (only `Meta/ForAll/Notation.lean` is left in `Meta/ForAll/`) |
| `for_all_fast` target `NumLean.Meta.ForAll.ForAllIn'.forAllIn'` | `NumLean.ForAllIn'.forAllIn'` |
| `inferForAllControlInfo`, `inferForAllFastControlInfo` (builtin handlers), `inferForAllControlInfoNested`, `inferForAllFastControlInfoNested`, `expandDoForAll`/`expandDoForAllFast` bodies, `elabDoForAll`/`elabDoForAllFast` bodies | `expandForAllPattern`, `forAllControlInfo`, `elabDoForAllCore`; the `meta` handlers `inferForAllControlInfo`, `inferForAllFastControlInfo`, `elabDoForAll`, `elabDoForAllFast`, `expandDoForAll`, `expandDoForAllFast` are wrappers; the two `builtin_doElem_control_info` registrations are gone |
| `NumLean/Data/Vector/RangeIterator.lean`: `Vector.Range.{cons,head_cons,tail_cons,Valid,instMembershipRcoVector}`, `forInLeafStep` copy, `ForInRank`, `instForIn'RcoVector`, `forInRange`, `card`, `linearIndex`, `Enum`, `Enum.Valid`, `instMembershipEnum`, `instForIn'Enum`, `forInEnum`, `instHasEnumRcoVector` | deleted (kept: `FoldProfile`, `HTuple.Range.foldRange`, owner decision) |
| `List.foldl_eq_of_perm_of_nodup_pairwise_commutes` | `List.foldl_eq_of_perm_of_pairwise_commutes_distinct` (no `_hnodup` argument) |
| `Fold.List.Perm.of_nodup_of_forall_mem_iff`, `List.subtype_ext_of_map_val_eq`, private `map_finRange_add_eq_range'`, `NumLean.List.foldl_append_singleton`, `foldl_append_singleton_nil`, `flatten_map_singleton` | deleted (`List.perm_ext_iff_of_nodup`, `List.map_injective_iff.2 Subtype.val_injective`, `List.range'_eq_map_range` + `List.map_coe_finRange_eq_range`) |
| private `Fold.List.foldl_add_eq_add_sum` (×2), private `Fold.List.foldl_mul_eq_mul_prod`, `Fold.foldl_guarded_eq_filterMap`, private `RangeMonoEmbedding.foldl_guarded_eq_filterMap`, hand-written `FinRangeView.sum_entries_eq_fin_sum`, `fold_eq_fin_sum` | `List.foldl_mul_eq_mul_prod`, `List.foldl_add_eq_add_sum` (`@[to_additive]`), `List.foldl_guarded_eq_filterMap` in the new `Mathlib/Data/List/Fold.lean`; `FinRangeView.sum_entries_eq_fin_sum`, `fold_eq_fin_sum` generated by `@[to_additive]` under the same names |
| `FinRangeView` fields `fromFin`, `mem_fromFin`, `toFin`, `toFin_fromFin`, `fromFin_toFin`, `entries_eq` (with `fromFin`) | fields `size`, `equiv`, `entries_eq`; `fromFin`, `toFin`, `mem_fromFin`, `toFin_fromFin`, `fromFin_toFin` are derived; `FinRangeView.rangeIsoFin` deleted (= `view.equiv`) |
| `Fold.fold_ext` proof (about 100 lines) | same statement, proved from `fold_getElem_setElem_ext`; new `instance LawfulSetElem cont (Fin n)` (`Interfaces/SetElem.lean`) |
| `RangeEquiv`, `RangeIso`, `RangeEmbedding`, `RangeMonoEmbedding` binders `[Fold] [LawfulFold]` | only `[FoldEntries]` (`ofSubtypeEquivAll`, `fold_eq_of_pairwise_commutes`, `RangeIso.fold_eq`, `fold_eq_guarded` keep `[Fold] [LawfulFold]`) |
| `fold_htuple_outer_inner_eq_prod`, `fold_rco_outer_inner_eq_prod`, `tensorScatterAdd_eq_orderedFold`, `tensorScatterContributionSum_eq_finsetSum` | deleted |
| private `Fold.mem_prodEntries`, `prodEntries_nodup` (`LawfulFold` binders) | public `Fold.mem_prodEntries`, `Fold.prodEntries_nodup` (hypotheses on the factors' entries) |
| the inlined pairing and entries script of `htupleProdRangeIso` | `htupleProdEquiv`, `foldHTupleEntries_prod`; `htupleProdRangeIso` is `RangeIso.ofSubtypeEquiv …` |
| `[DecidableLT α]` binder of the declarations in `Data/HTuple/Fold.lean`, `[LawfulFold]` binder of `fold_htuple_prod_eq_outer_inner` and `fold_rco_prod_eq_outer_inner` | removed (unused) |
| `LexOrder`/`ColexOrder`/`ElementwiseOrder` `linearOrderOf`/`ltOf`/`leOf` bodies (×3) | `linearOrderOfVal`, `ltOfVal`, `leOfVal` and one-liners; the 13 × 12 scalar instances by `wrapper_linear_orders`, `wrapper_orders` |
| `NumLean.List.lexLT`, `lexLE`, `colexLT`, `colexLE`, `elementwiseLT`, `elementwiseLE` | deleted (unused) |
| the four tuple-index macro bodies in `Interfaces/SetElem.lean` | one `private meta def tupleIndexTerm` |

#### Phase 3: account of every finding

| Finding | Status |
| --- | --- |
| M4 (`Meta/ForAll` runtime stack serves only `for_all_fast`) | done / kept: owner decision 2 keeps the fast path; the stack is split (s4) and its docstring says what the fast path is (arity loops with unboxed `MProd` components, measured in s5) |
| M9 (`RcoNative` twice) | done, s2 |
| M10 (two near-identical elaborators) | done, s6 (the two `builtin_doElem_control_info` registrations are removed, see s6) |
| M11 (per-type enumeration proofs) | done, s3 (direct generic induction; core's `Std.Rco.toList` route not needed) |
| M12 (arity copies) | done, s5 (kept for codegen, generated by one macro; `_eq_foldl` proved once) |
| M28 (runtime classes in `Meta`) | done, s4 |
| I15 (`foldl_eq_of_perm_of_nodup_pairwise_commutes`) | done, s8 |
| I16 (`RcoNativeStep` twice) | done, s2 |
| I17 (step laws, `USize` lawful) | done, s3 |
| I18 (Order copy-paste, unused `List.lexLT` …) | done, s15 (162 of the estimated 250 lines; no global `LT (LexOrder α)` instance, by the step's own rule; `List.elementwiseLT`/`lexLT` were unused and are deleted rather than replaced by Mathlib's/core's) |
| I19 Fold/List items (`Perm.of_nodup_of_forall_mem_iff`, `subtype_ext_of_map_val_eq`, `map_finRange_add_eq_range'`) | done, s8. The other I19 items (`Algebra/Equiv` transfer instances, `sigmaEquivProd`, `RCOps.re_foldl_add_init`, `tensor_getElem_congr`) are not Fold/List and stay with their later phases |
| I20 (copies inside the Fold files) | done: sum/guarded lemmas, `to_additive` twins and `finViewZeroNat` in s9, `fold_ext` in s10 |
| I23 (tuple-index macro body) | done, s16 |
| I30 (`FinRangeView` re-encodes an `Equiv`) | done, s11 |
| I34 (Fold binder soup) | done, s12 (`RangeEmbedding` takes its `FoldEntries` binders on the header, see s12) |
| V8 (HTuple traversals; `FoldProfile`, `Range.toList`) | done / decided: `Range.toList` went in Phase 1; `FoldProfile` is kept as the fast HTuple loop (owner decision after s1, 0.27 ms against 2.7 ms ForInProfile and 26 ms Fold); `Fold` and `ForInProfile` stay canonical |
| V9 (`Data/Vector/RangeIterator.lean`) | done, s7 |
| V19 (restated / `.symm` lemmas, `htupleProdRangeIso`, prod cases) | done, s13 (`RangeIso.mk'` is the existing `RangeIso.ofSubtypeEquiv`) |
| V30 (binder soup) | Fold/Prod/HTuple-iterator parts done (s7, s14); the `Vector/TensorAlgebra`, `TensorType`, `TensorScatter` layout binders, `HTuple/Basic` and the monomorphic universes are Phase 6/7 |

Status (Phase 3): all items above are done or recorded as decided; the full build, `lake exe tests`, the
removed-names grep and the benchmark/codegen comparison pass; the gate review passed (the gate itself
re-ran `lake build NumLeanAll Tests`, 3789 jobs, no warning or error; `lake exe tests` rests on the s17 run).

Open items for later phases:
- `for_all_fast` keeps the `MProd` arity loops (s5) because the generic `foldRcoNativeLoop` rebuilds the
  state constructor each iteration; any later change to `ForAllIn'` or the state representation re-checks
  `rowFastB`/`sumCountUSize` C against s5.
- New `Elab` tests (`def … : Nat := …` of an elaboration error) must be `example`s, not `def`s: a closed
  constant runs its initialiser at start-up of `lake exe tests` (s17).
- Hot HTuple range loops use `HTuple.Range.foldRange`; `Fold`/`ForInProfile` are for proofs and generic code.
- `builtin_doElem_control_info` registrations for `for_all`/`for_all_fast` are gone (s6); restoring them
  needs a separate module for the shared control-info body.
- Phase 6/7 still own the `Vector/TensorAlgebra`, `TensorType`, `TensorScatter` layout binders,
  `HTuple/Basic` binders and the monomorphic universes of V30, and the other I19 items.

## Phase 4: Scalars: generic logic, names, layout [done]
Workflow-step-build: changed

- Owner decisions 4 and 5: S4 (+S30), S5, S7, S8, S9, S14, T18, T19; S25 (`Float64` everywhere).
- S1 (+ M7's `cellIndex_eq_clamp_floor`), S17, S18 (+ the `Impl/` layer-word folders, also
  `Data/ArrayType/Impl/`), S20, S21, S22, S23, S24 (Mathlib's `npowBinRec`/`zpowRec`, closes the
  `log(n)` TODOs), S26 (`*_exact` → `toReal_*`, with the `LawfulRoundingROps` field names), S27, S28,
  S29, S31.
- Benchmarks: `Floor`, `Fma`, `DoubleDouble`, `Complex64Gemv`, `TensorOps` (the real action).
- Gate: full build, tests, `fmaCodeCheck.py`/`doubleDoubleLoopCheck.py` still pass, `#guard_axioms`.

Status: all items are done (s1–s18, s19a, s19b, 2026-10-25) and the gate review passed; see `## Phase 4 decisions`. The close-out found one per-call regression of the native `Complex64` kernels (from s15), fixed in s19a. Open items for later phases are the last list of that section.

## Phase 4 decisions [done]

### s1: baseline and real-action rows (2026-10-25)

**Baseline commit.** `2ae417a` (Phase 3 gate). The library is unchanged by s1.

**Method of the close-out comparison** (as in Phase 3 s17): `git archive 2ae417a | tar -x` into a
scratch directory (symlink `.lake/packages`, copy an existing `.lake/build`), copy the final
`Benchmarks/TensorOpsBenchmark.lean` into it, build `tensorOpsBenchmark` in both trees, and run old
and new interleaved, pinned to one core and load-gated (see the benchmarking notes).

**New rows** of `Benchmarks/TensorOpsBenchmark.lean` (real action, sizes 4096 and 1000000; they use
only notation and instance search, no library declaration name):

- `benchComplex`, `Complex64`: `r • x`, `Axpy.axpy r x y`, `inner Float x y` with `r : Float`.
- new `benchComplex32`, `Complex32`: `r • x`, `Axpy.axpy r x y`, `inner Float32 x y` with
  `r : Float32` (with `mkComplex32`, `sumComplex32`).

Scal and axpy thread the tensor, the dot threads an accumulator.

**Build status.** `tensorOpsBenchmark` builds at the baseline `2ae417a` (the file was built there, the
library being the baseline at s1).

### s2: `Float64` in `Data/Scalars`, namespace `NumLean.Float` → `NumLean.Float64` (S25 part 1)

Every signature, instance head, docstring in `NumLean/Data/Scalars/**` that names the type says
`Float64` (`abbrev Float64 := Float` and the folder stay). Renamed members (old → new, all in
`NumLean`): `Float.ofRat`, `Float.exactFloor`, `Float.exactCeil`, `Float.exactRound`,
`Float.floorInt`, `Float.two63`, `Float.cellIndex`, `Float.exactFma`,
`Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`, `Float.ofScientific_error_le`,
`Float.isFinite_pi`, `Float.pi_error_le` → the same names under `NumLean.Float64`.
Auto-generated instance names: `instROpsFloat`, `instIEEEBinaryFloat`, `instLawfulRoundingROpsFloat`,
`instAxpyFloat`, `instFieldOpsFloat`, `instLawfulRoundingTensorRingOpsBufferFloat`,
`instRCOpsFloatComplex64`, `instSMulFloatComplex64` (the `Complex64` scalar one of `Complex64/Algebra.lean`, not the tensor one), `instLawfulRoundingComplexTensorRingOpsBufferComplex64Float` → the same
with `Float64`. The explicitly named `Tensor.instSMulFloatComplex64`, `instAxpyFloatComplex64`,
`instInnerFloatComplex64` keep their names (a later step replaces them).

Init-only exceptions (cannot import the abbrev, keep `Float`): `FastLiterals.lean`, `FmaNative.lean`,
`Complex64/NativeKernels.lean`; core names (`Float.ofBits`, `Float.sqrt`, `Float.Model.*`, …) are
untouched. `implemented_by` compares types syntactically, so `exactFloor/Ceil/Round/Fma` use private
`@[inline]` wrappers (`floorNative`, …, `fmaNative`) at `Float64` around the core C functions.

### s3: `Float64` in the rest of `NumLean/` (S25 part 2)

Type mentions and docstrings outside `Data/Scalars/` (ByteRepr, Buffer, ArrayType incl. `Impl/`,
Tensor, HTuple, Prod, Interfaces, `Meta/Visualize`, both READMEs) say `Float64`. Modules that now name
it import `NumLean.Data.Scalars.Float64.Basic` (`ByteRepr/Lemmas`, `Interfaces/Order`,
`Meta/Visualize/Visualizers`). Remaining `Float`: the Init-only `Data/ByteRepr/Native.lean`,
`Data/Scalars/{FastLiterals,FmaNative}.lean`, `Complex64/NativeKernels.lean`; core function names;
declaration names derived from the native accessors (`readFloat`, `writeFloat`, …); the name literal
`` `Float `` in `scalarCandidates` (`HasFlatRepr/Deriving.lean`, matched against the type head); the
docstring of `Float64/Floor.lean` and the `abbrev` itself.

### s4: `*_exact` → `toReal_*` (S26)

Old → new, for the fields and theorems of `LawfulRoundingROps`, the theorems of `IEEEBinary`
(`IEEE/Binary.lean`) and the field of `Rounding.IsRoundingModel`: `zero_add_exact` → `toReal_zero_add`
(also the `LawfulRoundingROps` theorem); `neg_exact` → `toReal_neg`; `abs_exact` → `toReal_abs`;
`max_exact` → `toReal_max`; `min_exact` → `toReal_min`; `floor_exact` → `toReal_floor`;
`ceil_exact` → `toReal_ceil`; `round_exact` → `toReal_round`; `sub_floor_exact` →
`toReal_sub_floor`; `floorInt_exact` → `floorInt_eq` (field); `cellIndex_exact` → `cellIndex_eq`.
Exception: the `IEEEBinary` theorem `floorInt_exact` becomes `IEEEBinary.floorInt_eq_floor_toReal`,
because `IEEEBinary.floorInt_eq` is already a class field (`ROps.floorInt x = (unpack x).floorInt`).

Kept (unrelated model/toolkit names): `UnpackedFloat.round_exact` (`IEEE/Ops.lean`, used in
`IEEE/OfScientific.lean`), `ofNat_exact`, `ExtendedMantissa.approximates_exact`, `conclude_exact`,
`accurateDWPlusDW_bound_exact`, `isNaN_eq_false_of_isFinite` (Phase 7).

### s5: one `ofUnpacked` helper for the exact floor/ceil/round/floorInt/fma (S5)

New `NumLean/Data/Scalars/IEEE/OfUnpacked.lean` (in the `IEEE.lean` umbrella and `NumLean.lean`):
`@[inline] IEEEBinary.ofUnpacked₁ (unpack : F → UnpackedFloat) (pack : α → β) (f : UnpackedFloat → α)
(x : F) : β := pack (f (unpack x))` and `ofUnpacked₃` for three arguments (`fma`). They take `unpack`
and `pack` as arguments, not `[IEEEBinary F]`, because the `ROps` instances use them and
`IEEEBinary F` requires `ROps F`. `pack` may have any result type: `floorInt` uses `id`.

Per-type names, defined once and reused: `NumLean.Float64.unpack`/`pack` (`Float64/Basic.lean`:
`x.toModel.unpack`, `Float.ofModel ∘ Float.Model.pack`) and `NumLean.Float32.unpack`/`pack` (new
`Float32/Basic.lean`, in `NumLean.lean`). Both are `@[inline]`. The `IEEEBinary` instances say
`unpack := NumLean.Float64.unpack` (resp. `Float32`); their fields `unpack_floor`, `unpack_ceil`,
`unpack_round`, `floorInt_eq`, `unpack_fma` stay `rfl`.

The ten defs `exactFloor`, `exactCeil`, `exactRound`, `floorInt`, `exactFma` of `Float64` and
`Float32` are one line each (`IEEEBinary.ofUnpacked₁ unpack pack (UnpackedFloat.floorToIntegral
.binary64) x`, …); the `implemented_by` targets and the trusted-code docstrings are unchanged.

**Codegen comparison** (`FloorBenchmark.c`, `FmaBenchmark.c` from `.lake/build/ir/Benchmarks/`, before
and after): `FloorBenchmark.c` is byte-identical. `FmaBenchmark.c` differs in 42 diff lines, all in
the `Float32` join points: the two parameters of the `a * b` / `fmaf(a, b, c)` join point are
numbered in the other order, together with their assignments (`lean_float32_mul(y1029, y1030)` with
`y1029 = y1041, y1030 = y1042` becomes `lean_float32_mul(y1030, y1029)` with `y1029 = y1042,
y1030 = y1041`, so the same operands in the same order), and a temporary is renumbered
(`v___y_10631__boxed` → `v___y_10619__boxed`). The `Float64` loops are identical. `fmaCodeCheck.py`
passes (`FmaBenchmark`: every loop with `fma(` has a `vfmadd`, no call to libm `fma`, no unwanted
fusion). `lake build NumLeanAll Tests` and `lake exe tests` pass.

### s6: one generic `cellIndex` body; `cellIndex_eq_clamp_floor` moved (S1 + M7)

`IEEEBinary.cellIndex` (end of `IEEE/Floor.lean`, `@[inline]`) is the only cell-index body:
`cellIndex [LE F] [LT F] [OfNat F 1] [DecidableLE F] [DecidableLT F] (toUInt64 : F → UInt64)
(isFinite : F → Bool) (floorInt : F → Int) (two63 : F) (x : F) (n : Nat) : Fin (n + 1)`. It takes
the format primitives as explicit arguments, and not `[ROps F]`/`[IEEEBinary F]`, because the
`ROps Float64`/`ROps Float32` instances set their field `cellIndex` from it (`Float64/Algebra.lean`:
`cellIndex := IEEEBinary.cellIndex Float.toUInt64 Float.isFinite NumLean.Float64.floorInt
NumLean.Float64.two63`, likewise `Float32`) and `IEEEBinary F` requires `ROps F`. The comparisons
are core's order instances on the float types. The field `IEEEBinary.cellIndex_def` is now
`ROps.cellIndex x n = IEEEBinary.cellIndex (fun x => (unpack x).toUInt64) ROps.isFinite
ROps.floorInt two63 x n`; it is `rfl` at both types (`cellIndex_eq` and `cellIndex_of_isNaN` only
add `unfold IEEEBinary.cellIndex`).

Deleted: `NumLean.Float64.cellIndex`, `NumLean.Float32.cellIndex` (users go through `ROps.cellIndex`;
`Tests/ExactFloor.lean` now imports the two `Algebra` files for the instances). Kept:
`NumLean.Float64.two63`, `NumLean.Float32.two63`: the `ROps` instance and the `IEEEBinary` instance
(`two63 := …`) both need the constant, and it is a bit pattern (no software literal at run time),
not a name for a literal.

Moved: `cellIndex_eq_clamp_floor` (`NumLean/Rounding/LinearInterp.lean`) →
`LawfulRoundingROps.cellIndex_eq_clamp_floor` (`Interfaces/Rounding/ROps.lean`), statement unchanged
(`ROps.IsFinite x → ROps.cellIndex x n = Fin.clamp ⌊toReal x⌋₊ n`); `LinearInterp.lean` and the
docstring of `Mathlib/Analysis/LinearInterp.lean` use the new name. No new import was needed.

**Codegen** (`FloorBenchmark.c` before/after, scratch copies): the `sumCellIndexG` loop, which called
the library function `Float64.cellIndex` (returning a boxed `Nat`), now has the body inlined:
`lean_float_decLe`/`decLt`, the `two63` global, `lean_float_isfinite`, `lean_float_to_uint64`
(`lean_uint64_to_nat`), `lean_nat_dec_le` against the scalar `n`, and for `x ≥ 2⁶³` the call to
`Float64.floorInt`; no allocation or boxing in the loop (the `1.0` is a `lean_float_once` constant).
The other diff lines are renumbered temporaries. Timing, `info cellIndex (vs old floor)` row,
`taskset -c 11`, `n = 4000000`, 12 runs, old and new binaries alternating three times (load average
about 6.5, so noisy): random signs, new/base median old build 1.79, 1.90, 2.02, new build 1.81, 1.73,
1.90; positive, old build 1.10, 1.04, 1.08, new build 0.99, 1.00, 1.00. Within noise.

### s7: generic decimal-literal and π proofs (S7)

New in `IEEE/Binary.lean`, § Decimal literals (namespace `IEEEBinary`):

- `pow10Mantissa p e := 10 ^ e * 2 ^ (p - 1) / 2 ^ Nat.log2 (10 ^ e)` and `pow10Exponent p e :=
  Nat.log2 (10 ^ e) - (p - 1)`: the normalized `p`-bit form of `10 ^ e`;
- `toReal_of_unpack_eq_pow_ten`: if `unpack x` is that form (`rfl`) and the division is exact
  (`decide`), then `x` is finite with value `10 ^ e`. This replaces the 23 + 11 written-out `(M, E)`
  cases: `pow10` of each type is `interval_cases e <;> exact toReal_of_unpack_eq_pow_ten rfl (by
  decide)`. (Letting `rfl` find `M` and `E` as metavariables leaves unevaluated terms, so the form is
  computed instead.)
- `ofScientific_error_le_of_table`: the error law of a literal from the shape of the type's
  `ofScientific` (`hfast`, `hslow`), the exact conversion `ofN : UInt64 → F` (`hofN`), the exact
  table (`hpow`) and `P ≤ mantissaBits`, `P ≤ 64`. It contains `ofNat_small` (deleted in both
  types). `Float64.ofScientific_error_le` and `Float32.ofScientific_error_le` keep their statements
  and apply it with `P = 53, E = 22` (`23, 10` for `Float32`; `pow e := table.getD e 0`).
- `abs_toReal_sub_le_of_unpack_eq`: with `toReal_of_unpack_eq_finite`, it makes `isFinite_pi` a
  one-liner and `pi_error_le` the numeric bound only; the `unpack_pi` equations stay per type.

`LawfulRoundingROps.ofIEEEBinary` is unchanged. Profile (`lake env lean`, wall time of five
alternating runs, load about 6; median old/new): `Float64/Rounding.lean` 3.03 s / 2.69 s,
`Float32/Rounding.lean` 2.70 s / 2.75 s (import about 1.1 s of each). `--profile` cumulative:
tactic execution 300 → 220 ms (`Float64`) and 230 → 125 ms (`Float32`), `simp` 120/50 → 7 ms,
`norm_num` 130/105 → 85 ms, `elaboration` 250 → 380/390 ms (the `rfl`/`decide` of the table entries
and the shape proofs are term elaboration now). Not worse than noise overall.

### s8: the model's `sub` lemmas from `add` (S8)

In `IEEE/Ops.lean` (namespace `Float.Model.UnpackedFloat`):

- `sub_eq_add_neg : UnpackedFloat.sub spec x y = UnpackedFloat.add spec x y.neg` holds for all
  arguments, with no canonicity hypothesis. Every case of core's `sub` matches `add x y.neg`
  definitionally, except finite/finite, where `s₂.apply m - … = (-s₂).apply m + …` needs a split
  on `s₂`.
- The seven `sub` lemmas are now derived from the `add` ones through `neg_isCanonical`,
  `isFinite_neg` and `toReal_neg`, and their statements are unchanged. Those three `neg` lemmas
  moved up to sit before the `sub` block. The private `sub_spec` is deleted.
- The alignment identity that `add_spec` and `toReal_add_finite_of_abs_lt` both wrote out is now
  one public lemma, `toReal_aligned_add` (the name the plan proposed). It says that the integer
  sum of the mantissas, aligned to `min e₁ e₂` and scaled by `2 ^ min e₁ e₂`, equals
  `toReal x + toReal y`.

### s9: finite `mul`/`div` lemmas primary in `Ops.lean` (S9)

`IEEE/Ops.lean` now holds the finite case once: the private `mul_finite_spec` (canonical result,
standard-model error and nearest float, with the exponent hypothesis `he`) and `div_finite_spec`
(canonical result and error; no `he` is needed, it comes from `exists_approximates_divCore`), with
the public projections `mul_finite_isCanonical`, `toReal_mul_finite_error_le`, `div_finite_isCanonical`
and `toReal_div_finite_error_le`, statements unchanged. The finite cases of `mul_spec` and `div_spec`
(hence `mul_isCanonical`, `toReal_mul_error_le`, `isNearestFloat_toReal_mul`, `div_isCanonical`,
`toReal_div_error_le`) derive `he` from canonicity (mul) and call them. `IEEE/OfScientific.lean`
uses the public lemmas and has no copy (its private `mul_finite_err`/`div_finite_err` are deleted).
`isFinite_round` is in `Ops.lean` right after `round_isCanonical`; `unpack_pack_finite_of_lt` is in
`Pack.lean` (it needs only `unpack_pack_finite_of_fitsExponentRange`), both with unchanged statements.

### s10: S21 + S22 + S23

`one_le_precision`, `two_le_precision`, `unitRoundoff_eq_zpow` (from `IEEE/ErrorFree.lean`),
`abs_toReal_le_maxFinite`, `maxFinite_nonneg` (from `IEEE/Exact.lean`) now sit in `IEEE/Binary.lean`
§ "The binary grid" after `maxFinite`; the proof of `abs_toReal_le_maxFinite` uses
`maxFinite_nonneg`, `roundToIntMagic_spec` uses `two_le_precision`. New
`IEEEBinary.unitRoundoff_le_two_zpow_neg {k : ℕ} (h : k ≤ precision F) : unitRoundoff F ≤ 2 ^ (-(k : ℤ))`;
the four `0 < u`, `u ≤ 1/8` (`1/4`) sites of `DoubleDouble/Add.lean` and `Mul.lean` use it with
`unitRoundoff_pos`. `toReal_roundToIntMagic_of_not_tie` concludes `= round (toReal x)`
(`round_eq` in the proof); `roundToIntMagic_spec` keeps its tie-agnostic statement.

### s11: S14 + S28

`DoubleDouble.normalize_spec` is derived from `normalize_spec_of_exponent_le` (now stated first) as
`fastTwoSum_spec` is from its exponent form. Renamed: `DoubleDouble.ofF` → `ofFloat`, `toReal_ofF` →
`toReal_ofFloat`, `isNormalized_ofF` → `isNormalized_ofFloat` (users: `Tests/DoubleDouble.lean`,
`Tests/ExactnessAxioms.lean`, README; the local binder `ofF` of `Tests/ComplexFunctions.lean` is
unrelated). `Basic.lean` statements read `toReal x.hi`: the short name resolved all along; only the
body of the protected `DoubleDouble.toReal` needs `NumLean.toReal`, since inside its own definition
`toReal` is the recursive reference.

### s12: S27 model and bit-value names

`NumLean.ratToUnpackedFloat` → `Float.Model.UnpackedFloat.ofRat` (`IEEE/OfRat.lean`; users
`Float64.ofRat`, `Float32.ofRat`); `NumLean.ofBits64`/`ofBits32` → `NumLean.bitsValue64`/`bitsValue32`;
`NumLean.toReal_float_ofBits` → `NumLean.Float64.toReal_ofBits`, `NumLean.toReal_float32_ofBits` →
`NumLean.Float32.toReal_ofBits`. Users: `Tests/{IEEEErrorFree,DoubleDouble,ExactnessAxioms,CodyWaite}.lean`,
README.

### s13: `signBit`/`copySign` to the real types; complex powers by `npowBinRec` (S17 + S24)

S17: `NumLean.Complex64.signBit`/`copySign` and `NumLean.Complex32.signBit`/`copySign` are now
`NumLean.Float64.signBit`/`copySign` (`Float64/Basic.lean`) and `NumLean.Float32.signBit`/`copySign`
(`Float32/Basic.lean`, which now also is in the `Float32.lean` umbrella; `NumLean.lean` already lists
it). Bodies unchanged and `@[inline]`; the complex `sqrt`, `tan`, `tanh` call them by qualified name
(`Float64.signBit x`, …), as `Float64` is an abbrev for `Float` and dot notation would look in `Float`.

S24: deleted `npowRecComplex64`, `zpowRecComplex64` and the Complex32 `NumLean.npowRec`/`zpowRec`
(they shadowed Mathlib's root names), with the `log(n)` TODOs. `NatPow Complex64/Complex32` is
`pow z n := npowBinRec n z` and `Pow _ Int` is `pow z k := zpowRec npowBinRec k z` (needs only the
existing `One`, `Mul`, `Inv`). **Run-time change:** complex powers now square repeatedly, `O(log n)`
multiplications instead of `n`, so the rounding of `z ^ n` for large `n` differs from the old left
fold (exact on exactly representable values). New `Tests/ComplexPow.lean` (imported by `Tests.lean`,
`run` in `main`): at both types `z ^ n` and `z ^ (-n : ℤ)` against repeated multiplication for powers
of `1 + i` (`n ≤ 12`), `z ^ 0 = 1`, and a few closed values (`(1 + i) ^ 4 = -4`, `(2 + i) ^ 3 = 2 + 11 i`).

### s14: S20 + S29 + S31

`RNorm.ofNorm` moved from `Real/Algebra.lean` to `Interfaces/Algebra/RNorm/Lawful.lean`, not to
`RNorm.lean`: it needs Mathlib's `Norm` and `Real`, and `RNorm.lean` imports nothing (`Real/Algebra`
now imports `RNorm.Lawful`). `Tests/VectorSpaceDiamonds.lean` needed no change (the name is the same).
`toComplex_complex` → `NumLean.RCOps.toComplex_eq_self (z : ℂ) : RCOps.toComplex z = z`,
`ofComplex_complex` → `NumLean.RCOps.ofComplex_eq_self (z : ℂ) : (RCOps.ofComplex z : ℂ) = z`, both
`@[simp]` (normal-form rewrites). The `Complex64` `LawfulRoundingComplexTensorRingOps` instance is the
generic proof `ArrayType.lawfulRoundingComplexTensorRingOps` with `Ks` and `K` given, one term as for
`Complex32`.

### s15: descriptor helpers as layout API; no `Impl/` folders (S18)

Part 1: `Complex64.pushIndex`/`pushStrides` are gone. `HTuple.pushTo (x : HTuple Nat p) (acc :
Array Nat) : Array Nat` (`Data/HTuple/Basic.lean`) appends the leaves of a shape or offset in
row-major axis order; `HTuple.pushAllTo (x : HTuple (HTuple Nat q) p) acc` does the same for a tuple
of tuples (the strides of an `HTupleMap`); `Tensor.Layout.pushTo (l : Layout src dst) acc`
(`Data/Tensor/Layout.lean`) appends the offset and then the strides. `tensorDotNative`,
`tensorGemvNative` and `tensorGemmNative` use `shape.pushTo desc` and `xmap.pushTo desc`; the
descriptors are unchanged (same entries in the same order).

Part 2: renamed with `scripts/mv`, imports, umbrellas (`Data/ArrayType.lean`, `Data/Scalars/Complex64.lean`),
`NumLean.lean`, docstrings and the README paths fixed:
`Data/ArrayType/Impl/TensorType.lean` → `Data/ArrayType/StridedTensorType.lean`,
`Data/ArrayType/Impl/TensorAlgebra.lean` → `Data/ArrayType/StridedTensorAlgebra.lean`,
`Data/Scalars/Complex64/Impl/TensorAlgebra.lean` → `Data/Scalars/Complex64/NativeTensorAlgebra.lean`
(not folded into `Complex64/TensorAlgebra.lean`). `find NumLean -type d -name Impl` is empty;
declaration names are unchanged.

Codegen: `.lake/build/ir/Benchmarks/Complex64GemvBenchmark.c` from before and after is byte-identical.

### s16: one generic real action on complex tensors; Complex64 kernels via `implemented_by` (S4 + S30)

**Module.** New `NumLean/Data/Tensor/Algebra/RealAction.lean` (in the `Data/Tensor/Algebra.lean`
umbrella and `NumLean.lean`), namespace `NumLean.Tensor`, over
`{R K} [ByteRepr K nK] [NeZero nK] [HasDefaultFlatRepr X (Buffer K)] [HasFlatRepr X (Buffer K) nX]
[IndexType I nI] [FieldOps R] [RCOps R K] [ComplexPairOps R K]`:

- `Tensor.realScal (a : R) x`: `Buffer.mapInPlace (fun z => RCOps.make (a * re z) (a * im z))`;
- `Tensor.realAxpy a x y`: `Buffer.zipWithInPlace (fun v w => make (re v + a * re w) (im v + a * im w))`
  at the bytes of `y`;
- `Tensor.realInner x y`: the four-lane `Fin.foldl` body of the former Complex64 `realDot` (lane `j`
  sums the interleaved components `k ≡ j (mod 4)` in index order; result `(l₀ + l₁) + (l₂ + l₃)`).
  **This changes the summation order of the `Complex32` inner product** (it was one accumulator in
  index order); owner decision 4 overrides rule 2 here, since only this order lets one logical body
  carry Complex64's `implemented_by`. `Tests/Complex32Tensor.lean` checks the run-time result against
  the four lanes written out on data that rounds.
- instances `Tensor.instSMulReal`, `instAxpyReal`, `instInnerReal`, `priority := low`.
  `ComplexPairOps` keeps them off real tensors (`K = R`); `Tests/VectorSpaceDiamonds.lean` asserts
  that `ComplexPairOps Float Float` and `ComplexPairOps Float32 Float32` have no instance.

**Run time.** `realScal`/`realAxpy` are `@[inline]` and run their logical bodies (`mapInPlace`/
`zipWithInPlace` are already `USize` in-place loops, so no second body). `realInner` has
`@[implemented_by realInnerImpl]`: `@[inline] unsafe realInnerImpl` passes `(nI * nX).toUSize` and
the zero lanes to the `@[specialize] unsafe` tail-recursive `realInnerLoop` (two elements per step
over `Buffer.uget`, a last odd element into lanes 0/1). S30: a `for_all_fast` version over
`0...(n / 2)` with four `let mut` lanes compiles to the same element loop
(`forAllInRcoNativeMProd4Loop`), but returns the lanes as an `MProd`: three constructors and four
`Float32` boxes per call, which the caller unpacks. The tail recursion returns the unboxed `float`,
so it stays (scratch C of both, 2026-10-25).

**Complex64.** `Complex64/RealAction.lean` now only attaches the kernels: `Complex64.realScal`,
`realAxpy`, `realInner` are `@[implemented_by realScalNative/realAxpyNative/realInnerNative] def …
:= Tensor.realScal a x` (resp. `realAxpy`, `realInner`), as `Complex64.tensorDot` wraps
`ArrayType.tensorDot`; the instances `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`,
`instInnerRealComplex64` (default priority) are chosen first and are `rfl`-equal to the generic ones
(checked in `Tests/VectorSpaceDiamonds.lean`).

**Renamed / moved** (old → new): `Tensor.instSMulFloatComplex64` → `Tensor.instSMulRealComplex64`,
`Tensor.instAxpyFloatComplex64` → `Tensor.instAxpyRealComplex64`, `Tensor.instInnerFloatComplex64` →
`Tensor.instInnerRealComplex64`; `Tensor.instSMulFloat32Complex32Tensor` →
`Tensor.instSMulReal` (generic), `instAxpyFloat32Complex32Tensor` → `Tensor.instAxpyReal`,
`instInnerFloat32Complex32Tensor` → `Tensor.instInnerReal`; `Tensor.realScal`/`realAxpy` (Complex64,
native) → `Complex64.realScal`/`realAxpy` (the `Tensor.` names are now the generic defs);
`Tensor.realDot` → `Complex64.realInner` (native) / `Tensor.realInner` (generic);
`Tensor.realScal32`/`realAxpy32`/`realDot32` → `Tensor.realScal`/`realAxpy`/`realInner`;
`Tensor.realScalNative`/`realAxpyNative`/`realDotNative` → `Complex64.realScalNative`/
`realAxpyNative`/`realInnerNative`; `Tensor.ofBytesUnchecked`/`elemCount` →
`Complex64.ofBytesUnchecked`/`elemCount`. **Deleted:** `Tensor.size_data_complex64`,
`Tensor.size_data_complex32` (both were `x.size_data`), `Tensor.realDot32Loop`,
`Tensor.realDot32Impl`, `Data/Scalars/Complex32/RealAction.lean`.

**Codegen** (baseline: HEAD before s16 in a scratch tree): `Complex64GemvBenchmark.c` is identical
up to variable numbering. In `TensorOpsBenchmark.c` the six Complex64 real-action call sites are
the same (`numlean_complex64_real_scal/axpy/dot` inline, count `lean_sarray_size(bs) >> 4`); the
Complex32 `r • x` and `axpy` loops (`Buffer.mapUIdx.loop` specialisations) are the same up to names
(`a` → `r`/`eps`), with no per-element allocation; the Complex32 inner loop is
`realInnerLoop` specialised to `float` lanes: four memcpy loads per element pair, `float32` mul/add,
`goto`, no allocation or boxing.

**Timing** (`tensorOpsBenchmark`, old/new alternating, pinned `taskset -c 11`, gated on CPUs 10/11
idle and load < 6; medians of the per-round new/old ratios of the row medians):
six rounds (2026-10-25, load about 2), wall 16.9–18.2 s per run.

| row | n = 4096 | n = 10⁶ |
|---|---|---|
| Complex64 `r • x` | 0.99 (0.94–1.08) | 1.04 (0.98–1.12) |
| Complex64 `Axpy.axpy r x y` | 0.99 (0.94–1.07) | 1.03 (0.98–1.09) |
| Complex64 `inner Float x y` | 0.98 (0.93–1.07) | 1.02 (0.97–1.09) |
| Complex32 `r • x` | 1.01 (0.93–1.05) | 1.01 (0.94–1.06) |
| Complex32 `Axpy.axpy r x y` | 1.00 (0.94–1.07) | 1.02 (0.94–1.07) |
| Complex32 `inner Float32 x y` | **0.55** (0.52–0.69) | **0.73** (0.58–0.87) |
| control: Float `a • x` | 1.00 | 0.99 |
| control: Float `inner Float x y` | 0.98 | 0.97 |

The Complex64 rows and the Complex32 scal/axpy rows run the same C as before and stay within the
noise of the controls. The Complex32 inner product is faster: it has four independent lanes instead
of one accumulator chain. There is no regression.

### s17: `ByteRepr` builders for the Int and Complex instances (T18)

- New `@[instance_reducible, inline] def ByteRepr.ofEquiv (to : X → U) (of : U → X)
  (of_to : ∀ x, of (to x) = x) : ByteRepr X n` (`Interfaces/ByteRepr.lean`, § Builders, after the
  product instance), for `[ByteRepr U n]`: `read`/`uread` are `of ∘ read`/`of ∘ uread` of `U`,
  `write`/`uwrite` are `write`/`uwrite` of `U` at `to x`, `align := alignOf U`, and the laws are
  proved once.
- (a) `Int8/16/32/64` are one line each, `.ofEquiv IntN.toUIntN IntN.ofUIntN (fun _ => rfl)`. Core
  has no lemma `IntN.ofUIntN_toUIntN`; the round trip is definitional.
- (b) `Complex64`/`Complex32` are `.ofEquiv (U := Float64 × Float64) (fun z => (z.re, z.im))
  (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)` (resp. `Float32`). The product layout is the same: `re` at
  `0`, `im` at `roundUp 8 8 = 8` (`4`), align `8` (`4`), size `prodSize 8 8 8 8`, which reduces to
  the instance's literal `16` (`8`). The product fast paths are the components' `uread`/`uwrite`
  at `USize` offsets. **Choice by the C:** I tried both options of the plan. A pair builder
  (`ofPair mk fst snd`, with the old `implemented_by` fast paths written generically) and `ofEquiv`
  of the product both gave element loops identical to the old instances (see below). I kept the
  product route because it needs no second builder: the 2 × 75 lines are gone, with
  `Complex64/32.read/write/uread/uwrite` and their `Impl`s, and `ofPair` was not kept.
  `Data/ByteRepr/Scalars.lean` no longer contains `lcProof`, so it is out of the README's
  `lcProof` file list.
- (c) The private `congrArgTwo` is deleted. `congrArg₂` is Batteries' (`Batteries.Logic`), not
  core's; `Interfaces/ByteRepr.lean` imports only `Init`, and nothing needs it any more.
- **Codegen.** `lake env lean -c` on a scratch file, before and after, with eight loops per type
  over `Buffer Int32`, `Buffer Int64`, `Buffer Complex64` and `Buffer Complex32`: a sum over `uget`
  (`USize` index) and over `get` (`Nat` index), and a set loop over `uset` and over `set`. The C is
  **byte-identical** (756 lines, `diff` empty) for both the pair builder and the final product route.
  The loops are inline `memcpy` reads and writes at `i << 4` and `+ 8` (`i << 3` and `+ 4`), with
  no `lean_apply` and no allocation; the only boxing is in the `_boxed` wrappers.
  `Tests/ByteRepr.lean`, `Tests/Complex64Buffer.lean` and `Tests/IntegerTensors.lean` pass in
  `lake build Tests` and `lake exe tests`.

### s18: T19 `ByteRepr` lemma quartets

New `readLE_writeLE_of_lt (k) (bs off v h h') (hv : v < 256 ^ k) : readLE (writeLE bs off k v h) off k h' = v`
in `Data/ByteRepr/Lemmas.lean`; `readUInt16/32/64_writeT`, `readFloat32_writeFloat32` and
`readFloat_writeFloat` are one application of it each (plus `ofNat_toNat` / `ofBits_toBits`). Deleted
the unused non-offset `readUInt16/32/64_congr`, `readFloat32_congr`, `readFloat_congr` (grep over
`NumLean/`, `Tests/`, `Benchmarks/` found no user); the `read*_congr_offset` lemmas stay. `readLE_congr`
is now used only by itself.

### s19a: native Complex64 descriptors, per-call cost restored (s15 regression)

**Cause.** Since s15 the descriptor `Array Nat` of `tensorDotNative`, `tensorGemvNative` and
`tensorGemmNative` (`Complex64/NativeTensorAlgebra.lean`) was built by `Tensor.Layout.pushTo`, a separate
call per layout (not inlined), and `HTuple.pushAllTo`, whose leaf case `s.pushTo acc` made one more call per
stride axis. The baseline's `Complex64.pushIndex`/`pushStrides` pushed a leaf stride directly. s15 compared
only the C of the benchmark (`Benchmarks/Complex64GemvBenchmark.c`), which does not contain these library
functions, so the change was not seen there.

**Before the fix** (the s19 close-out attempt, 6 rounds against `2ae417a`, pinned and gated). The short
Complex64Gemv runs depend on the pair order (the run right after the idle gate is 10-20 % slower), so the
native column is normalised by the generic Lean column of the same row and run:

| row | native paired new/old per round (O = old first) | Lean impl paired new/old per round | native ÷ Lean per round | median of native ÷ Lean |
|---|---|---|---|---|
| GEMV 1x1 | O0.93 N1.05 O1.08 N1.10 O0.99 N1.10 | O0.79 N0.99 O0.94 N1.03 O1.03 N0.98 | 1.18 1.07 1.15 1.07 0.97 1.12 | 1.094 |
| GEMV 10x10 | O0.90 N1.05 O1.04 N1.08 O0.96 N1.06 | O0.87 N0.96 O0.96 N1.02 O0.86 N0.99 | 1.04 1.10 1.09 1.06 1.12 1.07 | 1.080 |
| GEMV 32x32 | O0.86 N1.01 O1.01 N1.01 O0.86 N1.01 | O0.88 N0.98 O0.95 N1.03 O0.88 N1.00 | 0.98 1.03 1.06 0.98 0.97 1.01 | 0.997 |
| GEMV 256x256 | O0.82 N1.01 O1.01 N1.04 O0.83 N1.01 | O0.80 N0.98 O0.98 N1.01 O0.83 N0.98 | 1.02 1.03 1.04 1.04 1.00 1.03 | 1.032 |
| GEMM 10x10 | O0.84 N1.00 O1.01 N1.05 O0.85 N1.02 | O0.81 N0.97 O0.98 N1.02 O0.82 N1.01 | 1.04 1.03 1.03 1.03 1.03 1.01 | 1.031 |
| GEMM 32x32 | O0.78 N1.06 O1.00 N1.00 O0.84 N0.99 | O0.79 N0.99 O0.98 N1.02 O0.83 N1.01 | 0.98 1.07 1.02 0.99 1.00 0.98 | 0.995 |

Native GEMV 1x1 +9 %, GEMV 10x10 +8 %, GEMM 10x10 +3 % (about 8-14 ns per call), nothing from 32x32 up.

**Fix.** `Tensor.Layout.pushTo` is `@[inline]` (`Data/Tensor/Layout.lean`), and the leaf case of
`HTuple.pushAllTo` (`Data/HTuple/Basic.lean`) matches the inner tuple with one level of `pushTo` unfolded
(`.unit => acc`, `.leaf n => acc.push n`, `.prod x y => y.pushTo (x.pushTo acc)`), with a one-line
comment. No statement, descriptor or proof changed.

**C check** (`lake build complex64GemvBenchmark`). In `.lake/build/ir/NumLean/Data/Scalars/Complex64/NativeTensorAlgebra.c`,
`tensorDotNative`, `tensorGemvNative` and `tensorGemmNative` call `HTuple_Profile_size`, then
`HTuple_pushTo` per shape, row/column index and offset and `HTuple_pushAllTo` per stride tuple, then the
kernel, with no `Tensor_Layout_pushTo`. The call sequence matches the baseline's `Complex64/Impl/TensorAlgebra.c`
one to one (`pushIndex` → `pushTo`, `pushStrides` → `pushAllTo`; dot 5 calls, gemv 8, gemm 9 after the
`Profile_size` calls). In `.lake/build/ir/NumLean/Data/HTuple/Basic.c` the leaf case of `pushAllTo` is a
tag test of the inner tuple and `lean_array_push`, with no call, like `pushStrides`, and the body of
`pushTo` is the body of `pushIndex`. `Benchmarks/Complex64GemvBenchmark.c` against the baseline's: 113 of
115 functions identical, as before this step. The two differences are the `re`/`im` reorder of
`mulAddStrided`/`axpyStrided` from s17, in the Lean loops, so this step does not change the benchmark C.

**After the fix.** `complex64GemvBenchmark` only, old = `/tmp/s19/base` (`git archive 2ae417a`, binaries of
the close-out), new = this worktree. Old and new back to back, order alternating per round (odd rounds old
first), each run `env LD_LIBRARY_PATH=.lake/build/lib taskset -c 11` under `/usr/bin/time`, started after a
gate (CPUs 10 and 11 at most 5 % busy over 3 s, 1-minute load below 10, at most 15 tries of about 16 s).
Batch 1, 6 rounds (2026-10-25 16:45-16:57): all runs gated (load 1.6-7.2, CPUs 10/11 0-5 %); wall/user per
run 3.6-4.1 s, except round 2 new (7.23 s wall / 3.50 s user) and round 3 old (7.37 / 3.70), which were
stalled. Batch 2, the one extra batch, 4 rounds (16:58-17:02): all gated (load 0.9-1.9), wall/user
3.3-4.3 s, wall = user.

Batch 1:

| row | native paired new/old per round (O = old first) | Lean impl paired per round | native ÷ Lean per round | median of native ÷ Lean |
|---|---|---|---|---|
| GEMV 1x1 | O1.15 N1.76 O0.54 N1.05 O1.05 N1.01 | O1.21 N1.43 O0.97 N1.03 O1.04 N1.00 | 0.95 1.23 0.55 1.02 1.01 1.01 | 1.009 |
| GEMV 10x10 | O1.11 N1.74 O0.54 N1.05 O1.04 N0.99 | O1.04 N1.61 O0.55 N0.96 O1.02 N0.96 | 1.06 1.08 0.99 1.09 1.02 1.03 | 1.044 |
| GEMV 32x32 | O0.98 N1.66 O0.54 N1.04 O0.99 N1.01 | O1.00 N1.65 O0.51 N1.01 O0.99 N1.02 | 0.98 1.01 1.04 1.03 1.01 0.99 | 1.007 |
| GEMV 256x256 | O0.95 N1.70 O0.54 N1.08 O0.99 N0.99 | O1.00 N1.80 O0.51 N0.99 O0.99 N1.03 | 0.95 0.95 1.07 1.09 1.00 0.96 | 0.977 |
| GEMM 10x10 | O0.99 N1.71 O0.52 N1.00 O0.99 N1.03 | O1.03 N1.72 O0.51 N0.99 O0.98 N1.01 | 0.96 0.99 1.02 1.02 1.01 1.02 | 1.013 |
| GEMM 32x32 | O1.07 N1.80 O0.51 N1.00 O1.00 N0.96 | O1.07 N1.85 O0.50 N1.00 O0.97 N1.00 | 1.00 0.98 1.02 1.00 1.03 0.96 | 1.001 |
| scal n = 16 | O1.06 N1.49 O0.57 N1.02 O1.02 N0.99 | O1.00 N1.59 O0.59 N1.09 O0.96 N0.96 | 1.07 0.94 0.97 0.93 1.06 1.03 | 0.998 |
| axpy n = 16 | O1.09 N1.74 O0.52 N1.04 O0.95 N0.94 | O1.00 N1.46 O0.60 N1.03 O1.06 N0.90 | 1.09 1.20 0.86 1.00 0.90 1.05 | 1.025 |
| inner n = 16 | O1.16 N1.82 O0.50 N1.05 O0.96 N0.97 | O1.08 N1.87 O0.51 N1.06 O1.00 N0.96 | 1.07 0.97 0.98 0.99 0.96 1.01 | 0.988 |

Batch 2:

| row | native paired new/old per round (O = old first) | Lean impl paired per round | native ÷ Lean per round | median of native ÷ Lean |
|---|---|---|---|---|
| GEMV 1x1 | O0.96 N1.02 O0.99 N1.03 | O0.96 N0.98 O0.96 N0.89 | 1.00 1.04 1.03 1.15 | 1.039 |
| GEMV 10x10 | O0.97 N0.95 O1.08 N0.99 | O0.94 N0.97 O1.00 N0.99 | 1.03 0.98 1.08 1.00 | 1.014 |
| GEMV 32x32 | O0.97 N0.94 O1.01 N1.00 | O0.95 N0.93 O0.97 N0.98 | 1.02 1.01 1.04 1.02 | 1.018 |
| GEMV 256x256 | O0.94 N0.99 O1.04 N0.98 | O0.95 N0.98 O0.99 N1.02 | 0.99 1.01 1.06 0.96 | 0.997 |
| GEMM 10x10 | O0.88 N0.97 O1.03 N1.00 | O0.93 N0.96 O1.00 N1.00 | 0.95 1.01 1.03 1.00 | 1.006 |
| GEMM 32x32 | O0.86 N0.91 O0.97 N0.97 | O0.85 N0.93 O1.02 N1.03 | 1.02 0.97 0.95 0.94 | 0.959 |
| scal n = 16 | O0.87 N0.94 O1.01 N0.93 | O0.84 N0.97 O1.01 N0.98 | 1.04 0.96 1.00 0.95 | 0.980 |
| axpy n = 16 | O0.84 N0.95 O0.99 N0.98 | O0.88 N0.94 O0.95 N0.92 | 0.95 1.01 1.04 1.07 | 1.027 |
| inner n = 16 | O0.86 N0.94 O1.02 N0.97 | O0.85 N0.98 O0.98 N1.01 | 1.01 0.97 1.04 0.96 | 0.989 |

native ÷ Lean, median (min-max):

| row | before the fix (6 rounds, s19 attempt) | after: all 10 rounds | after: 8 rounds without the 2 stalled runs |
|---|---|---|---|
| GEMV 1x1 | 1.094 | 1.015 (0.55-1.23) | 1.015 (0.95-1.15) |
| GEMV 10x10 | 1.080 | 1.027 (0.98-1.09) | 1.027 (0.98-1.09) |
| GEMV 32x32 | 0.997 | 1.011 (0.98-1.04) | 1.011 (0.98-1.04) |
| GEMV 256x256 | 1.032 | 0.992 (0.95-1.09) | 0.992 (0.95-1.09) |
| GEMM 10x10 | 1.031 | 1.011 (0.95-1.03) | 1.011 (0.95-1.03) |
| GEMM 32x32 | 0.995 | 0.986 (0.94-1.03) | 0.983 (0.94-1.03) |
| scal n = 16 | - | 0.984 (0.93-1.07) | 1.015 (0.93-1.07) |
| axpy n = 16 | - | 1.027 (0.86-1.20) | 1.027 (0.90-1.09) |
| inner n = 16 | - | 0.988 (0.96-1.07) | 1.003 (0.96-1.07) |

**Verdict.** The per-call regression is gone. GEMV 1x1 went from 1.094 to 1.015, GEMV 10x10 from 1.080 to
1.027 and GEMM 10x10 from 1.031 to 1.011, and the other rows are 0.98-1.03. All of these are within the
noise of the pairing (per-round 0.93-1.09, apart from the two stalled runs). The descriptor of GEMV 10x10 is
the same as that of 1x1 (rank-1 rows and columns), so the remaining 2.7 % there is not descriptor work. Its
normaliser, the Lean `mulAddStrided`, changed with s17's reorder (0.958 old → new in the close-out batch).
The descriptor itself is still an `Array Nat` per call (known leftover). (Phase 7 `### s18`: against `fe103be` the per-call cost was still about 10 ns at 1x1 and 10x10; it was removed there by inlining the first level of `HTuple.pushTo`/`pushAllTo`.)

### s19b: Phase 4 close-out: benchmarks

#### Benchmarks after (old = baseline 2ae417a, new = this worktree)

**Reuse of the close-out measurements.** The floor, fma, doubleDouble and tensorOps tables below are the
measurements of the reverted close-out attempt (2026-10-25, 14:41-15:09 and 15:10-15:15). They measured
the library of s18 (`0ee0254`), before the descriptor fix of s19a. That fix changed only
`HTuple.pushAllTo` and `Tensor.Layout.pushTo`, and these four benchmarks share the s18 code with the final
state:
- `grep -rn 'pushTo\|pushAllTo' NumLean Benchmarks --include=*.lean` finds them only in their definitions
  (`Data/HTuple/Basic.lean`, `Data/Tensor/Layout.lean`) and in
  `Data/Scalars/Complex64/NativeTensorAlgebra.lean`.
- After `lake build floorBenchmark fmaBenchmark doubleDoubleBenchmark tensorOpsBenchmark` at the final
  state, `.lake/build/ir/Benchmarks/{Floor,Fma,DoubleDouble,TensorOps}Benchmark.c` reference none of
  `tensorDotNative`, `tensorGemvNative`, `tensorGemmNative`, `HTuple_pushTo`, `HTuple_pushAllTo`,
  `Layout_pushTo` (0 matches each).
- The function-level comparison against the baseline (below) gives the same counts at the final state as
  in the attempt.

So nothing was re-measured for these four. Complex64Gemv is the exception: its 'after' numbers are the
after-fix tables of s19a (6 + 4 rounds, native ÷ Lean pooled 0.98-1.03 per row). The attempt's
Complex64Gemv batch-1 runs are the record of the regression, also in s19a.

**Method.** `git archive 2ae417a | tar -x` into `/tmp/s19/base` (outside the repository), with this
worktree's `Benchmarks/TensorOpsBenchmark.lean` (the s1 rows) copied in, `.lake/packages` symlinked to the
shared `packages` and this worktree's `.lake/build` copied, so only NumLean modules recompiled (`lake build
--no-build Mathlib`: "All targets up-to-date"; Mathlib was not rebuilt). `c/`, `lakefile.lean`,
`lake-manifest.json` and `lean-toolchain` are unchanged since `2ae417a`, and `libNumLeanNative.so` of both
trees is byte-identical (`sha256sum`). `floorBenchmark` (args `4000000 8 order`), `fmaBenchmark` and
`doubleDoubleBenchmark` (`1000000 16 order`), `complex64GemvBenchmark` and `tensorOpsBenchmark` were built
in both trees. 6 rounds; in each round every benchmark runs old and new back to back, the pair order
alternates (odd rounds old first), each run pinned with `taskset -c 11` and started after a gate (CPUs 10
and 11 at most 5 % busy over 3 s and 1-minute load below 10). All 60 runs passed the gate (load 0.65-9.6).
Two runs have wall ≫ user: round 1 `fmaBenchmark` old (7.5 s wall, 4.1 s user; my unpinned code-check
scripts overlapped it) and round 2 `tensorOpsBenchmark` new (15.2 s / 12.8 s). Both are kept in the tables.
Wall time per run, s (old/new by round): floor 18.0/15.7, 14.8/14.8, 14.7/15.3, 15.5/15.1, 14.7/14.3,
15.8/16.2; fma 7.5/4.0, 3.8/3.8, 3.4/3.3, 3.3/3.5, 3.3/3.2, 3.7/3.8; doubleDouble 13.4/13.1, 12.0/11.7,
11.6/12.0, 11.6/11.2, 11.5/12.7, 11.6/12.1; complex64Gemv 4.1/3.5, 3.1/3.3, 3.0/3.0, 2.9/3.0, 3.7/3.2,
3.0/3.0; tensorOps 12.9/13.5, 13.1/15.2, 12.4/12.9, 12.3/12.2, 13.7/14.4, 12.4/13.5.

Cells: the median over the rounds of each tree's printed value, and the paired ratio = per-round new/old
(below 1: new is faster), median with (min-max). Floor, Fma and DoubleDouble print two sides per row, the
reference `base` (a body written in the benchmark, the same code in both trees) and `new` (the library
path); the paired ratio of `base` measures the noise of the pairing itself. Complex64Gemv prints the generic
Lean loop (`Lean impl` / `complex route`) and the native kernel; TensorOps prints `median us` and `min us`.

##### floorBenchmark (6 rounds)

| row | base (old body, ref): old med | new med | paired new/old med (min-max) | new (ROps): old med | new med | paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| random signs, \|x\| < 1e6 / floor Float | 3.832 | 3.824 | 0.984 (0.94-1.02) | 1.156 | 1.126 | 0.967 (0.94-1.02) |
| random signs, \|x\| < 1e6 / ceil Float | 3.889 | 3.793 | 0.959 (0.50-1.01) | 1.153 | 1.137 | 0.961 (0.42-1.04) |
| random signs, \|x\| < 1e6 / round Float | 3.955 | 3.934 | 0.992 (0.90-1.01) | 1.315 | 1.293 | 0.992 (0.95-1.01) |
| random signs, \|x\| < 1e6 / floor Float32 | 3.217 | 3.19 | 0.980 (0.92-1.02) | 1.148 | 1.147 | 0.994 (0.94-1.02) |
| random signs, \|x\| < 1e6 / ceil Float32 | 3.153 | 3.142 | 0.993 (0.91-1.05) | 1.147 | 1.157 | 0.987 (0.92-1.10) |
| random signs, \|x\| < 1e6 / round Float32 | 3.542 | 3.523 | 1.000 (0.89-1.02) | 1.351 | 1.318 | 0.964 (0.90-1.04) |
| random signs, \|x\| < 1e6 / floor→Int64 Float | 3.793 | 3.801 | 0.994 (0.82-1.01) | 3.293 | 3.322 | 0.992 (0.82-1.02) |
| random signs, \|x\| < 1e6 / floor→Int64 Float32 | 3.182 | 3.196 | 0.998 (0.83-1.01) | 3.383 | 3.381 | 0.999 (0.81-1.01) |
| random signs, \|x\| < 1e6 / ref Float.floor direct vs ROps.floor | 1.124 | 1.131 | 0.992 (0.85-1.04) | 1.139 | 1.11 | 0.974 (0.85-1.02) |
| random signs, \|x\| < 1e6 / info floorInt (vs old floor, n/100) | 4.211 | 4.232 | 0.984 (0.87-1.04) | 1083 | 1085 | 0.990 (0.85-1.02) |
| random signs, \|x\| < 1e6 / info cellIndex (vs old floor) | 3.872 | 3.834 | 0.989 (0.81-1.01) | 7.752 | 7.262 | 0.943 (0.81-0.97) |
| random signs, \|x\| < 1e6 / cand floorBitsF (base: ROps.floor) | 1.121 | 1.145 | 1.009 (0.88-1.06) | 3.523 | 3.526 | 0.998 (0.85-1.01) |
| random signs, \|x\| < 1e6 / cand ceilBitsF (base: ROps.ceil) | 1.114 | 1.125 | 1.007 (0.87-1.09) | 3.619 | 3.611 | 0.988 (0.86-1.02) |
| random signs, \|x\| < 1e6 / cand roundBitsF (base: ROps.round) | 1.318 | 1.298 | 0.983 (0.90-1.03) | 3.153 | 3.123 | 0.993 (0.87-1.02) |
| random signs, \|x\| < 1e6 / cand floorBitsF32 (base: ROps.floor) | 1.159 | 1.167 | 1.010 (0.91-1.02) | 3.368 | 3.366 | 0.994 (0.90-1.01) |
| random signs, \|x\| < 1e6 / cand ceilBitsF32 (base: ROps.ceil) | 1.17 | 1.143 | 0.983 (0.92-1.03) | 3.666 | 3.697 | 0.999 (0.90-1.03) |
| random signs, \|x\| < 1e6 / cand roundBitsF32 (base: ROps.round) | 1.333 | 1.333 | 0.982 (0.88-1.05) | 3.195 | 3.191 | 0.993 (0.87-1.03) |
| positive, 1 <= x < 1e6 / floor Float | 3.806 | 3.801 | 0.990 (0.84-1.02) | 1.147 | 1.145 | 0.986 (0.86-1.04) |
| positive, 1 <= x < 1e6 / ceil Float | 3.821 | 3.81 | 0.983 (0.82-1.02) | 1.136 | 1.131 | 0.985 (0.85-1.03) |
| positive, 1 <= x < 1e6 / round Float | 3.948 | 3.935 | 0.986 (0.87-1.02) | 1.319 | 1.279 | 0.979 (0.88-1.04) |
| positive, 1 <= x < 1e6 / floor Float32 | 3.199 | 3.216 | 1.003 (0.91-1.02) | 1.171 | 1.152 | 0.985 (0.91-1.04) |
| positive, 1 <= x < 1e6 / ceil Float32 | 3.169 | 3.203 | 1.001 (0.87-1.03) | 1.16 | 1.154 | 0.994 (0.88-1.05) |
| positive, 1 <= x < 1e6 / round Float32 | 3.557 | 3.559 | 0.996 (0.81-1.02) | 1.313 | 1.328 | 0.996 (0.83-1.06) |
| positive, 1 <= x < 1e6 / floor→Int64 Float | 3.81 | 3.807 | 0.994 (0.76-1.01) | 3.313 | 3.303 | 0.990 (0.78-1.01) |
| positive, 1 <= x < 1e6 / floor→Int64 Float32 | 3.218 | 3.215 | 0.991 (0.80-1.00) | 3.413 | 3.411 | 0.989 (0.79-1.02) |
| positive, 1 <= x < 1e6 / ref Float.floor direct vs ROps.floor | 1.14 | 1.132 | 0.967 (0.83-1.02) | 1.135 | 1.123 | 0.983 (0.84-1.01) |
| positive, 1 <= x < 1e6 / info floorInt (vs old floor, n/100) | 4.341 | 4.333 | 0.968 (0.80-1.01) | 895.4 | 903.1 | 0.967 (0.78-1.03) |
| positive, 1 <= x < 1e6 / info cellIndex (vs old floor) | 3.826 | 3.818 | 0.996 (0.70-1.01) | 4.049 | 3.799 | 0.921 (0.67-0.96) |
| positive, 1 <= x < 1e6 / cand floorBitsF (base: ROps.floor) | 1.146 | 1.146 | 0.983 (0.84-1.18) | 3.541 | 3.623 | 1.004 (0.84-1.19) |
| positive, 1 <= x < 1e6 / cand ceilBitsF (base: ROps.ceil) | 1.139 | 1.152 | 1.017 (0.71-1.14) | 3.627 | 3.622 | 0.994 (0.71-1.17) |
| positive, 1 <= x < 1e6 / cand roundBitsF (base: ROps.round) | 1.312 | 1.341 | 1.019 (0.80-1.14) | 3.128 | 3.14 | 1.000 (0.80-1.18) |
| positive, 1 <= x < 1e6 / cand floorBitsF32 (base: ROps.floor) | 1.182 | 1.163 | 0.985 (0.87-1.11) | 3.368 | 3.416 | 1.006 (0.85-1.20) |
| positive, 1 <= x < 1e6 / cand ceilBitsF32 (base: ROps.ceil) | 1.191 | 1.166 | 0.961 (0.89-1.13) | 3.707 | 3.816 | 0.999 (0.87-1.19) |
| positive, 1 <= x < 1e6 / cand roundBitsF32 (base: ROps.round) | 1.347 | 1.359 | 1.005 (0.87-1.08) | 3.211 | 3.342 | 0.988 (0.87-1.15) |

##### fmaBenchmark (6 rounds)

| row | base: old med | new med | paired new/old med (min-max) | new (library): old med | new med | paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| fma map Float (a*b+c vs fma) | 2.099 | 2.175 | 0.966 (0.24-1.12) | 2.084 | 2.133 | 0.977 (0.29-1.11) |
| fma map Float32 (a*b+c vs fma) | 7.164 | 7.816 | 0.981 (0.29-1.13) | 7.181 | 7.824 | 1.003 (0.30-1.11) |
| fma chain Float (a*b+acc vs fma) | 1.185 | 1.281 | 1.013 (0.89-1.11) | 1.141 | 1.231 | 1.036 (0.86-1.13) |
| fma chain Float32 (a*b+acc vs fma) | 4.111 | 4.087 | 0.983 (0.42-1.05) | 4.047 | 4.004 | 0.985 (0.41-1.03) |
| twoSum Float (a+b vs twoSum) | 1.981 | 1.896 | 0.974 (0.41-1.07) | 3.46 | 3.318 | 0.993 (0.47-1.07) |
| twoSum Float32 (a+b vs twoSum) | 6.257 | 6.151 | 0.981 (0.55-1.03) | 9.462 | 9.303 | 0.979 (0.53-1.04) |
| fastTwoSum Float (a+b vs fastTwoSum) | 1.924 | 1.871 | 0.964 (0.48-1.02) | 3.366 | 3.288 | 0.976 (0.65-1.02) |
| fastTwoSum Float32 (a+b vs fastTwoSum) | 6.123 | 6.151 | 0.998 (0.59-1.02) | 9.253 | 9.252 | 0.999 (0.57-1.04) |
| twoProd Float (a*b vs twoProd) | 1.867 | 1.896 | 0.992 (0.44-1.04) | 3.285 | 3.314 | 0.999 (0.58-1.02) |
| twoProd Float32 (a*b vs twoProd) | 6.105 | 6.178 | 1.009 (0.62-1.04) | 9.092 | 9.194 | 1.004 (0.58-1.04) |
| twoSum Float (inlined copy vs library) | 3.18 | 3.215 | 1.000 (0.60-1.07) | 3.17 | 3.187 | 0.996 (0.43-1.08) |
| fastTwoSum Float (inlined copy vs library) | 3.171 | 3.203 | 1.005 (0.56-1.09) | 3.186 | 3.205 | 1.000 (0.60-1.09) |
| twoProd Float (inlined copy vs library) | 3.19 | 3.209 | 1.003 (0.59-1.16) | 3.187 | 3.196 | 0.988 (0.59-1.15) |

##### doubleDoubleBenchmark (6 rounds)

| row | base: old med | new med | paired new/old med (min-max) | new (library): old med | new med | paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| add (xh+yh vs DoubleDouble.add) | 1.708 | 1.631 | 0.986 (0.92-2.15) | 3.805 | 3.611 | 0.987 (0.90-2.04) |
| mulF (xh*y vs DoubleDouble.mulF) | 1.703 | 1.636 | 0.986 (0.89-1.75) | 3.085 | 2.938 | 0.991 (0.90-1.83) |
| mul (xh*yh vs DoubleDouble.mul) | 1.761 | 1.65 | 0.950 (0.88-1.65) | 3.557 | 3.285 | 0.939 (0.90-1.63) |
| add (inlined copy vs library) | 3.814 | 3.586 | 0.980 (0.91-1.61) | 3.793 | 3.57 | 0.979 (0.91-1.66) |
| mulF (inlined copy vs library) | 3.128 | 2.872 | 0.966 (0.90-2.69) | 3.079 | 2.875 | 0.982 (0.89-2.62) |
| mul (inlined copy vs library) | 3.436 | 3.335 | 1.012 (0.87-2.52) | 3.487 | 3.32 | 0.998 (0.88-2.50) |
| add chain (acc+xh vs acc.add x) | 1.037 | 1.001 | 1.026 (0.84-1.86) | 5.283 | 5.012 | 1.009 (0.87-1.73) |
| mulF chain (acc*c vs acc.mulF c) | 0.9776 | 0.9743 | 0.995 (0.85-1.84) | 3.816 | 3.685 | 0.966 (0.87-3.02) |
| mul chain (acc*ch vs acc.mul c) | 0.9917 | 0.964 | 1.013 (0.80-1.84) | 5.161 | 4.975 | 1.007 (0.81-1.67) |
| add chain (inlined copy vs library) | 5.127 | 4.982 | 1.001 (0.87-1.68) | 5.176 | 4.945 | 0.997 (0.88-1.66) |
| mulF chain (inlined copy vs library) | 3.892 | 3.681 | 0.999 (0.86-1.67) | 3.847 | 3.685 | 1.001 (0.86-1.66) |
| mul chain (inlined copy vs library) | 5.263 | 5.04 | 1.001 (0.86-1.65) | 5.294 | 4.996 | 1.003 (0.85-1.65) |

##### complex64GemvBenchmark

See `### s19a`: the before table (native ÷ Lean up to 1.09 at GEMV 1x1) and the after-fix tables
(pooled 1.015 at GEMV 1x1, 1.027 at 10x10, 1.011 at GEMM 10x10, 0.98-1.03 elsewhere).

##### tensorOpsBenchmark (6 rounds)

| row | median us: old med | new med | paired new/old med (min-max) | min us: old med | new med | paired new/old med (min-max) |
|---|---|---|---|---|---|---|
| Float Tensor.ofFn 4096 | 10.29 | 10.42 | 1.005 (1.00-1.03) | 10.23 | 10.2 | 1.006 (1.00-1.06) |
| Float sum x[i] 4096 | 4.534 | 4.604 | 1.009 (1.01-1.14) | 4.488 | 4.574 | 1.011 (0.99-1.17) |
| Float set x[i] := v 4096 | 4.811 | 5.053 | 1.047 (1.04-1.18) | 4.766 | 5.026 | 1.051 (1.04-1.16) |
| Float x + y 4096 | 1.992 | 2.075 | 1.039 (1.00-1.10) | 1.975 | 2.042 | 1.029 (0.99-1.10) |
| Float a • x 4096 | 1.506 | 1.591 | 1.044 (1.00-1.11) | 1.49 | 1.551 | 1.033 (1.01-1.10) |
| Float Axpy.axpy a x y 4096 | 2.017 | 2.126 | 1.043 (1.00-1.12) | 2.004 | 2.099 | 1.035 (1.00-1.10) |
| Float inner Float x y 4096 | 1.902 | 1.984 | 1.047 (0.98-1.12) | 1.887 | 1.922 | 1.030 (0.99-1.08) |
| Float32 sum x[i] 4096 | 4.643 | 4.971 | 1.009 (0.90-1.13) | 4.608 | 4.928 | 1.006 (0.94-1.11) |
| Float32 set x[i] := v 4096 | 4.962 | 5.156 | 1.018 (0.99-1.11) | 4.941 | 5.089 | 1.016 (0.99-1.08) |
| Complex64 sum x[i] 4096 | 4.398 | 4.54 | 1.013 (0.99-1.10) | 4.354 | 4.517 | 1.018 (1.00-1.09) |
| Complex64 set x[i] := v 4096 | 5.137 | 5.486 | 1.055 (0.98-1.10) | 5.109 | 5.382 | 1.038 (0.99-1.09) |
| Complex64 x + y 4096 | 3.758 | 4.136 | 1.112 (0.99-2.00) | 3.729 | 4.095 | 1.102 (0.99-1.56) |
| Complex64 c • x 4096 | 3.095 | 3.508 | 1.128 (1.00-1.94) | 3.072 | 3.383 | 1.094 (1.00-1.81) |
| Complex64 r • x 4096 | 1.833 | 2.043 | 1.110 (0.99-1.88) | 1.818 | 2 | 1.098 (0.99-1.81) |
| Complex64 Axpy.axpy r x y 4096 | 2.89 | 3.11 | 1.077 (1.00-1.96) | 2.87 | 3.065 | 1.065 (0.99-1.89) |
| Complex64 inner Float x y 4096 | 1.73 | 1.842 | 1.064 (1.00-1.97) | 1.716 | 1.817 | 1.057 (1.00-1.93) |
| Complex32 r • x 4096 | 3.112 | 3.315 | 1.048 (1.00-2.05) | 3.099 | 3.272 | 1.045 (0.99-1.89) |
| Complex32 Axpy.axpy r x y 4096 | 4.147 | 4.38 | 1.031 (0.99-1.08) | 4.139 | 4.32 | 1.031 (1.00-1.06) |
| Complex32 inner Float32 x y 4096 | 1.949 | 1.202 | 0.607 (0.56-0.63) | 1.942 | 1.179 | 0.602 (0.56-0.64) |
| Float Tensor.ofFn 1000000 | 2634 | 2713 | 1.025 (0.99-1.09) | 2615 | 2684 | 1.024 (0.99-1.05) |
| Float sum x[i] 1000000 | 1141 | 1197 | 1.056 (1.00-1.22) | 1116 | 1178 | 1.052 (1.01-1.26) |
| Float set x[i] := v 1000000 | 1250 | 1286 | 1.036 (0.99-1.16) | 1239 | 1276 | 1.038 (1.00-1.15) |
| Float x + y 1000000 | 523 | 542.4 | 1.041 (0.98-1.11) | 509.9 | 523.7 | 1.034 (0.98-1.13) |
| Float a • x 1000000 | 398 | 410.8 | 1.026 (0.99-1.10) | 392 | 400.7 | 1.028 (1.00-1.12) |
| Float Axpy.axpy a x y 1000000 | 525.4 | 550.5 | 1.048 (1.00-1.11) | 515.6 | 535.2 | 1.026 (0.99-1.13) |
| Float inner Float x y 1000000 | 469.1 | 475 | 1.023 (0.98-1.22) | 454.4 | 468.5 | 1.043 (1.00-1.23) |
| Float32 sum x[i] 1000000 | 1178 | 1217 | 1.031 (1.00-1.22) | 1169 | 1211 | 1.033 (0.99-1.24) |
| Float32 set x[i] := v 1000000 | 1221 | 1265 | 1.038 (1.01-1.17) | 1207 | 1250 | 1.041 (1.00-1.18) |
| Complex64 sum x[i] 1000000 | 1101 | 1130 | 1.023 (1.00-1.20) | 1081 | 1108 | 1.019 (1.00-1.21) |
| Complex64 set x[i] := v 1000000 | 1275 | 1329 | 1.034 (0.99-1.19) | 1264 | 1303 | 1.021 (0.99-1.19) |
| Complex64 x + y 1000000 | 1454 | 1462 | 1.012 (0.96-1.06) | 1428 | 1430 | 1.006 (0.97-1.06) |
| Complex64 c • x 1000000 | 810 | 863.8 | 1.051 (0.99-1.12) | 798 | 832.6 | 1.031 (0.98-1.16) |
| Complex64 r • x 1000000 | 545.5 | 578.8 | 1.074 (0.99-1.15) | 529.9 | 563 | 1.065 (1.00-1.14) |
| Complex64 Axpy.axpy r x y 1000000 | 1266 | 1304 | 1.020 (0.99-1.12) | 1251 | 1280 | 1.019 (0.99-1.10) |
| Complex64 inner Float x y 1000000 | 900.2 | 925.6 | 1.037 (0.97-1.20) | 878.6 | 904.5 | 1.022 (0.98-1.09) |
| Complex32 r • x 1000000 | 942.1 | 948.7 | 1.019 (0.96-1.08) | 920.3 | 925.7 | 1.015 (0.97-1.13) |
| Complex32 Axpy.axpy r x y 1000000 | 1088 | 1154 | 1.061 (0.99-2.05) | 1059 | 1111 | 1.060 (0.99-1.08) |
| Complex32 inner Float32 x y 1000000 | 474.6 | 338.3 | 0.709 (0.64-1.71) | 463.5 | 322.6 | 0.692 (0.65-1.19) |
| Float matVecMul 256 | 26.76 | 28.84 | 1.071 (0.97-2.17) | 26.4 | 28.46 | 1.069 (0.97-1.90) |
| Float matMul 128 | 1141 | 1195 | 1.054 (0.98-1.11) | 1110 | 1168 | 1.060 (0.98-1.13) |

**TensorOps, second batch.** Batch 1 showed the Complex64 rows at n = 4096 at 1.06-1.13 (above the Float
rows, 1.00-1.05), although their C is unchanged (below). Four more gated rounds of the same two binaries
(order alternating; a fifth round ran ungated under load 19 and was stopped and dropped) gave 0.94-1.01 for
those rows and 0.83-0.96 for the Float rows. Per row, `median us`; batch 1 without the interrupted round 2:

| row (`median us` column) | batch 1, rounds 1, 3-6: med (min-max) | batch 2, rounds 1-4: med (min-max) | pooled med (9 rounds) |
|---|---|---|---|
| Float Tensor.ofFn 4096 | 1.008 (1.00-1.03) | 0.911 (0.82-1.00) | 0.998 |
| Float sum x[i] 4096 | 1.009 (1.01-1.14) | 0.911 (0.80-1.00) | 1.007 |
| Float set x[i] := v 4096 | 1.045 (1.04-1.18) | 0.957 (0.89-1.03) | 1.039 |
| Float x + y 4096 | 1.070 (1.00-1.10) | 0.932 (0.88-1.00) | 0.998 |
| Float a • x 4096 | 1.078 (1.00-1.11) | 0.938 (0.90-1.00) | 1.001 |
| Float Axpy.axpy a x y 4096 | 1.076 (1.00-1.12) | 0.937 (0.88-0.98) | 0.998 |
| Float inner Float x y 4096 | 1.082 (0.98-1.12) | 0.828 (0.77-1.00) | 1.000 |
| Float32 sum x[i] 4096 | 1.009 (1.00-1.13) | 0.814 (0.76-0.99) | 1.003 |
| Float32 set x[i] := v 4096 | 1.034 (1.00-1.11) | 0.935 (0.86-1.00) | 1.001 |
| Complex64 sum x[i] 4096 | 1.028 (0.99-1.10) | 0.904 (0.77-1.07) | 1.006 |
| Complex64 set x[i] := v 4096 | 1.084 (0.98-1.10) | 0.934 (0.83-1.07) | 1.027 |
| Complex64 x + y 4096 | 1.094 (0.99-1.13) | 0.994 (0.82-1.07) | 1.026 |
| Complex64 c • x 4096 | 1.125 (1.00-1.21) | 1.005 (0.86-1.09) | 1.046 |
| Complex64 r • x 4096 | 1.094 (0.99-1.21) | 0.969 (0.82-1.07) | 1.010 |
| Complex64 Axpy.axpy r x y 4096 | 1.068 (1.00-1.19) | 0.950 (0.79-1.08) | 1.015 |
| Complex64 inner Float x y 4096 | 1.056 (1.00-1.10) | 0.942 (0.79-1.09) | 1.019 |
| Complex32 r • x 4096 | 1.045 (1.00-1.09) | 0.897 (0.81-1.06) | 1.015 |
| Complex32 Axpy.axpy r x y 4096 | 1.043 (0.99-1.08) | 0.878 (0.85-1.04) | 1.020 |
| Complex32 inner Float32 x y 4096 | 0.609 (0.56-0.63) | 0.487 (0.46-0.61) | 0.604 |
| Float Tensor.ofFn 1000000 | 1.032 (0.99-1.09) | 0.872 (0.83-1.02) | 1.016 |
| Float sum x[i] 1000000 | 1.074 (1.00-1.22) | 0.922 (0.82-1.10) | 1.037 |
| Float set x[i] := v 1000000 | 1.036 (0.99-1.16) | 0.946 (0.90-1.04) | 1.036 |
| Float x + y 1000000 | 1.062 (0.98-1.11) | 0.964 (0.88-1.01) | 1.007 |
| Float a • x 1000000 | 1.028 (0.99-1.10) | 0.946 (0.91-0.99) | 0.993 |
| Float Axpy.axpy a x y 1000000 | 1.063 (1.00-1.11) | 0.959 (0.89-1.11) | 1.033 |
| Float inner Float x y 1000000 | 1.034 (0.98-1.22) | 0.945 (0.80-1.10) | 1.013 |
| Float32 sum x[i] 1000000 | 1.056 (1.00-1.22) | 0.940 (0.82-1.06) | 1.005 |
| Float32 set x[i] := v 1000000 | 1.040 (1.01-1.17) | 0.934 (0.88-1.09) | 1.036 |
| Complex64 sum x[i] 1000000 | 1.032 (1.00-1.20) | 0.916 (0.85-1.15) | 1.015 |
| Complex64 set x[i] := v 1000000 | 1.035 (0.99-1.19) | 0.946 (0.89-1.09) | 1.033 |
| Complex64 x + y 1000000 | 1.010 (0.96-1.06) | 0.948 (0.87-1.06) | 0.969 |
| Complex64 c • x 1000000 | 1.095 (0.99-1.12) | 0.955 (0.85-1.04) | 0.995 |
| Complex64 r • x 1000000 | 1.117 (0.99-1.15) | 0.923 (0.82-0.98) | 0.993 |
| Complex64 Axpy.axpy r x y 1000000 | 1.018 (0.99-1.12) | 0.919 (0.88-1.01) | 1.006 |
| Complex64 inner Float x y 1000000 | 1.065 (0.97-1.20) | 0.955 (0.80-0.98) | 0.978 |
| Complex32 r • x 1000000 | 1.023 (0.99-1.08) | 0.966 (0.79-1.05) | 1.015 |
| Complex32 Axpy.axpy r x y 1000000 | 1.063 (0.99-2.05) | 0.961 (0.79-1.02) | 1.014 |
| Complex32 inner Float32 x y 1000000 | 0.676 (0.64-1.71) | 0.616 (0.47-0.65) | 0.650 |
| Float matVecMul 256 | 1.071 (0.97-2.17) | 0.946 (0.71-1.00) | 0.998 |
| Float matMul 128 | 1.033 (0.98-1.09) | 0.975 (0.85-0.99) | 0.993 |

The two batches of identical binaries differ by about 10 % in both directions: this is between-run drift
of the P-core clock, not code. The data placement is also the same: an `LD_PRELOAD` wrapper of
`numlean_complex64_real_scal`/`real_dot` printed the data address of every tensor modulo 64 and 4096 as 24
in both binaries (page-aligned allocation plus the 24-byte header). Pooled over 9 rounds every TensorOps row
is 0.97-1.05 except the Complex32 inner product.

**Verdict per benchmark.**
- Floor: no regression. The library rows' paired ratios are inside the band of the reference (`base`)
  rows. The `cellIndex` rows are faster (0.92-0.94, s6: the generic body is inlined into the loop).
- Fma: no regression (library rows 0.98-1.04, reference rows 0.96-1.01; the C is identical).
- DoubleDouble: no regression (0.94-1.01 library, 0.95-1.03 reference; the C is identical).
- TensorOps: no regression. Pooled over 9 gated rounds, every row is 0.97-1.05; batch 1 alone showed the
  Complex64 n = 4096 rows at 1.06-1.13, which the second batch of the same binaries (0.94-1.01) shows to
  be between-run drift, with identical C and identical data placement. The Complex32 inner product is
  faster, 0.60-0.69 (four lanes, s16).
- Complex64Gemv: a per-call regression of the native kernels from s15 (+8-9 % at GEMV 1x1/10x10, +3 % at
  GEMM 10x10) was found and fixed in s19a; after the fix every row is within 3 % (native ÷ Lean pooled),
  and the native and Lean loops are unchanged.

#### C comparison of the benchmark modules

Re-checked at the final state (after s19a), with the same counts as in the attempt.
`Complex64GemvBenchmark.c` was compared again after the fix: still 113 of 115 identical (s19a does not
touch the benchmark C).

`.lake/build/ir/Benchmarks/*.c` of both trees, split into functions, temporaries renumbered, compared:

- `FmaBenchmark.c` (223 functions) and `DoubleDoubleBenchmark.c` (125): identical.
- `FloorBenchmark.c`: 476 of 478 identical; the `sumCellIndexG` and `sumFloorIntG` loops differ, because
  the generic `IEEEBinary.cellIndex` body is inlined into the loop now (s6), plus one new
  `lean_float_once` initialiser for its `1.0`.
- `Complex64GemvBenchmark.c`: 113 of 115 identical; `mulAddStrided` (GEMV rows) and `axpyStrided` (complex
  route of axpy) contain the same operations in another order: the offset `+ 8` of `im` is computed after
  the read of `re`, from the product route of the `Complex64` `ByteRepr` instance (s17).
- `TensorOpsBenchmark.c`: the Complex32 real-action functions of the baseline (`realScal32`, `realAxpy32`,
  `realDot32Impl` specialisations) are replaced by the generic ones (`Buffer.mapUIdx.loop`/`ofUFn.loop`
  specialisations, `realInnerLoop`, s16), with the same element loops up to names; the four-lane loop is
  new. In the Complex32 rep loops the per-call setup (`(nI * nX).toUSize`, the size test) is now inline
  where the baseline called a separate specialisation. `benchFloat`, `benchFloat32`, `benchComplex`,
  `benchLinearAlgebra` and `axpyStrided` differ only in the order of join-point assignments (`benchComplex`
  also the `re`/`im` reorder above); the six Complex64 real-action calls are the same
  `numlean_complex64_real_*` calls.
- `libNumLeanNative.so`: byte-identical.

#### Code checks

Run on the final build (after s19a):
- `python3 -I Benchmarks/fmaCodeCheck.py`: exit 0. `FmaBenchmark` has 55 and `DoubleDoubleBenchmark` 11
  specialised loop functions, and all 66 are `ok`. Every loop whose C calls `fma` has as many `vfmadd`-like
  instructions as `fma` calls, there are no `fma`/`fmaf` calls to libm, and no other loop has a fused
  instruction.
- `python3 -I Benchmarks/doubleDoubleLoopCheck.py`: exit 0. All 10 element loops of `DoubleDoubleBenchmark`
  (`map2to1`, `map3to2`, `map4to2`, `chain1`, `chain2` specialisations) have a clean loop body. The exit
  branches allocate the result once per call (one `lean_alloc_ctor`, plus two `lean_box_float` for
  `chain2`), and `chain2@spec__9` is a wrapper without a loop.

#### Gate checks

Run on the final state (2026-10-25, after s19a–s19c):
- `lake build NumLeanAll Tests` passes (3792 jobs) with no `warning:` or `error:` line. The only
  messages are 104 `info` lines replayed from `#synth`/`#check` in `Tests.AdjointSpace`,
  `Tests.RealModel`, `Tests.ComplexModelDiamonds`, `Tests.Rounding` and `Tests.VectorSpaceDiamonds`.
- `lake exe tests`: exit 0, prints `tests done!`. The native `Complex64` kernels are bit-exact.
- `#guard_axioms` and the audit pass. `lake build Tests.ExactnessAxioms Tests.Audit` succeeds. These are
  the `#guard_axioms` checks of `Tests/ExactnessAxioms.lean` and the `#audit_numlean_axioms` check of
  `Tests/Audit.lean` (only `propext`, `Classical.choice`, `Quot.sound`), both part of `lake build Tests`.
- `NumLean.lean` imports all 283 `.lean` modules under `NumLean/` and no absent one; it needed no change.
- All 1572 `import` lines of the 387 files in `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`,
  `Tests.lean` and `NumLeanAll.lean` resolve to a file of the repository or of a dependency (the
  toolchain's `src/lean`, the shared packages). The root file `ProbeRowMajor.lean` is not a target and
  is not in these paths; its broken import is an open item (below).
- `python3 -I Benchmarks/fmaCodeCheck.py` and `python3 -I Benchmarks/doubleDoubleLoopCheck.py`: exit 0
  (see Code checks above).

### Phase 4: removed and moved names (old → new), for Phase 7's table

All in namespace `NumLean` unless written otherwise; "deleted" means no replacement name (the
replacement is said in words). No aliases were kept.

| old | new | step |
|---|---|---|
| `Float.ofRat`, `Float.exactFloor`, `Float.exactCeil`, `Float.exactRound`, `Float.floorInt`, `Float.two63`, `Float.exactFma`, `Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`, `Float.ofScientific_error_le`, `Float.isFinite_pi`, `Float.pi_error_le` | the same names in `NumLean.Float64` | s2 |
| `Float.cellIndex`, `Float32.cellIndex` | deleted: `ROps.cellIndex` is `IEEEBinary.cellIndex` of the format primitives | s2, s6 |
| instances `instROpsFloat`, `instIEEEBinaryFloat`, `instLawfulRoundingROpsFloat`, `instAxpyFloat`, `instFieldOpsFloat`, `instLawfulRoundingTensorRingOpsBufferFloat`, `instRCOpsFloatComplex64`, `instSMulFloatComplex64` (scalar), `instLawfulRoundingComplexTensorRingOpsBufferComplex64Float` | the same with `Float64` (`instROpsFloat64`, …) | s2 |
| `LawfulRoundingROps.zero_add_exact`, `neg_exact`, `abs_exact`, `max_exact`, `min_exact`, `floor_exact`, `ceil_exact`, `round_exact`, `sub_floor_exact`, `floorInt_exact`, `cellIndex_exact` (fields and theorems) | `toReal_zero_add`, `toReal_neg`, `toReal_abs`, `toReal_max`, `toReal_min`, `toReal_floor`, `toReal_ceil`, `toReal_round`, `toReal_sub_floor`, `floorInt_eq`, `cellIndex_eq` | s4 |
| `IEEEBinary.*_exact` theorems (same list) | `IEEEBinary.toReal_*`, except `IEEEBinary.floorInt_exact` → `IEEEBinary.floorInt_eq_floor_toReal` | s4 |
| `Rounding.IsRoundingModel.zero_add_exact` (field) | `toReal_zero_add` | s4 |
| `cellIndex_eq_clamp_floor` (`Rounding/LinearInterp.lean`) | `LawfulRoundingROps.cellIndex_eq_clamp_floor` (`Interfaces/Rounding/ROps.lean`) | s6 |
| private `Float64.ofNat_small`, `Float32.ofNat_small` (`*/Rounding.lean`) | deleted: `IEEEBinary.ofScientific_error_le_of_table` | s7 |
| private `Float.Model.UnpackedFloat.sub_spec` | deleted: `UnpackedFloat.sub_eq_add_neg` and the `add` lemmas | s8 |
| private `mul_finite_err`, `div_finite_err` (`IEEE/OfScientific.lean`) | deleted: `UnpackedFloat.toReal_mul_finite_error_le`, `toReal_div_finite_error_le` | s9 |
| `UnpackedFloat.mul_finite_isCanonical`, `toReal_mul_finite_error_le`, `div_finite_isCanonical`, `toReal_div_finite_error_le` in `IEEE/OfScientific.lean` | same names, in `IEEE/Ops.lean` | s9 |
| `UnpackedFloat.isFinite_round`, `unpack_pack_finite_of_lt` (`IEEE/OfScientific.lean`) | same names, in `IEEE/Ops.lean` and `IEEE/Pack.lean` | s9 |
| `one_le_precision`, `two_le_precision`, `unitRoundoff_eq_zpow` (`IEEE/ErrorFree.lean`), `abs_toReal_le_maxFinite`, `maxFinite_nonneg` (`IEEE/Exact.lean`) | same names, in `IEEE/Binary.lean` | s10 |
| `DoubleDouble.ofF`, `toReal_ofF`, `isNormalized_ofF` | `DoubleDouble.ofFloat`, `toReal_ofFloat`, `isNormalized_ofFloat` | s11 |
| `ratToUnpackedFloat` | `Float.Model.UnpackedFloat.ofRat` | s12 |
| `ofBits64`, `ofBits32` | `bitsValue64`, `bitsValue32` | s12 |
| `toReal_float_ofBits`, `toReal_float32_ofBits` | `Float64.toReal_ofBits`, `Float32.toReal_ofBits` | s12 |
| `Complex64.signBit`, `Complex64.copySign`, `Complex32.signBit`, `Complex32.copySign` | `Float64.signBit`, `Float64.copySign`, `Float32.signBit`, `Float32.copySign` | s13 |
| `npowRecComplex64`, `zpowRecComplex64`, Complex32's `NumLean.npowRec`, `NumLean.zpowRec` | deleted: Mathlib's `npowBinRec`, `zpowRec` (repeated squaring) | s13 |
| `toComplex_complex`, `ofComplex_complex` | `RCOps.toComplex_eq_self`, `RCOps.ofComplex_eq_self` | s14 |
| `RNorm.ofNorm` in `Real/Algebra.lean` | same name, in `Interfaces/Algebra/RNorm/Lawful.lean` | s14 |
| `Complex64.pushIndex`, `Complex64.pushStrides` | `HTuple.pushTo`, `HTuple.pushAllTo`, `Tensor.Layout.pushTo` | s15 |
| modules `Data/ArrayType/Impl/TensorType`, `Data/ArrayType/Impl/TensorAlgebra`, `Data/Scalars/Complex64/Impl/TensorAlgebra` | `Data/ArrayType/StridedTensorType`, `Data/ArrayType/StridedTensorAlgebra`, `Data/Scalars/Complex64/NativeTensorAlgebra` | s15 |
| `Tensor.instSMulFloatComplex64`, `Tensor.instAxpyFloatComplex64`, `Tensor.instInnerFloatComplex64` | `Tensor.instSMulRealComplex64`, `Tensor.instAxpyRealComplex64`, `Tensor.instInnerRealComplex64` | s16 |
| `Tensor.instSMulFloat32Complex32Tensor`, `instAxpyFloat32Complex32Tensor`, `instInnerFloat32Complex32Tensor` | generic `Tensor.instSMulReal`, `Tensor.instAxpyReal`, `Tensor.instInnerReal` | s16 |
| `Tensor.realScal`, `Tensor.realAxpy` (Complex64, native) | `Complex64.realScal`, `Complex64.realAxpy`; the `Tensor.` names are now the generic defs | s16 |
| `Tensor.realDot` | `Complex64.realInner` (native) / `Tensor.realInner` (generic) | s16 |
| `Tensor.realScal32`, `realAxpy32`, `realDot32` | `Tensor.realScal`, `realAxpy`, `realInner` | s16 |
| `Tensor.realDot32Loop`, `Tensor.realDot32Impl` | deleted: `Tensor.realInnerLoop`, `Tensor.realInnerImpl` | s16 |
| `Tensor.realScalNative`, `realAxpyNative`, `realDotNative` | `Complex64.realScalNative`, `realAxpyNative`, `realInnerNative` | s16 |
| `Tensor.ofBytesUnchecked`, `Tensor.elemCount` | `Complex64.ofBytesUnchecked`, `Complex64.elemCount` | s16 |
| `Tensor.size_data_complex64`, `Tensor.size_data_complex32` | deleted: `x.size_data` | s16 |
| module `Data/Scalars/Complex32/RealAction` | deleted: `Data/Tensor/Algebra/RealAction` (generic) | s16 |
| private `congrArgTwo` (`ByteRepr/Scalars.lean`) | deleted: core's `congr`/`congrArg` (`congrArg₂` is Batteries') | s17 |
| `Complex64.read`, `write`, `uread`, `uwrite`, `readImpl`, `writeImpl`, `ureadImpl`, `uwriteImpl` and the `Complex32` ones | deleted: `ByteRepr.ofEquiv` of the product instance | s17 |
| `readUInt16_congr`, `readUInt32_congr`, `readUInt64_congr`, `readFloat32_congr`, `readFloat_congr` | deleted (no users; the `_congr_offset` lemmas stay) | s18 |

New public names of the phase (not renames): `IEEEBinary.ofUnpacked₁`/`ofUnpacked₃`,
`Float64.unpack`/`pack`, `Float32.unpack`/`pack` (s5); `IEEEBinary.cellIndex` (s6);
`IEEEBinary.pow10Mantissa`, `pow10Exponent`, `toReal_of_unpack_eq_pow_ten`,
`ofScientific_error_le_of_table`, `abs_toReal_sub_le_of_unpack_eq` (s7);
`UnpackedFloat.sub_eq_add_neg`, `toReal_aligned_add` (s8); `IEEEBinary.unitRoundoff_le_two_zpow_neg`
(s10); `HTuple.pushTo`, `pushAllTo`,
`Tensor.Layout.pushTo` (s15); `Tensor.realScal`, `realAxpy`, `realInner`, `realInnerLoop`,
`realInnerImpl`, `instSMulReal`, `instAxpyReal`, `instInnerReal`, `Complex64.realScal`, `realAxpy`,
`realInner` (s16); `ByteRepr.ofEquiv` (s17); `readLE_writeLE_of_lt` (s18).

Kept on purpose (grep hits that are not leftovers): `Float.Model.UnpackedFloat.round_exact` (model
lemma, s4), the core names `Float.ofBits`, `Float.Model`, …, the C binding
`Complex64.Native.realDot` (its Lean wrapper is `Complex64.realInner`), the local binder `ofF` in
`Tests/ComplexFunctions.lean`.

**Grep of the old names** (2026-10-25, final state after s19a): the 39 patterns of the table, including the
old module paths `Data/ArrayType/Impl/…`, `Complex64/Impl/…`, `Complex32/RealAction` and the old instance
names, searched with `grep -rnP` over `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` and
`NumLean/Interfaces/README.md`. Result: empty except for the names kept on purpose:
`UnpackedFloat.round_exact` (5 hits in `IEEE/Ops.lean`, `IEEE/OfScientific.lean`), the local binder `ofF`
(20 hits, all in `Tests/ComplexFunctions.lean`) and the binding `Complex64.Native.realDot` (6 hits).

#### Phase 4: account of every finding

| finding | status | where |
|---|---|---|
| S1 | done, adapted. The cell-index body exists once (`IEEEBinary.cellIndex`); the per-type `Float64.cellIndex`/`Float32.cellIndex` are deleted. The finding's "drop the field `cellIndex_def`" is not done: `ROps Float64`/`Float32` set `cellIndex` from the generic body, and `IEEEBinary F` requires `ROps F`, so the field stays as an `rfl` equation stated through `IEEEBinary.cellIndex`; `two63`/`unpack_two63` stay because both instances need the constant. | s6 |
| M7 (`cellIndex_eq_clamp_floor` part) | done: `LawfulRoundingROps.cellIndex_eq_clamp_floor` in `Interfaces/Rounding/ROps.lean`. The other M7 items are not Phase 4's. | s6 |
| S4 | done: one generic real action (`Data/Tensor/Algebra/RealAction.lean`), Complex64 kernels attached by `implemented_by`; Complex32's inner product now sums in the four lanes (owner decision 4). | s16 |
| S5 | done: `IEEEBinary.ofUnpacked₁`/`ofUnpacked₃`. | s5 |
| S7 | done: generic decimal-literal and π lemmas in `IEEE/Binary.lean`. | s7 |
| S8 | done: `UnpackedFloat.sub_eq_add_neg`, all `sub` lemmas from `add`; no definition changed. | s8 |
| S9 | done: finite `mul`/`div` lemmas primary in `IEEE/Ops.lean`. | s9 |
| S14 | done: `DoubleDouble.normalize_spec` derived from `normalize_spec_of_exponent_le`. | s11 |
| S17 | done: `Float64.signBit`/`copySign`, `Float32.signBit`/`copySign`. | s13 |
| S18 | done, both options taken: descriptor helpers are `HTuple.pushTo`/`pushAllTo`/`Tensor.Layout.pushTo`; the `Impl/` folders (also `Data/ArrayType/Impl/`) are renamed to `Strided*`/`Native*` files. s15 made the native `Complex64` calls slower per call: about 8-14 ns, +9 % at GEMV 1x1, from a non-inlined `Layout.pushTo` and an extra call per stride axis. s19a fixed this (`@[inline] Layout.pushTo`, leaf case of `pushAllTo` unfolded), and every row is within 3 % of the baseline again. | s15, s19a |
| S20 | done, adapted: `RNorm.ofNorm` moved to `Interfaces/Algebra/RNorm/Lawful.lean`, not to `RNorm.lean` (which imports nothing and would need Mathlib's `Norm`). | s14 |
| S21 | done: precision and `maxFinite` facts in `IEEE/Binary.lean`. | s10 |
| S22 | done: `IEEEBinary.unitRoundoff_le_two_zpow_neg`. | s10 |
| S23 | done: `toReal_roundToIntMagic_of_not_tie` concludes `= round (toReal x)`. | s10 |
| S24 | done: Mathlib's `npowBinRec`/`zpowRec`; the `log(n)` TODOs are closed. Run-time change (repeated squaring) recorded, new `Tests/ComplexPow.lean`. | s13 |
| S25 | done: `Float64` in signatures, instance heads and docstrings; exceptions are the Init-only modules (`ByteRepr/Native.lean`, `FastLiterals.lean`, `FmaNative.lean`, `Complex64/NativeKernels.lean`), core names, the `abbrev` itself and the name literal `` `Float `` of `scalarCandidates`. | s2, s3 |
| S26 | done, one exception: `IEEEBinary.floorInt_exact` → `IEEEBinary.floorInt_eq_floor_toReal` (the name `floorInt_eq` is a class field). Unrelated `_exact` names kept (see s4). | s4 |
| S27 | done: `UnpackedFloat.ofRat`, `bitsValue64/32`, `Float64/Float32.toReal_ofBits`. | s12 |
| S28 | done: `DoubleDouble.ofFloat`, `toReal x.hi` spelling. | s11 |
| S29 | done: `RCOps.toComplex_eq_self`, `RCOps.ofComplex_eq_self` (`@[simp]`). | s14 |
| S30 | done by S4, adapted: `realDot32Loop` is gone; the generic `realInnerLoop` stays tail-recursive because a `for_all_fast` version returns its four lanes as an `MProd` (3 constructors and 4 boxes per call), measured on the C. | s16 |
| S31 | done: the Complex64 `LawfulRoundingComplexTensorRingOps` instance is one term. | s14 |
| T18 | done: `ByteRepr.ofEquiv`; Int instances one line; Complex instances `ofEquiv` of the product instance (chosen by the C, the pair builder gave the same C and was not kept); `congrArgTwo` deleted. | s17 |
| T19 | done: `readLE_writeLE_of_lt`; unused `_congr` family deleted. | s18 |

Open items for later phases:
- The native `Complex64` dot, gemv and gemm still build a descriptor `Array Nat` per call
  (`HTuple.pushTo`, `HTuple.pushAllTo`, `Tensor.Layout.pushTo`). Since s19a their call structure is the
  baseline's (`pushTo` per shape/index/offset, `pushAllTo` per stride tuple, `Layout.pushTo` inlined). A
  change to these helpers must re-check `tensor*Native` in the library C
  (`.lake/build/ir/NumLean/Data/Scalars/Complex64/NativeTensorAlgebra.c`, not only the benchmark C, which
  does not contain them) and the GEMV 1x1/10x10 rows of `complex64GemvBenchmark`, normalised as in s19a.
- `readLE_congr` is used only by itself (s18): Phase 5 (ByteRepr) decides whether it stays.
- Kept names that Phase 7's naming pass may revisit: `Float.Model.UnpackedFloat.round_exact`,
  `ofNat_exact`, `ExtendedMantissa.approximates_exact`, `conclude_exact`, `accurateDWPlusDW_bound_exact`,
  `isNaN_eq_false_of_isFinite` (s4).
- The real action on complex tensors and complex powers have no rounding law (docstrings, README "not
  covered").
- `IEEEBinary` keeps the fields `two63`, `unpack_two63`, `cellIndex_def` (S1 adapted, s6).
- The Init-only modules keep `Float` (S25 exceptions, s2/s3).
- The new generic lemmas `IEEEBinary.ofScientific_error_le_of_table` and
  `IEEEBinary.toReal_of_unpack_eq_pow_ten` (`IEEE/Binary.lean`, s7) write `(format F).mantissaBits`; the
  existing name `precision F` reads better. Phase 7 respells them (statement-only change; no run-time
  effect).
- The stale root file `ProbeRowMajor.lean` (imports the absent `Tests.FloatArrayTensorBenchmark`, built
  by no target) is for the owner or Phase 7 to delete; it is outside the paths of the phase steps.

## Phase 5: Tensor, ArrayType, Buffer, ByteRepr [done]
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

Status: all items are done (s1–s27, 2026-10-28); the full build, `lake exe tests`, the removed-names grep and the benchmarks (`### s26`, no row above noise) pass; see `## Phase 5 decisions`. Open items for later phases are the last list of that section. The gate review passed (2026-10-29).

## Phase 5 decisions [done]

### s1: baseline (2026-10-25)

**Baseline commit.** `40fffb0` (Phase 4 gate). The library is unchanged by s1 (only
`Benchmarks/TensorOpsBenchmark.lean` and this note).

**Method of the close-out comparison** (the Phase 4 one): `git archive 40fffb0 | tar -x` into a scratch
directory outside the repository, `.lake/packages` symlinked, an existing `.lake/build` copied, Mathlib
never rebuilt; the final `Benchmarks/TensorOpsBenchmark.lean` is copied into it, the five benchmarks are
built in both trees, and the old and new executables are run interleaved, pinned with `taskset -c 11`
and load-gated, as in the Phase 3 s1 and Phase 4 s19b notes (4 rounds, alternating order, a gate that
waits for CPUs 10 and 11 to be idle and for a low 1-minute load; `LD_LIBRARY_PATH=.lake/build/lib` when
a binary is started directly).

**New rows** of `Benchmarks/TensorOpsBenchmark.lean`, for run-time code that Phase 5 changes. They use
only `Tensor.ofFn`, `Tensor.toView`, `Tensor.mkView`, `View.toInjective`, `FinHTupleMap` layout
constructors (`strided1D`, `sndMap`, `fstMap`, `pair`, `prod`), `x[i]`, `x[i] := v`, `+`, `*ᵥ`, and the
`View.dot` method; no declaration that a Phase 5 step renames (`Tensor.writeBlock`, `View.extractMap`,
the Tensor/View mixed `VMul` instances and `Tensor.vecMatMul`-style names are not mentioned), so the
identical file runs before and after the phase. The mixed Tensor/View `*ᵥ` is not used: the operands
are `View`/`View`, with `Tensor.toView.toView` for the dense one. Helpers added: `hhEntry`
(`householder` is now defined from it, same values), `mkRows`, `sumRows`, `setRows`, `stridedLayout`,
`transposeLayout`, `stridedBase`, `stridedHouseholder`, `transposedHouseholder`.

- (a) T10, whole rows of a tensor of tensors, `x[i] := row` with `x : Tensor (Float^[k]) (Fin n)`
  (today `Tensor.writeBlock`): `Float^[4] set x[i] := row` (`n = 4096`, 2000 reps) and
  `Float^[64] set x[i] := row` (`n = 1024`, 2000 reps). The written row alternates between two tensors.
- (b) T11, `InjectiveView` `+` with a strided `View` operand and `View.dot` on strided views, on
  `128 × 128` views of `256 × 256` tensors (rows and columns `0, 2, …`; 400 reps):
  `Float  inj.view + strided` (contiguous destination view), `Float  strided + strided` (strided
  destination, strided operand), `Float  View.dot strided`, `Float  View.dot transp.` (transposed
  layout against a dense view).
- (c) T12, `*ᵥ` with `View`/`View` operands (vector rows at `n = 128`, matrix rows at `128`, the size of
  the existing `matMul` row; the existing `matVecMul` row has `256`): `Float  View mat*ᵥvec strided` (strided `A`, 400 reps),
  `Float  View mat*ᵥvec transp.` (transposed layout), `Float  View mat*ᵥmat strided` and
  `Float  View mat*ᵥmat transp.` (5 reps). The strided matrices embed `householder n` on the even rows
  and columns of a `2n × 2n` tensor, the transposed one is the (symmetric) reflection through the
  transposed layout, so the threaded vector and matrix keep their norm. All rows are in
  `benchViews 128 400 128 5`.

The existing rows (`Float`, `Float32`, `Complex64`, `Complex32` at 4096 and 10⁶, `matVecMul`, `matMul`)
are unchanged.

**Build status.** `lake build tensorOpsBenchmark bucketBenchmark copySliceBenchmark bufferBenchmark
complex64GemvBenchmark` succeeds at this commit, without new warnings; nothing under `NumLean/` changed.

**First run of the new rows** (once, `taskset -c 11`, not load-gated, only to check that they execute and
print checksums; median / min µs per repetition, checksum): `Float^[4] set x[i] := row` 30.4 / 30.4,
−15152; `Float^[64] set x[i] := row` 52.3 / 51.6, −3520; `inj.view + strided` 89.4 / 89.3, 358512;
`strided + strided` 93.6 / 89.6, 358976; `View.dot strided` 2035 / 2012, 129; `View.dot transp.` 2200 /
2177, 129; `View mat*ᵥvec strided` 12.3 / 12.3, −6.875; `View mat*ᵥvec transp.` 17.5 / 17.4, −6.875;
`View mat*ᵥmat strided` 2970 / 2963, −16; `View mat*ᵥmat transp.` 3359 / 3356, −16. For comparison, the
same run: `matVecMul` (256) 49.9 / 49.6, `matMul` (128) 2133 / 2119. The `View.dot` rows are
two orders of magnitude slower per element than the dense `inner` (about 120 ns per element): the
strided dot is the general `tensorDot` path, which the plan's T11 does not change; the close-out compares
before/after, not rows against each other.

### s2: one `Nat` block-arithmetic file (T16)

`NumLean/Mathlib/Data/Nat/Block.lean` (namespace `Nat`, no imports; `Interfaces/ArrayType.lean` and
`Data/Buffer/Basic.lean` import it) holds one statement per block-index fact. Core and Mathlib have
only the commuted `Nat.div_lt_of_lt_mul` (`m < n * k → m / n < k`) and
`Nat.mul_add_lt_mul_of_lt_of_lt` (`n * x + y < m * n`), so the block forms are new. Old → new:

| old | new |
|---|---|
| `NumLean.blockComponent_lt`, `NumLean.ArrayType.block_index_lt` | `Nat.mul_add_lt_mul_of_lt_of_lt_right : a < b → c < w → a * w + c < b * w` |
| `Buffer.mul_add_le_mul n h` | `Nat.mul_add_le_mul_of_lt n h : i * n + n ≤ m * n` |
| `Buffer.mul_add_le_of_lt_div` | `Nat.mul_add_le_of_lt_div : i < s / n → i * n + n ≤ s` |
| `Buffer.mul_add_le_or n h` | `Nat.mul_add_le_or_mul_add_le_of_ne n h` |
| `Buffer.add_mul_le_of_le_div n h` | `Nat.add_mul_le_of_le_div n h` |
| `ArrayType.div_lt_of_lt_mul'` | `Nat.div_lt_of_lt_mul_comm : k < n * w → k / w < n` |
| `ArrayType.mod_lt_of_lt_mul'` | `Nat.mod_lt_of_lt_mul : k < n * w → k % w < w` |

All users are ported (`Interfaces/{ArrayType,TensorType}.lean`, `Data/ArrayType/TensorType.lean`,
`Data/Buffer/{Basic,Ops,InPlace}.lean`, `Data/Vector/TensorType/CopyGather.lean`). In
`Data/Tensor/Basic.lean`, `getElem_set_ne` takes the separation of the two offsets from
`Nat.mul_add_le_or_mul_add_le_of_ne` (the 25-line case split and its todo are gone), and
`offset_add_width_le_nI_mul` and `index_lt_size` are one-line applications of the new lemmas. No
definition body changed. `lake build NumLean` succeeds with no new warnings.

### s3: one `USize`/`UInt64` lemma file (T17)

New `NumLean/Mathlib/Data/UInt.lean` (no imports, root namespace; core has no `USize`/`UInt64`
counterpart). Imported by `Interfaces/Fold/RcoNative.lean` and `Data/Buffer/InPlace.lean`.

| old | new |
|---|---|
| `NumLean.UInt64.toNat_add_one_of_lt` | `UInt64.toNat_add_one_of_lt` |
| `NumLean.USize.toNat_add_one_of_lt` | `USize.toNat_add_one_of_lt` |
| `NumLean.Buffer.toNat_add_one_of_lt` | deleted, `USize.toNat_add_one_of_lt` |
| `NumLean.Buffer.toNat_add_of_lt_size` | `USize.toNat_add_of_lt_size` |

### s4: stack-safe `Nat.all`/`Fin` decision lemmas out of `Lookup.lean` (T26, first part)

New `NumLean/Mathlib/Data/Nat/All.lean` (no imports; core has only `Nat.all_eq_finRange_all`).
The iff lemma's body is unchanged; the dead instance had no users, so no run-time change.

| old | new |
|---|---|
| `NumLean.Tensor.nat_all_eq_true_iff_forall_fin` | `Nat.all_eq_true_iff_forall_fin` |
| `NumLean.Tensor.decidableForallFin` | deleted: unused, and core's `Nat.decidableForallFin` (Init/Data/Nat/Lemmas) is the same instance, already tail-recursive through `Nat.all` csimp roots |

### s5: generic `Buffer`/`ByteRepr` facts placed or inlined (T26, second part)

| old | new |
|---|---|
| `Buffer.heq_of_size_eq` | `heq_of_forall_lt_eq` (`NumLean/Mathlib/Logic/HEq.lean`; cannot be `private`, the exposed `liftIdx` body uses it) |
| `Buffer.heq_of_size_eq_of_prop` | `heq_of_forall_pred_eq` (same file; same reason for `liftSize`) |
| `Buffer.read_eq_of_offset_eq` | `ByteRepr.read_eq_of_offset_eq` (`Interfaces/ByteRepr.lean`) |
| `Buffer.congr_usizeFn`, `congr_usizeFn₂` | deleted, inlined as `by congr 1; exact …` |
| `Buffer.read_congr_rel` (private) | deleted, `hab.2 _ _ _` |
| `readLE_congr` | deleted |

Decision on `readLE_congr` (closes the Phase 4 open item): deleted. Since Phase 4 s18 only its own
recursion used it; `readLE_congr_offset` and the class law `ByteRepr.read_congr` cover every use.
Only proofs changed (erased at run time), so the C of `bufferBenchmark` is unchanged up to names;
I did not diff generated C.

### s6: `Buffer.getNat!` (T27)

`Buffer.getNat! (xs : Buffer UInt64) (i : Nat) : Nat := (xs.get! i).toNat` is in `Data/Buffer/Basic.lean`
next to `get!`, with `getNat!_eq` (`rfl`, not `@[simp]`) and `getNat!_ofArray` (`@[simp]`, the one lemma
the tests need to evaluate literals; statements keep `getNat!` as their normal form). Every
`(b.get! i).toNat` in `Data/Tensor/{Lookup,Ragged,Bucket}.lean`, `Tests/Bucket.lean` and
`Tests/BucketScatter.lean` (294 sites) became `b.getNat! i`; `Tensor.offsetNat` and `offsetNat_eq` are
deleted (`Ragged.start`/`finish` read `getNat!`). `Benchmarks/BucketBenchmark.lean` is unchanged: its
`idxAt` is the benchmark's own read through `get!`, and the file must compile at the baseline.

**Attribute.** Four variants were built and compared with the generated C and with `bucketBenchmark`
against the baseline executable (the binary linked at s1, library = `40fffb0`):
- plain `def`, and `@[noinline] def` (one call per read, the `offsetNat` shape): Lookup, Ragged and
  Bucket call `getNat!` for every read, and `bucketBenchmark` is slower than the baseline:
  `LookupMap.mk?` 3.70 → 4.16 ns/entry (+12 %), `Bucketed.mkLinear?` +3…+15 %, `bucketCounts`
  3.0 → 3.7 ns/key (code placement: its C body is identical);
- `@[inline] def` with the body `(xs.get! i).toNat`: Lookup and Bucket are as at the baseline (the
  specialised `getBangImpl` returning `uint64_t`), but `Ragged.start`/`finish`, which are generic in
  the element type, are not specialised: they call the generic `Buffer.getBangImpl___redArg` with the
  `ByteRepr` closures and unbox its `UInt64` result, the problem `offsetNat` was there to avoid;
- chosen: `@[implemented_by getNatBangImpl]`, where `getNatBangImpl` is `@[inline] unsafe` and is the
  body of `getBangImpl` at `UInt64` (`Bytes.ltSizeDiv` test, `ureadElem`, `toNat`), written out so that
  no specialisation is needed. Sound for the reasons of `getBangImpl` (same test, same read).

**C check** (`.lake/build/ir/NumLean/Data/Tensor/{Lookup,Ragged,Bucket}.c`, before: the saved C of the
baseline): in Lookup, Ragged and Bucket there is no call to `getNat!`, and no generic `Buffer.getBangImpl`
(`___redArg` without `_at_…_spec`) any more; `Ragged.start`/`finish` are the bounds test
`i < size / 8` and a `lean_uint64_to_nat` of the `memcpy` read, with no `lean_box_uint64`/
`lean_unbox_uint64` and no call (baseline: a call of `offsetNat`, which called the specialised
`getBangImpl`); the checkers (`LookupMap.decideValid`, `decideOffsetsValid`, `decideCertificate`) read
inline in the `Nat.all` loops instead of calling the specialised `getBangImpl` (`lean_uint64_to_nat`
count 3/5/57 → 3/6/62 for Lookup/Ragged/Bucket; `lean_box_uint64`/`lean_unbox_uint64` count 2/2/5 →
0/2/5, the rest are in the builders and `Inhabited` defaults). The remaining `getBangImpl…_spec` in Ragged and Bucket serve
`offsets.get! 0 = 0` and the builders (`counts.get!`), which are not `getNat!` reads.

**`bucketBenchmark`, baseline against chosen build** (3 rounds, alternating, `taskset -c 11`, load 5-6,
not load-gated; ns per unit, baseline / new; ranges over the rounds): `bucket?` 66-71 / 65-66;
`bucketCounts` 3.0 / 2.78; `bucketOffsets+bucketCursors` 5.54 / 5.54; `bucketMaps` 8.9-9.0 / 8.8-9.1;
`Bucketed.mkLinear?` 53-55 / 53-54; `LookupMap.mk?` 3.69-3.70 / 3.24-3.26; `Tensor.gather` 7.1-7.5 /
7.1-7.2; `Ragged.mk?` 49-52 / 51-54 (the baseline row spans 48-55 across all runs); `Ragged pass
(finish - start)` 8.2-8.3 / 7.7. Checksums equal. The final close-out reruns this with the full
interleaved, load-gated method.

### s7: `LookupMap` with one `valid` field (T22, Lookup)

`LookupMap.Valid m n table` is now a `structure … : Prop` (`@[mk_iff]`) with the fields
`size_eq : table.size = m` and `getNat!_lt : ∀ i : Fin m, table.getNat! i < n`, defined before
`LookupMap`, which has the fields `table` and `valid : Valid m n table` (instead of `table_size` and
`table_bound`). `LookupMap.table_size` is now a `@[simp]` theorem from `valid.size_eq`. `mk?`,
`mk?_eq_some`, `mk?_eq_none`, `get` and `identity` are adapted; `Bucketed.sourceMap`, `Tests/Gather.lean`
(two maps), `Tests/Lookup.lean` use the new field. `decideValid` is `decidable_of_iff' _ (valid_iff m n
table)` with the `∀` decided by the new `Nat.decideForallFin` (`Mathlib/Data/Nat/All.lean`): the
clauses are stated once, in the structure. `Benchmarks/BucketBenchmark.lean` is unchanged (it uses only
`LookupMap.mk?`, whose signature is the same, and must compile at the baseline).

**Deviation from the step text: not `Nat.decidableForallFin`.** With core's instance `decideValid`
compiles to `Nat.decidableForallFin___redArg m (closure)` (the test called through a closure with a
boxed index and a boxed answer) and `bucketBenchmark`'s `LookupMap.mk?` row goes from 3.70 to 23 ns per
entry (3 rounds, 22.9-23.2). So the `∀` is decided by `Nat.decideForallFin`, `@[inline]`,
`decidable_of_iff _ (Nat.all_eq_true_iff_forall_fin p)`: the `Nat.all` loop specialised at the call
site. It is stack-safe the same way (`allTR`).

**C check** (`Lookup.c`): `decideValid` is the size test and a call of the specialised
`Nat.allTR.loop … _at_ …decideValid_spec__0`, a `goto _start` loop whose body is the bounds test, the
`memcpy` read of the `UInt64` (no `lean_box_uint64`/`lean_unbox_uint64`), `lean_uint64_to_nat` and
`lean_nat_dec_lt`; there is no closure and no call per entry.

**`LookupMap.mk?`, baseline `40fffb0` against this step** (`bucketBenchmark`, 4 rounds alternating,
`taskset -c 11`, load 8-16, not load-gated; ns per entry): 3.72 / 3.70 / 3.70 / 3.68 → 3.23 / 3.21 /
3.25 / 3.21 (the s6 build: 3.25 / 3.26 / 3.22 / 3.26): no regression. Other rows as in s6 (`Ragged.mk?`
51-55 against a baseline spread of 48-55; `Ragged.mk?` is untouched by this step).

### s8: `Ragged` (T9, T22, T32)

**Names.** `start_le_end` → `start_le_finish`, `end_le_values` → `finish_le_nValues`;
`start_add_length_le_values` is deleted. New: `Ragged.segmentLength xs i := xs.finish i - xs.start i`,
`start_add_segmentLength : start + segmentLength = finish` and
`start_add_segmentLength_le : start + segmentLength ≤ nValues`. The bound is needed as a term in
`segmentIndex`, `segment` and `segment_layout` (all use `start_add_segmentLength_le`); the equation is
used by `segmentIndex_in_range`. `segmentIndex`, `segmentIndex_in_range`, `segment` and
`segment_layout_apply` are stated with `Fin (xs.segmentLength i)`; `Tests/Ragged.lean` is ported.
`Benchmarks/BucketBenchmark.lean` is unchanged (it spells `r.finish i - r.start i` in its own loop
and must compile at the baseline).

**`OffsetsValid`** is a `structure … : Prop` (`@[mk_iff]`, so `offsetsValid_iff`) with `size_pos`,
`getNat!_zero`, `getNat!_le_getNat!` and `getNat!_le`. The zero test is now `getNat! 0 = 0` (it was
`get! 0 = 0` on `UInt64`), so `Ragged.offset_zero` reads `xs.offsets.getNat! 0 = 0`.
`Bucketed.offsets_valid_for_ragged` is the anonymous constructor (the `UInt64.le_antisymm` detour is
gone). `decideOffsetsValid` is `decidable_of_iff' _ (offsetsValid_iff …)` with the two `∀`s decided by
`Nat.decideForallFin` (see s7: not core's `Nat.decidableForallFin`, which `infer_instance` used here and
which calls the test through a closure).

**C check** (`Ragged.c`): two specialised `Nat.allTR.loop` functions (`goto _start`), no
`lean_box_uint64`/`lean_unbox_uint64`, no `getBangImpl`, no call of `getNat!`, six inline `memcpy` reads.

**`bucketBenchmark`, baseline `40fffb0` against this step** (6 rounds, three binaries interleaved,
`taskset -c 11`, load 7-8, not load-gated; ns per unit): `Ragged.mk?` (the `OffsetsValid` check, per
offset) 48.6-51.1 → 7.6-8.2, i.e. about six times faster: the baseline check went through core's
closure-based `decidableForallFin`, exactly the slow path found in s7. `Ragged pass (finish - start)`
8.04-8.20 → 7.59-7.67 (same as s6/s7). The other rows are within the baseline spread (`bucket?` 64-68 →
60-63, `Bucketed.mkLinear?` 52-56 → 50-54). Checksums equal (4513547829339). The s7 build had
`Ragged.mk?` 51-54, so this is the effect of this step.

### s9: `Bucketed` certificates as structures (T3, T22 Bucket part)

**Reads.** `Bucketed.sourceAt permutation p := permutation.getNat! p` and
`Bucketed.keyAt keys permutation p := keys.getNat! (sourceAt permutation p)` (both `Nat`-valued,
`p : Nat`), `@[macro_inline]` (see the C check). The fields, `toRagged_segment_key`, `sourceMap_get`
and the tests are stated with them.

**`Certificate`** is a `structure … : Prop` (`@[mk_iff]`) with the fields `keys_size`,
`permutation_size`, `inverse_size`, `key_lt`, `permutation_lt`, `inverse_lt`, `inverse_permutation`,
`permutation_inverse`, `sorted` (`p ≤ q → keyAt p ≤ keyAt q`), `stable`
(`p < q → keyAt p = keyAt q → sourceAt p < sourceAt q`), `offsets_size`, `offsets_zero`,
`offsets_last`, `offsets_le`, `offsets_mono`, `offset_span_iff`. **`LinearCertificate`** (`@[mk_iff]`)
has the same first eight fields, then `sorted_succ`, `stable_succ` (`p : Fin (n - 1)` against `p + 1`),
`offsets_size`, `offsets_zero`, `offsets_last`, `offsets_le`, `offsets_le_succ` (`b : Fin nBuckets`
against `b + 1`) and `boundaries` (the four boundary clauses of a bucket, one conjunction, so that they
stay one loop). The clauses and their order are the old ones; every `+ 1` is a `Nat` addition (checked
with `pp.coercions false`). `LinearCertificate.toCertificate` is a `where` term from three named
lemmas, `LinearCertificate.keyAt_le_keyAt` and `sourceAt_lt_sourceAt` (sortedness and stability
between any two positions) and `LinearCertificate.offset_span_iff` (the boundary argument); the
16-tuple `rcases` and the `change`s are gone. `Bucket.lean` is 625 → 435 lines.

| old | new |
|---|---|
| `Bucketed.Certificate` (16-fold `∧`) | `structure`, fields above |
| `Certificate.keys_size`, `permutation_size`, `inverse_size`, `offsets_size`, `offsets_zero`, `inverse_permutation`, `permutation_inverse`, `offset_span_iff` (projection theorems) | the fields of the same name |
| `Certificate.key_bound`, `permutation_bound`, `inverse_bound` | fields `key_lt`, `permutation_lt`, `inverse_lt` |
| `Certificate.sortedness`, `stability` | fields `sorted`, `stable` |
| `Certificate.offsets_end`, `offsets_bound`, `offsets_nondecreasing` | fields `offsets_last`, `offsets_le`, `offsets_mono` |
| `Bucketed.LinearCertificate` (16-fold `∧`) | `structure`, fields above |
| `LinearCertificateChecked`, `linearCertificateChecked_iff` | deleted; `decideLinearCertificate` decides the structure |
| `Bucketed.certificate` (field of `Bucketed`) | `Bucketed.valid` |
| `Bucketed.inverse_permutation`, `permutation_inverse`, `sortedness`, `stability`, `offset_span_iff`, `offsets_valid` | deleted; `bucketed.valid.<field>` |
| (`let`s in `toCertificate`) | `Bucketed.sourceAt`, `Bucketed.keyAt`, `LinearCertificate.keyAt_le_keyAt`, `LinearCertificate.sourceAt_lt_sourceAt`, `LinearCertificate.offset_span_iff` |

The two inverse fields are not `@[simp]`: the tests use them by term (`h.inverse_permutation 3`), and
the old `@[simp]` `Bucketed.inverse_permutation` had no `simp` user. `KeysInRange` is stated with
`keys.getNat! i` (no `.1`); `decideKeysInRange` is `Nat.decideForallFin keys.size …`.
`Tests/Bucket.lean` (`validCertificate` by fields) and `Tests/BucketScatter.lean` are ported.
`Benchmarks/BucketBenchmark.lean` needs no change: it uses only the data fields of `Bucketed`,
`Bucketed.mkLinear?`, `bucket?` and the kernels, whose signatures are unchanged, so the same file
times s8 and s9. The `get!` left in `Bucket.lean` are the `UInt64`-valued reads of the kernels
(`bucketCounts`, `bucketOffsets`, `bucketCursors`, `bucketMaps`: counts, totals and cursors stay
`UInt64`); no read converts a `get!` to a `Nat` key or index except the cursor of `bucketMaps`, which
is also stored as `UInt64` in `inverse` and `cursors`. The kernels are not part of this step.

**Decisions: not core's `Nat.decidableForallFin`** (deviation from the step text, as in s7/s8): every
bounded `∀` of `decideCertificate` and `decideLinearCertificate` is decided by `Nat.decideForallFin`
and the conjunction by `decidable_of_iff' _ (certificate_iff …)`/`(linearCertificate_iff …)`. The
quadratic `Certificate` (used by `mk?`) nests `Nat.decideForallFin` for its `∀ p q`. Before,
`decideCertificate` was `infer_instance`, i.e. core's closure-based instance; its C is now specialised
loops without closures or boxing (4 `lean_box` → 0 in `decideCertificate`). The predicates are named
once per `∀` in a `haveI`, as in s7/s8. Tried and rejected: `attribute [local instance high]
Nat.decideForallFin in` with a bare `decidable_of_iff' _ (…_iff …)`, which would not restate the
clauses: instance search then leaves `Nat.decideForallFin` un-inlined, and the C calls the generic
`Nat.allTR.loop` with a closure per clause (`lean_alloc_closure`, boxed index), the slow path of s7 (it
also warns that `Nat.decideForallFin` is semireducible).

**C check** (`.lake/build/ir/NumLean/Data/Tensor/Bucket.c` against the s8 build of `fff25b0` in a
scratch tree; functions compared after renaming the `v_…_N_` variables and the `_spec__N` suffixes):
`decideLinearCertificate`, `mkLinear?`, `bucket?`, `decideKeysInRange`, `bucketCounts.loop` and
`bucketMaps.loop` are identical to s8, and each of the ten `Nat.allTR.loop` calls of
`decideLinearCertificate` goes to a loop identical to its s8 counterpart: `goto _start` loops, unboxed
`memcpy` reads with `lean_uint64_to_nat`, no `lean_box_uint64`/`lean_unbox_uint64`, no closure, no call
per element, nothing built for the proofs (seven distinct loops, as in s8: clauses of the same shape
share one). Two things were needed for that:
- with `@[inline]` `keyAt`/`sourceAt`, the reads are expanded only after the first CSE pass, so the
  loops of `sorted_succ`, `stable_succ` and `boundaries` have 6, 8 and 20 `memcpy` sites against 4, 4
  and 16 (`stable_succ` reads `permutation[p]` and `permutation[p + 1]` twice; rechecked in this
  step); `@[macro_inline]` expands them when the code is converted, and the first CSE merges the reads
  again (the bodies use each argument once, so call-by-name evaluates nothing twice);
- the implication of `stable_succ` synthesised as a `DecidablePred` puts the conclusion under a
  `(fun a => …) p` redex, reduced only after the reads are inlined, so `permutation[p + 1]` was still
  read twice; an instance stated for each `p` (`fun _ => inferInstance`) removes the redex.

**`bucketBenchmark`, s8 (`fff25b0`, scratch build) against this step** (8 rounds, order alternating,
`taskset -c 11`, each run gated on CPUs 10/11 idle over 3 s and load < 6 (load 2.8-5.6); ns per key,
per round old → new):

| round | `bucket? (whole)` | `Bucketed.mkLinear?` | reference row |
|---|---|---|---|
| 1 | 64.71 → 51.54 | 53.51 → 40.52 | 1.64 → 1.52 |
| 2 | 50.28 → 48.35 | 42.92 → 41.93 | 1.52 → 1.51 |
| 3 | 49.76 → 50.11 | 42.44 → 42.92 | 1.51 → 1.51 |
| 4 | 49.25 → 46.95 | 41.03 → 39.88 | 1.46 → 1.52 |
| 5 | 47.85 → 48.18 | 41.50 → 40.87 | 1.46 → 1.51 |
| 6 | 77.65 → 51.51 | 60.89 → 41.98 | 1.95 → 1.51 |
| 7 | 35.88 → 33.73 | 30.33 → 29.25 | 1.09 → 1.00 |
| 8 | 32.89 → 33.82 | 29.42 → 29.41 | 1.02 → 1.00 |

Medians: `bucket?` 49.50 → 48.27, `mkLinear?` 41.97 → 40.70. The clock moved between rounds (the
same-run reference row is 1.00-1.95 ns; rounds 7-8 ran fast, the old runs of rounds 1 and 6 slow), so
the comparison is per round, normalised by the reference row of the same run: new/old
`bucket?` 0.86-1.05 (median 0.97), `mkLinear?` 0.82-1.06 (median 0.96). The ratios scatter around 1,
as expected with identical C: no regression. The other rows are unchanged (median ratios
0.95-1.01); checksums equal (4513547829339).

### s10: Bucket builders and the gather/offsets names (T33, T32)

**Names.** `Tensor.gather_access` → `Tensor.getElem_gather`, `Bucketed.gather_access` →
`Bucketed.getElem_gather`, `Bucketed.offsets_valid_for_ragged` → `Bucketed.offsetsValid`. Ported:
`Tests/Gather.lean`, `Tests/Bucket.lean`, `Tests/BucketScatter.lean`. `Benchmarks/BucketBenchmark.lean`
uses none of them and is unchanged.

**Builders.** Each was built as a `for` loop in `Id.run do` and measured (`bucketBenchmark`, 6 rounds,
three binaries interleaved: baseline `40fffb0`, s9, new; `taskset -c 11`; ns per unit, ranges over the
rounds):
- `bucketOffsets`: kept as a `for` loop. The first version carried the running `total : UInt64` as a
  second loop variable, which the C boxes (`lean_box_uint64` per iteration): `bucketOffsets+bucketCursors`
  4.7-5.1 → 10.2-14.4. Now `offsets[b + 1] = offsets[b] + counts[b]`, reading the total back from the
  buffer, one loop variable, no boxing: 4.69-4.87 against 4.69-5.14 (s9) and 4.69-4.90 (baseline).
- `bucketCursors`: kept, as `offsets.copyRange 0 (replicate nBuckets 0) 0 (min nBuckets offsets.size)`;
  one `memcpy` in the C (the old loop was a per-element copy); the combined row above is the
  `bucketOffsets+bucketCursors` row.
- `bucketCounts`: **recursion kept.** The `for` loop (`Std.Legacy.Range.forIn'.loop` specialised, the
  same `getNat!`/`get!`/`set!` calls) is 40 % slower: 3.34-3.47 ns/key against 2.35-2.59 (s9) and
  2.53-2.68 (baseline), in rounds where the reference row agrees within 4 %.
- `bucketMaps`: **recursion kept.** The `for` loop with three loop variables: 8.2-8.8 against 7.5-8.8
  (s9) and 7.5-8.4 (baseline), about 10 % slower. Both docstrings say so.
- `bucket? (whole)` and `Bucketed.mkLinear?` are unchanged within noise.

Final build (recursion for counts and maps, `for` for offsets, `copyRange` for cursors) against s9 and
the baseline, four rounds under variable load (clock 1.6-3.6 GHz; compare within a round): counts
2.47 / 3.06-3.08 / 2.82 with the reference row at 1.64 / 2.03 / 1.94, i.e. the same ratio to the
reference as s9 and the baseline in each round; `bucketOffsets+bucketCursors` and `bucketMaps` likewise.
Checksums equal (4513547829339). `lake build NumLean Tests bucketBenchmark` succeeds with no warnings.

### s11: tensor-of-tensors `set` by `ArrayType.copyRange` (T10)

`HasFlatRepr (Tensor X I)`: `set ks off x h := ArrayType.copyRange x.data 0 ks off (nI * nX) _ _`. The
whole `WriteBlock` section is deleted (`writeBlockLoop`, `writeBlockImpl`, `writeBlock`,
`size_writeBlock`, `get_writeBlock_of_not_mem`, `get_writeBlock_of_mem`, about 70 lines with an
`unsafe` loop); `array_get_set_eq` and `array_get_set_ne` follow from `ArrayType.get_copyRange`,
`size_set` from `size_copyRange`. The module docstring bullet is updated. `NumLean/Interfaces/README.md`
did not mention `writeBlock`. `grep writeBlock` over `NumLean/`, `Tests/`, `Benchmarks/` is empty.

**An extra kernel change, needed for the row at small `k`.** With the first version (`copyRangeBytes`
unchanged) the k = 4 row was slower than the `USize` loop: 19.2-25.3 µs against 15.4-20.2 for 4096
rows, about 1 ns per row. The libc `memcpy` of 32 bytes is not the cost (1.2 ns in a C test; a byte
loop is no faster); the generated C of every caller had two more `lean_nat_mul` per row, from
`copyRangeBytes`' `srcOff * n`, `dstOff * n`, `len * n`. So `copyRangeBytes` now calls the new
`Bytes.copyRangeBlocks n src srcOff dst dstOff len` (`ByteRepr/Native.lean`, in the precompiled module
because the interpreter needs the extern symbol; hypotheses `srcOff * n + len * n ≤ src.size` etc.;
logical body `Bytes.copyRange src (srcOff * n) …`), the same `memcpy` with the three products on unboxed
scalars in the C (the bounds make the offsets small scalars, as for `Bytes.copyRange`). New lemma
`Buffer.copyRangeBytes_eq` (`rfl`) for the three proofs that unfolded `copyRangeBytes`; no other
statement changed.

**C check** (`Benchmarks/TensorOpsBenchmark.c`, `setRows` loop, tensor of tensors): one iteration is
`flatLength`, one `lean_nat_mul` for the block offset, and one inline `({ … lean_is_exclusive …
__builtin_memcpy(dst + off * n_, src + 0 * n_, len * n_) … })`; there is no inner element loop and no
call of `writeBlockLoop`/`uset`. The generic instance (`Tensor.instHasFlatReprTensor`) calls the
`copyRange` field of the `ArrayType` dictionary; at `Buffer` it is the specialised kernel above.

**s1 rows, old (the s10 library with `writeBlock`) against new** (`tensorOpsBenchmark`, 6 rounds,
alternating order, `taskset -c 11`, µs per repetition of 4096 / 1024 rows, median over 7 trials, min
over rounds in brackets; the machine was at load 3-12 and the clock moved by a factor of two between
rounds, so ratios to the same run's `Float sum x[i]` reference row are also in the log):
`Float^[4] set x[i] := row` (4096 rows) old 17.6-42.1 [17.1], new 14.4-31.9 [14.4]; `Float^[64] set
x[i] := row` (1024 rows) old 30.3-70.7 [29.6], new 12.4-27.9 [12.3], i.e. 2.4 times faster. At
k = 4 the rounds overlap (new slower than old in rounds where the clock was lower for the new run;
best-of and median are lower for new); at k = 64 new is faster in every round. Checksums equal (-15152,
-3520).

`lake build NumLean Tests` and the five benchmarks succeed with no warnings; the `tests` executable
passes. `copySliceBenchmark` was run once after the kernel change (contiguous 1D rows at 0.93-1.02 of
the `ByteArray.copySlice` reference); the full before/after of the copy rows is the close-out's job.

### s12: readable `Tensor/Basic.lean` statements (T8, T35)

- `getElem_mk` is stated with `offset i` and the named bound:
  `(Tensor.mk xs hxs)[i] = HasFlatRepr.get xs (offset i) ((offset_add_width_le_nI_mul i).trans_eq hxs.symm)`,
  proved by `rfl`; no `by`, no `tbounds`. The `ext` proof that used it adds `offset` to its `simpa`.
- Identity-layout reindexing, once, by the existing `FinHTuple.leafEquiv n : FinHTuple h(n) ≃ Fin n`:
  `atLayout_id_fromFin` (over `Fin (HTuple.numel h(n))` and `fromFin`) is replaced by
  `atLayout_id : xs.atLayout (Layout.id h(n)) i = xs[FinHTuple.leafEquiv n i]`, and `sum_id_atLayout`
  now sums over `FinHTuple h(n)`: `∑ i, f (xs.atLayout id i) (ys.atLayout id i) = ∑ k : Fin n, f xs[k] ys[k]`.
  No statement in `Basic.lean` spells `HTuple.numel (h(n)` or `fromFin (I := FinHTuple`.
- The kernel laws sum over `Fin shape.numel` through `fromFin`; that step is one new lemma,
  `FinHTuple.sum_fromFin shape g : ∑ j : Fin shape.numel, g (fromFin j) = ∑ i : FinHTuple shape, g i`
  (`Interfaces/TensorIndexType.lean`, next to `finHTuple_fromFin_eq_equivFin_symm`). The three callers
  (`Interfaces/TensorAlgebra.lean` `tensorDot_id_eq_sum`, `Rounding/TensorRingOps.lean` and
  `Rounding/ComplexTensorRingOps.lean` `tensorDot_id_error_le`) rewrite with
  `(FinHTuple.sum_fromFin _ _).trans (Tensor.sum_id_atLayout xs ys f)`; the law fields are not restated.
- `Tensor.shape : Shape r` and `Tensor.rank : Rank` have return types (`Tests/TensorNotation.lean`'s
  expected `#check` message now reads `Tensor.Shape (hp(•, •))` instead of `HTuple ℕ (hp(•, •))`).
  `Tensor.size` is deleted; `Tests/NDArray.lean` uses `ArrayType.size t.data` (equal to `n * 1`
  through `size_data`).

`lake build NumLean Tests` and the five benchmarks succeed with no new warnings; the `tests`
executable passes.

### s13: EntrywiseOrder into the Mathlib layer; basic flat API out of `ToRn.lean` (T25)

Names do not change; only the file.

| declaration | from | to |
|---|---|---|
| `Matrix.EntrywiseOrder.instLattice`, `Matrix.abs_apply` | `Data/Tensor/Algebra/ToRn.lean` | new `NumLean/Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean` (Mathlib has no entrywise order on `Matrix`); imported by `MatrixRounding.lean` and `Tests/MatrixRounding.lean`, `ToRn.lean` does not use it |
| `Tensor.lt_size_data`, `data_ext`, `equivFun` (+ `_apply`, `_symm_apply`), `flatEquiv` (+ `_apply`, `_symm_apply_data`) | `ToRn.lean` | `Data/Tensor/Basic.lean`, after the first `Flat` section |
| `Tensor.lt_size_data_of` | `Algebra/Lawful.lean` | `Data/Tensor/Basic.lean`, after `lt_size_data`; kept, used in `Algebra/Lawful.lean`; not a duplicate of `lt_size_data` (it takes `k < size x.data` for another tensor `x`, not `k < nI * nX`) |
| `Tensor.flatEquiv_zero` | `ToRn.lean` | `Algebra/Ops.lean`, after `zero_def` (needs it, and `Basic.lean` has no `Zero`) |

### s14: flat entries once per direction; flat components through `flatEquiv` (T14, T4, T6-lite)

**Kept** (`Data/Tensor/Basic.lean`): `getElem_flat` (`x.flat[k] = ArrayType.get x.data k`, entry →
storage); its converse `get_data_eq_getElem_flat` (storage → entry; moved from `Lawful.lean`);
`flatEquiv_apply_get` (the old `@[simp] flatEquiv_apply`, `flatEquiv x k = ArrayType.get x.data k`); and
`flatEquiv_apply : flatEquiv x k = x.flat[k]`, the one bridge to the flat view (the old
`flatEquiv_apply'` of `ToRn.lean`, under the name the bridge should have). `getElem_eq_getElem_flat`
(the old `getElem_eq_getElem_flat_scalar` of `Equiv.lean`, moved to `Basic.lean`) is the cast lemma
`A[i] = A.flat[(toFin i).1]` for a tensor of scalars (`n * 1` hidden, `rfl`): it cannot be derived
from the other two, because `A` is indexed by an abstract `I'` and `A.flat` by `Fin (n * 1)`.

**Deleted**: `Tensor.getElem_eq_arrayType_get` (`Data/ArrayType/TensorType.lean`: its two users,
`toVector_copyGather` and `Tensor.getElem_gather`, now chain `get_data_eq_getElem_flat`);
`getElem_ofFlat_scalar` (users: `getElem_eq_getElem_flat`, then `flat_ofFlat`); `flatEquiv_apply'`
(`ToRn.lean`, `Tests/ToReal.lean`, `Rounding.lean`); `Tensor.getComp` and
`norm_getElem_sq_eq_sum_getComp` (unused outside each other; `getComp_getElem_eq_get` stays for the
`HasFlatRepr` side).

**Statements through `flatEquiv x k`**: `dot_eq_sum_data`, `toReal_re_inner_self`,
`toReal_rnorm_eq_sqrt_sum` (`Lawful.lean`), and `norm_toRn_sq`, `norm_toRn_eq_sqrt`, `norm_toCn_sq`,
`norm_toCn_eq_sqrt` (`ToRn.lean`). The `@[simp ←]` attribute of the four `ToRn` lemmas is gone: their
right-hand side is now in terms of `flatEquiv x k`, which `simp` rewrites to the storage element
(`flatEquiv_apply_get`), so the reverse rule could not fire; the only users were the two `simp only
[← norm_toRn_sq] at hd` of `Rounding.lean`, which now go through `← flatEquiv_apply` first, and three
`example`s of `Tests/ToReal.lean`, which now state the lemma terms. `x.flat[k]` is in no statement of
`Lawful.lean` or `ToRn.lean`.

**`blockComp` stays**, with a justification in its docstring and `blockComp_eq_flatEquiv` (`rfl`):
using `flatEquiv` as the block function of `ofFnBlocks` in the instance makes the compiled
`Tensor.ofFn` of a tensor of tensors build the `Equiv` structure (a specialisation of
`flatEquiv` with two lambdas and an `ofUFn` loop for the inverse) and call it through a closure per
block. With `blockComp` the C of the benchmark's `mkRows` (`ofFnBlocks.inner`, `ofFnBlocks.loop`,
`mkRows`) is identical to the s13 build after renaming variables; `replicate` uses the same block
function.

`lake build NumLean Tests` and the five benchmarks succeed with no warnings; the `tests` executable
passes.

### s15: one norm/inner formula per fact; `AdjointSpace.lean` and `LawfulRNorm.lean` merged (T15, T32)

**Merge.** `Data/Tensor/Algebra/AdjointSpace.lean` (`toReal_rnorm_eq_norm₂`) and
`Data/Tensor/Algebra/LawfulRNorm.lean` (`rnorm_eq_norm`, `instLawfulRNorm`, `instLawfulRNormInner`)
are deleted. `Lawful.lean` imports `Interfaces.Algebra.RNorm.Lawful` and `Mathlib.AdjointSpace.Basic`
and has the two instances at the end of `section NormedRCLike`. References fixed: `NumLean.lean`,
the three docstring paths in `Interfaces/Algebra/RNorm/Lawful.lean`, `Interfaces/Algebra/README.md`,
`Tests/LawfulRNorm.lean`. (`Tests/AdjointSpace.lean` is the test file of the `Mathlib/AdjointSpace`
layer and stays.)

**Formulas.**

| declaration | outcome |
|---|---|
| `norm_def`, `norm_toRn`, `norm_toRn_sq`, `norm_eq_sqrt_sum`, `inner_eq_sum_star` | kept, public |
| `rnorm_def` (`Ops.lean`) | kept, public: `Lawful.lean` and `Rounding.lean` rewrite with it |
| `dot_def` (`VMul.lean`) | private: no proof uses it |
| `norm_eq_sqrt_re_dot`, `norm_eq_sqrt_dot`, `inner_eq_dot` | deleted (unused) |
| `toReal_rnorm_eq_sqrt_sum`, `toReal_re_inner_self` | private (only `Lawful.lean` uses them) |
| `rnorm_eq_norm` | private (the instance proofs); `Tests/LawfulRNorm.lean` now proves it by `rfl` |
| `toReal_rnorm_eq_norm₂` | deleted: its one use is the field of `instLawfulRNormInner`, now `(norm₂_eq_norm v).symm`; `Tests/AdjointSpace.lean` and the README use `LawfulRNormInner.rnorm_eq_norm₂` |
| `norm_toRn_eq_sqrt` | deleted: `norm_toRn_sq` gives it in two rewrites; its test example and docstring mentions are gone. `norm_toCn_eq_sqrt` is not in the step list and stays |
| `norm_sq_eq_toReal_re_inner` | kept, public: `Tests/TensorNormedInstances.lean` states the generic-scalar form |
| `norm_toEuclidean` | kept, public: `Tests/TensorEquivAxioms.lean` and the README name it |

**Renames** (`Tensor` lemmas only; the `Mathlib/AdjointSpace` lemmas of the same names are other
declarations): `inner_add_left'` → `dot_add_left`, `inner_smul_left'` → `dot_smul_left`,
`norm_smul'` → `norm_smul_eq`.

`lake build NumLean Tests` and the five benchmarks succeed with no warnings; the `tests`
executable passes.

### s16: `Layout.injective_id`; one-line tensor op bodies and `rfl` defs (T13)

New `Tensor.Layout.injective_id (shape : Shape p) : (Layout.id shape).Injective` in
`Data/Tensor/Layout.lean`, next to `Layout.id` (plain term, `FinHTupleMap.injective_id shape`).
`instAdd`, `instSub`, `instSMul`, `instAxpy` and `instCopyInto` pass `(Layout.id h(nI * nX))` and
`(Layout.injective_id _)` directly, and `add_def`, `sub_def`, `smul_def`, `axpy_def`,
`copyInto_def` state the same one expression and are `rfl`. The comment on the reversed operand
order of `+` stays. The grep for `simpa [map] using FinHTupleMap.injective_id` finds nothing.

C check: I compiled the HEAD versions of `Algebra/Ops.lean` and `CopyInto.lean` with the same
`lean` and `LEAN_PATH` and diffed against the new `.c` (names and local variable names
normalised). The C is identical except for the module-name prefix and the order of one independent
`lean_box(1)` / `lean_obj_once` initialisation in `instAdd` and `instCopyInto`; the multiset of
lines in the function bodies is equal. `TensorOpsBenchmark.c` only calls these instances, so it
is unchanged; I did not diff it separately.

### s17: public `IndexType` sum/card lemmas; the index lemmas next to their user (leftover, T5, T6-lite)

- `Interfaces/IndexType.lean` (now importing `Mathlib.Algebra.BigOperators.Group.Finset.Basic`) has
  `IndexType.sum_fromFin (f : I → α) : ∑ j : Fin n, f (fromFin j) = ∑ i : I, f i` and
  `IndexType.card_eq : Fintype.card I = n`; neither name exists in Mathlib or NumLean. The private
  `sum_fromFin` and `card_index` of `MatrixRounding.lean` are gone; `MatrixRounding.lean` uses the
  public lemmas (4 + 2 sites) and so do the three `Equiv.sum_comp (IndexType.equivFin …).symm` steps
  of `getElem_matVecMul`, `getElem_vecMatMul` and `getElem_matMul` in `Equiv.lean`.
- T5: the whole section `IndexLemmas` of `Equiv.lean` moved into `MatrixRounding.lean` (its only user),
  every theorem `private`: `getElem_flat_of_layout_eq`, `getElem_flat_cast`,
  `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_matVecMul_eq_tensorGemv`,
  `getElem_matMul_eq_tensorGemm`. None is public, so their statements keep the explicit layouts
  (`.cast h(n) h(n * 1)`, `FinHTupleMap.eval_toScalar_lt_fin`) and no named layout was added. The
  `Equiv.lean` docstring no longer mentions section `IndexLemmas`.
- The `MatrixRounding.lean` module docstring says "below" instead of "of Phase 5", names the public
  `IndexType` lemmas for the reindexing, and describes the private index lemmas in their new place.

`lake build NumLean Tests` and the five benchmarks succeed with no new warnings; the `tests`
executable passes.

### s18: rounding nonnegativity helpers; named complex axpy/ger error lemmas (T28, T29)

- T28, `Interfaces/Rounding/ROps.lean` (now also importing `Mathlib/Rounding/Kernels`, for
  `gemvUnderflow`): `LawfulRoundingROps.gamma_nonneg (hn : GammaValid (unitRoundoff R) n) :
  0 ≤ gamma (unitRoundoff R) n` and `LawfulRoundingROps.gemvUnderflow_nonneg (hn : GammaValid
  (unitRoundoff R) n) (hNn : N - 1 ≤ n) : 0 ≤ gemvUnderflow (unitRoundoff R) (underflowBound R) N 1`
  (the second takes the side condition `N - 1 ≤ n` so that the sites keep their `GammaValid … (nJ + 2)`
  and need no `GammaValid.mono` step). No clash: the `Rounding.*` lemmas of the same stems are the
  generic `u`/`η` forms. Used at the 5 + 6 sites of `MatrixRounding.lean` (`hγ`/`hη` haves and the two
  inline blocks), at the three `Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg …) hn`
  sites of `Rounding/LogSumExp.lean` and in `cmulRelErr_nonneg` (`Interfaces/Rounding/RCOps.lean`).
  The remaining `gamma_nonneg hu …` uses pass a local `hu`.
- T29: the `where` auxiliaries `axpy_error_le` and `ger_error_le` of
  `Data/ArrayType/ComplexTensorRounding.lean` are `LawfulRoundingRCOps.norm_add_mul_error_le` and
  `LawfulRoundingRCOps.norm_add_mul_mul_error_le` in `Interfaces/Rounding/RCOpsNorm.lean`, statements
  unchanged (with `let u/μ/κ`); the instance proof calls them, and the module has no `where` block.
  The `RCOpsNorm` docstring lists them next to the real `add_mul_error_le`/`add_mul_mul_error_le`.

Proofs only. `lake build NumLean Tests` and the five benchmarks succeed with no warnings; the `tests`
executable passes.

### s19: `foldl_max_spec` in one place, the fold named once (T7, M23)

- `Rounding.foldl_max_spec` (`Mathlib/Rounding/Loop.lean`) is stated with `let m := Fin.foldl n (fun m i => mx m (y i)) m₀`; the fold appears once (proof: `dsimp only`, then as before).
- `Tensor.foldl_max_spec` is deleted (same statement at `ROps.max`, not a tensor fact). A private `Tensor.maxEntry_spec x hx` applies the generic lemma once to `x.maxEntry`; `isFinite_maxEntry`, `toReal_le_toReal_maxEntry` and `exists_toReal_maxEntry_eq` project from it. The grep for `foldl_max_spec` over `NumLean/`, `Tests/` and `Benchmarks/` finds only the generic lemma and its one use.

### s20: ArrayType kernel lemma names (T30)

All in `Data/ArrayType/TensorAlgebra.lean`; users in `TensorRounding.lean` and
`ComplexTensorRounding.lean` (code and docstrings) ported. No other user in `NumLean/`, `Tests/`, `Benchmarks/`.
The `Vector.getElem_tensor*_eval` lemmas are untouched (Phase 6).

| old | new |
|---|---|
| `ArrayType.getElem_tensorScal_eval` | `ArrayType.atLayout_tensorScal` |
| `ArrayType.getElem_tensorMul_eval` | `ArrayType.atLayout_tensorMul` |
| `ArrayType.getElem_tensorAxpy_eval` | `ArrayType.atLayout_tensorAxpy` |
| `ArrayType.getElem_tensorAxpySelf_eval` | `ArrayType.atLayout_tensorAxpySelf` |
| `ArrayType.getElem_tensorGer_eval` | `ArrayType.atLayout_tensorGer` |
| `ArrayType.getElem_tensorGemv_eval` | `ArrayType.atLayout_tensorGemv` |
| `ArrayType.getElem_tensorGemm_eval` | `ArrayType.atLayout_tensorGemm` |
| `ArrayType.tensorSum_eq` | `ArrayType.tensorSum_eq_vector_tensorSum` |
| `ArrayType.tensorDot_eq` | `ArrayType.tensorDot_eq_vector_tensorDot` |

### s21: strided kernels: ger through `axpyStrided`, soundness text once, `Layout.offsetUSize` (T21)

- `gerColsStrided` is deleted; `gerRowsStrided` calls `axpyStrided ax y yIdx yStride A aIdx aStride count` (same argument order and element formula `A[a] + ax * y[y]`).
- The soundness paragraph (`USize` offsets/strides, `lcProof` bounds sound because arrays have fewer than `USize.size` elements and the layouts are in bounds) is now only in the module docs of `StridedTensorAlgebra.lean`, `StridedTensorType.lean` and (added) `TensorScatter.lean`. The wrapper docstrings that repeated it keep what is specific (which `walk`, the `tensorOfData` size trust, disjointness) and refer to the module doc. `copyGatherImpl` keeps its own sentence: it is about `entry * width + j` not wrapping, which is specific.
- New `Tensor.Layout.offsetUSize (map : Layout s h(n)) : USize := map.offset.toScalar.toUSize` (`@[inline]`, `Data/Tensor/Layout.lean`); it replaces the 24 sites in the three files. It is stated for `Layout s h(n)`, the only case used, because `toScalar` needs a leaf destination.

C check (previous step's build against this one, variable names normalised): `TensorScatter.c`, `TensorOpsBenchmark.c` and `Complex64GemvBenchmark.c` are identical; `StridedTensorType.c` differs only in the order of two `size_t` locals in a declaration line; `StridedTensorAlgebra.c` loses the `gerColsStrided` definitions and its three call sites now call `axpyStrided___redArg` with the same 10 arguments.

### s22: one meta helper module for `Notation` and `SliceNotation` (T20)

- New `NumLean/Data/Tensor/NotationMeta.lean` (namespace `NumLean.Tensor`, `public meta import Lean`), `public meta import`ed by `Notation.lean` and `SliceNotation.lean`, listed in `NumLean.lean` and the `Data/Tensor.lean` umbrella. It holds each helper once: `isAtom`, `natLitValue?`, `tensorType?` (the old `flatTensorType?` and `tensorType?`), and the shape reader.
- The two shape readers differed only in output form (`List Nat` in `MetaM` for the delaborator, `HTuple.Profile × ShapeTree` in `TermElabM` for slices). There is now `IndexShape` (`unit | leaf dim value? | prod`) with `indexShape? : Expr → MetaM (Option IndexShape)`. `Notation.lean` uses `(← indexShape? I).bind IndexShape.dims?` (`dims?` is `none` for `Unit` and non-numeral dimensions, as `shapeOfIndexType?` was). `SliceNotation.lean` converts with `ShapeTree.ofIndexShape` (which does the `exprToSyntax`); `canonicalShapeTreeOfIndexType?` and `shapeOfIndexType?` are deleted. `shapeTreeOfIndexType?` (driven by a known profile) stays; it is a different function.
- `elabTensorOfFnNotation` builds the `Tensor.ofFn` syntax in one place: `uncurryIfNeeded` (the arity test) and `mkTensorOfFnStxOf X I fn` are used once per case, and `elabTermEnsuringType outStx expectedType?` ends it. The curried/direct elaboration against an expected tensor type is unchanged.
- `lake build NumLeanAll Tests` succeeds with no warnings, so the notation, nested elaboration, slice and `⊞` tests build unchanged.

### s23: `View.flatLayout` replaces the repeated linearised-layout casts; `tensorShapeSize` removed (T11)

- `View.extractMap` is renamed `View.flatLayout` (`@[inline]`, moved above `variable [TensorType Rs]` because the operators do not have that instance). It is the only place in `View.lean` with `(x.layout.pair (.id h(nX))).linearize` and the `size_eq_shape_size` cast. Users: `extract`, `extractImpl`, `InjectiveView.set` (source and destination), the destination of `InjectiveView.fill`, `HAdd`, `HSub`, `Neg`, `SMul` and `View.dot` (both operands). Injective views reach it as `dst.toView.flatLayout`.
- The kernels' disjointness side conditions (`by grind`) saw the cast `linearize` before and cannot see through `flatLayout`, so there is a new `@[grind ←] InjectiveView.injective_flatLayout (x : InjectiveView X J I) : x.toView.flatLayout.Injective` (proof: unfold, `grind`).
- Not changed: `fill`'s source (`(Layout.id (jshape.prod h(nX))).linearize`, no view) and `sum` (`x.layout.prod cmap`, a different map) do not fit `flatLayout`; `matVecMul` and the matrix operations use `x.layout.linearize`, which is another pattern.
- `NDArray.tensorShapeSize` is deleted; its three users in `NDArray.lean` use `TensorIndexTypeOfRank.size_eq_shape_size`.
- Open for Phase 6 (Interfaces naming pass): rename the field `TensorIndexTypeOfRank.size_eq_shape_size` (the finding's `card_eq_numel`).

C check: I compiled the HEAD `View.lean` and the new one with the same `lean` and `LEAN_PATH` and compared the generated C. The set of functions is the same (apart from the rename). Per function, the calls of `HTupleMap.rowMajorMap` (one per layout built) are equal in `set`, `fill`, `dot`, `HAdd`, `HSub`, `Neg`, `SMul`, `sum` and the matrix operations, so those still inline the layout as before. The only differences are three extra layout builds: `extractImpl` and `extractImpl___redArg` (they called the non-inline `extractMap`, and now have the layout inlined; one layout build per `extract`, no per-element work) and the `flatLayout` wrapper (a copy of the `___redArg` body instead of a call to it). The order of the independent allocations inside the bodies changed, so I did not compare them line by line. I did not run the View rows of `tensorOpsBenchmark`, only built it.

### s24: View matrix section: per-group variables, scalar `R`, `L` for index types, `InjectiveView` names (T34, T32)

- The matrix section of `Data/Tensor/View.lean` has no eight-index `variable` block and no `[HasFlatRepr X Rs 1]`. One scalar `variable` line (`R`, `Rs` and their instances) is followed by one section per operation, each with its own `variable` of only the index types it uses: `VecMatMul` (`I J IX IA IY`), `MatVecMul` (`I J IA IY IX`) and `MatMul` (`I J L IA IB IC`). A section holds the `InjectiveView.…Add` kernel wrapper, the `View.…` product and the `VMul` instances of that product, so the instances are now declared grouped by operation and their auto-generated names `instVMulProd__N` are renumbered (no user refers to them).
- `X` is replaced by the scalar `R` in the matrix section (`View R …`, `Tensor R …`). The only users of the view products are `Tests/Complex64TensorAlgebraEval.lean` and `Benchmarks/TensorOpsBenchmark.lean`, both at scalar element types (`Complex64`, `Float`), and both build unchanged.
- `K` is renamed `L` (and `nK krank kshape` to `nL lrank lshape`) for index types in `View.lean` (basic operations and matrix section), `Algebra/VMul.lean` and `Algebra/MatrixRounding.lean` (sections `MatMulAbs` and `MatMul`). The `K` in `{Ks K nX}` of the `View` structures is the array element type and stays. `MatrixRounding.lean` line 114/130 `(K := R)` is the same element-type name and stays. The text of the step names `MatrixRounding.lean:310`; the index-type `K` was at 393-526.
- T32: old → new
  - `add_inj_view_inj_view` → `InjectiveView.add_toView` (`x + y = x + y.toView`)
  - `add_inj_view_tensor` → `InjectiveView.add_tensor_toView` (`x + y = x + y.toView.toView`)
  - `sub_inj_view_inj_view` → `InjectiveView.sub_toView`
  - `sub_inj_view_tensor` → `InjectiveView.sub_tensor_toView`
  A grep finds no use of the old names outside `View.lean`; they stay `@[simp]`.
- No definition body changed except `X` to `R` and `L` for `K`. `lake build NumLeanAll Tests tensorOpsBenchmark complex64GemvBenchmark` succeeds with no warnings.

C check: I compiled the s23 `View.lean` and the new one with the same `lean` and `LEAN_PATH`. The set of functions is the same (163 each). For every function the multiset of called functions is equal, apart from the renumbering of the `instVMulProd__N` instances: after replacing `instVMulProd__N` by `instVMul`, the multiset of (function name, callees) of all 46 instance functions is equal. The signatures lose the `HasFlatRepr X Rs 1` and `HasDefaultFlatRepr X Rs` arguments of the matrix section, which are now global instances at `R`. I did not diff `TensorOpsBenchmark.c` against the s23 build and did not run the benchmark rows.

### s25: `Tensor` matmul primary, `View` products proved equal in exact arithmetic (T12)

**Owner decision (2026-10-28): option (A).** Both definitions are kept (the `Tensor` products of
`Algebra/VMul.lean`, the gemv/gemm `View` products of `Data/Tensor/View.lean`); nothing changes at run
time. The `View` products at identity views are proved equal to the `Tensor` products once, in exact
arithmetic. Done in s25.1 (routing), s25.2 (generic lemmas), s25.3/s25.4 (theorems) and s25.5 (tests,
run time, this entry).

**Theorems** (`NumLean/Data/Tensor/Algebra/ViewMatMul.lean`, namespace `NumLean.Tensor.View`, under
`[ArrayType Rs R] [HasDefaultFlatRepr R Rs] [CommRing R] [Star R] [TensorRingOps Rs R]
[LawfulTensorRingOps Rs R]`, the hypotheses of the `Tensor` specs in `Equiv.lean`; `RingOps R` and
`LawfulRingOps R` come from the `CommRing` bridge):

- entry lemmas `getElem_vecMatMul_toView` (`(View.vecMatMul x.toView.toView A.toView.toView)[j] =
  ∑ i, x[i] * A[i, j]`), `getElem_matVecMul_toView` (`… = ∑ j, A[i, j] * y[j]`) and
  `getElem_matMul_toView` (`(View.matMul A.toView.toView B.toView.toView)[i, l] =
  ∑ j, A[i, j] * B[j, l]`);
- equalities `vecMatMul_toView : View.vecMatMul x.toView.toView A.toView.toView = x *ᵥ A`,
  `matVecMul_toView : View.matVecMul A.toView.toView y.toView.toView = A *ᵥ y` and
  `matMul_toView : View.matMul A.toView.toView B.toView.toView = A *ᵥ B`, each `ext` plus the entry
  lemma and `getElem_vecMatMul`/`getElem_matVecMul`/`getElem_matMul` of `Equiv.lean`.
- The operands are written `x.toView.toView`: the `BijectiveView → View` coercion does not insert
  itself there (the operands stay metavariables). The mixed instances are the `View` products at
  `toView`, so the same theorems prove `x *ᵥ A.toView.toView = x *ᵥ A` etc. (`Tests/ViewMatMul.lean`).
- Private helpers in the same file: `getElem_nat_replicate` (the zero destination),
  `eval_id_comp_swap_linearize` and `eval_id_linearize_prod` (the matrix layouts at identity views as
  row-major indices; the casted layouts in the goals are not type-correct at reducible transparency,
  `h((s.prod t).numel)` against `h(s.numel * t.numel)`, so `simp` cannot rewrite there and the helpers
  are applied by definitional equality).
- Generic lemmas of s25.2: `FinHTuple.rowMajorIndex_fromFin` (`Interfaces/TensorIndexType.lean`),
  `FinHTupleMap.mem_rangeNat_of_eval_eq` and `FinHTupleMap.rangeNatInv_eq_of_eval_eq`
  (`Data/FinHTuple/FinHTupleMap.lean`).

**No float equation.** Float storages get no such equation, because the kernel classes
`TensorRingOps`/`RingOps` carry no laws, and the law the proof would need is not universal. The `View`
products accumulate into a `+0` destination with `β = 1`, the `Tensor` products use `β = 0`. "`β = 0`
equals `β = 1` on a `+0` destination" fails on `-0`: with a `-0` destination `0 · (-0) = -0`, so a `-0`
sum stays `-0` under `β = 0` but becomes `-0 + +0 = +0` under `β = 1`, and a BLAS-style kernel that
skips `y` when `β = 0` returns a `-0` sum as `-0`. Option C (adding such a law to
`TensorRingOps`/`RingOps`) was rejected by the owner for this reason. (The current `Float` and
`Complex64` kernels compute `α · acc + β · y` literally, `StridedTensorAlgebra.lean` and
`c/complex64_tensor_ops.c`, so on the `+0` destinations of these products both give `α · acc + +0`;
no class law guarantees it.)

**Routing (s25.1).** The six mixed Tensor/View `VMul` instances build the tensor operand's view with
`Tensor.toView` (`vecMatMul x.toView.toView A`, …), not through a `Coe (Tensor X I) (View X I I)`. C
check against s24 (b57c2ee): 157 of the 163 functions of `View.c` are identical; the six mixed instance
bodies call `Tensor.toView___redArg` instead of building `{data, layout}` inline. That function is the
same `HTupleMap.id` call and the same one 2-field constructor, so there is no `BijectiveView`/
`InjectiveView` wrapper and no extra allocation, only one direct call per product (not per element).
Marking `Tensor.toView` `@[inline]` would remove the call; it is left as an open option.

**Tests (s25.5).** `Tests/ViewMatMul.lean` (in `Tests.lean`, `run` called from `main`): the three
equalities at `ℝ` (`Array ℝ` storage), one with the rank-2 vector index `Fin 2 × Fin 3`, and the
three mixed forms; at run time on `Float` tensors with entries in `[-2, 2]` (all products exact), the
four operand forms (Tensor/Tensor, View/View, Tensor/View, View/Tensor) of each product against the
Tensor/Tensor result, which is itself checked against an explicit `Fin.foldl` sum; and transposed and
strided `mkView` operands against the product of their `View.extract`. Every mixed form elaborates
without a type ascription.

**Run time, `*ᵥ` rows old/new.** `tensorOpsBenchmark` built at s24 (b57c2ee: `git archive` into a
scratch directory outside the repository, `.lake/packages` symlinked, the worktree's `.lake/build`
copied; only NumLean modules were rebuilt, a watchdog would have stopped any dependency rebuild) and
at this step (the benchmark source is identical). 4 rounds, old and new back to back with the order
alternating per round, `taskset -c 11`, each run started after a gate (CPUs 10 and 11 at least 90 %
idle over 3 s and 1-minute load below 6; gate values idle 90.7-96.0 %, load 2.5-5.8). Wall time per run
36.5-37.0 s, except round 1 old at 80.3 s: the load rose to 12.2 during that run (other workflows), so
its rows are 1.3-1.6 times slower and the round is not used. The four rows use `View`/`View` operands
(s1 design), so they time the unchanged `View` products; the mixed instances differ only by the one
call per product of the s25.1 C check, which no row isolates. The dense `matVecMul` (256) and
`matMul` (128) rows of the same run are the reference.

| row (min µs per rep) | old r2 / r3 / r4 | new r2 / r3 / r4 | new/old r2 / r3 / r4 | normalised by reference row |
|---|---|---|---|---|
| `View mat*ᵥvec strided` (128) | 12.35 / 12.32 / 12.90 | 12.35 / 12.33 / 12.34 | 1.000 / 1.001 / 0.957 | 0.996 / 0.998 / 0.955 |
| `View mat*ᵥvec transp.` (128) | 17.58 / 17.53 / 18.32 | 17.52 / 17.51 / 17.52 | 0.997 / 0.999 / 0.957 | 0.994 / 0.996 / 0.955 |
| `View mat*ᵥmat strided` (128) | 2961 / 2962 / 3092 | 2965 / 2959 / 2962 | 1.001 / 0.999 / 0.958 | 1.003 / 0.999 / 0.993 |
| `View mat*ᵥmat transp.` (128) | 3348 / 3353 / 3456 | 3353 / 3349 / 3353 | 1.001 / 0.999 / 0.970 | 1.003 / 0.999 / 1.006 |
| reference `matVecMul` (256) | 49.53 / 49.45 / 49.55 | 49.70 / 49.58 / 49.64 | 1.003 / 1.003 / 1.002 | |
| reference `matMul` (128) | 2130 / 2117 / 2193 | 2127 / 2117 / 2114 | 0.998 / 1.000 / 0.964 | |

No regression: in rounds 2 and 3 every `View` row is within 0.997-1.003 of the old build, in round 4 the
new build is faster (the old run of that round was slower in all rows, the reference `matMul` too).
Checksums are equal in every run (`-6.875` for the vector rows, `-16` for the matrix rows, as in s1).

### s25.1: the six mixed Tensor/View `*ᵥ` instances go through `Tensor.toView` (T12, routing)

- Owner decision (2026-10-28): option (A) for T12. This step does the routing part only. In `Data/Tensor/View.lean`, the `Tensor / View` and `View / Tensor` instances of `VecMatMul`, `MatVecMul` and `MatMul` now pass the tensor operand as `x.toView.toView` instead of a hand-built `{ data := x, layout := .id ishape }`. The diff is that of the reverted 118b97d. No other definition changed. The four remaining `layout := .id` in `View.lean` are `Tensor.toView` itself and the zero destinations of `vecMatMul`, `matVecMul` and `matMul`.
- `lake build NumLean.Data.Tensor.View Tests.Complex64TensorAlgebraEval` succeeds with no warnings.

C check: I compiled the s24 `View.lean` (b57c2ee) and the new one with the same `lean` (v4.34.1) and `LEAN_PATH`, then compared the bodies of all functions with variable names normalised. Both files have the same 163 functions, and 157 are identical. The six that differ are the bodies (`instVMulProd__{1,2,4,5,7,8}___redArg___lam__0`) of the six mixed instances. They all differ in the same way. The old body builds the view inline: one `HTupleMap.id` call and one `lean_alloc_ctor(0, 2, 0)` (`{data, layout}`). The new body calls `l_NumLean_Tensor_toView___redArg(rank, x)`, which is exactly that `HTupleMap.id` call and that one 2-field constructor. The proof fields of `BijectiveView`/`InjectiveView` are erased and `.toInjectiveView.toView` compiles to nothing, so there is no wrapper allocation: there is the same one allocation per product as before, plus one direct, non-inlined call per product (not per element). `Tensor.toView` is not `@[inline]`; the existing `InjectiveView + Tensor` and `InjectiveView - Tensor` instances in the same file (`y.toView.toView`) already call it the same way. Marking `Tensor.toView` `@[inline]` would remove the call; this step was not allowed to change that definition, so it is left as an open option.

### s25.2: generic lemmas for the View entry lemmas (T12)

- `Interfaces/TensorIndexType.lean`: `@[simp] FinHTuple.rowMajorIndex_fromFin (shape) (k : Fin shape.numel) : (fromFin (I := FinHTuple shape) k).val.rowMajorIndex shape = k.val`, a term proof `congrArg Fin.val (IndexType.toFin_fromFin …)` (`toFin` of `finHTupleIndexType` is `rowMajorIndex` by definition).
- `Data/FinHTuple/FinHTupleMap.lean`: `mem_rangeNat_of_eval_eq (f) (t) (hk : (f t : Nat) = k) : k ∈ f.rangeNat` (`⟨t, hk⟩`) and `rangeNatInv_eq_of_eval_eq (f) (hf : f.Injective) (t) (hk) (hmem) : f.rangeNatInv k hmem = t` (`subst hk` and `rangeNatInv_eval`).
- No general equivalent existed: the only related lemmas are the private leaf/cast forms in `Algebra/Equiv.lean` (`mem_rangeNat_cast_id_leaf`, `rangeNatInv_cast_id_leaf`) and two local `have`s there at leaf shapes, which are left as they are. Proofs only, no definition changed.

### s26: Phase 5 close-out benchmarks (2026-10-28)

**Verdict.** No row regresses above noise. Checksums agree in every run of every benchmark. Four groups
of rows changed on purpose: `Ragged.mk?` (6.5× faster), `LookupMap.mk?` (about 12 % faster),
`Float^[64] set x[i] := row` (2.5× faster) and the contiguous `copySlice` rows at `N = 8, 64` (1.4–2×
faster). Everything else is within the noise of rows whose C did not change. One row,
`copySlice strided N = 64`, shows a persistent +15–19 %, with byte-identical machine code; it is code
placement (below).

**Method.** As in Phase 4 s19b. `git archive 40fffb0` into `/tmp/s26/base`, `.lake/packages`
symlinked to the shared `packages`, this worktree's `.lake/build` copied, so only NumLean modules
recompiled (4 min 40 s; no Mathlib, Batteries or Aesop module was rebuilt, `libNumLeanNative.so` has
the same sha256 in both trees). The five benchmarks (`bucketBenchmark`, `tensorOpsBenchmark`,
`copySliceBenchmark`, `bufferBenchmark`, `complex64GemvBenchmark`) were built in both trees from the
same `Benchmarks/*.lean`: **no benchmark file needed an adaptation**, none uses a name that s7–s10 or
any later step renamed or changed (the s1 file compiles at `40fffb0` unchanged), so the diff of the
benchmark files between the trees is empty and `Benchmarks/` is not touched by this step. Old and new ran back to
back, pinned with `taskset -c 11`, the order alternating by round (odd rounds old first), each run
started after a gate (CPUs 10 and 11 at most 5 % busy over 3 s, 1-minute load below 10; at most 60
tries, none was ungated; load at start 0.95–9.8). Rounds 1–6: all five benchmarks. Rounds 7–14:
`bucketBenchmark`, `copySliceBenchmark`, `bufferBenchmark` and `tensorOpsBenchmark` again, because the
first six rounds were disturbed by the machine clock (below). `complex64GemvBenchmark` has 6 rounds, its C is
identical (below). Columns: median over the rounds of each tree's value, and the paired ratio per round
new/old (below 1: new is faster), median with (min–max).

**Noise reference.** The machine clock moved by up to a factor of three between consecutive runs of the
same binary even with the gate passed (`tensorOpsBenchmark` wall time of one run: 21–144 s; round 1: old
144 s, new 45 s). The per-round speed factor, the median new/old over the 38 `tensorOpsBenchmark` rows
that no Phase 5 step touches, was 0.27, 1.33, 1.23, 1.33, 1.03, 0.66, 0.76, 1.00, 0.73, 0.94, 0.98, 0.74,
0.76, 1.27 in rounds 1–14. So single-round ratios and the min–max columns say nothing; the medians over
14 rounds and the ratios normalised by the round factor do. For rows whose C is identical the normalised
medians lie between 0.90 and 1.11: that is the noise band used below (Phase 3 had 1–6 % inside one run
and 10–30 % between runs). `bucketBenchmark` has a same-process reference row (`FloatArray sum`);
ratios normalised by it: `bucket? (whole)` 0.95 (0.86–1.07), `bucketCounts` 0.93, `bucketOffsets+bucketCursors`
1.00, `bucketMaps` 1.00, `Bucketed.mkLinear?` 0.96, `LookupMap.mk?` 0.88 (0.80–0.96), `Tensor.gather` 1.00,
`Ragged.mk?` 0.15, `Ragged pass` 0.94. `copySliceBenchmark` prints its own reference (core
`ByteArray.copySlice`), and the table has the ratio to it.


#### Verdict per row

- `bucketBenchmark`: `LookupMap.mk?` 0.88 (faster, s7), `Ragged.mk?` 0.15 (s8, the stack-safe
  `Nat.decideForallFin` instead of core's closure-calling instance), `Ragged pass` 0.94–0.95
  (s6 `getNat!`). `bucket? (whole)`, `bucketCounts`, `bucketOffsets+bucketCursors`, `bucketMaps`,
  `Bucketed.mkLinear?`, `Tensor.gather`: inside the noise band, at or below 1.04 raw and 1.00 normalised
  (s9, s10; the `for` builders of s10 were measured against the baseline there). No regression.
- `tensorOpsBenchmark`, rows not touched by Phase 5 (`Tensor.ofFn`, `sum`, `set`, `+`, `•`, `Axpy`,
  `inner` for Float, Float32, Complex64, Complex32, `matVecMul`, `matMul`): normalised medians
  0.90–1.11 for all 38 rows; the raw 14-round medians are 0.75–1.22 and the C is the same (below). Noise.
  The largest normalised values are `Float Tensor.ofFn 4096` 1.11, `Complex32 r • x 4096` 1.09 and
  `Float set x[i] := v 4096` 1.08, whose 1e6 sizes read 1.00, 0.92 and 1.00.
- `Float^[4] set x[i] := row`: 0.80 raw, 0.89 normalised (faster, or equal). `Float^[64] set x[i] :=
  row`: 0.38 raw, 0.41 normalised, 2.4× faster (s11: one `memcpy` per row instead of an element loop).
- View rows (`inj.view + strided` 0.99, `strided + strided` 1.02, `View.dot` 0.99/1.01,
  `View mat*ᵥvec` 1.01/1.02, `View mat*ᵥmat` 1.01/1.04 raw min-us medians; normalised 1.07, 1.04, 1.06, 1.07,
  0.98, 0.99, 1.00, 1.01): all inside the noise band of the unchanged rows. No regression from
  `flatLayout` (s23), the matrix-section regrouping (s24) or the `Tensor.toView` routing (s25.1). The
  `*ᵥ` rows use View/View operands (as at s1), so they do not time the extra call of the six mixed instances.
- `copySliceBenchmark`: contiguous 1D at `N = 8` and `64` (both destination offsets) are 0.52–0.70 of
  the baseline (`copyRangeBlocks`, s11: no `lean_nat_mul`), contiguous 2D and every `N ≥ 1024` row 0.94–1.06.
  `strided (src stride 2) N = 64` is 1.19 (24.8 → 28.6 ns per call; ratio to the reference 1.18, 1.0–1.4).
  The other strided rows are 1.01, 1.01, 1.00, 1.06 (`N = 8, 1024, 65536, 10⁶`). Placement, not code: the
  specialised `copyStrided` loop is byte-identical in both executables (`objdump -d`, addresses stripped)
  and has the same alignment modulo 64. To measure the sensitivity of the row, I rebuilt the **baseline**
  `copySliceBenchmark` with one unused `@[noinline] def` added to the benchmark file (library unchanged),
  which moves `runRows` by 0x720 bytes. Ten interleaved runs (`copySliceBenchmark 32 8`, pinned to CPU 11,
  waiting for load below 7, three binaries per round): ns per call, median (min–max), baseline 42.9 (39.1–58.4),
  baseline with the shifted code 59.0 (58.3–74.6), new 49.0 (34.4–55.9). The same old library code moves
  by +38 % with an unrelated change, more than the 15–19 % between old and new, so the row cannot
  distinguish them. No fix.
- `bufferBenchmark`: 0.97–1.02 for all rows of size 4096, 0.97–0.98 for the 10⁷ `sum`/`axpy`/`axpyC`
  rows, 1.00–1.01 for `replicate`/`ofFn`/`ofUFn`/`push` at 10⁷, and 1.04–1.05 for `zipWith`, `axpy
  zipWithInPlace`, `axpy uget/uset` at 10⁷ (range 0.77–1.57). `BufferBenchmark.c` is byte-identical in the
  two trees and the FloatArray reference rows in the same runs move by the same amounts (0.97–0.98 for the
  sum/axpy pairs), so this is the memory-bound noise of 80 MB operands (huge-page coverage, as in the
  Phase 3 notes), not a change. Noise.
- `complex64GemvBenchmark`: all rows 0.98–1.06 (6 rounds), the native column 0.99–1.05; the native
  descriptor path is unchanged (below).

#### Generated C against the baseline

Both trees' `.lake/build/ir` were compared function by function, after renaming the local variables
(`v_x_1234_` → `V`) and ignoring the order of local declarations (scripts in `/tmp/s26`, not kept in the
repository); a second comparison grouped the functions by name and compared the multiset of calls.

- **Tensor-of-tensors `set` (`copyRange`).** `TensorOpsBenchmark.c`: in the baseline `setRows` loops
  over rows and calls `writeBlockLoop`, a specialised `USize` element loop (`memcpy` read, `memcpy`
  write, `goto _start`) with `lean_usize_of_nat` on the offsets; in the new C each row is one `flatLength`,
  one `lean_nat_mul` and one inline `memcpy` with `lean_is_exclusive`. The 6 `writeBlock*` functions and
  the 4 `setRows` loop specialisations are the only functions that exist on one side only. The
  `Buffer.copyRangeBytes` and `copyRange` bodies of `Ops.c` lose three `lean_nat_mul` and three
  `lean_dec` (the products are formed on unboxed scalars in the new `Bytes.copyRangeBlocks`); the same
  change is in the contiguous branches of `CopySliceBenchmark.c`.
- **Lookup/Ragged/Bucket checkers and builders.** Baseline `Lookup.c`, `Ragged.c`, `Bucket.c` call
  `getBangImpl` 13, 16 and 70 times, with 2, 2 and 5 `lean_box_uint64`/`lean_unbox_uint64` and 2, 2 and 14
  closure sites; the new files have 0, 0 and 15 calls, 0, 0 and 4 box sites (only in `_boxed` wrappers)
  and 0, 0 and 0 closure sites. The `Nat.allTR.loop` specialisations iterate with `goto _start` and read
  with inline `__builtin_memcpy` (2 → 3, 1 → 6, 3 → 56 sites). The 15 remaining `getBangImpl` calls
  in `Bucket.c` are the `UInt64`-valued reads of the kernels `bucketCounts`, `bucketMaps`
  and the cursor loop, which no Phase 5 step changed, and the `_boxed` wrappers. `Ragged.start` and
  `Ragged.finish` are an inline bounds test plus a `memcpy` read plus `lean_uint64_to_nat`.
  `bucketCursors` is one `copyRange` instead of a loop (`bucketCursors_loop` and `bucketOffsets_loop`
  are gone, `bucketOffsets` is a `forIn` loop with one loop variable). `decideCertificate` has 0
  allocations instead of 10. These are the intended changes of s6–s10.
- **Strided ger (`axpyStrided`).** `StridedTensorAlgebra.c`: `gerColsStrided` (4 functions) is gone;
  the two call sites in `gerRowsStrided` now call `axpyStrided___redArg` with the same 10 arguments. The
  remaining differences in the file (`tensorGemvImpl`, `tensorGerImpl`, `tensorGemmImpl` `lam__0___boxed`)
  are the position of one `lean_unbox_usize` temporary. `TensorScatter.c`, `TensorType.c` are byte-identical.
- **`Layout.offsetUSize` sites.** `Layout.c` has the new `offsetUSize` (one `lean_usize_of_nat`; it is
  `@[inline]`, so no call remains). `StridedTensorType.c`: after normalisation only
  `layoutGatherImpl___lam__1___boxed` differs, again by the position of an `lean_unbox_usize`; `copySliceImpl`
  is identical. `Complex64GemvBenchmark.c` and `BufferBenchmark.c`: no difference after normalisation
  (before it, 5 functions differ in the name of a `USize` local).
- **View operations.** `View.c` has 166 functions in both trees; grouped by normalised name 27 of 128
  groups differ in their multiset of calls. The differences are: `extractMap` is `flatLayout` (now `@[inline]`,
  so `extractImpl` carries one `HTupleMap.comp` and two more allocations of the layout record, once per
  call); the `instVMulProd` lambdas of the six mixed instances call `Tensor.toView___redArg` six times
  instead of `HTupleMap.id` (s25.1: one call per product, same allocation); and the rest are
  `lean_inc`/`lean_dec`/`lean_ctor_set` counts in `InjectiveView.set`, `fill`, `+`, `-`, `View.dot`
  (e.g. `View.dot` `lean_inc` 42 → 38, `lean_ctor_set` 21 → 23) that come from the regrouped sections and
  `flatLayout`, with no new call to an element-level function. In `TensorOpsBenchmark.c` 7 groups differ
  after grouping: `setRows` and, in `benchViews`, a few `lean_inc`/`lean_dec` counts (±4 of about 170).
- **Native Complex64 descriptor path (Phase 4 open item).** `Data/Scalars/**/*.c` (92 files, including
  `Complex64/NativeTensorAlgebra.c`) are byte-identical; `libNumLeanNative.so` has the same sha256 in both
  trees; `Complex64GemvBenchmark.c` has no difference after local-name normalisation, so the call of
  the native kernels and the descriptor construction are the same C. The rows of `complex64GemvBenchmark`
  agree (above).

Closing: the C changes are the intended ones (rows copied by `memcpy`, closure-free checkers, the shorter
ger, the routed mixed `*ᵥ`); no element-level loop got a new call, box or allocation. Runtime
rows agree with that. No fix was needed, so no code changed in this step.

#### Tables


##### bucketBenchmark (14 rounds)

| row | ns per unit: old | new | new/old |
|---|---|---|---|
| bucket? (whole) | 39.88 | 40.3 | 0.971 (0.58–1.81) |
| bucketCounts | 1.417 | 1.368 | 0.930 (0.55–1.64) |
| bucketOffsets+bucketCursors | 2.613 | 2.743 | 1.004 (0.60–1.74) |
| bucketMaps | 4.447 | 4.717 | 1.021 (0.63–1.70) |
| Bucketed.mkLinear? | 32.33 | 33.73 | 0.975 (0.58–1.67) |
| LookupMap.mk? | 1.748 | 1.6 | 0.879 (0.51–1.57) |
| Tensor.gather | 4.755 | 5.049 | 1.021 (0.75–1.60) |
| Ragged.mk? | 24.23 | 3.578 | 0.153 (0.08–0.27) |
| Ragged pass (finish - start) | 3.785 | 3.582 | 0.948 (0.47–1.70) |
| reference: FloatArray sum | 0.9205 | 0.9844 | 1.006 (0.64–1.76) |

##### tensorOpsBenchmark (14 rounds), min us

Per-round speed factor (median new/old over the 38 rows not touched in Phase 5): r1 0.27, r2 1.33, r3 1.23, r4 1.33, r5 1.03, r6 0.66, r7 0.76, r8 1.00, r9 0.73, r10 0.94, r11 0.98, r12 0.74, r13 0.76, r14 1.27

| row | old | new | paired new/old | normalised by round speed |
|---|---|---|---|---|
| Float Tensor.ofFn 4096 | 10.18 | 10.15 | 0.976 (0.65–1.16) | 1.105 (0.51–2.69) |
| Float sum x[i] 4096 | 5.392 | 4.625 | 0.938 (0.53–1.30) | 0.909 (0.48–2.60) |
| Float set x[i] := v 4096 | 5.859 | 5.317 | 0.933 (0.51–1.41) | 1.079 (0.55–1.87) |
| Float x + y 4096 | 2.851 | 2.043 | 0.768 (0.48–1.40) | 1.002 (0.46–1.74) |
| Float a • x 4096 | 2.176 | 1.685 | 0.769 (0.45–1.47) | 0.924 (0.37–1.63) |
| Float Axpy.axpy a x y 4096 | 2.736 | 2.254 | 0.798 (0.27–1.69) | 0.980 (0.51–1.45) |
| Float inner Float x y 4096 | 2.573 | 2.258 | 0.835 (0.57–1.63) | 0.994 (0.54–2.08) |
| Float32 sum x[i] 4096 | 6.238 | 5.637 | 0.891 (0.51–1.48) | 1.022 (0.59–1.86) |
| Float32 set x[i] := v 4096 | 6.404 | 5.63 | 0.813 (0.51–1.33) | 1.043 (0.56–1.87) |
| Complex64 sum x[i] 4096 | 5.615 | 5.165 | 0.865 (0.58–1.26) | 1.010 (0.53–2.12) |
| Complex64 set x[i] := v 4096 | 6.398 | 6.08 | 0.888 (0.61–1.93) | 1.046 (0.57–2.22) |
| Complex64 x + y 4096 | 5.417 | 4.659 | 0.754 (0.48–1.53) | 1.012 (0.58–1.74) |
| Complex64 c • x 4096 | 3.808 | 3.573 | 0.878 (0.53–1.97) | 1.035 (0.74–1.98) |
| Complex64 r • x 4096 | 2.501 | 2.396 | 0.967 (0.61–8.31) | 1.046 (0.76–6.53) |
| Complex64 Axpy.axpy r x y 4096 | 4.17 | 4.444 | 1.027 (0.45–3.89) | 1.051 (0.79–3.06) |
| Complex64 inner Float x y 4096 | 2.418 | 2.821 | 1.080 (0.17–2.88) | 1.052 (0.61–2.26) |
| Complex32 r • x 4096 | 4.004 | 4.503 | 1.163 (0.12–1.92) | 1.090 (0.44–1.57) |
| Complex32 Axpy.axpy r x y 4096 | 5.269 | 5.323 | 0.988 (0.15–2.28) | 1.026 (0.54–1.79) |
| Complex32 inner Float32 x y 4096 | 1.467 | 1.498 | 0.980 (0.14–2.16) | 1.073 (0.52–1.70) |
| Float Tensor.ofFn 1000000 | 3425 | 3413 | 0.898 (0.13–2.11) | 1.001 (0.47–1.66) |
| Float sum x[i] 1000000 | 1683 | 1585 | 0.801 (0.18–2.06) | 0.955 (0.67–1.62) |
| Float set x[i] := v 1000000 | 1696 | 1568 | 0.872 (0.18–1.76) | 1.000 (0.63–1.38) |
| Float x + y 1000000 | 706 | 654.7 | 0.830 (0.17–1.75) | 0.969 (0.59–1.38) |
| Float a • x 1000000 | 576.3 | 526.3 | 0.767 (0.19–1.52) | 0.919 (0.60–1.20) |
| Float Axpy.axpy a x y 1000000 | 747.4 | 692.7 | 0.809 (0.21–1.72) | 0.955 (0.52–1.35) |
| Float inner Float x y 1000000 | 752.4 | 682.3 | 0.753 (0.27–1.68) | 0.944 (0.70–1.32) |
| Float32 sum x[i] 1000000 | 1758 | 1580 | 0.837 (0.30–1.68) | 0.986 (0.81–1.32) |
| Float32 set x[i] := v 1000000 | 1714 | 1521 | 0.861 (0.18–1.70) | 0.967 (0.67–1.28) |
| Complex64 sum x[i] 1000000 | 1559 | 1406 | 0.954 (0.12–1.81) | 1.002 (0.43–1.36) |
| Complex64 set x[i] := v 1000000 | 1779 | 1599 | 0.996 (0.13–1.67) | 1.011 (0.47–1.26) |
| Complex64 x + y 1000000 | 1831 | 1726 | 0.988 (0.17–1.58) | 1.026 (0.62–1.30) |
| Complex64 c • x 1000000 | 1253 | 1168 | 0.890 (0.18–1.72) | 0.940 (0.64–1.29) |
| Complex64 r • x 1000000 | 934.3 | 908.8 | 0.884 (0.18–1.74) | 0.904 (0.66–1.41) |
| Complex64 Axpy.axpy r x y 1000000 | 1786 | 1672 | 0.927 (0.18–1.77) | 1.044 (0.66–1.43) |
| Complex64 inner Float x y 1000000 | 1417 | 1350 | 0.917 (0.28–1.81) | 1.002 (0.86–1.47) |
| Complex32 r • x 1000000 | 1500 | 1412 | 0.918 (0.20–1.67) | 0.923 (0.73–1.35) |
| Complex32 Axpy.axpy r x y 1000000 | 1829 | 1538 | 0.906 (0.33–1.66) | 0.962 (0.75–1.35) |
| Complex32 inner Float32 x y 1000000 | 578.5 | 472.2 | 0.928 (0.32–1.73) | 0.979 (0.79–1.40) |
| Float matVecMul 256 | 47.61 | 40.34 | 0.993 (0.36–1.73) | 1.021 (0.78–1.40) |
| Float matMul 128 | 1943 | 1723 | 0.958 (0.36–1.63) | 1.001 (0.78–1.32) |
| Float^[4] set x[i] := row 4096 | 24 | 19.72 | 0.827 (0.26–1.36) | 0.885 (0.62–1.10) |
| Float^[64] set x[i] := row 1024 | 40.29 | 16.9 | 0.404 (0.20–0.82) | 0.413 (0.30–0.75) |
| Float inj.view + strided 128 | 69.73 | 69.46 | 0.980 (0.50–1.59) | 1.068 (0.79–1.82) |
| Float strided + strided 128 | 68.92 | 67.04 | 1.027 (0.40–1.68) | 1.038 (0.81–1.47) |
| Float View.dot strided 128 | 1430 | 1397 | 0.990 (0.60–1.28) | 1.055 (0.78–2.18) |
| Float View.dot transp. 128 | 1524 | 1507 | 1.005 (0.63–1.25) | 1.065 (0.77–2.30) |
| Float View mat*ᵥvec strided 128 | 10.13 | 9.219 | 1.008 (0.42–1.57) | 0.984 (0.60–2.05) |
| Float View mat*ᵥvec transp. 128 | 14.21 | 13.06 | 1.015 (0.42–1.54) | 0.988 (0.62–1.92) |
| Float View mat*ᵥmat strided 128 | 2348 | 2140 | 1.012 (0.42–1.49) | 1.004 (0.64–2.05) |
| Float View mat*ᵥmat transp. 128 | 2611 | 2454 | 1.035 (0.42–1.43) | 1.014 (0.64–2.37) |

##### copySliceBenchmark (14 rounds)

| row | ns/call: old | new | new/old | ratio to ref: old | new | new/old |
|---|---|---|---|---|---|---|
| contiguous 1D N=8 | 6.685 | 3.425 | 0.517 (0.18–1.41) | 1.82 | 0.94 | 0.516 (0.50–0.52) |
| contiguous 2D N=8 | 20.46 | 20.27 | 0.985 (0.33–1.91) | 5.13 | 5.125 | 0.986 (0.94–1.12) |
| strided (src stride 2) N=8 | 4.83 | 4.83 | 1.006 (0.30–1.61) | 1.235 | 1.23 | 1.000 (0.97–1.02) |
| contiguous 1D, dst 261 N=8 | 6.79 | 3.73 | 0.543 (0.16–0.89) | 1.82 | 0.94 | 0.516 (0.51–0.54) |
| contiguous 2D, dst 261 N=8 | 20.5 | 20.45 | 1.012 (0.32–1.66) | 5.14 | 5.09 | 0.990 (0.97–1.15) |
| contiguous 1D N=64 | 9.08 | 6.325 | 0.700 (0.24–1.58) | 1.34 | 0.945 | 0.711 (0.64–0.87) |
| contiguous 2D N=64 | 22.77 | 22.89 | 1.001 (0.35–1.94) | 3.46 | 3.32 | 0.965 (0.89–1.02) |
| strided (src stride 2) N=64 | 24.83 | 28.63 | 1.192 (0.42–1.98) | 3.625 | 4.22 | 1.184 (0.80–1.40) |
| contiguous 1D, dst 261 N=64 | 9.05 | 6.6 | 0.703 (0.24–1.39) | 1.34 | 0.92 | 0.687 (0.63–0.75) |
| contiguous 2D, dst 261 N=64 | 22.97 | 22.77 | 0.989 (0.33–2.01) | 3.33 | 3.26 | 0.964 (0.90–1.04) |
| contiguous 1D N=1024 | 58.34 | 57.7 | 0.966 (0.31–2.16) | 1.03 | 0.99 | 0.961 (0.93–0.98) |
| contiguous 2D N=1024 | 68.32 | 65.3 | 0.937 (0.30–2.08) | 1.25 | 1.15 | 0.927 (0.91–0.94) |
| strided (src stride 2) N=1024 | 274.3 | 278.7 | 1.007 (0.34–2.25) | 4.89 | 4.89 | 1.000 (0.95–1.04) |
| contiguous 1D, dst 261 N=1024 | 58.72 | 56.91 | 0.960 (0.33–2.13) | 1.06 | 1.02 | 0.962 (0.95–0.98) |
| contiguous 2D, dst 261 N=1024 | 66.09 | 63.75 | 0.950 (0.32–2.13) | 1.23 | 1.17 | 0.951 (0.91–0.96) |
| contiguous 1D N=65536 | 8946 | 8972 | 1.000 (0.36–2.20) | 1 | 1 | 1.000 (0.98–1.03) |
| contiguous 2D N=65536 | 8981 | 8967 | 0.999 (0.38–2.24) | 1 | 1 | 1.000 (0.91–1.06) |
| strided (src stride 2) N=65536 | 2.347e+04 | 2.337e+04 | 0.997 (0.38–2.22) | 2.59 | 2.58 | 0.996 (0.93–1.03) |
| contiguous 1D, dst 261 N=65536 | 8664 | 8745 | 1.000 (0.42–2.24) | 1 | 1 | 1.000 (0.99–1.03) |
| contiguous 2D, dst 261 N=65536 | 8676 | 8732 | 1.005 (0.40–2.25) | 1 | 1 | 1.000 (0.99–1.01) |
| contiguous 1D N=1000000 | 5.37e+05 | 5.336e+05 | 1.000 (0.42–2.05) | 1 | 1 | 1.000 (0.97–1.02) |
| contiguous 2D N=1000000 | 5.386e+05 | 5.394e+05 | 0.999 (0.41–1.88) | 1 | 1 | 1.000 (0.97–1.03) |
| strided (src stride 2) N=1000000 | 5.456e+05 | 4.965e+05 | 1.058 (0.31–1.79) | 1.74 | 1.625 | 0.992 (0.62–1.34) |
| contiguous 1D, dst 261 N=1000000 | 2.737e+05 | 2.772e+05 | 1.034 (0.40–1.75) | 1 | 1 | 1.000 (0.93–1.07) |
| contiguous 2D, dst 261 N=1000000 | 2.73e+05 | 2.771e+05 | 1.000 (0.38–1.80) | 1 | 1 | 1.000 (0.96–1.05) |

##### bufferBenchmark (14 rounds)

| row | ms/run: old | new | new/old |
|---|---|---|---|
| sum Buffer n=4096 | 0.001845 | 0.001856 | 1.006 (0.94–1.19) |
| sum FloatArray n=4096 | 0.001762 | 0.001749 | 1.001 (0.87–1.30) |
| axpy Buffer n=4096 | 0.001845 | 0.001825 | 0.999 (0.88–1.30) |
| axpy FloatArray n=4096 | 0.001932 | 0.001927 | 0.993 (0.89–1.26) |
| sum Buffer n=10000000 | 5.743 | 5.381 | 0.980 (0.87–1.26) |
| sum FloatArray n=10000000 | 5.677 | 5.343 | 0.968 (0.78–1.26) |
| axpy Buffer n=10000000 | 8.7 | 8.414 | 0.973 (0.71–1.11) |
| axpy FloatArray n=10000000 | 8.651 | 8.391 | 0.983 (0.81–1.16) |
| axpyC Buffer n=2048 | 0.001456 | 0.001441 | 0.987 (0.69–1.27) |
| axpyC FloatArray n=2048 | 0.001609 | 0.001591 | 0.987 (0.66–1.23) |
| axpyC Buffer n=5000000 | 8.353 | 8.109 | 0.972 (0.72–1.10) |
| axpyC FloatArray n=5000000 | 8.207 | 8.007 | 0.973 (0.87–1.12) |
| replicate (uninit) n=4096 | 0.0009985 | 0.0009955 | 0.988 (0.77–1.03) |
| replicate (zeroed) n=4096 | 0.001371 | 0.001393 | 1.013 (0.81–1.11) |
| ofFn (copy of src) n=4096 | 0.002943 | 0.00295 | 1.009 (0.69–1.03) |
| ofUFn (copy of src) n=4096 | 0.002971 | 0.002922 | 0.989 (0.66–1.09) |
| push (copy of src) n=4096 | 0.008643 | 0.008613 | 0.993 (0.70–1.20) |
| zipWith (allocating) n=4096 | 0.001999 | 0.002019 | 1.008 (0.66–1.17) |
| axpy zipWithInPlace n=4096 | 0.001955 | 0.001943 | 0.997 (0.65–1.18) |
| axpy uget/uset n=4096 | 0.001949 | 0.001951 | 1.009 (0.68–1.28) |
| replicate (uninit) n=10000000 | 4.833 | 4.943 | 1.011 (0.76–1.16) |
| replicate (zeroed) n=10000000 | 8.955 | 9.09 | 1.003 (0.77–1.12) |
| ofFn (copy of src) n=10000000 | 8.724 | 8.729 | 1.006 (0.87–1.38) |
| ofUFn (copy of src) n=10000000 | 8.229 | 8.311 | 1.008 (0.82–1.65) |
| push (copy of src) n=10000000 | 48.31 | 48.86 | 1.011 (0.69–1.75) |
| zipWith (allocating) n=10000000 | 9.623 | 10.03 | 1.052 (0.86–1.35) |
| axpy zipWithInPlace n=10000000 | 12.9 | 13.17 | 1.049 (0.79–1.41) |
| axpy uget/uset n=10000000 | 12.77 | 12.82 | 1.041 (0.77–1.57) |

##### complex64GemvBenchmark (6 rounds)

| row | Lean impl / complex route ns: old | new | new/old | native ns: old | new | new/old |
|---|---|---|---|---|---|---|
| GEMV 1x1 | 19.1 | 19.05 | 0.984 (0.91–1.85) | 93.3 | 92.5 | 0.990 (0.96–1.98) |
| GEMV 10x10 | 204.4 | 201.5 | 0.990 (0.95–1.98) | 166.8 | 171.3 | 1.038 (0.96–2.03) |
| GEMV 32x32 | 1410 | 1399 | 1.014 (0.96–1.86) | 699.9 | 682.4 | 0.995 (0.95–1.59) |
| GEMV 256x256 | 6.389e+04 | 6.205e+04 | 0.984 (0.95–1.42) | 3.24e+04 | 3.295e+04 | 1.013 (1.00–1.60) |
| GEMM 10x10 | 2021 | 1984 | 0.991 (0.76–1.43) | 914.2 | 921.5 | 1.015 (0.97–1.55) |
| GEMM 32x32 | 4.59e+04 | 4.49e+04 | 0.992 (0.94–1.46) | 1.854e+04 | 1.844e+04 | 0.987 (0.97–1.48) |
| GEMM 256x256 | 1.762e+07 | 1.738e+07 | 1.006 (0.95–1.46) | 8.228e+06 | 8.066e+06 | 1.050 (0.93–1.51) |
| scal n = 16 | 17.2 | 17.8 | 1.051 (1.00–1.38) | 14.95 | 14.85 | 0.999 (0.95–1.39) |
| axpy n = 16 | 20.35 | 20.85 | 1.032 (0.98–1.41) | 14.45 | 14.35 | 1.014 (0.93–1.40) |
| inner n = 16 | 92.6 | 94.05 | 1.064 (0.98–1.33) | 14.1 | 13.6 | 1.039 (0.94–1.34) |
| scal n = 1024 | 808.3 | 777.4 | 0.978 (0.94–1.34) | 490.5 | 447.1 | 1.008 (0.84–1.33) |
| axpy n = 1024 | 992.5 | 923.7 | 1.001 (0.87–1.39) | 546 | 492 | 1.002 (0.84–1.46) |
| inner n = 1024 | 974.4 | 889.8 | 1.000 (0.86–1.50) | 296.4 | 265.6 | 1.003 (0.84–1.41) |
| scal n = 65536 | 5.25e+04 | 4.854e+04 | 0.987 (0.85–1.51) | 3.275e+04 | 3.08e+04 | 1.013 (0.87–1.45) |
| axpy n = 65536 | 6.331e+04 | 6.269e+04 | 1.002 (0.98–1.36) | 5.144e+04 | 5.023e+04 | 0.994 (0.95–1.31) |
| inner n = 65536 | 5.217e+04 | 5.166e+04 | 0.992 (0.98–1.25) | 3.192e+04 | 3.184e+04 | 1.013 (0.99–1.31) |

### Phase 5: removed and moved names (old → new), for Phase 7's table

All in namespace `NumLean` unless written otherwise; "deleted" means no replacement name (the replacement
is said in words). No aliases were kept. The per-step tables are in `### s2`–`### s25`; this is the
collection.

| old | new | step |
|---|---|---|
| `blockComponent_lt` (`Data/Vector/TensorType/CopyGather.lean`), `ArrayType.block_index_lt` | `Nat.mul_add_lt_mul_of_lt_of_lt_right` (`Mathlib/Data/Nat/Block.lean`) | s2 |
| `Buffer.mul_add_le_mul`, `Buffer.mul_add_le_of_lt_div`, `Buffer.mul_add_le_or`, `Buffer.add_mul_le_of_le_div` | `Nat.mul_add_le_mul_of_lt`, `Nat.mul_add_le_of_lt_div`, `Nat.mul_add_le_or_mul_add_le_of_ne`, `Nat.add_mul_le_of_le_div` | s2 |
| `ArrayType.div_lt_of_lt_mul'`, `ArrayType.mod_lt_of_lt_mul'` | `Nat.div_lt_of_lt_mul_comm`, `Nat.mod_lt_of_lt_mul` | s2 |
| `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt` (two copies each, `Interfaces/Fold/RcoNative.lean`), `Buffer.toNat_add_one_of_lt`, `Buffer.toNat_add_of_lt_size` | `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`, `USize.toNat_add_of_lt_size` (root namespace, `Mathlib/Data/UInt.lean`) | s3 |
| `Tensor.nat_all_eq_true_iff_forall_fin` | `Nat.all_eq_true_iff_forall_fin` (`Mathlib/Data/Nat/All.lean`) | s4 |
| `Tensor.decidableForallFin` | deleted (unused; core's `Nat.decidableForallFin` is the same instance) | s4 |
| `Buffer.heq_of_size_eq`, `Buffer.heq_of_size_eq_of_prop` | `heq_of_forall_lt_eq`, `heq_of_forall_pred_eq` (`Mathlib/Logic/HEq.lean`) | s5 |
| `Buffer.read_eq_of_offset_eq` | `ByteRepr.read_eq_of_offset_eq` | s5 |
| `Buffer.congr_usizeFn`, `Buffer.congr_usizeFn₂`, private `read_congr_rel` | deleted: `by congr 1; exact …`, `hab.2` | s5 |
| `readLE_congr` | deleted (`readLE_congr_offset` and the class law `ByteRepr.read_congr` remain) | s5 |
| `Tensor.offsetNat`, `Tensor.offsetNat_eq` | `Buffer.getNat!`, `Buffer.getNat!_eq` (and `(b.get! i).toNat` at 294 sites) | s6 |
| `LookupMap` fields `table_size`, `table_bound`; `LookupMap.Valid` (a `def`) | field `valid : LookupMap.Valid m n table`; `Valid` a `structure … : Prop` with fields `size_eq`, `getNat!_lt`; `LookupMap.table_size` is a `@[simp]` theorem | s7 |
| `Ragged.start_le_end`, `Ragged.end_le_values` | `Ragged.start_le_finish`, `Ragged.finish_le_nValues` | s8 |
| `Ragged.start_add_length_le_values` | deleted: `Ragged.start_add_segmentLength_le`; new `Ragged.segmentLength`, `Ragged.start_add_segmentLength` | s8 |
| `Tensor.OffsetsValid` (a `def`) | `structure … : Prop`, fields `size_pos`, `getNat!_zero`, `getNat!_le_getNat!`, `getNat!_le`; `Ragged.offset_zero` is stated with `getNat!` | s8 |
| `Bucketed.Certificate`, `Bucketed.LinearCertificate` (16-fold `∧`) | `structure … : Prop`, fields in `### s9` | s9 |
| `Certificate.key_bound`, `permutation_bound`, `inverse_bound`, `sortedness`, `stability`, `offsets_end`, `offsets_bound`, `offsets_nondecreasing` (and the projections `keys_size`, …, `offset_span_iff`) | the fields `key_lt`, `permutation_lt`, `inverse_lt`, `sorted`, `stable`, `offsets_last`, `offsets_le`, `offsets_mono` (same names for the others) | s9 |
| `Bucketed.certificate` (field), `Bucketed.inverse_permutation`, `permutation_inverse`, `sortedness`, `stability`, `offset_span_iff`, `offsets_valid` | field `Bucketed.valid`; the others deleted (`bucketed.valid.<field>`) | s9 |
| `LinearCertificateChecked`, `linearCertificateChecked_iff` | deleted: `decideLinearCertificate` decides `LinearCertificate` | s9 |
| `Tensor.gather_access`, `Bucketed.gather_access` | `Tensor.getElem_gather`, `Bucketed.getElem_gather` | s10 |
| `Bucketed.offsets_valid_for_ragged` | `Bucketed.offsetsValid` | s10 |
| `Tensor.writeBlock`, `writeBlockImpl`, `writeBlockLoop`, `size_writeBlock`, `get_writeBlock_of_not_mem`, `get_writeBlock_of_mem` | deleted: `ArrayType.copyRange x.data 0 ks off (nI * nX) _ _` and its laws; new `Bytes.copyRangeBlocks` (`ByteRepr/Native.lean`), `Buffer.copyRangeBytes_eq` | s11 |
| `Tensor.atLayout_id_fromFin` | `Tensor.atLayout_id` (indexed by `FinHTuple.leafEquiv n`); new `FinHTuple.sum_fromFin` | s12 |
| `Tensor.size` | deleted: `ArrayType.size t.data`; `Tensor.shape : Shape r`, `Tensor.rank : Rank` get return types | s12 |
| `Matrix.EntrywiseOrder.instLattice`, `Matrix.abs_apply` (`Data/Tensor/Algebra/ToRn.lean`) | same names, `Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean` | s13 |
| `Tensor.lt_size_data`, `data_ext`, `equivFun`, `flatEquiv` (+ simp lemmas), `lt_size_data_of` (`ToRn.lean`, `Lawful.lean`) | same names, `Data/Tensor/Basic.lean`; `flatEquiv_zero` to `Algebra/Ops.lean` | s13 |
| `Tensor.flatEquiv_apply` (`@[simp]`, storage element) | `Tensor.flatEquiv_apply_get` | s14 |
| `Tensor.flatEquiv_apply'` (`flatEquiv x k = x.flat[k]`) | `Tensor.flatEquiv_apply` | s14 |
| `Tensor.getElem_eq_getElem_flat_scalar` (`Algebra/Equiv.lean`) | `Tensor.getElem_eq_getElem_flat` (`Data/Tensor/Basic.lean`) | s14 |
| `get_data_eq_getElem_flat` (`Algebra/Lawful.lean`) | same name, `Data/Tensor/Basic.lean` | s14 |
| `Tensor.getElem_eq_arrayType_get`, `getElem_ofFlat_scalar`, `Tensor.getComp`, `norm_getElem_sq_eq_sum_getComp` | deleted (`get_data_eq_getElem_flat`, `getElem_eq_getElem_flat` + `flat_ofFlat`); `getComp_getElem_eq_get` stays | s14 |
| modules `Data/Tensor/Algebra/AdjointSpace`, `Data/Tensor/Algebra/LawfulRNorm` | `Data/Tensor/Algebra/Lawful` (`instLawfulRNorm`, `instLawfulRNormInner`) | s15 |
| `norm_eq_sqrt_re_dot`, `norm_eq_sqrt_dot`, `inner_eq_dot`, `toReal_rnorm_eq_norm₂`, `norm_toRn_eq_sqrt` | deleted (`norm_toRn_sq`; `(norm₂_eq_norm v).symm`; `LawfulRNormInner.rnorm_eq_norm₂`) | s15 |
| `Tensor.toReal_rnorm_eq_sqrt_sum`, `toReal_re_inner_self`, `rnorm_eq_norm`, `dot_def` | same names, `private` | s15 |
| `Tensor.inner_add_left'`, `inner_smul_left'`, `norm_smul'` | `Tensor.dot_add_left`, `dot_smul_left`, `norm_smul_eq` | s15 |
| `sum_fromFin`, `card_index` (private, `MatrixRounding.lean`) | `IndexType.sum_fromFin`, `IndexType.card_eq` (public, `Interfaces/IndexType.lean`) | s17 |
| `Tensor.getElem_flat_of_layout_eq`, `getElem_flat_cast`, `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_matVecMul_eq_tensorGemv`, `getElem_matMul_eq_tensorGemm` (public, `Algebra/Equiv.lean`) | same names, `private` in `Algebra/MatrixRounding.lean` | s17 |
| `where` auxiliaries `axpy_error_le`, `ger_error_le` (`Data/ArrayType/ComplexTensorRounding.lean`) | `LawfulRoundingRCOps.norm_add_mul_error_le`, `norm_add_mul_mul_error_le` (`Interfaces/Rounding/RCOpsNorm.lean`) | s18 |
| `Tensor.foldl_max_spec` | deleted: `Rounding.foldl_max_spec` (stated with `let m`), private `Tensor.maxEntry_spec` | s19 |
| `ArrayType.getElem_tensor{Scal,Mul,Axpy,AxpySelf,Ger,Gemv,Gemm}_eval` | `ArrayType.atLayout_tensor{Scal,Mul,Axpy,AxpySelf,Ger,Gemv,Gemm}` | s20 |
| `ArrayType.tensorSum_eq`, `ArrayType.tensorDot_eq` | `ArrayType.tensorSum_eq_vector_tensorSum`, `ArrayType.tensorDot_eq_vector_tensorDot` | s20 |
| `ArrayType.gerColsStrided` | deleted: `ArrayType.axpyStrided` | s21 |
| `map.offset.toScalar.toUSize` (24 sites) | `Tensor.Layout.offsetUSize` | s21 |
| `flatTensorType?`, `canonicalShapeTreeOfIndexType?`, `shapeOfIndexType?` (meta, `Notation.lean`, `SliceNotation.lean`) | `tensorType?`, `indexShape?` + `ShapeTree.ofIndexShape` (`Data/Tensor/NotationMeta.lean`) | s22 |
| `View.extractMap` | `View.flatLayout` (`@[inline]`); new `InjectiveView.injective_flatLayout` | s23 |
| `NDArray.tensorShapeSize` (`ArrayType` namespace) | deleted: `TensorIndexTypeOfRank.size_eq_shape_size` | s23 |
| `add_inj_view_inj_view`, `add_inj_view_tensor`, `sub_inj_view_inj_view`, `sub_inj_view_tensor` | `InjectiveView.add_toView`, `add_tensor_toView`, `sub_toView`, `sub_tensor_toView` | s24 |
| instance names `instVMulProd__N` of the `View` products | renumbered (grouped by operation); nothing refers to them | s24 |

New public names of the phase (not renames): `Nat.mul_add_le_mul_of_lt` … (s2); `Nat.decideForallFin` (s7);
`Buffer.getNat!`, `getNat!_ofArray` (s6); `Ragged.segmentLength` (s8); `Bucketed.keyAt`, `sourceAt`,
`LinearCertificate.keyAt_le_keyAt`, `sourceAt_lt_sourceAt` (s9); `Bytes.copyRangeBlocks` (s11);
`FinHTuple.sum_fromFin` (s12); `Tensor.Layout.injective_id` (s16); `IndexType.sum_fromFin`, `card_eq` (s17);
`LawfulRoundingROps.gamma_nonneg`, `gemvUnderflow_nonneg` (s18); `Tensor.Layout.offsetUSize` (s21);
`FinHTuple.rowMajorIndex_fromFin`, `FinHTupleMap.mem_rangeNat_of_eval_eq`, `rangeNatInv_eq_of_eval_eq` (s25.2);
`View.getElem_vecMatMul_toView`, `vecMatMul_toView`, `getElem_matVecMul_toView`, `matVecMul_toView`,
`getElem_matMul_toView`, `matMul_toView` (s25.3, s25.4).

New modules: `Mathlib/Data/Nat/Block.lean`, `Mathlib/Data/Nat/All.lean`, `Mathlib/Data/UInt.lean`,
`Mathlib/Logic/HEq.lean`, `Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean`, `Data/Tensor/NotationMeta.lean`,
`Data/Tensor/Algebra/ViewMatMul.lean`, `Tests/ViewMatMul.lean`. Deleted modules:
`Data/Tensor/Algebra/AdjointSpace.lean`, `Data/Tensor/Algebra/LawfulRNorm.lean`.

Kept on purpose (grep hits that are not leftovers): `ByteRepr.read_eq_of_offset_eq` (the new name of
`Buffer.read_eq_of_offset_eq`); `NumLean/Data/Prod/Algebra/LawfulRNorm.lean` (the `Prod` instance, a different
module; `Tests/LawfulRNorm.lean` too); the Mathlib-layer lemmas `inner_add_left'`, `inner_smul_left'`
(`Mathlib/AdjointSpace/`, other declarations); `Vector.getElem_tensor{Scal,Mul,Axpy,AxpySelf,Ger,Gemv,Gemm}_eval`
(`Data/Vector/TensorAlgebra/Lemmas.lean`, Phase 6).

**Grep of the old names** (2026-10-28, final state): the 64 patterns of the table (one per old name, with a
guard against the new name where the two share a stem, for example `ByteRepr.read_eq_of_offset_eq`; the old
module paths `Algebra/AdjointSpace`, `Algebra/LawfulRNorm`), searched with `grep -rnP` over `NumLean/`,
`Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` and `NumLean/Interfaces/README.md`. Result: empty except
for the names kept on purpose above. `writeBlock`, `offsetNat`, `tensorShapeSize`, `extractMap`,
`gerColsStrided` also match nothing unanchored.

#### Phase 5: account of every finding

| finding | status | where |
|---|---|---|
| T3 | done: `Certificate` and `LinearCertificate` are `structure … : Prop` with named fields stated with `keyAt`/`sourceAt`/`getNat!`; the 15 projection lemmas and the `Bucketed` restatements are deleted; `Bucket.lean` 625 → 435 lines (the finding expected about 350). | s9 |
| T4 | done, adapted: `dot_eq_sum_data`, `toReal_re_inner_self`, `toReal_rnorm_eq_sqrt_sum`, `norm_toRn_sq`, `norm_toCn_sq` and `norm_toCn_eq_sqrt` are stated with `flatEquiv x k`; `x.flat[k]` is in no statement of `Lawful.lean` or `ToRn.lean` (`flatEquiv_apply` is the one bridge); `Tensor.getComp` is deleted. Not done: `blockComp` stays, because using `flatEquiv` as the `ofFnBlocks` block function builds an `Equiv` structure and calls it through a closure per block (the C of `mkRows` changed); it has a docstring and `blockComp_eq_flatEquiv`. | s14 |
| T5 | done: the six index lemmas moved into `MatrixRounding.lean`, their only user, as `private`; the statements keep the explicit layouts (no named layout was added, none would be shorter). | s17 |
| T7 + M23 | done: `Rounding.foldl_max_spec` has `let m := Fin.foldl …`; `Tensor.foldl_max_spec` deleted, one private `Tensor.maxEntry_spec`. | s19 |
| T8 | done: `getElem_mk` is stated with `offset i` and the named bound (`rfl`, no `by`); `atLayout_id` / `sum_id_atLayout` reindexed by `FinHTuple.leafEquiv`, with one new lemma `FinHTuple.sum_fromFin` for the kernel laws. | s12 |
| T9 | done: `Ragged.segmentLength`; `start_add_length_le_values` deleted (`start_add_segmentLength_le`). | s8 |
| T10 | done, with one run-time addition: `set` of a tensor of tensors is `ArrayType.copyRange`; the `WriteBlock` section is deleted. `Bytes.copyRangeBlocks` (precompiled module) forms the three products on unboxed scalars (two `lean_nat_mul` per row were 1 ns at `k = 4`). Float^[64] row 2.4× faster; `k = 4` equal or faster. | s11, s26 |
| T11 | done: `View.flatLayout` (`@[inline]`) is the one place of the linearised layout cast, `tensorShapeSize` deleted. `fill`'s source, `sum` and the matrix operations use other maps and keep their layouts (reasons in `### s23`). `TensorIndexTypeOfRank.size_eq_shape_size` is not renamed (open, Phase 6). | s23 |
| T12 | done, adapted by the owner's decision (A) of 2026-10-28: both definitions kept (nothing changes at run time); the six mixed `Tensor`/`View` instances go through `Tensor.toView` (one extra call per product); `View.vecMatMul`/`matVecMul`/`matMul` at `toView` operands are proved equal to the `Tensor` `*ᵥ` once, in exact arithmetic (`ViewMatMul.lean`, `Tests/ViewMatMul.lean`). Rejected: the finding's `Coe (Tensor X I) (View X I I)` (the owner kept the mixed instances); no float equation, because the kernel classes carry no laws and β = 0 and β = 1 differ on a `-0` destination (option C rejected). | s25 |
| T13 | done: `Layout.injective_id`; the tensor operations' bodies and the `*_def` theorems are one expression and `rfl`. | s16 |
| T14 | done, adapted: `getElem_flat` and `get_data_eq_getElem_flat` (one per direction), `flatEquiv_apply` / `flatEquiv_apply_get` (the bridge and the storage form) and `getElem_eq_getElem_flat` (the `* 1` cast lemma, which the others cannot derive) in `Basic.lean`; `getElem_eq_arrayType_get`, `getElem_ofFlat_scalar`, `flatEquiv_apply'` deleted. The six statements are now four (`getElem_flat`, `get_data_eq_getElem_flat`, `getElem_eq_getElem_flat`, `flatEquiv_apply`) besides the storage form `flatEquiv_apply_get`; the finding's "6 → 2" is not reached, because the cast lemma cannot be derived from the others. | s14 |
| T15 | done: one formula per fact (`norm_def`, `norm_toRn`, `norm_toRn_sq`, `norm_eq_sqrt_sum`, `inner_eq_sum_star`, `rnorm_def` public); `AdjointSpace.lean` and `LawfulRNorm.lean` merged into `Lawful.lean`; three unused formulas and `norm_toRn_eq_sqrt` deleted, four made private. | s15 |
| T16 | done: `Mathlib/Data/Nat/Block.lean` (seven statements); `getElem_set_ne` lost its 25-line case split. | s2 |
| T17 | done: `Mathlib/Data/UInt.lean`; the two `RcoNative` copies, `Buffer.toNat_add_one_of_lt` and `Buffer.toNat_add_of_lt_size` deleted. The `Meta/ForAll/RcoNative.lean` copy of the finding was already gone before Phase 5. | s3 |
| T20 | done: `Data/Tensor/NotationMeta.lean` holds `isAtom`, `natLitValue?`, `tensorType?`, `indexShape?`; `elabTensorOfFnNotation` has one `uncurryIfNeeded` and one `mkTensorOfFnStxOf`. | s22 |
| T21 | done: `gerColsStrided` deleted (`gerRowsStrided` calls `axpyStrided`); the soundness paragraph is in the three module docs only; `Layout.offsetUSize` replaces the 24 sites. C identical except for the removed definitions. | s21 |
| T22 | done, adapted: every bounded `∀` of the three types is decided by `Nat.decideForallFin` (the stack-safe `Nat.all` loop, specialised at the call site) and not by core's `Nat.decidableForallFin` as the finding says, because that instance calls the test through a closure (`LookupMap.mk?` 6× and `Ragged.mk?` 6× slower; recorded in s7/s8/s9). The `decide…` + `instance` + `mk?` pattern remains once per type (each has its own check); the `Checked` copy is deleted; `LookupMap`, `Ragged` and `Bucketed` have one `valid` field of a `Prop` structure. `Ragged.mk?` is 0.15 of the baseline, `LookupMap.mk?` 0.88. | s7, s8, s9, s26 |
| T25 | done: `Matrix.EntrywiseOrder` in `Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean`; `lt_size_data`, `data_ext`, `equivFun`, `flatEquiv` in `Basic.lean` (`flatEquiv_zero` in `Algebra/Ops.lean`); `lt_size_data_of` kept, it is not a duplicate. | s13 |
| T26 | done: `Nat.all_eq_true_iff_forall_fin` (`Mathlib/Data/Nat/All.lean`; `decidableForallFin` deleted as unused), `heq_of_forall_lt_eq`/`heq_of_forall_pred_eq` (`Mathlib/Logic/HEq.lean`; they cannot be private, the exposed bodies of `liftIdx`/`liftSize` use them), `ByteRepr.read_eq_of_offset_eq`, `congr_usizeFn(₂)` and `read_congr_rel` inlined. | s4, s5 |
| T27 | done: `Buffer.getNat!` (`@[implemented_by getNatBangImpl]`, an inline copy of `getBangImpl` at `UInt64`; a plain or `@[inline]` def added a call or a box per read); 294 sites; `Tensor.offsetNat` deleted. | s6 |
| T28 | done, adapted: `LawfulRoundingROps.gamma_nonneg` and `gemvUnderflow_nonneg` take the `GammaValid` hypothesis plus the side condition `N - 1 ≤ n` (one hypothesis more than "only `hn`", so the sites keep `GammaValid … (nJ + 2)`). | s18 |
| T29 | done: `LawfulRoundingRCOps.norm_add_mul_error_le`, `norm_add_mul_mul_error_le` in `RCOpsNorm.lean`. | s18 |
| T30 | done: `ArrayType.atLayout_tensor*`, `tensorSum_eq_vector_tensorSum`, `tensorDot_eq_vector_tensorDot`; the `Vector.getElem_tensor*_eval` names are untouched (open, Phase 6). | s20 |
| T32 | done: `getElem_gather`, `start_le_finish`, `finish_le_nValues`, `offsetsValid`, `InjectiveView.add_toView` and its three siblings, `dot_add_left`, `dot_smul_left`, `norm_smul_eq`; `LinearCertificateChecked` deleted with T22. | s8, s9, s10, s15, s24 |
| T33 | done, adapted: `bucketOffsets` is a `for` loop (it reads the running total back from the buffer, one loop variable, no boxing) and `bucketCursors` is one `copyRange`; `bucketCounts` and `bucketMaps` keep their recursion, because the `for` versions measured 40 % and 10 % slower (the two docstrings say so). | s10 |
| T34 | done: one scalar `variable` line and one section per operation (`VecMatMul`, `MatVecMul`, `MatMul`) with only the index types it uses; `X` is the scalar `R`; the index type `K` is `L` in `View.lean`, `VMul.lean`, `MatrixRounding.lean` (the finding's `MatrixRounding.lean:310` was `393-526`). | s24 |
| T35 | done: `Tensor.shape : Shape r`, `Tensor.rank : Rank`, `Tensor.size` deleted. | s12 |
| `sum_fromFin` / `card_index` leftover | done: `IndexType.sum_fromFin`, `IndexType.card_eq`, used by `MatrixRounding.lean` (4 + 2 sites) and `Equiv.lean` (three `Equiv.sum_comp` steps). | s17 |
| T6-lite (decision 6) | done as far as the decision goes: `Fin (nI * nX)` indexing is kept; the `* 1` cast is hidden behind `getElem_eq_getElem_flat` (`rfl`), `getElem_mk` and `atLayout_id`. The 31 `.cast h(…)` sites of `VMul`, `Equiv` and `MatrixRounding` keep their count (the six `IndexLemmas` moved from `Equiv` to `MatrixRounding`, private); no named layout was added. | s12, s14, s17 |
| `readLE_congr` (Phase 4 open item) | done: deleted; `readLE_congr_offset` and the class law `ByteRepr.read_congr` cover every use. | s5 |

#### Phase 5: open items for Phases 6 and 7

- Phase 6 (Interfaces naming pass): rename the field `TensorIndexTypeOfRank.size_eq_shape_size` (the
  finding's `card_eq_numel`; about 25 users in `Tensor/`); decide the names of the
  `Vector.getElem_tensor*_eval` lemmas of `Data/Vector/TensorAlgebra/Lemmas.lean` (the `ArrayType`
  lemmas that use them were renamed in s20 to `atLayout_tensor*`; the Vector ones state `getElem` of a
  vector and keep their names until Phase 6 decides).
- Phase 7: `Tensor.toView` is not `@[inline]`, so each of the six mixed Tensor/View `*ᵥ` products makes
  one extra direct call (s25.1; no extra allocation). Marking it `@[inline]` would remove it; not done,
  because no row measures it.
- Phase 7: the `UInt64`-valued reads of the kernels `bucketCounts`, `bucketMaps` and the cursor loop
  still use `Buffer.get!` (15 `getBangImpl` calls in `Bucket.c`); a name for "read as `UInt64`" is a
  naming question only.
- Phase 7: the strided `copySlice` row at `N = 64` of `copySliceBenchmark` is 15-19 % slower in the new
  executable with identical machine code of the loop (s26); a code-placement effect of +38 % was
  reproduced on the baseline, so there is nothing to fix, but a future run of that row should be read
  with that in mind.
- Phase 7: `View.extractImpl` carries one inlined layout build per call (`flatLayout` is `@[inline]`, s23);
  not measurable in the rows.
- Phase 7 / owner: the stale root file `ProbeRowMajor.lean` (Phase 4 open item) is still there.
- Float storages have no equation `View.matMul = Tensor *ᵥ` (owner decision (A)); the README says so.
- The README and the docstrings say nothing about the new `Tests/ViewMatMul.lean` beyond this note;
  the `Interfaces/Algebra/README.md` was updated in s15 for the merged norm instances.

#### Gate checks

Run on the final state (2026-10-28, after s26 and the README of s27):
- `lake build NumLeanAll Tests` passes (3798 jobs) with no `warning:` or `error:` line; the only messages
  are the 104 `info` lines replayed from `#synth`/`#check` in the tests.
- `lake exe tests` exits 0 and prints `tests done!` (including the new `Tests.ViewMatMul`, the copy-slice,
  Buffer and Bucket tests).
- The removed-names grep above is empty (kept names excepted).
- `NumLean.lean` imports all 288 `.lean` modules under `NumLean/` and no absent one (checked with a script
  that compares the module paths with the `import` lines); it needed no change in this step.
- The proof-escape grep (the escape keywords the program rejects, spelled out in the project rules) finds
  no hit in `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` (comments excluded).
- `grep -rl lcProof NumLean` lists exactly the eleven files the README names (plus the README itself).
- README (`NumLean/Interfaces/README.md`): new paragraph "Generic facts live in `NumLean/Mathlib/`"
  (`Nat/Block`, `Nat/All`, `UInt`, `HEq`, `EntrywiseOrder`, `IndexType.sum_fromFin`/`card_eq`); the
  `Buffer UInt64` paragraph names `getNat!`, the `valid` fields and `Nat.decideForallFin`; the `Tensor`
  bullet names the flat API in `Basic.lean`, the merged `Lawful.lean`, `copyRange` for `set` of a tensor
  of tensors and `ViewMatMul.lean`; the `copyRange` paragraph names `Bytes.copyRangeBlocks`. It mentions no
  deleted declaration or file.

## Phase 6: Interfaces, Vector, HTuple, FinHTuple, Prod: statements and vocabulary [done]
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

Status: all items are done, adapted or rejected with a reason (s1–s25, 2026-10-29); the full build, `lake exe tests`, the removed-names grep and the benchmarks (`### s25`, no row above noise) pass; see `## Phase 6 decisions` and `#### Phase 6: account of every finding`. Open items for later phases are in `#### Phase 6: open items for Phase 7`.

## Phase 6 decisions [done]

### s1: baseline (2026-10-29)

**Baseline commit.** `f77d127` (Phase 5 gate). The library is unchanged by s1 (only this note).
`lake build tensorOpsBenchmark shortRowBenchmark` succeeds there.

**Method** (Phase 3 `### s1`, Phase 5 `### s26`): the two executables built from the worktree, started
directly (`LD_LIBRARY_PATH=.lake/build/lib`), pinned with `taskset -c 11`, 4 rounds alternating
`tensorOpsBenchmark`, `shortRowBenchmark`, each run gated on 1-minute load < 6 and on CPUs 10 and 11
being idle over 3 s (/proc/stat). Machine: i7-1280P, 18 logical CPUs. Load (1-minute, at start of each
run): r1 5.08 / 3.32, r2 3.05 / 2.56, r3 2.56 / 1.76, r4 1.62 / 5.44 (tensorOps / shortRow). Wall
(user) seconds, tensorOps: 20.56 (20.53), 19.77 (19.76), 22.68 (22.66), **146.50 (139.33)**; shortRow:
0.99, 0.98, 0.96, **1.87**. Round 4 was disturbed (a parallel build raised the load to 14.9 during the
tensorOps run; the shortRow run of round 4 is 2x slower on every row), so it is excluded: the tables use
rounds 1–3. In round 3 the last twelve tensorOps rows (the `View` rows) ran ~1.3x slower than in rounds
1–2 (throttling); their median is therefore the round 2 value, the best column the min. The close-out
should compare against the **best** column first and against the median second, and rerun the baseline
interleaved if a row differs by more than 10%.

Columns: best = smallest per-run minimum over rounds 1–3; median = median over rounds 1–3 of the
per-run median; last column the three per-round medians. tensorOps in µs per repetition (size after
`@`, e.g. 4096 elements), shortRow in ns/cell (`w` = row width, ref column omitted: `(a)`/`(c)` are
the references). The gate rows for V10 and V13 (pointwise HTuple algebra, `inner`): `x + y`, `a • x`,
`Axpy.axpy`, `inner`, `sum x[i]`, `matVecMul`, `matMul` and the `View` rows; for shortRow, rows
`(a)`–`(f)`.

tensorOpsBenchmark (µs): best = min over rounds of min, median = median over rounds of median; rounds
| row | best | median | per-round medians |
|---|---|---|---|
| Float Tensor.ofFn @4096 | 9.587 | 10.21 | 10.09 / 10.21 / 10.36 |
| Float sum x[i] @4096 | 4.517 | 5.667 | 5.667 / 4.525 / 5.725 |
| Float set x[i] := v @4096 | 4.883 | 5.135 | 6.013 / 4.918 / 5.135 |
| Float x + y @4096 | 1.945 | 2.002 | 2.517 / 1.956 / 2.002 |
| Float a • x @4096 | 1.47 | 1.518 | 1.915 / 1.478 / 1.518 |
| Float Axpy.axpy a x y @4096 | 1.942 | 2.188 | 4.592 / 1.955 / 2.188 |
| Float inner Float x y @4096 | 1.771 | 2.067 | 2.366 / 1.804 / 2.067 |
| Float32 sum x[i] @4096 | 4.538 | 4.693 | 4.693 / 4.549 / 4.713 |
| Float32 set x[i] := v @4096 | 4.674 | 4.925 | 4.827 / 4.925 / 5.002 |
| Complex64 sum x[i] @4096 | 4.371 | 4.504 | 5.188 / 4.504 / 4.47 |
| Complex64 set x[i] := v @4096 | 4.906 | 5.039 | 4.914 / 5.039 / 5.185 |
| Complex64 x + y @4096 | 3.575 | 3.75 | 3.779 / 3.649 / 3.75 |
| Complex64 c • x @4096 | 2.62 | 2.695 | 2.648 / 2.695 / 2.772 |
| Complex64 r • x @4096 | 1.732 | 1.783 | 1.737 / 1.783 / 1.837 |
| Complex64 Axpy.axpy r x y @4096 | 2.788 | 2.84 | 2.799 / 2.84 / 2.898 |
| Complex64 inner Float x y @4096 | 1.68 | 1.709 | 1.682 / 1.709 / 1.825 |
| Complex32 r • x @4096 | 2.916 | 3.016 | 2.933 / 3.016 / 3.146 |
| Complex32 Axpy.axpy r x y @4096 | 3.866 | 4.037 | 3.922 / 4.037 / 4.22 |
| Complex32 inner Float32 x y @4096 | 1.107 | 1.157 | 1.111 / 1.157 / 1.215 |
| Float Tensor.ofFn @1000000 | 2484 | 2531 | 2519 / 2531 / 2634 |
| Float sum x[i] @1000000 | 1091 | 1169 | 1201 / 1094 / 1169 |
| Float set x[i] := v @1000000 | 1236 | 1297 | 1297 / 1253 / 1323 |
| Float x + y @1000000 | 497.2 | 527.1 | 574.3 / 511.3 / 527.1 |
| Float a • x @1000000 | 379 | 401.2 | 459.9 / 381.3 / 401.2 |
| Float Axpy.axpy a x y @1000000 | 511.1 | 539.6 | 598.5 / 537.4 / 539.6 |
| Float inner Float x y @1000000 | 471.7 | 503.8 | 576.6 / 503.8 / 481.4 |
| Float32 sum x[i] @1000000 | 1164 | 1264 | 1434 / 1264 / 1181 |
| Float32 set x[i] := v @1000000 | 1218 | 1273 | 1273 / 1295 / 1228 |
| Complex64 sum x[i] @1000000 | 1088 | 1117 | 1109 / 1125 / 1117 |
| Complex64 set x[i] := v @1000000 | 1205 | 1255 | 1225 / 1255 / 1278 |
| Complex64 x + y @1000000 | 1360 | 1407 | 1407 / 1394 / 1414 |
| Complex64 c • x @1000000 | 748.6 | 762.3 | 762.3 / 758.6 / 772.5 |
| Complex64 r • x @1000000 | 529 | 565.7 | 574.7 / 547 / 565.7 |
| Complex64 Axpy.axpy r x y @1000000 | 1216 | 1261 | 1261 / 1250 / 1265 |
| Complex64 inner Float x y @1000000 | 874.9 | 899.6 | 899.6 / 885.2 / 905.2 |
| Complex32 r • x @1000000 | 888 | 908.4 | 900.3 / 908.4 / 938.3 |
| Complex32 Axpy.axpy r x y @1000000 | 1020 | 1069 | 1020 / 1069 / 1091 |
| Complex32 inner Float32 x y @1000000 | 297.7 | 319.6 | 319.6 / 314.4 / 329.6 |
| Float matVecMul @256 | 25.36 | 26.05 | 26.05 / 25.67 / 26.17 |
| Float matMul @128 | 1081 | 1109 | 1103 / 1109 / 1148 |
| Float^[4] set x[i] := row @4096 | 12.72 | 13.02 | 12.81 / 13.02 / 13.38 |
| Float^[64] set x[i] := row @1024 | 11.01 | 11.18 | 11.04 / 11.18 / 11.3 |
| Float inj.view + strided @128 | 46.32 | 49.16 | 47.4 / 49.16 / 50.99 |
| Float strided + strided @128 | 46.87 | 48.77 | 47.16 / 48.77 / 55.96 |
| Float View.dot strided @128 | 1104 | 1161 | 1122 / 1161 / 1461 |
| Float View.dot transp. @128 | 1186 | 1227 | 1197 / 1227 / 1594 |
| Float View mat*ᵥvec strided @128 | 6.3 | 6.454 | 6.358 / 6.454 / 8.865 |
| Float View mat*ᵥvec transp. @128 | 8.878 | 9.088 | 9.088 / 9.088 / 12.46 |
| Float View mat*ᵥmat strided @128 | 1517 | 1546 | 1537 / 1546 / 2107 |
| Float View mat*ᵥmat transp. @128 | 1714 | 1760 | 1738 / 1760 / 2377 |

shortRowBenchmark (ns/cell): best = min over rounds of min, median = median over rounds of median; rounds
| row | best | median | per-round medians |
|---|---|---|---|
| (a) for_all_fast USize, 1 acc w=8 | 0.43 | 0.43 | 0.43 / 0.43 / 0.44 |
| (c) for_all USize, 1 acc w=8 | 0.43 | 0.43 | 0.43 / 0.43 / 0.43 |
| (e) for_all_fast UInt64, 1 acc w=8 | 0.59 | 0.59 | 0.59 / 0.59 / 0.61 |
| (b) for_all_fast USize, acc + ys w=8 | 2.9 | 3.01 | 3.01 / 2.9 / 3.14 |
| (d) for_all USize, acc + ys w=8 | 8.82 | 9.06 | 9.61 / 9.06 / 8.82 |
| (f) for_all_fast UInt64, acc + ys w=8 | 3.03 | 3.15 | 3.34 / 3.15 / 3.03 |
| (a) for_all_fast USize, 1 acc w=16 | 0.43 | 0.43 | 0.43 / 0.43 / 0.43 |
| (c) for_all USize, 1 acc w=16 | 0.43 | 0.43 | 0.43 / 0.43 / 0.43 |
| (e) for_all_fast UInt64, 1 acc w=16 | 0.51 | 0.51 | 0.51 / 0.51 / 0.51 |
| (b) for_all_fast USize, acc + ys w=16 | 1.71 | 1.77 | 1.81 / 1.77 / 1.71 |
| (d) for_all USize, acc + ys w=16 | 7.13 | 7.39 | 7.6 / 7.39 / 7.13 |
| (f) for_all_fast UInt64, acc + ys w=16 | 1.89 | 1.94 | 1.94 / 1.97 / 1.89 |
| (a) for_all_fast USize, 1 acc w=128 | 0.43 | 0.43 | 0.43 / 0.43 / 0.43 |
| (c) for_all USize, 1 acc w=128 | 0.43 | 0.43 | 0.43 / 0.43 / 0.43 |
| (e) for_all_fast UInt64, 1 acc w=128 | 0.44 | 0.44 | 0.44 / 0.44 / 0.44 |
| (b) for_all_fast USize, acc + ys w=128 | 0.85 | 0.88 | 0.89 / 0.88 / 0.85 |
| (d) for_all USize, acc + ys w=128 | 5.76 | 6 | 6.02 / 6 / 5.76 |
| (f) for_all_fast UInt64, acc + ys w=128 | 0.93 | 0.93 | 0.93 / 0.95 / 0.93 |

Raw outputs are in `/tmp/p6s1/` (may be gone); the tables above are the record.

### s3: Vector tensor-algebra statements (2026-10-29)

**`_eval` naming (Phase 5 open item, settled).** `Vector.getElem_tensor{Axpy,AxpySelf,Scal,Mul,Ger}_eval`
keep their names: the suffix names `FinHTupleMap.eval`, the application `ymap i` of the output layout at a
tuple index, as in `FinHTupleMap.rangeNatInv_eval`. They state `getElem` of a vector, so the `ArrayType`
names `atLayout_tensor*` (Phase 5 s20) do not apply. The statements read
`(tensorAxpy a xs xmap ys ymap hymap)[(ymap i : Nat)] = ys[ymap i] + a * xs[xmap i]`; the left-hand index
keeps the `(… : Nat)` ascription because the project linter `linter.getElemSetElemLhs` asks for the
simp-normal `Nat` index on the left of an equation, the right-hand sides use the tuple index directly
(`get_tensor_elem_tactic` closes the bound with `FinHTupleMap.eval_toScalar_lt_fin`).

**Sums and binders.** `tensorSum_eq_sum`, `tensorDot_eq_sum`, `getElem_tensorGemv` and
`getElem_tensorGemm` sum over the index type (`∑ j : FinHTuple cols, …`); the primed `Fin numel` twins
(`tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `getElem_tensorGemv'`, `getElem_tensorGemm'`) are deleted.
`getElem_tensorGemv`/`getElem_tensorGemm` need only `[AddCommMonoid K] [Mul K]`; `getElem_tensorGer` and
`getElem_tensorGemm` read the output pair as `FinHTuple.prodEquiv _ _ (amap.rangeNatInv idx h)`. No
statement carries a bound proof; the files elaborate in about 2.5 s, so no tactic fast path was needed.

### s8: bound proofs in statements (V6, 2026-10-29)

No theorem statement or class field in `Vector/TensorType.lean`, `Interfaces/TensorType.lean`,
`Vector/LayoutMap.lean`, `FinHTuple/FinHTupleMap.lean`, `HTuple/Fold.lean`, `Prod/Fold.lean` and
`Interfaces/HasFlatRepr/Basic.lean` contains a `(by …)` any more. `FinHTuple` reads are `xs[map i]`;
`rangeInv_eval`/`rangeNatInv_eval` use `mem_range_eval`/`mem_rangeNat_eval`; the product-range folds
use `HTuple.Range.mem_prod_iff.2` and `mem_rco_prod_iff.2`. In `HasFlatRepr` the bounds of the `get`
laws are named arithmetic lemmas (`HasFlatRepr.add_lt_of_le_of_lt`, `lt_of_mem_block`,
`lt_of_size_eq`, `block_add_lt`, … stated before the class, taking the size equation of the
operation, e.g. `size_set ks off x hoff`, as an argument), and the `get` theorems after the class use
`le_size_set`, `le_size_push`, `le_size_append`, `block_le_size_replicate`, `block_le_size_ofFn`.

**Exception (Phase 5 scope).** The bounds inside the class fields of `ArrayType` and the size lemmas
after it (`Interfaces/ArrayType.lean`) are left as they are: the bound of a field can only come from
an earlier field of the same class, so a `by` block there is the proof of that earlier field's law,
not a free-standing bound.

### s10: HTuple pointwise operations through `map`/`map₂` (V13, 2026-10-29)

`HTuple.add`, `mul`, `sub` are `map₂ (· + ·)` etc., `neg` and `smul r` are `map (- ·)` and
`map (r • ·)`, all `@[inline, specialize]` one-liners in `HTuple/Ops.lean`. `HTuple.get_map₂` is new
(`HTuple/Basic.lean`); `get_add`, `get_mul`, `get_sub`, `get_neg`, `get_smul` in `HTuple/Algebra.lean` are
one-liners from `get_map`/`get_map₂`. `HTuple.zipWith` (alias of `map₂`) and `HTuple.foldMap` had no
user and are deleted. `innerWith` keeps its recursive definition (layout evaluation path).

**`zero`/`one` keep their recursion.** `HTuple.ofFn fun _ => 0` is the only constant-tuple builder; it
takes a function, and in the scratch compile below it left a closure (`l_tZero___lam__0___boxed`) and an
unspecialised `HTuple.ofFn` call, also inside the `.unit` case of the `innerWith` that `HTupleMap.eval`
specialises (`innerWith ... [Zero γ]` at `γ = HTuple Nat q`). So `get_zero`/`get_one` keep their
induction proofs.

**C comparison** (rule 2; scratch file outside the repository, `lake env lean --root=… -c`, instantiating
`x + y`, `x * y` (`Nat`), `-x`, `x - y` (`Int`), `a • x`, `0`, `1` at `HTuple _ (.prod .leaf .leaf)`,
`HTupleMap.eval`, `comp`, `id`). Before: 1727 lines, after 1598. Diff after normalising names: the
specialisations are renamed (`HTuple.add___at___00tAdd` → `HTuple.map₂___at___00tAdd`, `neg`/`smul` →
`map`), and the `smul` that `HTupleMap.eval` used to specialise separately is now the shared
`map___at___00tSmul` specialisation; everything else is identical. Counts of `lean_apply*` and
`lean_alloc_closure`: 0 before and after; `lean_box` 24 → 22, `lean_alloc_ctor` 25 → 23,
`lean_ctor_set` 116 → 106, `lean_inc` 66 → 61, `lean_dec` 94 → 87. No new allocation, closure or
boxing, so the benchmarks were not rerun.

### s11: HTuple and Vector pointwise algebra by transfer (V10, 2026-10-29)

`HTuple/Algebra.lean` and `Vector/Algebra.lean` build `Semigroup`, `CommSemigroup`, `Monoid`,
`CommMonoid`, `AddCommMonoid`, `AddCommGroup`, `Module`, `Semiring`, `CommSemiring` (and `Ring`, new
for HTuple together with `CommRing`) with `Function.Injective.*` along `HTuple.get` /
`Vector.toFn` (`fun x i => x[i]`, injective by `HTuple.ext` / `Vector.ext`). The data arguments are
the existing instances (`Add`, `Mul`, `Neg`, `Sub`, `SMul ℕ`, `SMul ℤ`, `SMul R`, `Zero`, `One`) plus
file-local `Pow _ ℕ` (`npow`) and `NatCast`/`IntCast` instances, so the structure fields hold the same
functions as before. HTuple casts are `HTuple.natCast`/`intCast` (`ofFn fun _ => n`, as before); Vector
casts stay `Nat.unaryCast` and `Int.castDef` (what the old structures got by default), with
`Vector.toFn_natCast`/`toFn_intCast` proved by induction. New lemmas: `HTuple.get_injective`,
`get_npow`, `get_natCast`, `get_intCast`, `getAddMonoidHom`; `Vector.getElem_npow`, `toFn_*`,
`toFnAddMonoidHom`. `get_nsmul`/`get_zsmul` are `get_smul` at `R = ℕ`/`ℤ`. Kept as they are:
`instModuleRefined` (induction on `Refines`, the scalar tuple has a different profile than the
module), and `instIsScalarTower` (one `ext` line).

**C comparison** (scratch `lake env lean --root=… -c`, “before” = the old files pasted into the scratch
file, “after” = the new modules): `x + y`, `x * y`, `x ^ 3`, `2 • x`, `a • x`, `(3 : ℕ) • x` at
`HTuple Nat (.prod .leaf .leaf)`, and `x + y`, `x * y`, `x ^ 3`, `2 • x`, `-x`, `x - y`, `0`, `1` at
`Vector Float 4` / `Vector Nat 4` / `Vector Int 4`: the generated functions are identical after
normalising numbered names. Only the cast paths (`(n : HTuple Int P)`, `(n : Vector Int 4)`) differ: an
extra forwarding call `Nat.cast → Nat.cast` through the file-local `NatCast`, the same specialised
`ofFn` / `Nat.unaryCast` underneath. `Tests/VectorSpaceDiamonds.lean` and `lake build NumLeanAll Tests`
pass with no new warning.

### s12: `HTuple.inner` → `HTuple.dot` (V28, 2026-10-29)

`HTuple.inner idx stride = ∑ idxᵢ • strideᵢ` has no conjugation, so it is not an inner product, and its
name collided with Mathlib's `inner`. Renamed `HTuple.inner` → `HTuple.dot`, `HTuple.innerWith` →
`HTuple.dotWith` and every `inner_*` lemma about them to `dot_*` (also
`rowMajorIndex_eq_dot_rowMajorStride`, `colMajorIndex_eq_dot_colMajorStride`, `map_dot_basisTuple`).
Bodies and attributes are unchanged, so the compiled code is unchanged. `dot` is the conventional
“index · stride” of strided layouts. `linearCombination` was rejected: Mathlib's
`Fintype.linearCombination` takes the vectors first and the coefficients second and is a linear map,
not a function of two tuples. The Mathlib `inner`/`⟪⟫` and the `inner_eq_sum*` lemmas are untouched.

### s14: FinHTupleMap without HTuple-valued range twins (V14, 2026-10-29)

Deleted from `FinHTuple/FinHTupleMap.lean` (no user outside the file, and the lemmas that only they
used): `tupleFun`, `tupleFun_apply`, `tupleFun_injective`, `tupleFun_invFun_eq`,
`mem_range_iff_mem_range_tupleFun`, `invFun_tupleFun_eq_rangeInv`, `rangeInv`, `rangeInv_lt_src`,
`eval_rangeInv`, `rangeInv_eval`. Kept: `range` (the set of the `Disjoint srcMap.range dstMap.range`
hypotheses), `rangeNat`, `rangeNatInv` and their lemmas, `indexFun` with `indexFun_apply`,
`indexFun_injective`, `indexFun_invFun_eq`, `invFun_indexFun_eq_rangeNatInv` and
`mem_rangeNat_iff_mem_range_indexFun` (used by `Fold.fold_layout_ext`), and the single bridge
`mem_range_iff_mem_rangeNat` between `range` and `rangeNat`. `rangeNat` is not redefined as the image
of `range` under `toScalar`: its 150 uses unfold it through `Set.range`.

### s15: one simp-normal form for the coercions of `FinHTuple h(n)` (V17, 2026-10-29)

**Normal form: `i.val.toScalar`**, not `(i : Nat)`. It is the only form that also covers tuples that
are not `FinHTuple`s (`(f x).toScalar`, `h(k).toScalar`), which is what the layout lemmas
(`eval_toScalar_lt`, `HTuple.toScalar_injective`, `eval_rangeNat…`) are stated with; a lemma towards
`(i : Nat)` cannot rewrite those. One simp lemma per other spelling, each towards it:
`toNat_eq_val_toScalar` (`i.toNat`), `toFin_val_eq_val_toScalar` (`(i.toFin : Nat)`),
`coe_eq_val_toScalar` (`(i : Nat)`), `ofNatLt_val_toScalar` (`ofNatLt` read back). Deleted:
`coe_coe`, `coe_toFin_nat`, `coe_toFin_nat'` (same statement as `coe_toFin_nat`), `coe_eq_toNat`
(rewrote the other way and fought `coe_eq_val_toScalar`), `ofNatLt_toNat`, `coe_ofNatLt`,
`coe_val_ofNatLt` (each follows from the normal form and `ofNatLt_val_toScalar`); none had a user by
name. In `HTuple/Algebra.lean`, `coe_natCast_leaf` is deleted and `natCast_eq_toScalar` stays
(`natCast_leaf` is the different statement `(n : HTuple Nat .leaf) = .leaf n`). No other module needed
a change.

### s16: one zero lemma, Preorder for the elementwise orders (V18, V4, 2026-10-29)

`HTuple.zero_elementwiseLE (h : ∀ a, 0 ≤ a) : 0 ≤ₑ x` replaces the four copies; `elementwiseLE_zero_nat`,
`_usize`, `_uint32`, `_uint64` stay as one-line instances of it because `get_tensor_elem_tactic` and
`grind` use their `simp`/`grind ←` attributes. `elementwiseLE_refl`/`elementwiseLE_trans` are deleted
(no user outside the file) and are the fields of the new
`HTuple.instElementwiseOrderPreorder : Preorder (ElementwiseOrder (HTuple α p))`;
`Vector.instPreorderElementwiseOrder` does the same for `ElementwiseOrder (Vector α n)` in
`Vector/Ops.lean`. `Tests/ElementwiseOrderPreorder.lean` has the `#synth`s and checks that `<ₑ` still
unfolds to `HTuple.elementwiseLT` / `∀ i, x[i] < y[i]`.

**The `<` of these preorders is not `<ₑ`.** `Preorder.lt_iff_le_not_ge` forces `x < y ↔ x ≤ y ∧ ¬ y ≤ x`,
while the elementwise `<ₑ` of both types is “every entry strictly smaller” (the bound `i <ₑ shape` of the
layouts), and the two differ (`(0,0) ≤ (1,0)` but not `(0,0) <ₑ (1,0)`). So the `LT (ElementwiseOrder _)`
instance stays as the dedicated one and `Preorder.toLT` is a second, not defeq `LT`: instance search for
`<ₑ` finds the dedicated one (it is declared later), Mathlib lemmas stated for `Preorder.toLT` do not fire on
`<ₑ`, and a Mathlib lemma whose `α` is inferred from `¬ b ≤ₑ a` can now pick the wrapper type instead of the
scalar type (two proofs in `Order.lean`, `elementwise_lt_not_le_of_pos` and `elementwise_le_not_lt_of_pos`,
needed `(α := α)`). Use `≤`-only lemmas (`le_refl`, `le_trans`, `le_rfl`) with these instances. `Vector` itself
has core's `Vector.instLT`/`instLE`; the instances here are on the wrapper and do not meet them (tested).

### s17: core/Mathlib duplicates in `Idx.lean` and `Sigma.lean` (V16, V23, 2026-10-29)

`Idx.lean`: `Nat.pos_left_of_mul_pos`/`pos_right_of_mul_pos` are core's `Nat.pos_of_mul_pos_right`
(`0 < a * b → 0 < a`) and `Nat.pos_of_mul_pos_left` (`→ 0 < b`); `UInt64.toNat_toUInt64_of_lt` is
`UInt64.toNat_ofNat_of_lt'` (a `rw` with it still matches `k.toUInt64`); `Idx` is `@[ext]`, so
`Idx.eq_of_val_eq`/`val_eq_of_eq` are gone and `Idx.val_inj` is `Idx.ext_iff.symm`. The generic
`UInt64.equivFin`, `toNat_mod_toUInt64_lt`, `div_add_mod'`, `mod_toUInt64_eq_self` moved to
`NumLean/Mathlib/Data/UInt.lean` (root `UInt64` namespace; no clash with core). `Sigma.lean`: the whole
`NumLean.Unit` block is deleted. `Zero`, `One`, `Add`, `Sub`, `Neg`, `Mul`, `Div`, `Inv` on `Unit` come from
Mathlib's `PUnit` shortcut instances (new imports `Mathlib.Algebra.Group.PUnit`,
`Mathlib.Algebra.Module.PUnit`), `NatPow`, `Pow Unit Int` and `SMul ℕ/ℤ Unit` from the existing
`GroupOps`/`AddGroupOps Unit` instances. Every result is `()`. Nothing is kept: Mathlib lacked none of them.

### s18: remaining Mathlib/core duplicates (I19) and complex list sums (I32, 2026-10-29)

`Interfaces/Algebra/Equiv.lean` keeps only `AddGroupOps.ofEquiv` and `GroupOps.ofEquiv`: the core-class
`Zero/One/Add/Sub/Neg/Mul/Div/Inv/Star.ofEquiv` copies are deleted. The deriving handler
(`Meta/Deriving/Algebra.lean`) uses Mathlib's `Equiv.zero/one/add/sub/Neg/mul/div/Inv` on
`(proxy_equiv% T).symm` (Mathlib's arrow is the reverse one); `Star.ofEquiv` had no user and Mathlib has
`Equiv.star`, so nothing was kept. `HasFlatRepr.sigmaEquivProd` is `Equiv.sigmaEquivProd`.
`RCOps.re_foldl_add_init`/`im_foldl_add_init` are deleted; `re_foldl_add`/`im_foldl_add` use
`List.foldl_hom`. `Complex.re_list_sum`/`im_list_sum` are new in
`NumLean/Mathlib/Analysis/Complex/ListSum.lean` (imported by `NumLean.lean` and `RCOpsLoop.lean`) and
replace the two pasted `hsre`/`hsim` pairs in `RCOpsLoop.lean`.

**C of a derived `+`** (scratch `lake env lean --root=… -c` with `structure F2 where x y : Float deriving
AddGroupOps, GroupOps` and `a + b`, `a - b`, `-a`, `0`, `a * b`, `a / b`, `a⁻¹`, `1`): before and after the
generated C has the same 1253 lines; the user functions (`dAdd`, …) are identical and the instance
lambdas (`instAddF2._lam_0` etc.) differ only in binder names (Mathlib's `x y` against `y y'`).

### s20: generic facts out of the specific files (V23, 2026-10-29)

- `HTuple.numel_leaf/numel_unit/numel_prod` moved from `FinHTuple/Basic.lean` to `HTuple/Basic.lean`
  right after `HTuple.numel` (names `HTuple.numel_*`, unchanged). `numel_eq_range_card_zero` moved to
  `HTuple/Range.lean` after `Range.card`, now `HTuple.Range.numel_eq_range_card_zero` (one user in
  `FinHTuple/Basic.lean`), proved by `sub_zero_nat`.
- `Fold.fold_layout_ext` moved from `FinHTuple/Fold.lean` to `Data/Vector/LayoutMap.lean` before
  `Tensor.Layout.map` (which imports `FinHTuple/Fold`, so no cycle); name unchanged, users unchanged.
  `Tensor.Layout.map/map₂` stay in `LayoutMap.lean`, where they already are.
- `sqrt_sq_add_sq_le` and `sqrt_sq_add_sq_le_mul` are now `Real.sqrt_sq_add_sq_le` and
  `Real.sqrt_sq_add_sq_le_mul` in `Mathlib/Analysis/SpecialFunctions/Sqrt.lean`; a grep of Mathlib finds
  no equivalent. `Prod/Algebra/NormedGroup.lean` imports that file.
- `nat_lt_of_mem_zero_div` (`HTuple.Range`) is now `Nat.lt_of_mem_zero_div` in
  `Mathlib/Data/Nat/Block.lean` (no `RcoNative` import is needed there); `HTuple/Order.lean` keeps its
  `grind_htuple_order →` tag with `attribute [grind_htuple_order →] Nat.lt_of_mem_zero_div`.
- `blockComponent_lt` no longer exists (Phase 5 s2), nothing to move.

### s21: small renames and docstring fixes (V27 + I33, 2026-10-29)

- V27: `Profile.mul_leaf/mul_unit/mul_prod/leaf_mul` → `tmul_leaf/tmul_unit/tmul_prod/leaf_tmul`
  (there is no `Mul Profile`; the old names read like the pointwise `HTuple.mul_leaf`).
- I33: `LawfulSetElem.getElem_setElem_neq` → `getElem_setElem_ne`, `HasFlatRepr.getComp_setComp_neq` →
  `getComp_setComp_ne`; the `ROps.lean` module docstring no longer says “under their old names”; the
  `eval_eq_ofReal` docstring says 18 unary laws (`ElementaryFn` has 18 constructors, not 16).
- Colex notation: `<ₗ`/`≤ₗ` → `<ᶜ`/`≤ᶜ` (lex stays `<ˡ`/`≤ˡ`). `Tests/TupleOrderNotation.lean` checks
  that Mathlib's complement `sᶜ` (also `sᶜᶜ`) still parses; the users in `Vector/Ops`, `Prod/Order` and
  two tests are updated.
- Rejected: renaming `ComplexPairOps`. The README's naming section names it as the example of a Prop
  mixin of the `RCOps` family, and a rename would break downstream users for no gain.

### s22: equivalence, fold and field names (V29 + Phase 5 leftover, 2026-10-29)

| old | new |
|---|---|
| `FinHTuple.card_eq_htuple_card` | `FinHTuple.card_eq_numel` |
| `TensorIndexTypeOfRank.size_eq_shape_size` (field) | `TensorIndexTypeOfRank.card_eq_numel` |
| `FinHTuple.zeroRangeEquivFlatFin` (to `Fin ns.numel`) | `FinHTuple.zeroRangeEquivFin` (moved to `FinHTuple/Fold.lean`) |
| `FinHTuple.zeroRangeEquivFin` (to the `Nat`-range subtype) | deleted: one user, a `.trans` of `zeroRangeEquivFin` and `Fin.equivZeroRange`; inlined |
| `FinHTuple.zeroRangeRangeEquivFin` | `FinHTuple.zeroRangeEquivNatRange` |
| `finEquivZeroRange` | `Fin.equivZeroRange` |
| `foldHTuple` | `HTuple.Range.fold` (rename only; attributes and body unchanged) |
| `foldHTupleEntries` | `HTuple.Range.entries` |
| `foldHTupleEntries_prod` | `HTuple.Range.entries_prod_eq_map_prodEntries` |
| `foldHTuple_eq_foldl` | `HTuple.Range.fold_eq_foldl` |
| `htupleProdEquiv` | `HTuple.Range.prodEquiv` |
| `htupleProdRangeIso` | `HTuple.Range.prodRangeIso` |
| `entries_htuple_prod` | `HTuple.Range.entries_prod` |
| `fold_htuple_prod_eq_pair` | `HTuple.Range.fold_prod_eq_pair` |
| `fold_htuple_prod_eq_outer_inner` | `HTuple.Range.fold_prod_eq_outer_inner` |
| `Vector.get_tensorScatterAdd` | `Vector.getElem_tensorScatterAdd` |
| `FinHTupleMap.linearize` | `FinHTupleMap.linearizeRowMajor` |
| `FinHTupleMap.colLinearize` | `FinHTupleMap.linearizeColMajor` |

`HTuple.Range.foldRange` (the kept fast loop) is a different name and does not clash.

### s23: variable sections and universe-polymorphic binders (V30 rest, 2026-10-29)

- `Vector/TensorAlgebra/Core.lean` and `Vector/TensorScatter.lean` take `{m n : Nat} {r : Rank}
  {shape : Shape r}` from a `variable` line. `K` is `{K : Type}` in Core: the kernels use `for_all`, whose
  `0...shape` range does not elaborate with `K : Type*` (the universe of `K` leaks into the range
  type). In `TensorScatter.lean` nothing uses `for_all`, so `{K : Type*}` works and
  `tensorScatterContribution` (formerly `{K : Type}`) is universe-polymorphic.
- `Data/HTuple/Basic.lean`: `variable {α : Type u} {β : Type v} {γ : Type w}` after the last
  section; about 50 re-bound binders are gone. The order of the implicit binders of every declaration is
  unchanged (the type variables were always first).
- `Interfaces/TensorType.lean`, `Interfaces/TensorScatter.lean`: unchanged. The repeated
  `{m n : Nat} {r : Rank} {shape : Shape r}` are fields of one class (a `variable` does not reach class
  fields), and the theorems of `TensorType.lean` bind different subsets of `m n width shape`
  (`variable {r : Rank}` is already there), so no group of three or more repeats on more than two
  consecutive declarations.
- `Prod/Algebra/LawfulRNorm.lean`: `{X Y : Type}` stays: `LawfulRNorm` and `LawfulRNormInner` are classes
  over `X : Type` (checked: with `{X Y : Type*}` the instances fail with “expected `Type`”), so the
  instances cannot be more polymorphic than the classes.

### s24: `ArrayType.copyRangeLoop` as a `for` loop (I35, 2026-10-29): kept the recursion

Measured first; the rewrite is not equally fast, so `NumLean/Interfaces/ArrayType.lean` is unchanged.

- Candidate: `Id.run do let mut dst := dst; for h : j in [0:len] do dst := dst.setIfInBounds (dstOff + j) (src[srcOff + j]'…); return dst`
  (bound from `Membership.get_elem_helper h rfl`), against the current tail recursion `copyRangeLoop … 0 dst`.
- Method: a self-contained scratch file outside the repository (`/tmp/s24/Loop.lean`, both loops pasted in,
  `lake env lean --root=/tmp/s24 -c`, `leanc -O3`), `taskset -c 11`, load 3–4. Each size times `reps` copies of `n`
  elements into an exclusive array (`reps * n` ≈ 4·10⁸ elements), old and new back to back, order alternated, 6 rounds.
  (A first version with a pure `let r := run …` was hoisted out of the timed region; the runs are `IO` now.)
- Result (µs per 4·10⁸ elements, min / median over 6 rounds; ratio = new / old):

  | element | n | old min / med | new min / med | ratio min | ratio med |
  |---|---|---|---|---|---|
  | Float64 | 16 | 429 782 / 737 806 | 707 178 / 812 281 | 1.65 | 1.10 |
  | Float64 | 1 000 | 1 294 758 / 1 580 485 | 1 635 606 / 2 473 753 | 1.26 | 1.57 |
  | Float64 | 100 000 | 1 511 689 / 2 443 569 | 1 865 536 / 2 667 956 | 1.23 | 1.09 |
  | Float64 | 4 000 000 | 2 186 954 / 3 228 993 | 2 727 374 / 3 474 598 | 1.25 | 1.08 |
  | Nat | 16 | 423 044 / 619 588 | 602 480 / 720 919 | 1.42 | 1.16 |
  | Nat | 1 000 | 1 201 917 / 1 584 569 | 1 806 523 / 2 833 627 | 1.50 | 1.79 |
  | Nat | 100 000 | 1 369 296 / 1 926 448 | 1 718 995 / 2 843 477 | 1.26 | 1.48 |
  | Nat | 4 000 000 | 1 844 758 / 2 141 731 | 2 326 306 / 3 268 714 | 1.26 | 1.53 |

  The machine was noisy (medians drift by up to 1.5x between rounds), but in every row the best `for` run is 1.23–1.65x
  slower than the best recursion, and the median is never faster. Condition (1) fails, so the second condition (the proof
  of `size_copyRangeLoop` / `toArray_copyRange` over a `forIn` loop) was not tried. The recursion stays; it is
  `ArrayType`'s run-time `copyRange` for `Array K`.

### s25: benchmarks after Phase 6 (2026-10-29)

**Commit.** `d11e76d` (Phase 6 s24); before = `f77d127` (`### s1`).

**Method.** As in `### s1` (executables started directly, `taskset -c 11`, 1-minute load < 6 and CPUs 10/11 idle
over 3 s before each start), in two parts.

1. *Solo runs* of the new executables: rounds 1–4, then 5–7 (alternating `tensorOpsBenchmark`,
   `shortRowBenchmark`). The `tensorOps` walls were 41.5, 81.9, 19.4, 20.8 s (rounds 1–4) and 28.4, 29.5, 26.1 s
   (rounds 5–7), against 19.8–22.7 s for the clean baseline runs. The slow runs are uniformly slow in every
   row, including `Tensor.ofFn @4096` (the first row), and user time equals wall time, so this is the clock of
   the shared P-core package, as in baseline round 3 and in the Phase 3 note, not a code effect. The old
   executable showed the same: of six solo runs interleaved with the new one, one took 83.9 s (the others
   20.0–23.1 s), while the new executable was slow in six of six of those runs (33–92 s). Because solo old and new
   runs cannot be compared under such drift, the *best* column uses all clean-or-not rounds (the minimum is
   insensitive to slow rounds) and the *median* column uses only rounds 3–4 (walls like the baseline's).
2. *Paired concurrent runs of the old and the new executable.* The `f77d127` `tensorOpsBenchmark` (built by Phase 5's
   gate worktree, unchanged since 2026-10-28 21:28) and the new one were started at the same moment on CPU 9 and
   CPU 11 (both idle-gated), four times with the CPUs swapped between runs. They run under identical machine
   conditions (walls 38.0–43.4 s each, within 1 % of each other in every run). The `shortRowBenchmark` of `f77d127`
   was not available (no executable in the Phase 5 worktree), so its rows are compared solo only; all its rows are
   at the `for_all` loops whose C was not touched by this phase.

Columns: best = smallest per-run minimum (after: rounds 3–7), median = median over rounds of the per-run median
(after: rounds 3–4); ratio = after / before; paired ratio = new min / old min of the same row in the same pair of
concurrent runs, median of four with the range in brackets. The `inner`/`x + y`/`a • x`/`Axpy.axpy`/`sum`,
`matVecMul`/`matMul` and `View` rows are the gate rows of V10 and V13. Verdict `same` = paired ratio within
0.93–1.07 and best ratio ≤ 1.06; the shortRow verdict uses best and median ratio ≤ 1.06.

**Verdict.** No row regresses above noise. Paired ratios lie between 0.92 and 1.07: the largest are `Float inner
@1000000` (1.07; 1.06 / 1.08 / 1.09 / 1.01, and its solo best ratio is 0.92), `Complex32 inner @4096` and
`@1000000` (1.05, range 0.90–1.29 for the second) and `Complex32 r • x @1000000` (1.03). All of these rows run C
kernels that this phase did not change; the spread inside one pair is as large as the difference, which is the
1–6 % (up to 9 % here) pairing noise of Phase 3. The fastest, `Float x + y @1000000` (0.92), is faster in the
pairs and equal solo. The checksums agree in every run. The HTuple algebra of V10/V13 does not appear in the rows
beyond layout evaluation, which is the same code (`HTupleMap.eval`, `map₂` specialisations with identical C,
`### s10`/`### s11`). The shortRow rows are equal (best ratio 0.91–1.00; the `(b)` row at `w=8`, 0.91, is faster on
clock noise, 2.63 vs 2.90 ns/cell with the median equal).

tensorOpsBenchmark (µs)

| row | before best | before median | after best | after median | best ratio | paired ratio (4 runs) | verdict |
|---|---|---|---|---|---|---|---|
| Float Tensor.ofFn @4096 | 9.587 | 10.21 | 9.326 | 9.923 | 0.97 | 1.00 (1.00–1.00) | same |
| Float sum x[i] @4096 | 4.517 | 5.667 | 4.485 | 4.53 | 0.99 | 1.00 (1.00–1.00) | same |
| Float set x[i] := v @4096 | 4.883 | 5.135 | 4.77 | 4.94 | 0.98 | 0.99 (0.97–0.99) | same |
| Float x + y @4096 | 1.945 | 2.002 | 1.893 | 1.946 | 0.97 | 0.99 (0.96–1.00) | same |
| Float a • x @4096 | 1.47 | 1.518 | 1.424 | 1.454 | 0.97 | 1.00 (1.00–1.04) | same |
| Float Axpy.axpy a x y @4096 | 1.942 | 2.188 | 1.924 | 1.962 | 0.99 | 1.00 (0.95–1.01) | same |
| Float inner Float x y @4096 | 1.771 | 2.067 | 1.756 | 1.816 | 0.99 | 1.00 (1.00–1.00) | same |
| Float32 sum x[i] @4096 | 4.538 | 4.693 | 4.536 | 4.571 | 1.00 | 1.00 (1.00–1.00) | same |
| Float32 set x[i] := v @4096 | 4.674 | 4.925 | 4.545 | 4.863 | 0.97 | 0.99 (0.98–0.99) | same |
| Complex64 sum x[i] @4096 | 4.371 | 4.504 | 4.039 | 4.243 | 0.92 | 1.00 (0.98–1.03) | same (faster in noise) |
| Complex64 set x[i] := v @4096 | 4.906 | 5.039 | 4.913 | 5.068 | 1.00 | 1.00 (0.99–1.00) | same |
| Complex64 x + y @4096 | 3.575 | 3.75 | 3.587 | 3.799 | 1.00 | 1.00 (0.99–1.01) | same |
| Complex64 c • x @4096 | 2.62 | 2.695 | 2.641 | 2.936 | 1.01 | 1.00 (1.00–1.05) | same |
| Complex64 r • x @4096 | 1.732 | 1.783 | 1.743 | 1.946 | 1.01 | 1.00 (0.94–1.00) | same |
| Complex64 Axpy.axpy r x y @4096 | 2.788 | 2.84 | 2.793 | 3.127 | 1.00 | 1.00 (0.95–1.01) | same |
| Complex64 inner Float x y @4096 | 1.68 | 1.709 | 1.682 | 1.884 | 1.00 | 1.00 (1.00–1.05) | same |
| Complex32 r • x @4096 | 2.916 | 3.016 | 2.93 | 3.154 | 1.00 | 1.00 (0.99–1.01) | same |
| Complex32 Axpy.axpy r x y @4096 | 3.866 | 4.037 | 3.923 | 4.182 | 1.01 | 1.00 (1.00–1.00) | same |
| Complex32 inner Float32 x y @4096 | 1.107 | 1.157 | 1.159 | 1.301 | 1.05 | 1.05 (1.03–1.09) | same |
| Float Tensor.ofFn @1000000 | 2484 | 2531 | 2518 | 2750 | 1.01 | 0.99 (0.96–1.00) | same |
| Float sum x[i] @1000000 | 1091 | 1169 | 1099 | 1191 | 1.01 | 1.00 (0.97–1.01) | same |
| Float set x[i] := v @1000000 | 1236 | 1297 | 1212 | 1332 | 0.98 | 0.99 (0.96–1.00) | same |
| Float x + y @1000000 | 497.2 | 527.1 | 485.3 | 522.6 | 0.98 | 0.92 (0.90–0.98) | faster (paired), same solo |
| Float a • x @1000000 | 379 | 401.2 | 379.3 | 397.2 | 1.00 | 1.00 (0.99–1.04) | same |
| Float Axpy.axpy a x y @1000000 | 511.1 | 539.6 | 489.6 | 546.5 | 0.96 | 0.98 (0.94–1.01) | same |
| Float inner Float x y @1000000 | 471.7 | 503.8 | 432.9 | 502.2 | 0.92 | 1.07 (1.01–1.09) | same (faster in noise) |
| Float32 sum x[i] @1000000 | 1164 | 1264 | 1094 | 1202 | 0.94 | 1.01 (1.00–1.06) | same |
| Float32 set x[i] := v @1000000 | 1218 | 1273 | 1164 | 1274 | 0.96 | 1.01 (0.99–1.01) | same |
| Complex64 sum x[i] @1000000 | 1088 | 1117 | 1045 | 1149 | 0.96 | 0.99 (0.98–1.00) | same |
| Complex64 set x[i] := v @1000000 | 1205 | 1255 | 1209 | 1321 | 1.00 | 0.99 (0.96–0.99) | same |
| Complex64 x + y @1000000 | 1360 | 1407 | 1369 | 1510 | 1.01 | 0.97 (0.95–1.03) | same |
| Complex64 c • x @1000000 | 748.6 | 762.3 | 781 | 888.8 | 1.04 | 1.00 (0.84–1.03) | same |
| Complex64 r • x @1000000 | 529 | 565.7 | 554.4 | 583.1 | 1.05 | 0.96 (0.92–1.01) | same |
| Complex64 Axpy.axpy r x y @1000000 | 1216 | 1261 | 1244 | 1280 | 1.02 | 1.00 (0.99–1.03) | same |
| Complex64 inner Float x y @1000000 | 874.9 | 899.6 | 866 | 939.5 | 0.99 | 1.01 (0.99–1.13) | same |
| Complex32 r • x @1000000 | 888 | 908.4 | 882.4 | 925 | 0.99 | 1.03 (0.96–1.11) | same |
| Complex32 Axpy.axpy r x y @1000000 | 1020 | 1069 | 1034 | 1076 | 1.01 | 1.01 (1.00–1.04) | same |
| Complex32 inner Float32 x y @1000000 | 297.7 | 319.6 | 298.9 | 315.2 | 1.00 | 1.05 (0.90–1.29) | same |
| Float matVecMul @256 | 25.36 | 26.05 | 25.33 | 25.98 | 1.00 | 0.98 (0.94–1.09) | same |
| Float matMul @128 | 1081 | 1109 | 1098 | 1127 | 1.02 | 0.98 (0.94–1.13) | same |
| Float^[4] set x[i] := row @4096 | 12.72 | 13.02 | 12.85 | 13.28 | 1.01 | 1.00 (0.99–1.02) | same |
| Float^[64] set x[i] := row @1024 | 11.01 | 11.18 | 10.96 | 11.24 | 1.00 | 1.00 (0.99–1.00) | same |
| Float inj.view + strided @128 | 46.32 | 49.16 | 47.29 | 50.08 | 1.02 | 1.00 (1.00–1.00) | same |
| Float strided + strided @128 | 46.87 | 48.77 | 48.51 | 50.28 | 1.04 | 1.00 (1.00–1.01) | same |
| Float View.dot strided @128 | 1104 | 1161 | 1122 | 1164 | 1.02 | 1.00 (0.98–1.01) | same |
| Float View.dot transp. @128 | 1186 | 1227 | 1203 | 1244 | 1.01 | 1.02 (1.00–1.03) | same |
| Float View mat*ᵥvec strided @128 | 6.3 | 6.454 | 6.16 | 6.505 | 0.98 | 1.00 (0.95–1.00) | same |
| Float View mat*ᵥvec transp. @128 | 8.878 | 9.088 | 8.901 | 9.155 | 1.00 | 0.98 (0.84–1.00) | same |
| Float View mat*ᵥmat strided @128 | 1517 | 1546 | 1523 | 1555 | 1.00 | 0.97 (0.94–1.00) | same |
| Float View mat*ᵥmat transp. @128 | 1714 | 1760 | 1722 | 1765 | 1.00 | 0.98 (0.90–1.00) | same |

shortRowBenchmark (ns/cell)

| row | before best | before median | after best | after median | best ratio | median ratio | verdict |
|---|---|---|---|---|---|---|---|
| (a) for_all_fast USize, 1 acc w=8 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (c) for_all USize, 1 acc w=8 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (e) for_all_fast UInt64, 1 acc w=8 | 0.59 | 0.59 | 0.59 | 0.59 | 1.00 | 1.00 | same |
| (b) for_all_fast USize, acc + ys w=8 | 2.9 | 3.01 | 2.63 | 3.065 | 0.91 | 1.02 | same |
| (d) for_all USize, acc + ys w=8 | 8.82 | 9.06 | 8.53 | 9.46 | 0.97 | 1.04 | same |
| (f) for_all_fast UInt64, acc + ys w=8 | 3.03 | 3.15 | 3.04 | 3.315 | 1.00 | 1.05 | same |
| (a) for_all_fast USize, 1 acc w=16 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (c) for_all USize, 1 acc w=16 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (e) for_all_fast UInt64, 1 acc w=16 | 0.51 | 0.51 | 0.51 | 0.51 | 1.00 | 1.00 | same |
| (b) for_all_fast USize, acc + ys w=16 | 1.71 | 1.77 | 1.65 | 1.805 | 0.96 | 1.02 | same |
| (d) for_all USize, acc + ys w=16 | 7.13 | 7.39 | 6.92 | 7.685 | 0.97 | 1.04 | same |
| (f) for_all_fast UInt64, acc + ys w=16 | 1.89 | 1.94 | 1.78 | 1.985 | 0.94 | 1.02 | same |
| (a) for_all_fast USize, 1 acc w=128 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (c) for_all USize, 1 acc w=128 | 0.43 | 0.43 | 0.43 | 0.43 | 1.00 | 1.00 | same |
| (e) for_all_fast UInt64, 1 acc w=128 | 0.44 | 0.44 | 0.44 | 0.44 | 1.00 | 1.00 | same |
| (b) for_all_fast USize, acc + ys w=128 | 0.85 | 0.88 | 0.84 | 0.925 | 0.99 | 1.05 | same |
| (d) for_all USize, acc + ys w=128 | 5.76 | 6 | 5.63 | 6 | 0.98 | 1.00 | same |
| (f) for_all_fast UInt64, acc + ys w=128 | 0.93 | 0.93 | 0.9 | 0.96 | 0.97 | 1.03 | same |

Raw outputs are in `/tmp/p6s25/` (solo `tensorOpsBenchmark.N.out`, `shortRowBenchmark.N.out`; paired `conc*.out`; may be gone).


### Phase 6: removed and moved names (old → new), for Phase 7's table

| old | new | step |
|---|---|---|
| `FinHTuple.sum_map_entries_ofEntry` (`Interfaces/TensorIndexType.lean`, sum over `Fin ns.numel`) | `FinHTuple.sum_map_entries_ofEntry` in `FinHTuple/Fold.lean`, sum over `FinHTuple ns`; new `FinHTuple.sum_entries_zeroRange` | s2 |
| `FinHTuple.sum_zeroRange_eq_fin`, `FinHTuple.sum_map_entries_zeroRange` | same names, `private` | s2 |
| `List.map_flatMap'`, `List.map_append'`, `List.range_flatMap_rowMajor_outer`, `List.range_flatMap_rowMajor`, `List.map_range_rowMajor_block` (private, `FinHTuple/Fold.lean`) | deleted (core `List.map_flatMap`, `List.map_append`; the rest unused) | s2 |
| `Vector.tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `getElem_tensorGemv'`, `getElem_tensorGemm'` (`Fin shape.numel` twins) | deleted; `Vector.tensorSum_eq_sum`, `tensorDot_eq_sum`, `getElem_tensorGemv`, `getElem_tensorGemm`, `getElem_tensorGer` sum over `FinHTuple`, no bound proofs | s3 |
| `TensorRingOps.tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `get_tensorGemv'`, `get_tensorGemm'`, `tensorSum_id`, `tensorDot_id`, private `tensor_getElem_congr` | deleted; `tensorSum_eq_sum`, `tensorDot_eq_sum`, `get_tensorGemv`, `get_tensorGemm`, `get_tensorGer` restated over `FinHTuple`; `tensorDot_id_eq_sum` stays | s4 |
| `get_tensorGer_rowMajor`, `get_tensorGemv_rowMajor`, `get_tensorGemm_rowMajor` with `(by get_elem_tactic)` in the statement | same names, stated over `FinHTuple` arguments and `toFin` | s4 |
| `Tensor.Layout.mem_rangeNat_id`, `Tensor.Layout.rangeNatInv_id` | new `@[simp]` lemmas (`Data/Tensor/Layout.lean`) | s4 |
| the 18 rounding law fields summing over `Fin N` (`LawfulRoundingTensorRingOps`, `LawfulRoundingComplexTensorRingOps`: `tensorSum_error_le`, `tensorDot_error_le`, `tensorGemv_error_le`, `tensorGemm_error_le`) | same names, sums over `FinHTuple shape`/`cols`/`ks`; `tensorDot_id_error_le` keeps `Fin N` | s6, s7 |
| the hand-written `(HTuple.Range.mem_iff_le_lt.mp h).2` (≈ 20 sites) | `HTuple.Range.lt_of_mem_zero_range` (new, `HTuple/Order.lean`) | s9 |
| `HTuple.zipWith`, `HTuple.foldMap` | deleted (no user); `HTuple.add/mul/sub` are `map₂`, `neg`/`smul` are `map`; new `HTuple.get_map₂` | s10 |
| hand-written `HTuple` algebra instance fields (`instSemigroup` … `instCommSemiring`), `Vector` ones, `instNumLeanRing` | same instance names, `Function.Injective.*` along `HTuple.get` / `Vector.toFn`; new `instRing`, `instCommRing` (HTuple), `get_injective`, `get_npow`, `get_natCast`, `get_intCast`, `getAddMonoidHom`, `Vector.getElem_npow`, `toFn_*` | s11 |
| `HTuple.inner`, `HTuple.innerWith`, `HTuple.inner_*` | `HTuple.dot`, `HTuple.dotWith`, `HTuple.dot_*` (also `rowMajorIndex_eq_dot_rowMajorStride`, `colMajorIndex_eq_dot_colMajorStride`, `map_dot_basisTuple`) | s12 |
| — | `HTuple.dot_eq_sum`, `HTuple.Index.prodEquiv`, `Fintype (HTuple.Index p)`, `HTuple.get_sum`, `get_basis`, `get_basisTuple` (new) | s13 |
| `FinHTupleMap.tupleFun`, `tupleFun_apply`, `tupleFun_injective`, `tupleFun_invFun_eq`, `mem_range_iff_mem_range_tupleFun`, `invFun_tupleFun_eq_rangeInv`, `rangeInv`, `rangeInv_lt_src`, `eval_rangeInv`, `rangeInv_eval` | deleted (the `Nat`-valued `indexFun`, `rangeNat`, `rangeNatInv` forms stay) | s14 |
| `FinHTuple.coe_coe`, `coe_toFin_nat`, `coe_toFin_nat'`, `coe_eq_toNat`, `ofNatLt_toNat`, `coe_ofNatLt`, `coe_val_ofNatLt`, `HTuple.coe_natCast_leaf` | deleted (`i.val.toScalar` is the normal form; `toNat_eq_val_toScalar`, `toFin_val_eq_val_toScalar`, `coe_eq_val_toScalar`, `ofNatLt_val_toScalar` stay) | s15 |
| `HTuple.elementwiseLE_refl`, `elementwiseLE_trans` | the `le_refl`/`le_trans` fields of `HTuple.instElementwiseOrderPreorder`; new `Vector.instPreorderElementwiseOrder`, `HTuple.zero_elementwiseLE` (the four `elementwiseLE_zero_*` are instances of it) | s16 |
| `Nat.pos_left_of_mul_pos`, `Nat.pos_right_of_mul_pos` | core `Nat.pos_of_mul_pos_right`, `Nat.pos_of_mul_pos_left` | s17 |
| `UInt64.toNat_toUInt64_of_lt` | core `UInt64.toNat_ofNat_of_lt'` | s17 |
| `Idx.eq_of_val_eq`, `Idx.val_eq_of_eq`, hand-written `Idx.ext` | `@[ext] Idx` (`Idx.ext`, `Idx.ext_iff`); `Idx.val_inj` is `Idx.ext_iff.symm` | s17 |
| `UInt64.equivFin`, `toNat_mod_toUInt64_lt`, `div_add_mod'`, `mod_toUInt64_eq_self` (`Idx.lean`) | same names, `Mathlib/Data/UInt.lean` | s17 |
| the `NumLean.Unit` instance block of `Sigma.lean` (`Zero`, `One`, `Add`, `Sub`, `Neg`, `Mul`, `Div`, `Inv`, …) | deleted: Mathlib's `PUnit` instances and the `GroupOps`/`AddGroupOps Unit` instances | s17 |
| `Zero/One/Add/Sub/Neg/Mul/Div/Inv/Star.ofEquiv` (`Interfaces/Algebra/Equiv.lean`) | deleted: Mathlib's `Equiv.zero/one/add/sub/neg/mul/div/inv/star` (applied to `(proxy_equiv% T).symm` in the deriving handler); `AddGroupOps.ofEquiv`, `GroupOps.ofEquiv` stay | s18 |
| `HasFlatRepr.sigmaEquivProd` | `Equiv.sigmaEquivProd` | s18 |
| `RCOps.re_foldl_add_init`, `RCOps.im_foldl_add_init`; the pasted `hsre`/`hsim` of `RCOpsLoop.lean` | deleted (`List.foldl_hom`); new `Complex.re_list_sum`, `Complex.im_list_sum` (`Mathlib/Analysis/Complex/ListSum.lean`) | s18 |
| `NumLean.Fold.List.foldl_eq_of_perm_of_pairwise_commutes` (`_distinct`) | `List.foldl_eq_of_perm_of_pairwise_commutes` (`_distinct`), `Mathlib/Data/List/Fold.lean`, commutation hypothesis stated literally | s19 |
| `NumLean.Fold.LawfulFold.fold_eq_foldl_perm`, `…_of_pairwise_commutes` (as `LawfulFold.*` in namespace `Fold`) | `NumLean.LawfulFold.fold_eq_foldl_perm`, `…_of_pairwise_commutes` | s19 |
| `NumLean.FoldMap.foldl_get_eq_foldl_filter_affectors` | `List.foldl_get_eq_foldl_filter_affectors` (`Mathlib/Data/List/Fold.lean`) | s19 |
| `NumLean.FoldMap.foldl_get_eq_foldl_filter_affectors_vector` | `List.foldl_get_eq_foldl_filter_affectors_vector` | s19 |
| `numel_eq_range_card_zero` (`FinHTuple/Basic.lean`) | `HTuple.Range.numel_eq_range_card_zero` (`HTuple/Range.lean`) | s20 |
| `numel_leaf`, `numel_unit`, `numel_prod` | same names, after `HTuple.numel` in `HTuple/Basic.lean` | s20 |
| `Fold.fold_layout_ext` | same name, `Data/Vector/LayoutMap.lean` | s20 |
| `sqrt_sq_add_sq_le`, `sqrt_sq_add_sq_le_mul` | `Real.sqrt_sq_add_sq_le`, `Real.sqrt_sq_add_sq_le_mul` (`Mathlib/Analysis/SpecialFunctions/Sqrt.lean`) | s20 |
| `nat_lt_of_mem_zero_div` | `Nat.lt_of_mem_zero_div` (`Mathlib/Data/Nat/Block.lean`; `grind_htuple_order →` kept by `attribute`) | s20 |
| `blockComponent_lt` | deleted (no user) | s20 |
| `Profile.mul_leaf`, `mul_unit`, `mul_prod`, `leaf_mul` | `Profile.tmul_leaf`, `tmul_unit`, `tmul_prod`, `leaf_tmul` | s21 |
| `LawfulSetElem.getElem_setElem_neq`, `HasFlatRepr.getComp_setComp_neq` | `getElem_setElem_ne`, `getComp_setComp_ne` | s21 |
| colex notation `<ₗ`, `≤ₗ` | `<ᶜ`, `≤ᶜ` (lex stays `<ˡ`, `≤ˡ`) | s21 |
| `FinHTuple.card_eq_htuple_card`, field `TensorIndexTypeOfRank.size_eq_shape_size` | `FinHTuple.card_eq_numel`, `TensorIndexTypeOfRank.card_eq_numel` | s22 |
| `FinHTuple.zeroRangeEquivFlatFin` | `FinHTuple.zeroRangeEquivFin` | s22 |
| `FinHTuple.zeroRangeEquivFin` (to the `Nat`-range subtype) | deleted: inlined (`(zeroRangeEquivFin ns).trans (Fin.equivZeroRange ns.numel)`) | s22 |
| `FinHTuple.zeroRangeRangeEquivFin` | `FinHTuple.zeroRangeEquivNatRange` | s22 |
| `finEquivZeroRange` | `Fin.equivZeroRange` | s22 |
| `foldHTuple`, `foldHTupleEntries`, `foldHTuple_eq_foldl`, `foldHTupleEntries_prod` | `HTuple.Range.fold`, `entries`, `fold_eq_foldl`, `entries_prod_eq_map_prodEntries` (`fold` keeps its attributes and body) | s22 |
| `htupleProdEquiv`, `htupleProdRangeIso`, `entries_htuple_prod`, `fold_htuple_prod_eq_pair`, `fold_htuple_prod_eq_outer_inner` | `HTuple.Range.prodEquiv`, `prodRangeIso`, `entries_prod`, `fold_prod_eq_pair`, `fold_prod_eq_outer_inner` | s22 |
| `Vector.get_tensorScatterAdd` | `Vector.getElem_tensorScatterAdd` | s22 |
| `FinHTupleMap.linearize`, `FinHTupleMap.colLinearize` | `FinHTupleMap.linearizeRowMajor`, `FinHTupleMap.linearizeColMajor` | s22 |

New public names of the phase (not renames): `FinHTuple.sum_entries_zeroRange` (s2); `Tensor.Layout.mem_rangeNat_id`,
`rangeNatInv_id` (s4); `HTuple.Range.lt_of_mem_zero_range` (s9); `HTuple.get_map₂` (s10); the
`Function.Injective` instances and lemmas of s11; `HTuple.dot_eq_sum`, `HTuple.Index.prodEquiv`,
`Fintype (HTuple.Index p)` (s13); the two `Preorder (ElementwiseOrder _)` instances, `HTuple.zero_elementwiseLE`
(s16); `Complex.re_list_sum`, `Complex.im_list_sum` (s18).

#### Phase 6: account of every finding

Finding texts are in `ai/notes/numlean_sweep_findings.md`.

| ID | status | step |
|---|---|---|
| I12 | done, adapted: every `(K:=K)` and `(r:=…)` is gone from `TensorAlgebra.lean`, and `ComplexTensorRingOps.lean`; `(Ks := Ks)` stays where `Ks` is in no argument or result type. Not done: a `Tensor`-namespace API (`xs.tensorSum (Ks := Ks) xmap`), the finding's "better still"; it is an API change outside this phase. | s4, s7 |
| I13 | done: `tensorSum_eq_sum`, `tensorDot_eq_sum`, `get_tensorGemv`, `get_tensorGemm`, `get_tensorGer` sum over `FinHTuple`; the primed twins, `tensorSum_id`, `tensorDot_id` are deleted; `tensorDot_id_eq_sum` stays (identity layout over `Fin N`). The 18 rounding law fields: the summing ones (`tensorSum_error_le`, `tensorDot_error_le`, `tensorGemv_error_le`, `tensorGemm_error_le`, real and complex) sum over `FinHTuple`; `tensorDot_id_error_le` and the matrix forms against Mathlib's `*ᵥ` keep `Fin N`, bridged by `FinHTuple.sum_fromFin`. | s3, s4, s5, s6, s7 |
| I14 | done: `[LawfulRingOps K]` is dropped from the `CommRing` section of `TensorAlgebra.lean`; the Vector lemmas need only `[AddCommMonoid K] [Mul K]`. | s3, s4 |
| I19 (rest) | done: the `Zero/One/Add/Sub/Neg/Mul/Div/Inv/Star.ofEquiv` of `Interfaces/Algebra/Equiv.lean` and `HasFlatRepr.sigmaEquivProd` are Mathlib's `Equiv.*`; `RCOps.re_foldl_add_init`/`im_foldl_add_init` are `List.foldl_hom`; with s17 (`Idx.lean` and `Sigma.lean` duplicates, V16) this is the rest of I19. `AddGroupOps.ofEquiv`/`GroupOps.ofEquiv` stay (no Mathlib counterpart for the Ops classes). | s17, s18 |
| I28 (rest) | done: the three generic fold lemmas are in `Mathlib/Data/List/Fold.lean` as `List.*`; `fold_eq_foldl_perm*` are `LawfulFold.*`. `finEquivZeroRange` is at the end of `RcoNative.lean` (now `Fin.equivZeroRange`). | s19, s22 |
| I31 | done: `Tensor.Layout.mem_rangeNat_id`, `rangeNatInv_id` are `@[simp]`; `get_tensorAxpy_id`, `get_tensorScal_id`, `get_tensorMul_id` are `simp [hidx]`. | s4 |
| I32 | done: `Complex.re_list_sum`, `Complex.im_list_sum`. | s18 |
| I33 | done: `getElem_setElem_ne`, `getComp_setComp_ne`; docstring fixes (`ROps.lean`, `eval_eq_ofReal`); colex notation `<ᶜ`. The `ComplexPairOps` rename is rejected (README names it as the Prop-mixin example of the `RCOps` family; a rename breaks users for no gain). | s21 |
| I35 | rejected after measuring: the `for` loop version of `ArrayType.copyRangeLoop` is 1.23–1.65× slower at best (Float64 and Nat, n = 16 … 4·10⁶), so the recursion stays (`### s24`). | s24 |
| V4 | done: `Preorder (ElementwiseOrder (HTuple α p))` and `(ElementwiseOrder (Vector α n))`; `elementwiseLE_refl`/`trans` are the fields. The `<` of the preorder is not `<ₑ` (`### s16`); `≤`-only lemmas apply. | s16 |
| V5 | done: see I13 for the Vector lemmas; `FinHTuple/Fold.lean`'s `sum_zeroRange_eq_fin` and `sum_map_entries_zeroRange` are `private`, the public bridges `sum_entries_zeroRange`, `sum_map_entries_ofEntry`, `sum_fromFin` are over the index type. | s2, s3 |
| V6 | done: no theorem statement or class field of the Vector, FinHTuple, HTuple, Prod and Interfaces files named in the finding has a `(by …)`; bounds are closed by `get_tensor_elem_tactic` or named lemmas. Exception: `ArrayType` class fields and their size lemmas (Phase 5, `### s8`). | s3, s4, s8 |
| V7 | done: `getElem_tensorGemv`, `getElem_tensorGemm` need `[AddCommMonoid K] [Mul K]`. | s3 |
| V10 | done: `HTuple` and `Vector` algebra by `Function.Injective.*` along `HTuple.get` / `Vector.toFn`; HTuple gains `Ring`/`CommRing`. C identical after normalising names (`### s11`). | s11 |
| V13 | done: `add/mul/sub` are `map₂`, `neg/smul` are `map`; `zero`/`one` keep their recursion (the `ofFn` version allocates a closure); `zipWith`, `foldMap` deleted; `innerWith` (now `dotWith`) keeps its recursion. | s10 |
| V14 | done, adapted: the HTuple-valued twins are deleted; `rangeNat` is not defined as an image of `range` (about 150 uses unfold it through `Set.range`; `### s14`). | s14 |
| V16 | done: `Idx.lean` core duplicates and the `NumLean.Unit` instances; `FinHTuple/Fold.lean`'s private `map_flatMap'`/`map_append'`. | s2, s17 |
| V17 | done: normal form `i.val.toScalar`; one simp lemma per other spelling; seven duplicates deleted. | s15 |
| V18 | done: `HTuple.zero_elementwiseLE`; the four `elementwiseLE_zero_*` stay as one-line instances (they carry the `simp`/`grind` attributes). | s16 |
| V23 | done: `numel_leaf/unit/prod`, `numel_eq_range_card_zero`, `Fold.fold_layout_ext`, `Real.sqrt_sq_add_sq_le(_mul)`, `Nat.lt_of_mem_zero_div`, the `UInt64` facts moved. `Tensor.Layout.map/map₂` stay in `LayoutMap.lean`. | s17, s20 |
| V25 | done: `HTuple.dot_eq_sum`; the five `dot_*` lemmas are one `simp` line each; `dot_basisTuple`, `map_dot_basisTuple` derive from it (the three helper lemmas use `induction`). | s13 |
| V26 | done: `HTuple.Range.lt_of_mem_zero_range`. | s9 |
| V27 | done: `Profile.tmul_*`. | s21 |
| V28 | done: `HTuple.inner` → `HTuple.dot` (`linearCombination` rejected: Mathlib's takes the vectors first and is a linear map). | s12 |
| V29 | done: `card_eq_numel`, the zero-range equivalences, `HTuple.Range.fold` group, `getElem_tensorScatterAdd`, `linearizeRowMajor`/`linearizeColMajor`. | s22 |
| V30 (rest) | done: `variable` lines in `Vector/TensorAlgebra/Lemmas.lean`, `Foldl.lean`, `Core.lean`, `TensorScatter.lean`, `HTuple/Basic.lean`; `Interfaces/TensorType.lean`, `Interfaces/TensorScatter.lean` and `Prod/Algebra/LawfulRNorm.lean` unchanged (reasons in `### s23`). | s3, s23 |
| Phase 5 open item `size_eq_shape_size` | done: `TensorIndexTypeOfRank.card_eq_numel` (all sites in `Tensor/` updated). | s22 |
| Phase 5 open item `getElem_tensor*_eval` | settled: the names stay; the suffix names `FinHTupleMap.eval`, as in `rangeNatInv_eval` (`### s3`). The statements lost their `'(…)`; the left-hand index keeps `(… : Nat)` for `linter.getElemSetElemLhs`. | s3 |

#### Phase 6: open items for Phase 7

- `HTuple.Range.fold` (`Data/HTuple/Fold.lean`) and `FoldProfile.foldRange` / `ForInProfile` (`RangeIterator.lean`) are
  separate traversals with different roles (the `Fold` instance and the kept fast loop); this phase only renamed `fold`.
- The `<` of `Preorder (ElementwiseOrder _)` is not `<ₑ` (`### s16`); a user of Mathlib's strict-order lemmas on the wrapper
  gets the wrong `<`. A Phase 7 docs pass should say it next to the elementwise-order notation.
- `HTuple.zero`/`one` keep their recursion because the `ofFn` version allocates a closure (`### s10`); a specialised
  `HTuple.replicate` would remove the two recursions.
- `rangeNat` stays a `Set.range` of the `Nat`-valued index function (`### s14`); defining it as `toScalar '' range` would
  touch about 150 uses.
- `Interfaces/TensorType.lean` and `Interfaces/TensorScatter.lean` repeat `{m n : Nat} {r : Rank} {shape : Shape r}` in class
  fields (a `variable` does not reach them; `### s23`).
- The `Tensor`-namespace API for the `TensorRingOps` calls (`xs.tensorSum (Ks := Ks) xmap`) of finding I12 is not done.
- From Phase 5, unchanged: `Tensor.toView` is not `@[inline]`; the `UInt64` reads of `bucketCounts`/`bucketMaps`; the
  `copySlice` N = 64 row placement effect; `View.extractImpl`'s inlined layout build; the stale root `ProbeRowMajor.lean`;
  float storages have no `View.matMul = Tensor *ᵥ` equation.

#### Gate checks

Run on the final state (2026-10-29, after s25):
- `lake build NumLeanAll Tests` passes with no `warning:` or `error:` line (3800 jobs; the 106 `info` lines are replayed from `#synth`/`#check` in the tests).
- `lake exe tests` exits 0 and prints `tests done!`.
- The removed-names grep over `NumLean/`, `Tests/`, `Benchmarks/` is empty. It covers the names of the table above
  that no longer exist (`tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `get_tensorGemv'`, `get_tensorGemm'`,
  `getElem_tensorGemv'`, `getElem_tensorGemm'`, `tensorSum_id`, `tensorDot_id` as a whole word, `tupleFun`,
  `rangeInv`, `coe_coe`, `elementwiseLE_refl/trans`, `pos_left_of_mul_pos`, `toNat_toUInt64_of_lt`, `HTuple.inner`,
  `innerWith`, `HTuple.zipWith/foldMap`, `card_eq_htuple_card`, `size_eq_shape_size`, `zeroRangeEquivFlatFin`,
  `zeroRangeRangeEquivFin`, `foldHTuple*`, `htupleProd*`, `entries_htuple_prod`, `fold_htuple_prod*`,
  `Vector.get_tensorScatterAdd`, `colLinearize`, `.linearize`, `finEquivZeroRange`, `getElem_setElem_neq`,
  `getComp_setComp_neq`, `<ₗ`, `≤ₗ`, `Profile.mul_leaf`, …); the unqualified `numel_eq_range_card_zero` and
  `sqrt_sq_add_sq_le` occur only as the namespaced `HTuple.Range.*` and `Real.*` declarations.
- `NumLean.lean` imports all 289 `.lean` modules under `NumLean/` and no absent one (checked with a script that
  compares the module paths with the `import` lines); it needed no change in this step.
- The proof-escape grep (the escape keywords the program rejects, spelled out in the project rules) finds
  no hit in `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean`.
- `grep -rl lcProof NumLean` lists the eleven files the README names, plus the README itself.
- Benchmarks: `### s25` (no row above noise).
- README (`NumLean/Interfaces/README.md`): new section "Layouts, `HTuple.dot` and the sums of the exact lemmas"
  (`offset + x.dot stride`, `HTuple.dot_eq_sum`, sums over `FinHTuple shape`, `FinHTuple.card_eq_numel`,
  `TensorIndexTypeOfRank.card_eq_numel`, `HTuple.Range.fold`); the paragraph "Generic facts live in
  `NumLean/Mathlib/`" names the Phase 6 moves (`Nat.lt_of_mem_zero_div`, the `UInt64` facts, the fold lemmas in
  `Mathlib/Data/List/Fold.lean`, `Complex.re_list_sum`/`im_list_sum`, `Real.sqrt_sq_add_sq_le(_mul)`). It mentions no
  deleted declaration.

## Phase 7: Mathlib layer, algorithms, leftovers, docs [done]
Workflow-step-build: changed

Status: all items below are done (2026-10-29), recorded in `## Phase 7 decisions` (`### s1`–`### s18`); the gate
(`#### Gate checks` under `### Phase 7 close-out`) passed. The account of every finding is `## C4: account of every
finding`; the optional open items are its follow-ups `F1`–`F11`.

- M5 (both inner-product instances side by side in NumLean-owned files; no layer inversion), M6 + M26
  (`NumLean/Algorithms/`, `Tensor` namespace), M7, M13 (`sumLeaves` → `eval`), M14, M15, M18, M19,
  M27, M29.
- LogSumExp/LinearInterp statements: M21, M22, M24 (`Real.logSumExp`, `Real.softmax` reference
  functions), M25.
- Open from Phase 4 (see `## Phase 4 decisions`): `precision F` for `(format F).mantissaBits` in
  `ofScientific_error_le_of_table` and `toReal_of_unpack_eq_pow_ten`; `readLE_congr` (Phase 5 decides);
  the kept `_exact` names; `ProbeRowMajor.lean`.
- Known leftovers: raw `loopUnderflow` spellings (`Tensor/Algebra/Rounding.lean:55`,
  `RCOpsLoop.lean:124-133`, `dotLoop`), `LinearInterp.lean:139` (`le_gamma`), let-named `S`/`T` in
  `Kernels.lean:95` and `Loop.lean:131`, `Nat.log2_bounds` (use `Nat.log2_eq_iff`), `sg` →
  `SignType.sign`.
- Docs: `NumLean/Interfaces/README.md` and module docstrings reflect the new layout; this note gets
  the **removed/renamed-names table** (old → new, per phase; Phase 1's table is already in "Phase 1:
  removed and moved names", continue it per phase and merge) and a **downstream section**: for each of
  SciLeanFMM, SciLeanFEM, SciLean, SciLeanAMR, SciLeanPPL, LeanSpecialFunctions, NumLeanOpenCL the
  occurrences of removed/renamed names (grep), with the replacement. Do not edit those repos.
- Open from Phase 6 (see `#### Phase 6: open items for Phase 7`): the docs pass says next to the elementwise-order
  notation that the `<` of `Preorder (ElementwiseOrder _)` is not `<ₑ`; the Phase 6 names table
  (`### Phase 6: removed and moved names`) is merged into the final one; the other items there (`HTuple.replicate`,
  `rangeNat` as an image, the `Tensor`-namespace API of I12) are optional.
- Open from Phase 2 (see `## Phase 2 decisions`): fix the `LE ℝ` comment in
  `Tests/VectorSpaceDiamonds.lean`, re-wrap the >100-column lines (`LawfulFieldOps` header,
  `Interfaces/Algebra/README.md`), and optionally run `#check @HasAdjoint` and a `Float`
  `HasFlatRepr.LawfulAdd*Ops` resolution example.
- Open from Phase 1, for the PR description: the owner runs `git rm ProbeRowMajor.lean` and deletes the
  78 gitignored editor backups in the owner's checkout; `FloatArrayTensorBenchmark`/`ForAllBenchmark`
  build again since Phase 3 (s1); Phase 1 did not build `Benchmarks/`, so the final benchmark run also
  checks that every other benchmark compiles. The Phase 3 names table is merged into the final one.
- Gate: full build, all tests, all benchmarks of the list (final table: before C4 vs after), 0 new
  `sorry`/axioms, every finding ID accounted for in this note (done / rejected with reason / moved to a
  named follow-up).

## Phase 7 decisions [done]

Status: done. Steps `### s1`–`### s18`; the names table is `### Phase 7: removed and moved names`, the merged table
`## C4: removed and renamed names (old → new), all phases`, the downstream section `## C4: downstream occurrences`,
the account of every finding `## C4: account of every finding` (s19), the gate `### Phase 7 close-out`.

### s1

M5: both `Inner` instances side by side in a Mathlib-layer file; no layer inversion in
`AdjointSpace`.

Moved (old → new):

- `NumLean/Data/Prod/Algebra/Inner.lean` → `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean`
  (module `NumLean.Data.Prod.Algebra.Inner` → `NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi`);
  it imports only `Mathlib.Analysis.InnerProductSpace.Basic`.
- `NumLean.instInnerPi`, `NumLean.inner_pi_def`: `NumLean/Mathlib/AdjointSpace/Basic.lean` → the
  same new file, next to `NumLean.instInnerProd` and `NumLean.inner_prod_def`. Names, namespace and
  binders (`[Add K]` for the product, `[AddCommMonoid K]` for pi) are unchanged.
- `@[hierarchy_graph algebra_lawful]` on `NumLean.AdjointSpace`: removed from
  `NumLean/Mathlib/AdjointSpace/Basic.lean` (which no longer imports `NumLean.Meta.HierarchyGraph`),
  now `attribute [hierarchy_graph algebra_lawful] AdjointSpace` in
  `NumLean/Interfaces/Algebra/RNorm/Lawful.lean`.

Importers updated: `NumLean/Data/Prod.lean`, `NumLean/Data/Prod/Algebra/LawfulRNorm.lean`,
`NumLean.lean`, `NumLean/Mathlib/AdjointSpace/Basic.lean`. The old file brought
`Interfaces.Algebra.RCLike.Lawful` and `Data.Prod.Algebra.NormedGroup` into every importer of
`AdjointSpace.Basic`; the module that broke without it (`Data/Prod/Algebra/LawfulRNorm.lean`, which
needs `ROps ℝ` for `instRNormProd`) now imports `NumLean.Interfaces.Algebra.RCLike.Lawful` itself.
Docs: `NumLean/Interfaces/Algebra/README.md` (design rule 4 and 'Products and `AdjointSpace`') and
the `AdjointSpace.Basic` docstrings name the new file.

### s2

M18 + M27: minimal `AdjointSpace` lemma API in namespace `NumLean.AdjointSpace`, no primes. All
kept lemmas are `protected` (so `open NumLean.AdjointSpace` is never ambiguous with Mathlib's root
lemmas) and keep their `@[simp]`/`@[fun_prop]` attributes. The stale `-- todo: move this` comments
are gone.

Deleted (old → gone):

- `real_inner_self_nonneg'` (the class field `AdjointSpace.re_inner_nonneg`).
- `fromL2_inner_left`, `toL2_inner_left` (rfl twins of `AdjointSpace.ofLp_inner_left`,
  `AdjointSpace.toLp_inner_left`, kept in the `WithLp.ofLp`/`WithLp.toLp` form; these two now
  state `rfl` and omit the unused section variables). The one user, `ContinuousLinearMap.hasAdjoint`,
  now uses `ContinuousLinearMap.adjoint_inner_left` of Mathlib directly (defeq).
- `ext_inner_left'`, `inner_sub_left'`, `inner_sub_right'`, `inner_sum'`: no user in `NumLean/` or
  `Tests/`.

Restored after deleting, because `Adjoint.lean` needs them implicitly through `simp` (now unprimed
and protected): `inner_zero_left'`, `inner_zero_right'`, `inner_neg_left'`, `inner_neg_right'`,
`inner_self_eq_zero'`.

Renamed (old → new, all in `NumLean/Mathlib/AdjointSpace/`):

| old | new |
| --- | --- |
| `ext_inner_right'` | `AdjointSpace.ext_inner_right` |
| `inner_conj_symm'` | `AdjointSpace.inner_conj_symm` |
| `inner_smul_left'`, `inner_smul_right'` | `AdjointSpace.inner_smul_left`, `AdjointSpace.inner_smul_right` |
| `inner_add_left'`, `inner_add_right'` | `AdjointSpace.inner_add_left`, `AdjointSpace.inner_add_right` |
| `inner_zero_left'`, `inner_zero_right'` | `AdjointSpace.inner_zero_left`, `AdjointSpace.inner_zero_right` |
| `inner_neg_left'`, `inner_neg_right'` | `AdjointSpace.inner_neg_left`, `AdjointSpace.inner_neg_right` |
| `inner_self_eq_zero'` | `AdjointSpace.inner_self_eq_zero` |
| `real_inner_comm'` | `AdjointSpace.real_inner_comm` |
| `isBoundedBilinearMap_inner'` | `AdjointSpace.isBoundedBilinearMap_inner` |
| `Continuous.inner'` | `AdjointSpace.continuous_inner` |
| `ContDiffAt.inner'` | `AdjointSpace.contDiffAt_inner` |
| `ContDiff.inner'` | `AdjointSpace.contDiff_inner` |
| `fderivInnerCLM'` | `AdjointSpace.fderivInnerCLM` (not protected: a `def`) |
| `HasFDerivAt.inner'` | `AdjointSpace.hasFDerivAt_inner` |
| `fderiv_inner_apply'` | `AdjointSpace.fderiv_inner_apply` |
| `deriv_inner_apply'` | `AdjointSpace.deriv_inner_apply` |
| `DifferentiableAt.inner'` | `AdjointSpace.differentiableAt_inner` |

Users updated: `Adjoint.lean`, `Tests/AdjointSpace.lean`; `Submodule.lean` and `Data/Tensor` used
none of the primed names. The README ('Products and `AdjointSpace`') describes the API.

### s3: IEEE-model cleanups

- M14: deleted `Int.floor_intCast_div_natCast` (`Mathlib/Data/Int/Floor.lean`); its three uses in
  `IEEE/Floor.lean` are `rw [Int.floor_div_natCast, Int.floor_intCast]`. Module docstring fixed.
- Deleted `Nat.log2_bounds`; the uses are `Nat.log2_self_le`, `Nat.lt_log2_self` or
  `(Nat.log2_eq_iff h).mp rfl` (core).
- `IEEEBinary.toReal_of_unpack_eq_pow_ten` and `ofScientific_error_le_of_table` are stated with
  `precision F`.
- Renamed (S26): `Float.Model.UnpackedFloat.ofNat_exact` → `UnpackedFloat.toReal_ofNat`;
  `UnpackedFloat.round_exact` → `UnpackedFloat.toReal_round` (no clash: `IEEEBinary.toReal_round` lives
  in another namespace); `conclude_exact` → `private abs_sub_le_and_isNearestFloat_of_toReal_eq`
  (no user outside `IEEE/Fma.lean`).
- Kept: `ExtendedMantissa.approximates_exact` ("exact" names the guard-bit-free mantissa, not a
  `toReal` equation); `Rounding.accurateDWPlusDW_bound_exact` (names the no-cancellation case);
  `isNaN_eq_false_of_isFinite` (already Mathlib style).

### s4

M14 + M29 in `NumLean/Mathlib/Analysis/SpecialFunctions/Reference.lean` (the names `realAtan2`,
`realCbrt`, `realRound`, `complexSqrt` are kept, owner default M-Q3).

New: `realAtan2_eq_arg (y x : ℝ) : realAtan2 y x = Complex.arg ⟨x, y⟩`, proved by the signs of `x`
and `y` with `Complex.tan_arg`, `Real.arctan_tan`, `Complex.arg_le_pi_div_two_iff`,
`Complex.neg_pi_div_two_le_arg_iff`, `Complex.abs_arg_lt_pi_div_two_iff` and the `re = 0` cases
`Complex.arg_eq_pi_div_two_iff`, `Complex.arg_eq_neg_pi_div_two_iff`, `arg 0 = 0`. The `realAtan2`
docstring names it.

Renamed (old → new; the `realAtan2`/`complexSqrt`/`realCbrt` sub-namespaces are gone):

| old | new |
| --- | --- |
| `realAtan2.of_pos` | `realAtan2_of_pos` |
| `realAtan2.of_neg_of_nonneg` | `realAtan2_of_neg_of_nonneg` |
| `realAtan2.of_neg_of_neg` | `realAtan2_of_neg_of_neg` |
| `complexSqrt.zero` | `complexSqrt_zero` |
| `complexSqrt.mul_self` | `complexSqrt_mul_self` |
| `complexSqrt.ofReal_nonneg` | `complexSqrt_ofReal_of_nonneg` |
| `realCbrt.of_nonneg` | `realCbrt_of_nonneg` |
| `realCbrt.of_neg` | `realCbrt_of_neg` |
| `realCbrt.pow_three_cbrt` (`realCbrt (x ^ 3) = x`) | `realCbrt_pow_three` |
| `realCbrt.pow_three` (`realCbrt x ^ 3 = x`) | `pow_three_realCbrt` |

Users updated: `Tests/RealFunctions.lean`, `Tests/ComplexFunctions.lean`, `Tests/InverseTrig.lean`;
no library user.

### s5

Mathlib-layer duplicates and copy-paste (M7, M14, M15, `sg`).

- M7: `Rounding.eq_zero_or_two_zpow_le_abs_of_lattice` moved (name and namespace unchanged) from
  `NumLean/Mathlib/Rounding/DoubleWord.lean` to `NumLean/Mathlib/Rounding/BinaryFormat.lean`,
  next to `abs_sub_le_of_lattice`; the module docstring of `BinaryFormat.lean` names both. Users:
  `DoubleWord.lean` (imports it through `ErrorFreeGrid`) and `Data/Scalars/DoubleDouble/Add.lean`.
- M14: private `abs_add_add_le` deleted from `DoubleWord.lean`. It had no user left (no
  `abs_add_three` call was needed).
- M15: `Real.abs_linearInterp_sub_le_of_mem_cell` (`LinearInterp.lean`): in the cell `[j, j + 1]`
  with `|f j.succ - f j.castSucc| ≤ L` and `σ ≤ s`, `|linearInterp f s - linearInterp f σ| ≤
  L * (s - σ)`. The two 9-line calcs of `abs_linearInterp_sub_le_of_le_nat` are one call each;
  the module docstring lists it.
- M15: `Real.exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x` (`ExpLog.lean`; Mathlib has no
  such lemma), used by `exp_sub_exp_le_of_perturb` and `exp_sub_exp_le_mul_of_perturb`;
  the docstring lists it.
- `Backward.lean`: the local `sg` is Mathlib's `(SignType.sign (v i) : ℝ)`, with `self_mul_sign`
  (`v * sign v = |v|`) and `|sign v| ≤ 1`.

No statement of an existing public theorem changed.

### s6

M13 + M7/M29 in `NumLean/Mathlib/Rounding/`.

- `SumTree.sumLeaves` deleted: it is `SumTree.eval` at `ℝ`. `eval_error_le` and
  `eval_error_le_of_approx` now read `t.eval (fun a => toReal (f a))`, `t.eval g`, and so on; the
  same in `Tests/Rounding.lean`.
- Renames (old → new): `sumLeaves_eq` → `eval_eq_sum_leaves` (stated for any `[AddCommMonoid M]`),
  `abs_sumLeaves_le` → `abs_eval_le`, `sumLeaves_abs_nonneg` → `eval_abs_nonneg`.
- `sumLeaves_sub` deleted. Mathlib has no `List.sum_map_sub`, so the one use in
  `eval_error_le_of_approx` is a three-line list induction after `eval_eq_sum_leaves`.
- `SumOrders.lean`: `sumLeaves_sequential` → `leaves_sequential` (`(sequential t xs).leaves =
  t.leaves ++ xs`, used with `eval_eq_sum_leaves`); `sumLeaves_pairwise` → `eval_pairwise` (for any
  `[AddCommMonoid M]`).
- `SumTree.All_sequential` (`Loop.lean`) → `SumTree.all_sequential` (`SumOrders.lean`, next to
  `sequential`); `Loop.lean` has no `SumTree` namespace block any more. Users: the proof of
  `foldl_zero_add_error_le_of_approx`.

### s7

M29 + known leftovers (`NumLean/Mathlib/Rounding/`, `Interfaces/Rounding/`, `Data/Tensor/Algebra/Rounding.lean`).

- Renames (old → new): `Rounding.foldl_zero_add_mul_error_le` → `Rounding.dotLoop_error_le`;
  `LawfulRoundingRCOps.norm_foldl_zero_add_mul_error_le` → `LawfulRoundingRCOps.norm_dotLoop_error_le`.
  Users: `Mathlib/Rounding/Kernels.lean`, `Data/ArrayType/TensorRounding.lean`, `RCOpsLoop.lean` and
  the docstrings. `norm_foldl_zero_add_star_mul_error_le` and `norm_affine_foldl_mul_error_le` keep
  their names.
- `dotLoop_error_le` and `affine_foldl_mul_error_le` state `let S` and `let T` (the exact and the
  absolute sum) like `norm_dotLoop_error_le`; the sums are no longer spelled out.
- `Tensor.rnorm_error_le` states `let D := 2 * Rounding.loopUnderflow u η N`; its docstring, the
  module doc, `Interfaces/README.md` and the `Float.rnorm_err` test in `Tests/TensorRounding.lean`
  follow. The `hD` conversion in the proof is gone.
- The proof of `norm_dotLoop_error_le` (`RCOpsLoop.lean`) names `D := loopUnderflow …` with
  `loopUnderflow_nonneg` and keeps `dotLoop l p q` in the goal instead of the raw
  `(1 + gamma …) * l.length * …` and `l.foldl (fun acc a => acc + p a * q a) 0`.
- Not touched: `LogSumExp.lean` and `Tests/LogSumExp.lean`, `Tests/MatrixRounding.lean` (their raw
  spellings are outside this step's files; LogSumExp statements are M21/M22/M24).

### s8: `NumLean/Rounding/` → `NumLean/Algorithms/`, `Tensor` namespace (M6, M26)

Files: `NumLean/Rounding/LinearInterp.lean` → `NumLean/Algorithms/LinearInterp.lean`;
`NumLean/Rounding/LogSumExp.lean` → `NumLean/Algorithms/LogSumExp.lean` (modules
`NumLean.Rounding.LinearInterp` → `NumLean.Algorithms.LinearInterp`, likewise `LogSumExp`).
`NumLean/Rounding/` is gone.

| old | new |
| --- | --- |
| `NumLean.Rounding.linearInterp`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb` | `NumLean.Tensor.*` |
| `NumLean.Rounding.sumExp`, `logSumExpNaive`, `softmaxNaive`, `sumExpSub`, `logSumExp`, `softmax` | `NumLean.Tensor.*` |
| `NumLean.Rounding.isFinite_exp_of_isFinite_sumExp`, `sumExp_error_le`, `logSumExpNaive_error_le`, `softmaxNaive_error_le`, `logSumExp_error_le(_of_huge_spread)`, `softmax_error_le(_of_huge_spread)` | `NumLean.Tensor.*` |
| `NumLean.Rounding.LogSumExp.{one_le_sum_exp_sub_maxEntry, isFinite_exp_sub_of_isFinite_sumExpSub, sumExpSub_error_le(_of_huge_spread), maxEntry_sub_le_of_spread_le, logSumExp_error_le_of_sum_error_le, softmax_error_le_of_sum_error_le}` | `NumLean.Tensor.LogSumExp.*` |
| `NumLean.Rounding.LogSumExpNaive.{sumRelError, sumRelError_nonneg}` | `NumLean.LogSumExpNaive.*` |
| `NumLean.Rounding.LogSumExp.{sumRelError, termError, termErrorOfHugeSpread, sumRelErrorOfHugeSpread, shiftPerturbation, *_nonneg, exp_sub_error_le, exp_sub_error_le_of_huge_spread}` | `NumLean.LogSumExp.*` |

Updated: `NumLean.lean`, `Tests/LogSumExp.lean`, `Tests/LinearInterp.lean`, `Tests/Audit.lean`,
the docstring of `Data/Tensor/MaxEntry.lean`, `Interfaces/README.md`.

### s9

M24: reference functions in `NumLean/Mathlib/Analysis/SpecialFunctions/ExpLog.lean` (namespace
`Real`; Mathlib has neither `Real.logSumExp` nor `Real.softmax`).

- New: `Real.logSumExp (v : ι → ℝ) = log (Σ exp (v i))`, `Real.softmax (v : ι → ℝ) (i : ι) =
  exp (v i) / Σ exp (v j)`.
- New lemmas: `Real.sum_exp_pos`, `Real.exp_logSumExp`, `Real.logSumExp_sub_const`
  (`logSumExp (fun i => v i - c) = logSumExp v - c`, needs `[Nonempty ι]`), `Real.softmax_pos`,
  `Real.sum_softmax`, `Real.softmax_sub_const` (no `Nonempty`: `i` provides it) and
  `Real.softmax_eq_exp_sub_logSumExp`. The module docstring lists them.
- Removed: `Real.log_sum_exp_shift` → `Real.logSumExp_sub_const` (`log Σ exp (y i) = m + log Σ
  exp (y i - m)` is that lemma at `c := m`, after unfolding `logSumExp`); its one use in
  `NumLean/Algorithms/LogSumExp.lean` (`logSumExp_error_le`, `hL`) is rewritten.

### s10

M25: `Fin.foldl` forms of the loop lemmas, in `NumLean/Mathlib/Rounding/Loop.lean` (namespace
`NumLean.Rounding`), both proved from the list versions with `Fin.foldl_eq_finRange_foldl`,
`List.finRange` and `Fin.sum_univ_def`; the module docstring names them. The names are as in the
plan.

- `finFoldl_zero_add_error_le_of_approx`: for `h : Fin n → R`, `g ε : Fin n → ℝ`,
  `|toReal (Fin.foldl n (fun s i => s + h i) 0) - ∑ i, g i| ≤ gamma u (n - 1) * ∑ i, (|g i| + ε i)
  + ∑ i, ε i`.
- `IsRoundingModel.isFinite_of_isFinite_finFoldl_add`: `IsFinite (Fin.foldl n (fun s i => s + h i)
  init)` gives `IsFinite init ∧ ∀ i, IsFinite (h i)`.

### s11

M21 + M22 + M24 + M25 for the naive part of `NumLean/Algorithms/LogSumExp.lean` (namespace
`NumLean.Tensor`). Names unchanged; statements changed:

- `sumExp`, `logSumExpNaive`, `softmaxNaive`, `isFinite_exp_of_isFinite_sumExp`, `sumExp_error_le`,
  `logSumExpNaive_error_le`, `softmaxNaive_error_le` take `x : R^[n]` (was `Tensor R (Fin n)`);
  `softmaxNaive` returns `R^[n]`.
- The bounds state `let u := unitRoundoff R`, `let η := underflowBound R`, `let b`/`let b'` (the
  `exp`/`log` budgets), `let S := ∑ i, Real.exp (toRealVec x i)`,
  `let θ := LogSumExpNaive.sumRelError R n`, `let D := Rounding.loopUnderflow u η n`,
  `let M := (1 - θ) * S - D` (only those each statement uses).
- `logSumExpNaive_error_le` and `softmaxNaive_error_le` no longer take `hM` before the colon: they
  conclude `0 < M → …`. The references are `L := Real.logSumExp (toRealVec x)` and
  `σ := Real.softmax (toRealVec x) i` (with `E := Real.exp (toRealVec x i)`):
  `|toReal x.logSumExpNaive - L| ≤ (1 + b' * u) * ((θ * S + D) / M) + b' * u * |L| + η` and
  `|toReal x.softmaxNaive[i] - σ| ≤ (1 + u) * (((b * u + θ) * E * S + η * S + E * D) / (M * S)) +
  u * σ + η`. `sumExp_error_le` concludes `|toReal x.sumExp - S| ≤ θ * S + D`.
- Proofs use `finFoldl_zero_add_error_le_of_approx` and
  `IsRoundingModel.isFinite_of_isFinite_finFoldl_add`; `Fin.foldl_eq_finRange_foldl` and the
  list-sum conversions are gone from the naive part. The private `sumExp_facts` states the same
  `let`s with `0 < M →` and also returns `0 ≤ θ * S + D`.
- Module docstring: the notation paragraph names the `let`s and the reference functions.
- `Tests/LogSumExp.lean`: `Float.logSumExpNaive_err` → `Float64.logSumExpNaive_err`, stated with
  `let u : ℝ := 2 ^ (-53 : ℤ)`, `let η : ℝ := 2 ^ (-1075 : ℤ)`, `let γ := Rounding.gamma u (n - 1)`,
  `θ := γ * (1 + b * u) + b * u`, `D := (1 + γ) * n * η`, `M`, and the hypotheses
  `((n - 1 : ℕ) : ℝ) * u < 1 → 0 < M → …` after the `let`s; the `softmaxNaive` example states its
  type with the `let`s of the theorem; the naive `#eval`s use `Float64^[3]`. The max-shifted part
  (still `Tensor R (Fin (n + 1))`, `Float`) is not touched.

### s12

M21 + M22 + M24 + M25 for the max-shifted part of `NumLean/Algorithms/LogSumExp.lean`, with the
rules of `### s11`. Names unchanged (the scalar constants `NumLean.LogSumExp.*` and
`exp_sub_error_le(_of_huge_spread)` are untouched); statements changed:

- `sumExpSub`, `logSumExp`, `softmax` and every helper and bound take `x : R^[n + 1]` (was
  `Tensor R (Fin (n + 1))`); `softmax` returns `R^[n + 1]`.
- `let`s: `m := x.maxEntry`, `S' := ∑ i, Real.exp (toRealVec x i - toReal m)`,
  `L := Real.logSumExp (toRealVec x)`, `p := Real.softmax (toRealVec x) i`,
  `E := Real.exp (toRealVec x i - toReal m)`, `u`, `η`, `b'` (the `log` budget), `ε` (term error),
  `θ` (relative error of the shifted sum).
- `one_le_sum_exp_sub_maxEntry`: `1 ≤ S'`. `sumExpSub_error_le(_of_huge_spread)`:
  `1 ≤ S' ∧ |toReal (x.sumExpSub m) - S'| ≤ θ * S'`.
- `LogSumExp.logSumExp_error_le_of_sum_error_le (θ) (hθ0) hd hs hfin` and
  `LogSumExp.softmax_error_le_of_sum_error_le (θ α β) (hθ0 hα hβ) hs i hfin`: the hypotheses
  `θ < 1`, `1 ≤ S'`, `|toReal (x.sumExpSub m) - S'| ≤ θ * S'` (and the term bound
  `IsFinite (exp (x[i] - m)) → |toReal (exp (x[i] - m)) - E| ≤ α * E + β`) moved after the `let`s,
  in this order, as `→` premises.
- The four public bounds take no `hθ` before the colon; they conclude `θ < 1 → …`.
  `logSumExp_error_le(_of_huge_spread)`: `|toReal x.logSumExp - L| ≤
  u * |L| + (1 + u) * ((1 + b' * u) * (θ / (1 - θ)) + b' * u * Real.log (n + 1) + η)`;
  `softmax_error_le`: `|toReal x.softmax[i] - p| ≤
  (1 + u) * (((ε + θ) * p + η) / (1 - θ)) + u * p + η`; `softmax_error_le_of_huge_spread`: the
  same with `(ε + θ * p) / (1 - θ)`.
- Proofs: `finFoldl_zero_add_error_le_of_approx` and
  `IsRoundingModel.isFinite_of_isFinite_finFoldl_add` replace `Fin.foldl_eq_finRange_foldl` and
  the `hSum` conversions (the file has no `Fin.foldl_eq_finRange_foldl` left);
  `L = toReal m + log S'` is `Real.logSumExp_sub_const`, `p = E / S'` is
  `Real.softmax_sub_const` (the former 5-line `hp`).
- Module docstring: the max-shifted notation names the `let`s and lists the four bounds.
- `Tests/LogSumExp.lean`: everything at `Float64` (the `maxEntry` tests too); the test-local
  `Float.unitRoundoff_le_half` → `Float64.unitRoundoff_le_half`; the uniform `logSumExp`, the spread
  `softmax` and the uniform shifted-sum examples state their type with the theorem's `let`s, the
  others apply `hθ` as the last argument. `Tests/Audit.lean` needed no change (no name changed).

### s13

M22 + the `le_gamma` leftover in `NumLean/Algorithms/LinearInterp.lean`.

- `Tensor.linearInterp`, `linearInterp_error_le` and `linearInterp_error_le_of_perturb` take
  `f : R^[n + 1]` (was `Tensor R (Fin (n + 1))`, the same type).
- The real interpolant is `Real.linearInterp (toRealVec f) …` (was `fun j : Fin (n + 1) =>
  toReal f[j]`); the proofs rewrite `toRealVec f` back to the lambda by `rfl` at the start.
- Both bounds state `let u := unitRoundoff R`, `η := underflowBound R`, `γ := Rounding.gamma u 3`
  before the inequality; `hu : GammaValid (unitRoundoff R) 3` stays a hypothesis before the colon.
- `hu_le : u ≤ γ₃` is `Rounding.le_gamma hu0 (by norm_num) hu`.
- The module imports `Data.Tensor.Algebra.ToRn` (`toRealVec`) and `Data.Tensor.Notation`; the
  docstrings name `γ₃` and `toRealVec`.
- `Tests/LinearInterp.lean` is at `Float64` (`Float64^[4]`, `Float64.linearInterp_err`, was
  `Float.linearInterp_err`) and `Float64.linearInterp_err` states the `let`s `u`, `η`, `γ`.

### s14: open Phase 2 items and M19

- `Tests/VectorSpaceDiamonds.lean`: the `LE ℝ`/`LT ℝ` comment now says `#synth LE ℝ` finds
  `Real.instLE` first and that it agrees with `ROps.instLE` at instance transparency.
- `Interfaces/Algebra/Field/Basic.lean`: the `FieldOps` and `LawfulFieldOps` headers and the
  `ofScientific_def` field are re-wrapped to 100 columns.
- `Tests/AdjointSpace.lean`: `example : Prop := HasAdjoint ℝ (fun x : ℝ^[3] => x) (fun y => y)`
  (M30).
- `Tests/VectorSpaceDiamonds.lean`: `HasFlatRepr.LawfulAddMonoidOps` and `LawfulAddGroupOps` resolve
  at `Float64` with `Buffer Float64` (scalar instances in `Interfaces/HasFlatRepr/Lawful.lean`).
- M19: `Meta/ExposedProxyType.lean` has the stop-gap module docstring.

### s15

Docs pass for Phase 7.

- `NumLean/Interfaces/README.md`: 'Statements name their constants' names `dotLoop_error_le` (with
  `let S`, `let T`) and `let D := 2 * loopUnderflow …`; 'Derived results' puts `logSumExp`,
  `softmax` and `linearInterp` in `NumLean/Algorithms/` (namespace `NumLean.Tensor`, `R^[n + 1]`)
  and names the references `Real.logSumExp (toRealVec x)`, `Real.softmax`,
  `Real.linearInterp (toRealVec f)`; 'The toolkit' has `SumTree.eval` at `ℝ`
  (`eval_eq_sum_leaves`, no `sumLeaves`), `leaves_sequential`, `all_sequential`, `eval_pairwise`,
  the `Fin.foldl` loop lemmas, `Real.exp_sub_one_le_mul_exp`,
  `Real.abs_linearInterp_sub_le_of_mem_cell`, `realAtan2_eq_arg`, the Mathlib-style reference
  lemma names and the lattice lemmas in `BinaryFormat`; 'Generic facts live in `NumLean/Mathlib/`'
  names `Mathlib/Analysis/InnerProductSpace/ProdPi.lean` (both `Inner` instances, imports only
  Mathlib), the `AdjointSpace.*` lemmas, and says that no Mathlib-layer file imports another layer
  (the `hierarchy_graph` tag of `AdjointSpace` lives in `Interfaces/Algebra/RNorm/Lawful.lean`).
  New section 'Orders on `HTuple` and `Vector`': the `<` of `Preorder (ElementwiseOrder _)` is
  `≤ ∧ ¬ ≥`, not `<ₑ`; only the `≤` lemmas apply to `≤ₑ`.
- `NumLean/Interfaces/Order.lean`: docstrings of `elementwiseLT` and `elementwiseLE` and a comment
  at the `<ₑ` notation say the same. `Data/HTuple/Order.lean` and `Data/Vector/Ops.lean` already
  had the note on their `Preorder` instances.
- `NumLean/Interfaces/Algebra/README.md`: 'Products and `AdjointSpace`' was done in s1/s2 (instance
  file, `AdjointSpace.*` names).
- `NumLean/Mathlib/Rounding.lean` has a module docstring listing the toolkit modules.
- Re-wrap: both READMEs have no line over 100 bytes (`awk 'length > 100'` counts bytes, so this
  also holds in characters). The 'Coordinates' table, whose rows cannot be wrapped, is now a list.
  Only whitespace changed in the wrapped paragraphs (checked by comparing the word sequences).
- Grep over `NumLean/` (code and markdown) for the Phase 7 old names and paths (`NumLean/Rounding/`,
  `sumLeaves`, `foldl_zero_add_mul_error_le`, `log_sum_exp_shift`, the primed `AdjointSpace`
  names, `Data/Prod/Algebra/Inner`, `All_sequential`, the dotted `realAtan2.`/`realCbrt.`/
  `complexSqrt.` names, `Nat.log2_bounds`, the old `_exact` names): no hit. `NumLean.Rounding` is
  still the namespace of the toolkit in `NumLean/Mathlib/Rounding/`, so `NumLean.Rounding.gamma`
  and the like are current. The old paths survive only in historical plans under `ai/notes/`.

### Phase 7: removed and moved names (old → new)

All in namespace `NumLean` unless written otherwise; "deleted" means no replacement name (the
replacement is said in words). No aliases were kept. The per-step records are in `### s1`–`### s15`.

| old | new | step |
|---|---|---|
| `NumLean/Data/Prod/Algebra/Inner.lean` (module `NumLean.Data.Prod.Algebra.Inner`) | `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean` (module `NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi`; imports only Mathlib) | s1 |
| `instInnerPi`, `inner_pi_def` (`Mathlib/AdjointSpace/Basic.lean`) | the same names, in `Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, next to `instInnerProd`, `inner_prod_def` | s1 |
| `@[hierarchy_graph algebra_lawful]` on `class AdjointSpace` (`Mathlib/AdjointSpace/Basic.lean`, which imported `Meta.HierarchyGraph`) | `attribute [hierarchy_graph algebra_lawful] AdjointSpace` in `Interfaces/Algebra/RNorm/Lawful.lean`; `Mathlib/AdjointSpace/Basic.lean` no longer imports `Meta.HierarchyGraph` | s1 |
| `real_inner_self_nonneg'` | deleted: the class field `AdjointSpace.re_inner_nonneg` | s2 |
| `fromL2_inner_left`, `toL2_inner_left` | deleted (rfl twins): `AdjointSpace.ofLp_inner_left`, `AdjointSpace.toLp_inner_left`; the user `ContinuousLinearMap.hasAdjoint` uses `ContinuousLinearMap.adjoint_inner_left` of Mathlib | s2 |
| `ext_inner_left'`, `inner_sub_left'`, `inner_sub_right'`, `inner_sum'` | deleted (no user) | s2 |
| `ext_inner_right'`, `inner_conj_symm'`, `inner_smul_left'`, `inner_smul_right'`, `inner_add_left'`, `inner_add_right'` | `AdjointSpace.ext_inner_right`, `AdjointSpace.inner_conj_symm`, `AdjointSpace.inner_smul_left`, `AdjointSpace.inner_smul_right`, `AdjointSpace.inner_add_left`, `AdjointSpace.inner_add_right` (`protected`) | s2 |
| `inner_zero_left'`, `inner_zero_right'`, `inner_neg_left'`, `inner_neg_right'`, `inner_self_eq_zero'` | `AdjointSpace.inner_zero_left`, `AdjointSpace.inner_zero_right`, `AdjointSpace.inner_neg_left`, `AdjointSpace.inner_neg_right`, `AdjointSpace.inner_self_eq_zero` (`protected`, `@[simp]`) | s2 |
| `real_inner_comm'`, `isBoundedBilinearMap_inner'` | `AdjointSpace.real_inner_comm`, `AdjointSpace.isBoundedBilinearMap_inner` (`protected`) | s2 |
| `Continuous.inner'`, `ContDiffAt.inner'`, `ContDiff.inner'` | `AdjointSpace.continuous_inner`, `AdjointSpace.contDiffAt_inner`, `AdjointSpace.contDiff_inner` (`protected`, `@[fun_prop]`) | s2 |
| `fderivInnerCLM'`, `HasFDerivAt.inner'`, `fderiv_inner_apply'`, `deriv_inner_apply'`, `DifferentiableAt.inner'` (`Mathlib/AdjointSpace/Calculus.lean`) | `AdjointSpace.fderivInnerCLM` (a `def`), `AdjointSpace.hasFDerivAt_inner`, `AdjointSpace.fderiv_inner_apply`, `AdjointSpace.deriv_inner_apply`, `AdjointSpace.differentiableAt_inner` (`protected`) | s2 |
| `Int.floor_intCast_div_natCast` (`Mathlib/Data/Int/Floor.lean`) | deleted: `Int.floor_div_natCast`, `Int.floor_intCast` | s3 |
| `Nat.log2_bounds` (`Mathlib/Data/Nat/Log2.lean`) | deleted: core's `Nat.log2_self_le`, `Nat.lt_log2_self`, `Nat.log2_eq_iff` | s3 |
| `Float.Model.UnpackedFloat.ofNat_exact`, `UnpackedFloat.round_exact` | `UnpackedFloat.toReal_ofNat`, `UnpackedFloat.toReal_round` | s3 |
| `UnpackedFloat.conclude_exact` (`IEEE/Fma.lean`) | private `abs_sub_le_and_isNearestFloat_of_toReal_eq` | s3 |
| `realAtan2.of_pos`, `realAtan2.of_neg_of_nonneg`, `realAtan2.of_neg_of_neg` | `realAtan2_of_pos`, `realAtan2_of_neg_of_nonneg`, `realAtan2_of_neg_of_neg`; new `realAtan2_eq_arg` | s4 |
| `complexSqrt.zero`, `complexSqrt.mul_self`, `complexSqrt.ofReal_nonneg` | `complexSqrt_zero`, `complexSqrt_mul_self`, `complexSqrt_ofReal_of_nonneg` | s4 |
| `realCbrt.of_nonneg`, `realCbrt.of_neg` | `realCbrt_of_nonneg`, `realCbrt_of_neg` | s4 |
| `realCbrt.pow_three_cbrt` (`realCbrt (x ^ 3) = x`), `realCbrt.pow_three` (`realCbrt x ^ 3 = x`) | `realCbrt_pow_three`, `pow_three_realCbrt` | s4 |
| private `abs_add_add_le` (`Mathlib/Rounding/DoubleWord.lean`) | deleted (no user left; Mathlib's `abs_add_three`) | s5 |
| `Rounding.eq_zero_or_two_zpow_le_abs_of_lattice` (`Mathlib/Rounding/DoubleWord.lean`) | the same name, `Mathlib/Rounding/BinaryFormat.lean`, next to `abs_sub_le_of_lattice` | s5 |
| `SumTree.sumLeaves` | deleted: `SumTree.eval` at `ℝ` | s6 |
| `SumTree.sumLeaves_eq`, `abs_sumLeaves_le`, `sumLeaves_abs_nonneg` | `SumTree.eval_eq_sum_leaves` (any `[AddCommMonoid M]`), `SumTree.abs_eval_le`, `SumTree.eval_abs_nonneg` | s6 |
| `SumTree.sumLeaves_sub` | deleted (a list induction after `eval_eq_sum_leaves`) | s6 |
| `SumTree.sumLeaves_sequential`, `SumTree.sumLeaves_pairwise` | `SumTree.leaves_sequential` (with `eval_eq_sum_leaves`), `SumTree.eval_pairwise` (any `[AddCommMonoid M]`) | s6 |
| `SumTree.All_sequential` (`Mathlib/Rounding/Loop.lean`) | `SumTree.all_sequential` (`Mathlib/Rounding/SumOrders.lean`, next to `sequential`) | s6 |
| `Rounding.foldl_zero_add_mul_error_le` | `Rounding.dotLoop_error_le` (states `let S`, `let T`) | s7 |
| `LawfulRoundingRCOps.norm_foldl_zero_add_mul_error_le` | `LawfulRoundingRCOps.norm_dotLoop_error_le` | s7 |
| modules `NumLean.Rounding.LinearInterp`, `NumLean.Rounding.LogSumExp` (`NumLean/Rounding/`) | `NumLean.Algorithms.LinearInterp`, `NumLean.Algorithms.LogSumExp` (`NumLean/Algorithms/`); `NumLean/Rounding/` is gone | s8 |
| `NumLean.Rounding.linearInterp`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb` | `NumLean.Tensor.linearInterp`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb` | s8 |
| `NumLean.Rounding.sumExp`, `logSumExpNaive`, `softmaxNaive`, `sumExpSub`, `logSumExp`, `softmax` | `NumLean.Tensor.*` | s8 |
| `NumLean.Rounding.isFinite_exp_of_isFinite_sumExp`, `sumExp_error_le`, `logSumExpNaive_error_le`, `softmaxNaive_error_le`, `logSumExp_error_le(_of_huge_spread)`, `softmax_error_le(_of_huge_spread)` | `NumLean.Tensor.*` | s8 |
| `NumLean.Rounding.LogSumExp.{one_le_sum_exp_sub_maxEntry, isFinite_exp_sub_of_isFinite_sumExpSub, sumExpSub_error_le(_of_huge_spread), maxEntry_sub_le_of_spread_le, logSumExp_error_le_of_sum_error_le, softmax_error_le_of_sum_error_le}` | `NumLean.Tensor.LogSumExp.*` | s8 |
| `NumLean.Rounding.LogSumExpNaive.{sumRelError, sumRelError_nonneg}` | `NumLean.LogSumExpNaive.*` | s8 |
| `NumLean.Rounding.LogSumExp.{sumRelError, termError, termErrorOfHugeSpread, sumRelErrorOfHugeSpread, shiftPerturbation, *_nonneg, exp_sub_error_le, exp_sub_error_le_of_huge_spread}` | `NumLean.LogSumExp.*` | s8 |
| `Real.log_sum_exp_shift` | `Real.logSumExp_sub_const` (new `Real.logSumExp`, `Real.softmax` and their lemmas) | s9 |
| tests `Float.logSumExpNaive_err` (`Tests/LogSumExp.lean`), `Float.unitRoundoff_le_half` (test-local), `Float.linearInterp_err` (`Tests/LinearInterp.lean`) | `Float64.logSumExpNaive_err`, `Float64.unitRoundoff_le_half`, `Float64.linearInterp_err` | s11-s13 |

Statement changes without a rename (records `### s3`, `### s7`, `### s11`–`### s13`): `IEEEBinary.toReal_of_unpack_eq_pow_ten` and `ofScientific_error_le_of_table` are stated with `precision F`; `dotLoop_error_le` and `affine_foldl_mul_error_le` state `let S`, `let T`; `Tensor.rnorm_error_le` states `let D := 2 * Rounding.loopUnderflow u η N`; the `LogSumExp` and `LinearInterp` bounds take `x : R^[n]`/`R^[n + 1]`, compare with `Real.logSumExp (toRealVec x)`, `Real.softmax`, `Real.linearInterp (toRealVec f)`, and state `let u`, `η`, `S`, `θ`, … with the hypothesis `θ < 1` or `0 < M` after the colon where the record says so.

### s18: benchmarks, before C4 vs after (2026-10-29)

**Verdict.** All 16 `lean_exe` benchmark targets of `lakefile.lean` build at the final state (the five outside
the list, `prodIndexBenchmark`, `scalarCompareBenchmark`, `sliceRangeOpsBenchmark`, `ndArrayPushBenchmark` and
`reserveBenchmark`, included; no warning), `lake build NumLeanAll Tests` succeeds, `lake exe tests` prints `tests
done!`, and `python3 -I Benchmarks/fmaCodeCheck.py` and `python3 -I Benchmarks/doubleDoubleLoopCheck.py` exit 0.
The 12 listed benchmarks were run on `fe103be` (master before C4) and on the final state; 343 rows are common to
both executables. **One real regression was found and fixed in this step** (the native `Complex64` descriptor,
below); after the fix no row is slower in both measures (solo best ratio above 1.06 and concurrent paired ratio
above 1.07); 6 rows are faster on purpose (Phase 5 `### s26`: `Ragged.mk?` 0.15, `LookupMap.mk?` 0.88, the four
contiguous 1D `copySlice` rows at `N = 8, 64`) and one, `copySlice` `contiguous 2D N = 1024`, at 0.92 / 0.92 is at
the edge of the noise band. 213 rows are `same` in both measures, 123 have
one measure outside the band on clock or placement drift while the other one agrees with `same` (explained
below), 0 are above noise. Every run exited 0; the checksum pairs that the benchmarks print for compared rows
agree in every run (`Blas1FixedCost` op against reference, 152 rows; `Complex64Gemv` Lean against native, 320
rows; the `ShortRow` variants of one width).

**Commits.** before = `fe103be`, extracted with `git archive fe103be | tar -x` into `/tmp/c4base`, outside the
repository (`.lake/packages` symlinked to the shared `packages`, the `.lake/build` of the Phase 1 worktree copied;
`lake build --no-build Mathlib`: "All targets up-to-date (8923 jobs)", so Mathlib was not rebuilt; only NumLean
modules and the benchmarks recompiled). All 12 listed benchmarks build there, `FloatArrayTensorBenchmark` and
`ForAllBenchmark` included, so no later C4 baseline was needed. after = the phase-7 worktree at `5483143`
plus the `pushTo` fix of this step (`NumLean/Data/HTuple/Basic.lean`, below). The `Benchmarks/*.lean` of the two
trees differ in renames only (`Float.exactFma` → `Float64.exactFma`, `NormedAlgebraOps.algebraMap` →
`AlgebraOps.algebraMap`, `Meta.ForAll` opens), apart from two files: `FloatArrayTensorBenchmark.lean` lost 4
rows (26 → 22) and `TensorOpsBenchmark.lean` gained 22 (28 → 50, the `View` and `x[i] := row` rows of Phases 5 and
6, which the old library cannot run). The tables show the rows common to both executables only (22 and 28).
For the 11 benchmarks other than `Complex64Gemv` the measured binaries are those of `5483143`; the fix changes
only `HTuple/Basic` and `Complex64/NativeTensorAlgebra` in the generated C, and `.lake/build/ir/Benchmarks/*.c` of
all 17 benchmark files is byte-identical before and after it (`cmp`), so their numbers stand for the final state.
`Complex64Gemv` was re-measured on the fixed build (10 rounds, the first 4 rounds on the unfixed build are
discarded and described below).

**One regression found and fixed: native `Complex64` GEMV at 1x1 and 10x10.** The first pass showed
`complex64GemvBenchmark` native `GEMV 1x1` +14 % and `GEMV 10x10` +8 % against `fe103be` (solo best 1.115 and
1.036, concurrent pairs 1.137 and 1.077, in 4 of 4 rounds). Pairs of the unfixed final state (B) against older
builds (A), 6 rounds each, the native column, best ratio B/A and paired median:

| A | GEMV 1x1 | GEMV 10x10 | GEMV 32x32 | GEMM 10x10 |
|---|---|---|---|---|
| `fe103be` (before C4) | 1.130 / 1.129 (1.118-1.153) | 1.087 / 1.086 (1.077-1.113) | 1.028 / 1.029 | 1.008 / 1.010 |
| `9b3ef14` (Phase 2 gate) | 1.116 / 1.103 (1.068-1.122) | 1.157 / 1.090 (1.078-1.157) | 1.047 / 1.027 | 1.015 / 1.001 |
| `40fffb0` (Phase 4 gate) | 1.005 / 0.998 (0.985-1.020) | 1.016 / 1.010 | 1.005 / 1.001 | 0.994 / 1.004 |
| `f77d127` (Phase 5 gate) | 0.932 / 1.011 (0.932-1.024) | 0.950 / 1.003 | 1.030 / 1.029 | 0.992 / 0.987 |

So the cost of about 10 ns per call (on 80 ns) entered in Phase 4 s15 and is the same at the Phase 4 gate, the
Phase 5 gate and the final state: the fix recorded in Phase 4 `### s19a` (`Tensor.Layout.pushTo` `@[inline]`, the leaf
case of `HTuple.pushAllTo` unfolded) did not remove it; its measurement (native ÷ Lean per row against `2ae417a`,
1.015) did not show it. **Cause.** The baseline's `Complex64.pushIndex`/`pushStrides` were defined in the module of
`tensorGemvNative`, so clang inlined their three-way dispatch into it. `HTuple.pushTo`/`pushAllTo` are in
`Data/HTuple/Basic`, a call that clang cannot inline across modules: `NativeTensorAlgebra.c` has 5
`HTuple_pushTo___redArg` and 3 `HTuple_pushAllTo___redArg` calls in `tensorGemvNative` (8 calls of the descriptor
build, as many as the baseline's local ones). **Fix.** `HTuple.pushTo` and
`HTuple.pushAllTo` are now `@[inline]` wrappers that match the first level of the tuple and call the new recursive
functions `HTuple.pushToRec` and `HTuple.pushAllToRec` only for a product; the statements and results are unchanged
(no lemma mentions them), and the generated `NativeTensorAlgebra.c` has no call of `HTuple_pushTo` or
`HTuple_pushAllTo` left. The fixed build (`/tmp/c4fix`, a scratch copy) against `fe103be` (6 rounds): GEMV 1x1
1.051 / 1.049 (1.036-1.056), GEMV 10x10 1.017 / 1.016, GEMV 32x32 0.974 / 0.975, GEMM 10x10 1.009 / 1.005; against
the unfixed final state 0.913 / 0.915 and 0.947 / 0.946. The table below is the 10-round comparison of the fixed
worktree build: GEMV 1x1 native 1.045 / 1.033 (0.956-1.063), GEMV 10x10 1.006 / 1.019.

**Method.** The method of Phase 3 `### s1` and Phase 6 `### s25`. Machine: i7-1280P, governor `powersave`, 18 CPUs
visible, laptop shared with other workflows. Every run: the executable started alone with `LD_LIBRARY_PATH` set to
its `.lake/build/lib` (for `libNumLeanNative`), `taskset -c 11` and `/usr/bin/time`, after a gate that waits until
both threads of core 10/11 (CPUs 10 and 11 together) are at least 90 % idle over 3 s and the 1-minute load is
below 6. Gate values: idle 90-99 %, load at start 0.47-5.82 (188 solo runs); no suspend (`journalctl` has none,
wall time equals user time in every run).
1. *Solo runs*, old and new back to back, the order alternating per round (odd rounds old first) and the benchmark
   order reversed in even rounds. 4 rounds for every benchmark; the cheap ones were run longer because their
   first four rounds were noisy: `ShortRow`, `Bucket`, `CopySlice`, `Buffer` 14 rounds, `Complex64Gemv` 10. The
   arguments are the defaults, except that `floorBenchmark` (`10000000 16 order`), `fmaBenchmark` and
   `doubleDoubleBenchmark` (`1000000 16 order`) get `order` = the round parity (the side that runs first inside
   a pair alternates). Solo wall times per run: `Blas1FixedCost` 9-10 s, `ShortRow` 0.9-2.3 s, `ForAll` 44-79 s,
   `Floor` 60-103 s, `Fma` 3-8 s, `DoubleDouble` 11-21 s, `Complex64Gemv` 2.8-3 s, `Bucket` 0.8-2.6 s, `TensorOps`
   10-20 s (old) and 23-36 s (new: 22 more rows), `CopySlice` 1.4-2.8 s, `Buffer` 2.7-7 s, `FloatArrayTensor` 8-14 s
   (old) and 3-5 s (new: 4 fewer rows).
2. *Concurrent pairs*: the old and the new executable started at the same moment on CPU 9 and CPU 11, swapped every
   round, gated on CPUs 8-11 (at least 90 % idle over 3 s, load below 6; idle 93-99 %, load 0.5-4.4). They see the
   same clock and the same machine load, which solo runs do not (the P-core clock moves by up to a factor of three
   between runs). One caveat: when the two executables run different row sets for different durations
   (`TensorOps`, `FloatArrayTensor`), the memory-bound rows of one overlap with other rows of the other.

Columns of the tables: *before/after best* = the smallest per-run best over the solo rounds (insensitive to
slow rounds); *before/after median* = the median over the rounds of the per-run median (the single printed value
for benchmarks that print one number per row); *best ratio* = after best / before best; *pair ratio* = median over
the pairs of (new best / old best of the same row in the same pair), with the range in brackets; *same-run ratio*
= the ratio that the benchmark itself prints (operation / hand-written loop, row / reference row, native / Lean,
`new/base`), median over the solo rounds, before → after. For `Fma`, `DoubleDouble` and `Floor` every row appears
twice, the `base` and the `new` side of the benchmark's own pair, and for `ForAll` the rows `X / Y` are the
same-run ratio of two rows of one process. Verdict: `same` = best ratio within 0.93-1.06 and pair ratio within
0.93-1.07; `faster` = both below 0.93; `ABOVE NOISE` = both measures slower (best above 1.06 and pair above 1.07);
`same (one measure out of band)` = only one of the two measures is outside the band, so the two disagree.

**Rows with one measure out of band (123 rows, no row slower in both).**
- *Clock drift of the solo minima* (`Floor` 45 rows, `ForAll` 20, `FloatArrayTensor` 12): the minima of the "after"
  rounds happened to fall in faster clock windows (best ratios 0.76-0.85, or 1.07-1.25 on the rows whose
  denominators are tiny: `tail recursive` at 1-5 ms, `for_all / tail recursive`); the concurrent pairs and
  the same-run ratios agree with 1.0 (`Floor` `new/base` 0.282 → 0.286 and so on, `ForAll` `for_all / direct nested`
  at `h(n,n,n)` UInt64 pair 1.007-1.025). This is the noise recorded in Phase 3 `### s17` ("no reproducible regression;
  the 4-round TensorOps/ForAll excess is placement/clock noise of this machine").
- *Identical code, shifted placement* (`DoubleDouble` 18 rows, `Fma` 2): pair ratios 1.07-1.17 on the `chain` and
  `inlined copy` rows and 0.79-0.92 on others, solo best ratios 0.97-1.04, and the `base` side of every pair, which
  is a plain Lean loop, moves with the `new` side. `FmaBenchmark.c` and `DoubleDoubleBenchmark.c` are the same
  after renaming `Float.exactFma` → `Float64.exactFma` (0 differing lines), and `objdump -d` of the executables
  (addresses and call targets stripped) gives identical machine code for all 221 functions of `FmaBenchmark` and all
  123 of `DoubleDoubleBenchmark`; the executables differ only in where the code sits, the effect that Phase 5 `### s26`
  measured at +38 % on a baseline with one unrelated `@[noinline] def` added.
- *Memory-bound rows* (`Buffer` 3 rows at 5-10 million elements, `CopySlice` 2, `TensorOps` 18): `sum FloatArray
  n=10000000` (a pure `FloatArray` row, no NumLean code), `axpyC Buffer n=5000000` and `replicate (uninit)
  n=10000000` read 1.08-1.10 in the pairs and 1.00-1.02 solo; `copySlice` `strided (src stride 2) N=64` has pair 1.125
  (0.78-1.44) and best 1.017, and `contiguous 2D, dst 261 N=1000000` pair 1.254 (0.70-1.84) and best 0.999.
  Phase 5 `### s26` recorded both: the strided `N = 64` row at +15-19 % with byte-identical machine code of the
  `copyStrided` loop (a code-placement effect of +38 % was reproduced on the baseline) and the 10^7 rows of
  `bufferBenchmark` as the memory-bound noise of 80 MB operands (huge-page coverage). The 18 `TensorOps` rows are
  the 1000000-element rows at pair 0.73-0.87 with solo best 0.99-1.08 (the old executable runs 28 rows and the new one
  50, so the two processes are in different phases of their runs and the memory-bound rows overlap with
  other work), plus four `4096` rows with best 1.07-1.32 and pair 0.99-1.02 (`Complex64 c • x @4096` best 1.315 is
  one slow round: median ratio 1.008).
- *Other*: `Blas1FixedCost` `1000000 inner Float` (0.958 / 0.930) and `Float^[2] Axpy.axpy` (0.897 / 1.000), `Bucket`
  `bucket? (whole)` (0.917 solo, pair 1.041, 14 rounds each; its same-process reference row `FloatArray sum` has
  1.000 / 1.032): all faster or equal.

**Rows that changed on purpose** (Phase 5 `### s26`, reproduced here): `Ragged.mk?` 0.150 / 0.155 (s8, the
stack-safe `Nat.decideForallFin`), `LookupMap.mk?` 0.875 / 0.884 (s7), `copySlice` contiguous 1D at `N = 8` and
`64` (both destination offsets) 0.52-0.72 (s11, `copyRangeBlocks`). The other rows
of the three benchmarks, `ShortRow` (18 rows, all `same`, best ratio 0.98-1.03) and `Complex64Gemv` (32 rows, all
`same` after the fix) show no difference.

**Not run for the table.** `prodIndexBenchmark`, `scalarCompareBenchmark`, `sliceRangeOpsBenchmark`,
`ndArrayPushBenchmark` and `reserveBenchmark` are not in the list; they build.

##### blas1FixedCostBenchmark (ns per call; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| 2 / x + y | 3.300 | 3.450 | 3.200 | 3.500 | 0.970 | 1.000 [0.971-1.031] | 1.705 → 1.730 | same |
| 2 / a • x | 2.800 | 3.000 | 2.800 | 2.900 | 1.000 | 1.000 [0.964-1.000] | 1.355 → 1.365 | same |
| 2 / Axpy.axpy a x y | 3.100 | 3.450 | 3.100 | 3.350 | 1.000 | 1.000 [1.000-1.000] | 1.570 → 1.580 | same |
| 2 / inner Float x y | 4.000 | 4.550 | 4.000 | 4.900 | 1.000 | 1.000 [1.000-1.000] | 1.265 → 1.225 | same |
| 16 / x + y | 10.20 | 11.70 | 9.900 | 13.35 | 0.971 | 0.997 [0.975-1.000] | 1.025 → 1.055 | same |
| 16 / a • x | 10.00 | 11.75 | 9.700 | 13.20 | 0.970 | 0.993 [0.977-1.000] | 1.495 → 1.485 | same |
| 16 / Axpy.axpy a x y | 11.40 | 13.50 | 11.00 | 14.95 | 0.965 | 1.003 [1.000-1.016] | 1.140 → 1.175 | same |
| 16 / inner Float x y | 7.900 | 9.100 | 7.700 | 11.35 | 0.975 | 0.997 [0.976-1.119] | 1.545 → 1.470 | same |
| 4096 / x + y | 2019 | 2573 | 1948 | 3105 | 0.965 | 0.994 [0.922-0.999] | 1.005 → 1.000 | same |
| 4096 / a • x | 1513 | 2071 | 1470 | 2094 | 0.972 | 0.979 [0.954-1.002] | 0.970 → 0.965 | same |
| 4096 / Axpy.axpy a x y | 2007 | 2501 | 1957 | 2686 | 0.975 | 0.978 [0.944-1.023] | 1.010 → 1.010 | same |
| 4096 / inner Float x y | 1773 | 2222 | 1749 | 2566 | 0.987 | 1.000 [0.904-1.000] | 1.010 → 1.010 | same |
| 1000000 / x + y | 516454 | 633490 | 510516 | 710480 | 0.989 | 1.035 [0.994-1.288] | 0.995 → 1.000 | same |
| 1000000 / a • x | 391672 | 499185 | 387146 | 589420 | 0.988 | 1.005 [0.957-1.048] | 1.020 → 1.015 | same |
| 1000000 / Axpy.axpy a x y | 518446 | 673227 | 523895 | 871893 | 1.011 | 1.030 [0.985-1.080] | 0.990 → 1.010 | same |
| 1000000 / inner Float x y | 468915 | 697321 | 449394 | 821133 | 0.958 | 0.930 [0.738-1.393] | 1.000 → 1.010 | same (one measure out of band) |
| Float^[2] / x + y | 2.700 | 3.650 | 2.700 | 4.000 | 1.000 | 0.982 [0.958-1.530] | 1.380 → 1.380 | same |
| Float^[2] / a • x | 2.400 | 2.950 | 2.300 | 3.000 | 0.958 | 1.024 [0.972-1.216] | 1.050 → 1.020 | same |
| Float^[2] / Axpy.axpy a x y | 2.900 | 3.400 | 2.600 | 3.500 | 0.897 | 1.000 [0.962-1.032] | 1.375 → 1.385 | same (one measure out of band) |
| Float^[2] / inner Float x y | 4.200 | 5.250 | 4.000 | 5.800 | 0.952 | 0.970 [0.877-1.012] | 1.890 → 1.890 | same |
| Float^[2] / lbfgsDirection m=5 | 150.4 | 199.2 | 147.8 | 205.8 | 0.983 | 0.993 [0.937-1.011] | 1.230 → 1.230 | same |
| Float^[2] / lbfgsDirection m=10 | 276.5 | 387.4 | 269.0 | 352.8 | 0.973 | 0.962 [0.837-1.179] | 1.145 → 1.125 | same |

##### shortRowBenchmark (ns per cell; solo rounds 14, concurrent pairs 14)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| (a) for_all_fast USize, 1 acc / w=8 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [1.000-1.000] | 1.000 → 1.000 | same |
| (c) for_all USize, 1 acc / w=8 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [1.000-1.140] | 1.000 → 1.000 | same |
| (e) for_all_fast UInt64, 1 acc / w=8 | 0.590 | 0.590 | 0.590 | 0.590 | 1.000 | 1.000 [1.000-1.000] | 1.380 → 1.380 | same |
| (b) for_all_fast USize, acc + ys / w=8 | 2.500 | 2.740 | 2.610 | 2.730 | 1.044 | 0.986 [0.880-1.126] | 2.085 → 2.150 | same |
| (d) for_all USize, acc + ys / w=8 | 8.280 | 8.485 | 8.660 | 8.735 | 1.046 | 1.030 [0.916-1.103] | 6.575 → 6.790 | same |
| (f) for_all_fast UInt64, acc + ys / w=8 | 2.930 | 3.070 | 3.010 | 3.080 | 1.027 | 1.013 [0.849-1.149] | 2.330 → 2.380 | same |
| (a) for_all_fast USize, 1 acc / w=16 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [0.896-1.140] | 1.000 → 1.000 | same |
| (c) for_all USize, 1 acc / w=16 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [0.935-1.093] | 1.000 → 1.000 | same |
| (e) for_all_fast UInt64, 1 acc / w=16 | 0.510 | 0.510 | 0.510 | 0.510 | 1.000 | 1.000 [0.897-1.076] | 1.190 → 1.190 | same |
| (b) for_all_fast USize, acc + ys / w=16 | 1.600 | 1.685 | 1.580 | 1.660 | 0.988 | 1.016 [0.772-1.098] | 1.620 → 1.660 | same |
| (d) for_all USize, acc + ys / w=16 | 6.890 | 7.040 | 7.000 | 7.075 | 1.016 | 1.028 [0.918-1.078] | 6.960 → 7.025 | same |
| (f) for_all_fast UInt64, acc + ys / w=16 | 1.720 | 1.790 | 1.750 | 1.835 | 1.017 | 1.020 [0.851-1.334] | 1.730 → 1.795 | same |
| (a) for_all_fast USize, 1 acc / w=128 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [0.915-1.114] | 1.000 → 1.000 | same |
| (c) for_all USize, 1 acc / w=128 | 0.430 | 0.430 | 0.430 | 0.430 | 1.000 | 1.000 [0.842-1.186] | 1.000 → 1.000 | same |
| (e) for_all_fast UInt64, 1 acc / w=128 | 0.440 | 0.440 | 0.440 | 0.440 | 1.000 | 1.000 [0.936-1.279] | 1.020 → 1.020 | same |
| (b) for_all_fast USize, acc + ys / w=128 | 0.820 | 0.855 | 0.820 | 0.840 | 1.000 | 1.026 [0.908-1.169] | 1.120 → 1.140 | same |
| (d) for_all USize, acc + ys / w=128 | 5.630 | 5.795 | 5.710 | 5.770 | 1.014 | 1.022 [0.973-1.183] | 7.150 → 7.155 | same |
| (f) for_all_fast UInt64, acc + ys / w=128 | 0.900 | 0.915 | 0.880 | 0.910 | 0.978 | 1.039 [0.968-1.111] | 1.145 → 1.155 | same |

##### forAllBenchmark (ms per run; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| tail recursive / 0...n Nat / n=1000000 | 1.982 | 2.023 | 1.984 | 2.924 | 1.001 | 1.000 [0.985-1.027] |  | same |
| tail recursive [Buffer Float] / 0...n Nat / n=1000000 | 1.997 | 2.028 | 2.013 | 2.915 | 1.008 | 1.001 [0.968-1.017] |  | same |
| direct for / 0...n Nat / n=1000000 | 31.94 | 33.88 | 25.57 | 42.40 | 0.801 | 1.004 [0.997-1.017] |  | same (one measure out of band) |
| direct for [Buffer Float] / 0...n Nat / n=1000000 | 32.01 | 33.90 | 25.72 | 42.42 | 0.804 | 1.006 [0.999-1.020] |  | same (one measure out of band) |
| for_all / 0...n Nat / n=1000000 | 37.15 | 37.92 | 26.63 | 43.28 | 0.717 | 1.013 [0.996-1.056] |  | same (one measure out of band) |
| for_all [Buffer Float] / 0...n Nat / n=1000000 | 36.60 | 37.40 | 26.61 | 43.21 | 0.727 | 1.014 [1.002-1.068] |  | same (one measure out of band) |
| tail recursive / 0...n UInt64 / n=1000000 | 1.081 | 1.483 | 1.192 | 1.490 | 1.102 | 0.997 [0.871-1.009] |  | same (one measure out of band) |
| tail recursive [Buffer Float] / 0...n UInt64 / n=1000000 | 1.079 | 1.483 | 1.191 | 1.491 | 1.104 | 0.996 [0.868-1.010] |  | same (one measure out of band) |
| direct for / 0...n UInt64 / n=1000000 | 27.12 | 38.69 | 26.67 | 43.07 | 0.984 | 1.008 [0.992-1.030] |  | same |
| direct for [Buffer Float] / 0...n UInt64 / n=1000000 | 26.90 | 38.26 | 26.55 | 42.78 | 0.987 | 1.005 [0.996-1.032] |  | same |
| for_all / 0...n UInt64 / n=1000000 | 28.09 | 38.30 | 28.51 | 42.64 | 1.015 | 1.024 [0.996-1.122] |  | same |
| for_all [Buffer Float] / 0...n UInt64 / n=1000000 | 27.47 | 37.51 | 27.47 | 40.80 | 1.000 | 1.006 [0.980-1.107] |  | same |
| tail recursive / 0...h(n,n,n) Nat / n=100 | 4.339 | 6.367 | 4.099 | 5.547 | 0.945 | 0.997 [0.983-1.018] |  | same |
| tail recursive [Buffer Float] / 0...h(n,n,n) Nat / n=100 | 4.377 | 6.529 | 4.237 | 5.695 | 0.968 | 0.998 [0.986-1.006] |  | same |
| direct nested / 0...h(n,n,n) Nat / n=100 | 28.06 | 41.39 | 28.74 | 38.38 | 1.024 | 1.000 [0.993-1.014] |  | same |
| direct nested [Buffer Float] / 0...h(n,n,n) Nat / n=100 | 27.35 | 40.28 | 28.49 | 38.01 | 1.042 | 1.021 [1.011-1.030] |  | same |
| for_all / 0...h(n,n,n) Nat / n=100 | 69.18 | 93.75 | 70.17 | 93.20 | 1.014 | 1.010 [0.989-1.079] |  | same |
| for_all [Buffer Float] / 0...h(n,n,n) Nat / n=100 | 70.00 | 94.48 | 70.92 | 93.79 | 1.013 | 1.008 [0.989-1.068] |  | same |
| tail recursive / 0...h(n,n,n) UInt64 / n=100 | 0.965 | 1.480 | 0.968 | 1.628 | 1.003 | 1.009 [0.911-1.162] |  | same |
| tail recursive [Buffer Float] / 0...h(n,n,n) UInt64 / n=100 | 0.970 | 1.484 | 0.969 | 1.627 | 1.000 | 1.010 [0.909-1.164] |  | same |
| direct nested / 0...h(n,n,n) UInt64 / n=100 | 28.62 | 43.24 | 28.34 | 38.54 | 0.990 | 0.991 [0.938-1.007] |  | same |
| direct nested [Buffer Float] / 0...h(n,n,n) UInt64 / n=100 | 27.75 | 41.64 | 27.62 | 37.53 | 0.995 | 0.996 [0.944-1.010] |  | same |
| for_all / 0...h(n,n,n) UInt64 / n=100 | 72.58 | 86.77 | 81.78 | 110.8 | 1.127 | 0.994 [0.967-1.012] |  | same (one measure out of band) |
| for_all [Buffer Float] / 0...h(n,n,n) UInt64 / n=100 | 71.51 | 85.02 | 82.02 | 111.7 | 1.147 | 1.013 [1.000-1.027] |  | same (one measure out of band) |
| for_all / direct for / 0...n Nat / n=1000000 | 0.964 | 1.112 | 1.019 | 1.032 | 1.057 | 1.009 [0.999-1.038] | 1.112 → 1.032 | same |
| for_all / tail recursive / 0...n Nat / n=1000000 | 13.02 | 18.62 | 12.78 | 13.96 | 0.982 | 1.013 [0.970-1.072] | 18.62 → 13.96 | same |
| for_all [Buffer Float] / direct for [Buffer Float] / 0...n Nat / n=1000000 | 0.949 | 1.096 | 1.014 | 1.030 | 1.068 | 1.011 [0.997-1.047] | 1.096 → 1.030 | same (one measure out of band) |
| for_all [Buffer Float] / tail recursive [Buffer Float] / 0...n Nat / n=1000000 | 12.78 | 18.27 | 12.72 | 13.85 | 0.995 | 1.030 [1.001-1.050] | 18.27 → 13.85 | same |
| for_all / direct for / 0...n UInt64 / n=1000000 | 0.970 | 0.990 | 0.791 | 1.050 | 0.816 | 1.025 [0.989-1.089] | 0.990 → 1.050 | same (one measure out of band) |
| for_all / tail recursive / 0...n UInt64 / n=1000000 | 22.39 | 24.64 | 23.92 | 27.01 | 1.068 | 1.024 [0.996-1.288] | 24.64 → 27.01 | same (one measure out of band) |
| for_all [Buffer Float] / direct for [Buffer Float] / 0...n UInt64 / n=1000000 | 0.949 | 0.981 | 0.755 | 1.017 | 0.796 | 1.003 [0.979-1.073] | 0.981 → 1.017 | same (one measure out of band) |
| for_all [Buffer Float] / tail recursive [Buffer Float] / 0...n UInt64 / n=1000000 | 21.91 | 24.16 | 23.07 | 25.86 | 1.053 | 1.005 [0.980-1.275] | 24.16 → 25.86 | same |
| for_all / direct nested / 0...h(n,n,n) Nat / n=100 | 2.224 | 2.377 | 2.396 | 2.452 | 1.077 | 1.010 [0.996-1.064] | 2.377 → 2.452 | same (one measure out of band) |
| for_all / tail recursive / 0...h(n,n,n) Nat / n=100 | 13.36 | 15.37 | 16.66 | 17.04 | 1.247 | 1.021 [0.991-1.060] | 15.37 → 17.04 | same (one measure out of band) |
| for_all [Buffer Float] / direct nested [Buffer Float] / 0...h(n,n,n) Nat / n=100 | 2.289 | 2.475 | 2.436 | 2.495 | 1.064 | 0.992 [0.970-1.037] | 2.475 → 2.495 | same (one measure out of band) |
| for_all [Buffer Float] / tail recursive [Buffer Float] / 0...h(n,n,n) Nat / n=100 | 13.16 | 15.34 | 16.31 | 16.69 | 1.239 | 1.017 [0.990-1.062] | 15.34 → 16.69 | same (one measure out of band) |
| for_all / direct nested / 0...h(n,n,n) UInt64 / n=100 | 1.768 | 1.959 | 2.051 | 2.963 | 1.160 | 1.007 [0.997-1.031] | 1.959 → 2.963 | same (one measure out of band) |
| for_all / tail recursive / 0...h(n,n,n) UInt64 / n=100 | 48.41 | 53.66 | 40.45 | 81.47 | 0.836 | 0.996 [0.832-1.087] | 53.66 → 81.47 | same (one measure out of band) |
| for_all [Buffer Float] / direct nested [Buffer Float] / 0...h(n,n,n) UInt64 / n=100 | 1.784 | 2.001 | 2.109 | 3.067 | 1.182 | 1.025 [1.002-1.059] | 2.001 → 3.067 | same (one measure out of band) |
| for_all [Buffer Float] / tail recursive [Buffer Float] / 0...h(n,n,n) UInt64 / n=100 | 47.49 | 52.58 | 40.56 | 82.00 | 0.854 | 1.009 [0.859-1.117] | 52.58 → 82.00 | same (one measure out of band) |

##### floorBenchmark (ns per element; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| random: floor Float [base] | 3.591 | 5.152 | 3.702 | 5.155 | 1.031 | 0.982 [0.962-1.580] | 0.282 → 0.286 | same |
| random: floor Float [new] | 1.075 | 1.458 | 1.076 | 1.469 | 1.001 | 1.002 [0.952-1.006] | 0.282 → 0.286 | same |
| random: ceil Float [base] | 3.727 | 5.157 | 3.681 | 4.947 | 0.988 | 1.005 [0.994-1.560] | 0.288 → 0.288 | same |
| random: ceil Float [new] | 1.097 | 1.466 | 1.078 | 1.414 | 0.982 | 1.008 [0.987-1.013] | 0.288 → 0.288 | same |
| random: round Float [base] | 3.862 | 5.312 | 3.873 | 5.257 | 1.003 | 0.999 [0.998-1.019] | 0.311 → 0.319 | same |
| random: round Float [new] | 1.214 | 1.663 | 1.257 | 1.676 | 1.035 | 1.029 [1.010-1.048] | 0.311 → 0.319 | same |
| random: floor Float32 [base] | 3.158 | 4.329 | 3.153 | 4.592 | 0.998 | 1.000 [0.976-1.005] | 0.343 → 0.340 | same |
| random: floor Float32 [new] | 1.095 | 1.504 | 1.102 | 1.561 | 1.006 | 1.007 [0.960-1.025] | 0.343 → 0.340 | same |
| random: ceil Float32 [base] | 3.112 | 4.321 | 3.096 | 4.365 | 0.995 | 1.029 [0.998-1.271] | 0.347 → 0.344 | same |
| random: ceil Float32 [new] | 1.098 | 1.515 | 1.073 | 1.511 | 0.978 | 1.045 [0.994-1.195] | 0.347 → 0.344 | same |
| random: round Float32 [base] | 3.473 | 4.787 | 3.444 | 4.799 | 0.992 | 1.008 [0.993-1.020] | 0.360 → 0.358 | same |
| random: round Float32 [new] | 1.252 | 1.735 | 1.231 | 1.739 | 0.984 | 1.008 [1.003-1.014] | 0.360 → 0.358 | same |
| random: floor→Int64 Float [base] | 3.757 | 4.959 | 3.711 | 5.094 | 0.988 | 1.147 [0.961-1.580] | 0.868 → 0.869 | same (one measure out of band) |
| random: floor→Int64 Float [new] | 3.246 | 4.300 | 3.250 | 4.425 | 1.001 | 1.092 [1.001-1.669] | 0.868 → 0.869 | same (one measure out of band) |
| random: floor→Int64 Float32 [base] | 3.199 | 4.278 | 3.159 | 4.914 | 0.987 | 1.014 [0.996-1.052] | 1.068 → 1.057 | same |
| random: floor→Int64 Float32 [new] | 3.387 | 4.574 | 3.352 | 5.323 | 0.990 | 1.005 [0.993-1.046] | 1.068 → 1.057 | same |
| random: ref Float.floor direct vs ROps.floor [base] | 1.083 | 1.461 | 1.212 | 1.798 | 1.120 | 1.026 [0.946-1.210] | 1.001 → 1.001 | same (one measure out of band) |
| random: ref Float.floor direct vs ROps.floor [new] | 1.073 | 1.459 | 1.224 | 1.795 | 1.141 | 1.028 [0.929-1.212] | 1.001 → 1.001 | same (one measure out of band) |
| random: info floorInt (vs old floor, n/100) [base] | 4.017 | 5.249 | 3.735 | 6.063 | 0.930 | 1.016 [0.964-1.609] | 257.2 → 261.5 | same (one measure out of band) |
| random: info floorInt (vs old floor, n/100) [new] | 1056 | 1327 | 1003 | 1545 | 0.950 | 1.010 [0.990-1.032] | 257.2 → 261.5 | same |
| random: info cellIndex (vs old floor) [base] | 3.773 | 5.371 | 3.522 | 5.512 | 0.933 | 1.001 [0.988-1.570] | 1.842 → 1.768 | same |
| random: info cellIndex (vs old floor) [new] | 7.611 | 9.970 | 6.761 | 9.476 | 0.888 | 0.945 [0.933-0.971] | 1.842 → 1.768 | same (one measure out of band) |
| random: cand floorBitsF (base: ROps.floor) [base] | 1.376 | 1.797 | 1.082 | 1.739 | 0.786 | 1.012 [0.999-1.483] | 3.302 → 3.229 | same (one measure out of band) |
| random: cand floorBitsF (base: ROps.floor) [new] | 4.461 | 5.884 | 3.459 | 5.609 | 0.775 | 1.003 [1.001-1.486] | 3.302 → 3.229 | same (one measure out of band) |
| random: cand ceilBitsF (base: ROps.ceil) [base] | 1.372 | 1.669 | 1.080 | 1.614 | 0.787 | 1.010 [0.966-1.441] | 3.319 → 3.275 | same (one measure out of band) |
| random: cand ceilBitsF (base: ROps.ceil) [new] | 4.525 | 5.510 | 3.503 | 5.265 | 0.774 | 1.001 [0.957-1.440] | 3.319 → 3.275 | same (one measure out of band) |
| random: cand roundBitsF (base: ROps.round) [base] | 1.764 | 2.230 | 1.239 | 1.734 | 0.702 | 0.982 [0.960-1.026] | 2.504 → 2.479 | same (one measure out of band) |
| random: cand roundBitsF (base: ROps.round) [new] | 4.325 | 5.482 | 3.051 | 4.278 | 0.705 | 0.981 [0.939-1.009] | 2.504 → 2.479 | same (one measure out of band) |
| random: cand floorBitsF32 (base: ROps.floor) [base] | 1.415 | 2.027 | 1.091 | 2.044 | 0.771 | 1.004 [0.967-1.025] | 3.079 → 3.038 | same (one measure out of band) |
| random: cand floorBitsF32 (base: ROps.floor) [new] | 4.285 | 6.111 | 3.288 | 6.225 | 0.767 | 0.998 [0.986-1.004] | 3.079 → 3.038 | same (one measure out of band) |
| random: cand ceilBitsF32 (base: ROps.ceil) [base] | 1.396 | 2.255 | 1.140 | 1.573 | 0.816 | 0.998 [0.957-1.000] | 3.368 → 3.345 | same (one measure out of band) |
| random: cand ceilBitsF32 (base: ROps.ceil) [new] | 4.642 | 7.716 | 3.749 | 5.277 | 0.808 | 0.999 [0.961-1.002] | 3.368 → 3.345 | same (one measure out of band) |
| random: cand roundBitsF32 (base: ROps.round) [base] | 1.854 | 2.632 | 1.245 | 1.731 | 0.671 | 0.984 [0.948-1.058] | 2.523 → 2.514 | same (one measure out of band) |
| random: cand roundBitsF32 (base: ROps.round) [new] | 4.752 | 6.643 | 3.125 | 4.301 | 0.658 | 0.977 [0.938-1.012] | 2.523 → 2.514 | same (one measure out of band) |
| positive: floor Float [base] | 4.999 | 7.268 | 3.715 | 5.193 | 0.743 | 0.982 [0.921-1.042] | 0.281 → 0.285 | same (one measure out of band) |
| positive: floor Float [new] | 1.409 | 2.091 | 1.081 | 1.480 | 0.767 | 0.987 [0.966-1.043] | 0.281 → 0.285 | same (one measure out of band) |
| positive: ceil Float [base] | 4.824 | 5.687 | 3.694 | 6.059 | 0.766 | 0.992 [0.887-0.998] | 0.283 → 0.290 | same (one measure out of band) |
| positive: ceil Float [new] | 1.371 | 1.625 | 1.086 | 1.754 | 0.792 | 1.006 [0.897-1.039] | 0.283 → 0.290 | same (one measure out of band) |
| positive: round Float [base] | 5.026 | 6.365 | 3.878 | 5.370 | 0.772 | 1.022 [0.929-1.045] | 0.310 → 0.318 | same (one measure out of band) |
| positive: round Float [new] | 1.563 | 1.929 | 1.242 | 1.722 | 0.794 | 1.041 [0.956-1.063] | 0.310 → 0.318 | same (one measure out of band) |
| positive: floor Float32 [base] | 4.107 | 5.757 | 3.157 | 4.688 | 0.769 | 1.090 [1.039-1.128] | 0.341 → 0.341 | same (one measure out of band) |
| positive: floor Float32 [new] | 1.402 | 1.956 | 1.088 | 1.595 | 0.776 | 1.075 [1.038-1.116] | 0.341 → 0.341 | same (one measure out of band) |
| positive: ceil Float32 [base] | 4.307 | 5.406 | 3.104 | 4.295 | 0.721 | 0.986 [0.961-1.000] | 0.342 → 0.344 | same (one measure out of band) |
| positive: ceil Float32 [new] | 1.471 | 1.897 | 1.088 | 1.490 | 0.740 | 0.997 [0.965-0.999] | 0.342 → 0.344 | same (one measure out of band) |
| positive: round Float32 [base] | 4.606 | 5.379 | 3.444 | 5.503 | 0.748 | 0.996 [0.979-1.059] | 0.359 → 0.361 | same (one measure out of band) |
| positive: round Float32 [new] | 1.641 | 1.944 | 1.241 | 1.973 | 0.757 | 1.005 [0.987-1.037] | 0.359 → 0.361 | same (one measure out of band) |
| positive: floor→Int64 Float [base] | 4.719 | 6.537 | 3.710 | 5.067 | 0.786 | 1.001 [0.996-1.176] | 0.873 → 0.870 | same (one measure out of band) |
| positive: floor→Int64 Float [new] | 4.167 | 5.578 | 3.225 | 4.429 | 0.774 | 1.002 [0.983-1.181] | 0.873 → 0.870 | same (one measure out of band) |
| positive: floor→Int64 Float32 [base] | 4.070 | 5.183 | 3.839 | 5.166 | 0.943 | 1.032 [0.997-1.111] | 1.066 → 1.075 | same |
| positive: floor→Int64 Float32 [new] | 4.333 | 5.593 | 4.188 | 5.515 | 0.966 | 1.029 [0.991-1.083] | 1.066 → 1.075 | same |
| positive: ref Float.floor direct vs ROps.floor [base] | 1.407 | 2.061 | 1.382 | 1.692 | 0.982 | 1.026 [0.821-1.295] | 0.998 → 1.002 | same |
| positive: ref Float.floor direct vs ROps.floor [new] | 1.404 | 2.060 | 1.392 | 1.696 | 0.991 | 1.026 [0.815-1.307] | 0.998 → 1.002 | same |
| positive: info floorInt (vs old floor, n/100) [base] | 4.749 | 7.299 | 5.061 | 6.354 | 1.066 | 0.997 [0.969-1.039] | 210.2 → 211.8 | same (one measure out of band) |
| positive: info floorInt (vs old floor, n/100) [new] | 999.8 | 1513 | 1079 | 1326 | 1.079 | 1.025 [1.013-1.050] | 210.2 → 211.8 | same (one measure out of band) |
| positive: info cellIndex (vs old floor) [base] | 4.834 | 7.433 | 4.812 | 5.852 | 0.996 | 1.002 [0.885-1.003] | 1.062 → 0.994 | same |
| positive: info cellIndex (vs old floor) [new] | 5.132 | 7.885 | 4.776 | 5.836 | 0.931 | 0.939 [0.845-0.946] | 1.062 → 0.994 | same |
| positive: cand floorBitsF (base: ROps.floor) [base] | 1.384 | 1.894 | 1.517 | 2.021 | 1.096 | 0.972 [0.946-1.108] | 3.278 → 3.208 | same (one measure out of band) |
| positive: cand floorBitsF (base: ROps.floor) [new] | 4.535 | 6.173 | 4.805 | 6.739 | 1.059 | 0.967 [0.953-1.143] | 3.278 → 3.208 | same |
| positive: cand ceilBitsF (base: ROps.ceil) [base] | 1.375 | 1.877 | 1.153 | 1.687 | 0.838 | 1.011 [1.007-1.103] | 3.309 → 3.261 | same (one measure out of band) |
| positive: cand ceilBitsF (base: ROps.ceil) [new] | 4.530 | 6.112 | 3.699 | 5.501 | 0.816 | 1.000 [0.999-1.090] | 3.309 → 3.261 | same (one measure out of band) |
| positive: cand roundBitsF (base: ROps.round) [base] | 1.607 | 2.206 | 1.221 | 1.944 | 0.760 | 1.021 [0.983-1.062] | 2.506 → 2.460 | same (one measure out of band) |
| positive: cand roundBitsF (base: ROps.round) [new] | 4.043 | 5.756 | 3.010 | 4.727 | 0.745 | 1.002 [0.956-1.017] | 2.506 → 2.460 | same (one measure out of band) |
| positive: cand floorBitsF32 (base: ROps.floor) [base] | 1.394 | 1.662 | 1.081 | 1.902 | 0.776 | 0.998 [0.961-1.042] | 3.046 → 3.074 | same (one measure out of band) |
| positive: cand floorBitsF32 (base: ROps.floor) [new] | 4.257 | 5.065 | 3.250 | 5.837 | 0.763 | 1.007 [0.991-1.027] | 3.046 → 3.074 | same (one measure out of band) |
| positive: cand ceilBitsF32 (base: ROps.ceil) [base] | 1.389 | 2.050 | 1.124 | 1.680 | 0.809 | 0.973 [0.786-0.995] | 3.345 → 3.345 | same (one measure out of band) |
| positive: cand ceilBitsF32 (base: ROps.ceil) [new] | 4.637 | 6.879 | 3.535 | 5.603 | 0.762 | 0.994 [0.784-0.999] | 3.345 → 3.345 | same (one measure out of band) |
| positive: cand roundBitsF32 (base: ROps.round) [base] | 1.629 | 1.942 | 1.239 | 1.766 | 0.761 | 0.992 [0.772-1.144] | 2.497 → 2.498 | same (one measure out of band) |
| positive: cand roundBitsF32 (base: ROps.round) [new] | 4.054 | 4.833 | 3.074 | 4.403 | 0.758 | 0.972 [0.771-1.132] | 2.497 → 2.498 | same (one measure out of band) |

##### fmaBenchmark (ns per element; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| fma map Float (a*b+c vs fma) [base] | 1.843 | 2.324 | 1.872 | 3.083 | 1.016 | 0.995 [0.932-1.085] | 0.996 → 0.990 | same |
| fma map Float (a*b+c vs fma) [new] | 1.838 | 2.334 | 1.842 | 3.050 | 1.002 | 0.996 [0.933-1.079] | 0.996 → 0.990 | same |
| fma map Float32 (a*b+c vs fma) [base] | 6.398 | 8.764 | 6.526 | 11.63 | 1.020 | 0.990 [0.952-1.010] | 1.001 → 0.996 | same |
| fma map Float32 (a*b+c vs fma) [new] | 6.418 | 8.656 | 6.412 | 11.68 | 0.999 | 0.996 [0.967-1.001] | 1.001 → 0.996 | same |
| fma chain Float (a*b+acc vs fma) [base] | 1.071 | 1.571 | 1.056 | 2.081 | 0.986 | 1.002 [0.937-1.020] | 0.962 → 0.994 | same |
| fma chain Float (a*b+acc vs fma) [new] | 1.020 | 1.550 | 1.020 | 2.042 | 1.000 | 0.987 [0.950-1.022] | 0.962 → 0.994 | same |
| fma chain Float32 (a*b+acc vs fma) [base] | 3.550 | 5.680 | 3.714 | 7.179 | 1.046 | 1.000 [0.974-1.002] | 0.973 → 0.978 | same |
| fma chain Float32 (a*b+acc vs fma) [new] | 3.476 | 5.555 | 3.591 | 7.055 | 1.033 | 1.004 [1.002-1.013] | 0.973 → 0.978 | same |
| twoSum Float (a+b vs twoSum) [base] | 1.625 | 2.568 | 1.651 | 3.127 | 1.016 | 0.989 [0.970-1.088] | 1.739 → 1.788 | same |
| twoSum Float (a+b vs twoSum) [new] | 2.934 | 4.561 | 2.984 | 5.547 | 1.017 | 0.950 [0.909-1.070] | 1.739 → 1.788 | same |
| twoSum Float32 (a+b vs twoSum) [base] | 5.292 | 8.264 | 5.307 | 10.49 | 1.003 | 1.001 [0.997-1.079] | 1.470 → 1.468 | same |
| twoSum Float32 (a+b vs twoSum) [new] | 8.313 | 12.19 | 8.309 | 15.49 | 1.000 | 1.004 [0.987-1.078] | 1.470 → 1.468 | same |
| fastTwoSum Float (a+b vs fastTwoSum) [base] | 1.637 | 2.610 | 1.687 | 3.196 | 1.031 | 0.990 [0.984-0.995] | 1.746 → 1.744 | same |
| fastTwoSum Float (a+b vs fastTwoSum) [new] | 2.908 | 4.578 | 2.942 | 5.634 | 1.012 | 1.003 [0.966-1.048] | 1.746 → 1.744 | same |
| fastTwoSum Float32 (a+b vs fastTwoSum) [base] | 5.255 | 8.201 | 5.366 | 9.685 | 1.021 | 0.993 [0.975-0.999] | 1.505 → 1.506 | same |
| fastTwoSum Float32 (a+b vs fastTwoSum) [new] | 8.311 | 12.17 | 8.437 | 14.51 | 1.015 | 0.995 [0.970-1.010] | 1.505 → 1.506 | same |
| twoProd Float (a*b vs twoProd) [base] | 1.670 | 2.600 | 1.701 | 3.049 | 1.018 | 1.018 [0.976-1.062] | 1.762 → 1.728 | same |
| twoProd Float (a*b vs twoProd) [new] | 2.992 | 4.570 | 2.982 | 5.378 | 0.997 | 0.977 [0.930-1.057] | 1.762 → 1.728 | same |
| twoProd Float32 (a*b vs twoProd) [base] | 5.314 | 8.619 | 5.345 | 9.423 | 1.006 | 1.002 [0.990-1.004] | 1.468 → 1.455 | same |
| twoProd Float32 (a*b vs twoProd) [new] | 8.278 | 12.60 | 8.380 | 13.79 | 1.012 | 0.996 [0.983-1.007] | 1.468 → 1.455 | same |
| twoSum Float (inlined copy vs library) [base] | 2.910 | 4.895 | 2.935 | 5.225 | 1.009 | 0.905 [0.824-1.094] | 0.997 → 0.996 | same (one measure out of band) |
| twoSum Float (inlined copy vs library) [new] | 2.879 | 4.901 | 2.922 | 5.257 | 1.015 | 0.911 [0.844-1.075] | 0.997 → 0.996 | same (one measure out of band) |
| fastTwoSum Float (inlined copy vs library) [base] | 2.855 | 5.043 | 2.897 | 5.252 | 1.015 | 0.992 [0.981-1.006] | 1.012 → 1.004 | same |
| fastTwoSum Float (inlined copy vs library) [new] | 2.942 | 5.050 | 2.958 | 5.294 | 1.005 | 1.001 [1.000-1.018] | 1.012 → 1.004 | same |
| twoProd Float (inlined copy vs library) [base] | 3.002 | 5.201 | 2.942 | 5.439 | 0.980 | 1.066 [0.944-1.174] | 0.998 → 0.999 | same |
| twoProd Float (inlined copy vs library) [new] | 2.894 | 5.177 | 2.902 | 5.468 | 1.003 | 1.051 [0.912-1.155] | 0.998 → 0.999 | same |

##### doubleDoubleBenchmark (ns per element; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| add (xh+yh vs DoubleDouble.add) [base] | 1.519 | 2.290 | 1.501 | 2.178 | 0.988 | 0.875 [0.790-0.916] | 2.247 → 2.269 | same (one measure out of band) |
| add (xh+yh vs DoubleDouble.add) [new] | 3.371 | 5.199 | 3.439 | 4.903 | 1.020 | 0.880 [0.798-0.948] | 2.247 → 2.269 | same (one measure out of band) |
| mulF (xh*y vs DoubleDouble.mulF) [base] | 1.560 | 2.339 | 1.516 | 2.271 | 0.971 | 0.894 [0.806-0.937] | 1.773 → 1.788 | same (one measure out of band) |
| mulF (xh*y vs DoubleDouble.mulF) [new] | 2.745 | 4.179 | 2.700 | 4.079 | 0.983 | 0.867 [0.813-0.920] | 1.773 → 1.788 | same (one measure out of band) |
| mul (xh*yh vs DoubleDouble.mul) [base] | 1.549 | 2.404 | 1.522 | 2.237 | 0.982 | 0.906 [0.856-0.919] | 1.972 → 1.990 | same (one measure out of band) |
| mul (xh*yh vs DoubleDouble.mul) [new] | 3.082 | 4.836 | 3.090 | 4.508 | 1.003 | 0.879 [0.848-0.908] | 1.972 → 1.990 | same (one measure out of band) |
| add (inlined copy vs library) [base] | 3.402 | 5.529 | 3.390 | 4.963 | 0.996 | 0.962 [0.849-1.005] | 0.998 → 1.005 | same |
| add (inlined copy vs library) [new] | 3.412 | 5.542 | 3.387 | 4.914 | 0.993 | 0.967 [0.876-1.028] | 0.998 → 1.005 | same |
| mulF (inlined copy vs library) [base] | 2.729 | 4.224 | 2.639 | 3.765 | 0.967 | 1.117 [1.038-1.213] | 0.997 → 1.010 | same (one measure out of band) |
| mulF (inlined copy vs library) [new] | 2.704 | 4.218 | 2.643 | 3.768 | 0.977 | 1.110 [1.043-1.175] | 0.997 → 1.010 | same (one measure out of band) |
| mul (inlined copy vs library) [base] | 3.094 | 4.698 | 3.134 | 4.384 | 1.013 | 1.126 [1.084-1.172] | 1.002 → 0.997 | same (one measure out of band) |
| mul (inlined copy vs library) [new] | 3.147 | 4.682 | 3.094 | 4.434 | 0.983 | 1.131 [1.092-1.216] | 1.002 → 0.997 | same (one measure out of band) |
| add chain (acc+xh vs acc.add x) [base] | 0.940 | 1.521 | 0.940 | 1.435 | 1.000 | 1.114 [1.065-1.157] | 5.229 → 5.230 | same (one measure out of band) |
| add chain (acc+xh vs acc.add x) [new] | 4.916 | 7.976 | 4.917 | 7.415 | 1.000 | 1.104 [1.053-1.159] | 5.229 → 5.230 | same (one measure out of band) |
| mulF chain (acc*c vs acc.mulF c) [base] | 0.945 | 1.438 | 0.938 | 1.344 | 0.993 | 1.150 [1.122-1.267] | 3.857 → 3.868 | same (one measure out of band) |
| mulF chain (acc*c vs acc.mulF c) [new] | 3.630 | 5.428 | 3.630 | 5.127 | 1.000 | 1.135 [1.117-1.260] | 3.857 → 3.868 | same (one measure out of band) |
| mul chain (acc*ch vs acc.mul c) [base] | 0.900 | 1.362 | 0.939 | 1.304 | 1.043 | 1.092 [1.076-1.159] | 5.266 → 5.236 | same (one measure out of band) |
| mul chain (acc*ch vs acc.mul c) [new] | 4.913 | 7.034 | 4.913 | 6.666 | 1.000 | 1.079 [1.064-1.123] | 5.266 → 5.236 | same (one measure out of band) |
| add chain (inlined copy vs library) [base] | 4.916 | 6.750 | 4.918 | 6.586 | 1.000 | 1.011 [1.000-1.039] | 1.000 → 1.000 | same |
| add chain (inlined copy vs library) [new] | 4.916 | 6.748 | 4.917 | 6.584 | 1.000 | 1.002 [1.000-1.039] | 1.000 → 1.000 | same |
| mulF chain (inlined copy vs library) [base] | 3.630 | 4.802 | 3.630 | 4.981 | 1.000 | 1.030 [1.025-1.037] | 1.000 → 1.000 | same |
| mulF chain (inlined copy vs library) [new] | 3.629 | 4.802 | 3.630 | 4.982 | 1.000 | 1.030 [1.017-1.037] | 1.000 → 1.000 | same |
| mul chain (inlined copy vs library) [base] | 4.913 | 6.433 | 4.912 | 7.214 | 1.000 | 1.072 [1.069-1.081] | 0.999 → 1.000 | same (one measure out of band) |
| mul chain (inlined copy vs library) [new] | 4.914 | 6.446 | 4.913 | 7.177 | 1.000 | 1.075 [1.071-1.078] | 0.999 → 1.000 | same (one measure out of band) |

##### complex64GemvBenchmark (ns per call; solo rounds 10, concurrent pairs 10)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| GEMV 1x1 / first | 18.80 | 19.20 | 18.70 | 19.25 | 0.995 | 1.015 [0.991-1.110] | 4.319 → 4.426 | same |
| GEMV 1x1 / native | 80.60 | 82.75 | 84.20 | 85.70 | 1.045 | 1.033 [0.956-1.063] | 4.319 → 4.426 | same |
| GEMV 10x10 / first | 193.3 | 200.2 | 195.9 | 202.1 | 1.013 | 1.017 [0.985-1.032] | 0.783 → 0.782 | same |
| GEMV 10x10 / native | 154.5 | 156.8 | 155.4 | 157.1 | 1.006 | 1.019 [0.995-1.033] | 0.783 → 0.782 | same |
| GEMV 32x32 / first | 1371 | 1408 | 1377 | 1414 | 1.004 | 1.002 [0.987-1.047] | 0.482 → 0.472 | same |
| GEMV 32x32 / native | 642.1 | 682.9 | 655.0 | 669.8 | 1.020 | 0.973 [0.969-1.002] | 0.482 → 0.472 | same |
| GEMV 256x256 / first | 62183 | 62702 | 62085 | 63053 | 0.998 | 1.009 [0.992-1.035] | 0.505 → 0.493 | same |
| GEMV 256x256 / native | 30675 | 31746 | 30547 | 30977 | 0.996 | 0.999 [0.990-1.011] | 0.505 → 0.493 | same |
| GEMM 10x10 / first | 1905 | 1982 | 1925 | 1996 | 1.010 | 1.009 [0.958-1.027] | 0.458 → 0.464 | same |
| GEMM 10x10 / native | 893.1 | 908.1 | 903.7 | 916.5 | 1.012 | 1.012 [1.008-1.017] | 0.458 → 0.464 | same |
| GEMM 32x32 / first | 44762 | 45364 | 44300 | 45739 | 0.990 | 1.002 [0.968-1.024] | 0.410 → 0.408 | same |
| GEMM 32x32 / native | 17710 | 18630 | 18308 | 18638 | 1.034 | 1.000 [0.984-1.024] | 0.410 → 0.408 | same |
| GEMM 256x256 / first | 16713000 | 17232500 | 16953000 | 17209500 | 1.014 | 0.999 [0.970-1.121] | 0.456 → 0.455 | same |
| GEMM 256x256 / native | 7651000 | 7854500 | 7651000 | 7837500 | 1.000 | 1.004 [0.995-1.012] | 0.456 → 0.455 | same |
| scal n = 16 / first | 15.80 | 17.50 | 16.70 | 17.70 | 1.057 | 1.020 [0.881-1.083] | 0.822 → 0.806 | same |
| scal n = 16 / native | 13.90 | 14.30 | 13.90 | 14.20 | 1.000 | 0.984 [0.947-1.054] | 0.822 → 0.806 | same |
| axpy n = 16 / first | 19.30 | 19.70 | 19.50 | 19.70 | 1.010 | 1.015 [0.980-1.085] | 0.697 → 0.695 | same |
| axpy n = 16 / native | 13.00 | 13.75 | 13.40 | 13.75 | 1.031 | 0.990 [0.897-1.103] | 0.697 → 0.695 | same |
| inner n = 16 / first | 85.40 | 87.80 | 82.20 | 84.20 | 0.963 | 0.953 [0.932-1.002] | 0.152 → 0.158 | same |
| inner n = 16 / native | 12.80 | 13.25 | 12.90 | 13.20 | 1.008 | 1.014 [0.835-1.180] | 0.152 → 0.158 | same |
| scal n = 1024 / first | 740.2 | 752.0 | 746.6 | 754.9 | 1.009 | 1.001 [0.959-1.078] | 0.588 → 0.576 | same |
| scal n = 1024 / native | 437.0 | 440.5 | 427.4 | 437.6 | 0.978 | 0.999 [0.993-1.018] | 0.588 → 0.576 | same |
| axpy n = 1024 / first | 880.0 | 894.2 | 881.7 | 892.4 | 1.002 | 1.006 [0.983-1.092] | 0.542 → 0.547 | same |
| axpy n = 1024 / native | 450.6 | 484.3 | 463.7 | 488.4 | 1.029 | 0.999 [0.946-1.190] | 0.542 → 0.547 | same |
| inner n = 1024 / first | 848.1 | 873.6 | 851.5 | 871.6 | 1.004 | 0.999 [0.981-1.011] | 0.303 → 0.304 | same |
| inner n = 1024 / native | 254.7 | 263.9 | 256.6 | 264.2 | 1.007 | 1.000 [0.983-1.161] | 0.303 → 0.304 | same |
| scal n = 65536 / first | 47257 | 47773 | 47177 | 48254 | 0.998 | 1.002 [0.969-1.074] | 0.634 → 0.618 | same |
| scal n = 65536 / native | 29028 | 30324 | 28969 | 30337 | 0.998 | 1.009 [0.962-1.074] | 0.634 → 0.618 | same |
| axpy n = 65536 / first | 60271 | 61110 | 60248 | 60919 | 1.000 | 1.007 [0.988-1.130] | 0.822 → 0.822 | same |
| axpy n = 65536 / native | 49415 | 50268 | 49823 | 50019 | 1.008 | 1.007 [0.991-1.078] | 0.822 → 0.822 | same |
| inner n = 65536 / first | 50578 | 51472 | 51101 | 51316 | 1.010 | 0.995 [0.979-1.001] | 0.612 → 0.611 | same |
| inner n = 65536 / native | 30228 | 31497 | 31161 | 31438 | 1.031 | 1.004 [0.923-1.021] | 0.612 → 0.611 | same |

##### bucketBenchmark (ns per unit; solo rounds 14, concurrent pairs 14)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| bucket? (whole) / key | 32.35 | 34.57 | 29.67 | 31.04 | 0.917 | 1.041 [0.912-1.122] |  | same (one measure out of band) |
| bucketCounts / key | 1.395 | 1.408 | 1.298 | 1.314 | 0.930 | 0.943 [0.886-0.986] |  | same |
| bucketOffsets+bucketCursors / bucket | 2.585 | 2.600 | 2.587 | 2.603 | 1.001 | 1.003 [0.985-1.024] |  | same |
| bucketMaps / key | 4.284 | 4.336 | 4.303 | 4.362 | 1.005 | 1.004 [0.961-1.061] |  | same |
| Bucketed.mkLinear? / key | 26.70 | 28.61 | 25.40 | 28.38 | 0.951 | 0.986 [0.913-1.137] |  | same |
| LookupMap.mk? / entry | 1.720 | 1.741 | 1.505 | 1.520 | 0.875 | 0.884 [0.831-0.942] |  | faster |
| Tensor.gather / element | 4.493 | 4.630 | 4.478 | 4.642 | 0.997 | 0.986 [0.937-1.030] |  | same |
| Ragged.mk? / offset | 23.68 | 24.55 | 3.542 | 3.558 | 0.150 | 0.155 [0.144-0.170] |  | faster |
| Ragged pass (finish - start) / segment | 3.748 | 3.879 | 3.545 | 3.571 | 0.946 | 0.948 [0.870-1.056] |  | same |
| reference: FloatArray sum / element | 0.890 | 0.896 | 0.891 | 0.896 | 1.000 | 1.032 [0.997-1.094] |  | same |

##### tensorOpsBenchmark (µs; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| Float  Tensor.ofFn / @4096 | 10.18 | 13.82 | 10.17 | 15.29 | 1.000 | 0.996 [0.994-1.011] |  | same |
| Float  sum x[i] / @4096 | 4.427 | 6.080 | 4.534 | 9.561 | 1.024 | 1.021 [1.021-1.026] |  | same |
| Float  set x[i] := v / @4096 | 4.741 | 7.500 | 5.089 | 7.027 | 1.073 | 1.005 [0.996-1.020] |  | same (one measure out of band) |
| Float  x + y / @4096 | 1.945 | 3.383 | 1.989 | 2.938 | 1.023 | 1.001 [0.999-1.009] |  | same |
| Float  a • x / @4096 | 1.468 | 2.301 | 1.474 | 2.222 | 1.004 | 1.004 [1.001-1.012] |  | same |
| Float  Axpy.axpy a x y / @4096 | 1.985 | 3.032 | 1.968 | 2.986 | 0.991 | 1.010 [0.996-1.031] |  | same |
| Float  inner Float x y / @4096 | 1.843 | 2.894 | 1.894 | 2.929 | 1.028 | 1.000 [0.993-1.001] |  | same |
| Float32 sum x[i] / @4096 | 4.551 | 7.636 | 4.588 | 7.441 | 1.008 | 0.994 [0.969-0.998] |  | same |
| Float32 set x[i] := v / @4096 | 4.888 | 7.694 | 4.952 | 7.867 | 1.013 | 1.018 [1.018-1.023] |  | same |
| Complex64 sum x[i] / @4096 | 4.334 | 8.705 | 4.647 | 6.927 | 1.072 | 1.017 [1.016-1.028] |  | same (one measure out of band) |
| Complex64 set x[i] := v / @4096 | 5.048 | 8.004 | 5.321 | 7.638 | 1.054 | 1.011 [0.992-1.015] |  | same |
| Complex64 x + y / @4096 | 3.698 | 5.584 | 4.043 | 5.683 | 1.093 | 0.991 [0.978-1.010] |  | same (one measure out of band) |
| Complex64 c • x / @4096 | 2.692 | 4.475 | 3.541 | 4.559 | 1.315 | 1.008 [1.003-1.017] |  | same (one measure out of band) |
| Float  Tensor.ofFn / @1000000 | 2724 | 5000 | 2862 | 3943 | 1.051 | 0.940 [0.867-1.075] |  | same |
| Float  sum x[i] / @1000000 | 1300 | 2137 | 1320 | 2092 | 1.015 | 0.873 [0.845-0.906] |  | same (one measure out of band) |
| Float  set x[i] := v / @1000000 | 1352 | 2147 | 1334 | 1948 | 0.986 | 0.842 [0.732-0.864] |  | same (one measure out of band) |
| Float  x + y / @1000000 | 558.5 | 993.1 | 558.0 | 834.7 | 0.999 | 0.811 [0.659-0.860] |  | same (one measure out of band) |
| Float  a • x / @1000000 | 450.9 | 786.6 | 451.6 | 660.5 | 1.002 | 0.810 [0.754-0.853] |  | same (one measure out of band) |
| Float  Axpy.axpy a x y / @1000000 | 585.6 | 1066 | 592.4 | 846.0 | 1.011 | 0.794 [0.740-0.814] |  | same (one measure out of band) |
| Float  inner Float x y / @1000000 | 564.8 | 1045 | 570.9 | 809.4 | 1.011 | 0.792 [0.729-0.834] |  | same (one measure out of band) |
| Float32 sum x[i] / @1000000 | 1339 | 2616 | 1349 | 1901 | 1.008 | 0.776 [0.699-0.834] |  | same (one measure out of band) |
| Float32 set x[i] := v / @1000000 | 1302 | 2415 | 1309 | 1826 | 1.006 | 0.778 [0.758-0.840] |  | same (one measure out of band) |
| Complex64 sum x[i] / @1000000 | 1198 | 2129 | 1195 | 1698 | 0.998 | 0.796 [0.670-0.847] |  | same (one measure out of band) |
| Complex64 set x[i] := v / @1000000 | 1350 | 2512 | 1346 | 1923 | 0.997 | 0.779 [0.592-0.833] |  | same (one measure out of band) |
| Complex64 x + y / @1000000 | 1516 | 2357 | 1493 | 1955 | 0.985 | 0.792 [0.637-0.930] |  | same (one measure out of band) |
| Complex64 c • x / @1000000 | 900.0 | 1673 | 974.8 | 1340 | 1.083 | 0.725 [0.618-0.839] |  | same (one measure out of band) |
| Float  matVecMul / @256 | 31.38 | 57.08 | 32.07 | 44.37 | 1.022 | 0.759 [0.605-0.897] |  | same (one measure out of band) |
| Float  matMul / @128 | 1293 | 2358 | 1363 | 1872 | 1.054 | 0.743 [0.602-0.927] |  | same (one measure out of band) |

##### copySliceBenchmark (ns per call; solo rounds 14, concurrent pairs 14)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| contiguous 1D / N=8 | 6.620 | 6.620 | 3.410 | 3.420 | 0.515 | 0.510 [0.502-0.519] | 1.820 → 0.940 | faster |
| contiguous 2D / N=8 | 19.91 | 20.38 | 19.85 | 20.32 | 0.997 | 1.021 [0.918-1.090] | 5.155 → 5.190 | same |
| strided (src stride 2) / N=8 | 4.680 | 4.795 | 4.680 | 4.805 | 1.000 | 0.996 [0.944-1.096] | 1.240 → 1.240 | same |
| contiguous 1D, dst 261 / N=8 | 6.620 | 6.910 | 3.650 | 3.660 | 0.551 | 0.514 [0.490-0.522] | 1.820 → 0.940 | faster |
| contiguous 2D, dst 261 / N=8 | 19.95 | 20.47 | 19.72 | 20.19 | 0.988 | 0.996 [0.930-1.164] | 5.130 → 5.105 | same |
| contiguous 1D / N=64 | 8.540 | 8.740 | 6.000 | 6.200 | 0.703 | 0.695 [0.613-0.814] | 1.320 → 0.935 | faster |
| contiguous 2D / N=64 | 21.65 | 22.76 | 21.68 | 22.51 | 1.001 | 1.013 [0.947-1.159] | 3.440 → 3.460 | same |
| strided (src stride 2) / N=64 | 21.95 | 26.02 | 22.33 | 28.31 | 1.017 | 1.125 [0.782-1.444] | 4.010 → 4.180 | same (one measure out of band) |
| contiguous 1D, dst 261 / N=64 | 8.620 | 8.830 | 5.870 | 6.170 | 0.681 | 0.716 [0.651-0.878] | 1.325 → 0.940 | faster |
| contiguous 2D, dst 261 / N=64 | 21.70 | 22.91 | 21.61 | 22.45 | 0.996 | 1.028 [0.926-1.144] | 3.380 → 3.350 | same |
| contiguous 1D / N=1024 | 56.40 | 58.74 | 54.49 | 56.88 | 0.966 | 0.969 [0.878-1.084] | 1.030 → 0.990 | same |
| contiguous 2D / N=1024 | 68.00 | 68.37 | 62.58 | 63.48 | 0.920 | 0.920 [0.798-1.026] | 1.250 → 1.140 | faster |
| strided (src stride 2) / N=1024 | 267.4 | 276.0 | 267.8 | 276.9 | 1.001 | 1.002 [0.892-1.109] | 4.995 → 4.895 | same |
| contiguous 1D, dst 261 / N=1024 | 56.80 | 58.06 | 54.50 | 56.79 | 0.960 | 0.981 [0.822-1.093] | 1.060 → 1.020 | same |
| contiguous 2D, dst 261 / N=1024 | 65.96 | 66.25 | 62.48 | 63.39 | 0.947 | 0.946 [0.808-1.097] | 1.235 → 1.170 | same |
| contiguous 1D / N=65536 | 8413 | 8863 | 8384 | 8952 | 0.997 | 0.992 [0.850-1.033] | 1.000 → 1.000 | same |
| contiguous 2D / N=65536 | 8402 | 8876 | 8373 | 8966 | 0.997 | 0.998 [0.820-1.136] | 1.000 → 1.000 | same |
| strided (src stride 2) / N=65536 | 21671 | 23225 | 21676 | 23493 | 1.000 | 0.993 [0.828-1.037] | 2.585 → 2.600 | same |
| contiguous 1D, dst 261 / N=65536 | 8110 | 8659 | 8468 | 8657 | 1.044 | 0.999 [0.816-1.096] | 1.000 → 1.000 | same |
| contiguous 2D, dst 261 / N=65536 | 8314 | 8681 | 8416 | 8679 | 1.012 | 0.999 [0.809-1.086] | 1.000 → 1.000 | same |
| contiguous 1D / N=1000000 | 532669 | 533091 | 531783 | 532924 | 0.998 | 0.963 [0.813-1.066] | 1.000 → 1.000 | same |
| contiguous 2D / N=1000000 | 532022 | 533510 | 532385 | 533020 | 1.001 | 1.004 [0.888-1.106] | 1.000 → 1.000 | same |
| strided (src stride 2) / N=1000000 | 402904 | 467462 | 395594 | 440946 | 0.982 | 0.989 [0.922-1.137] | 1.650 → 1.645 | same |
| contiguous 1D, dst 261 / N=1000000 | 262384 | 271687 | 262484 | 270010 | 1.000 | 1.060 [0.679-1.315] | 1.010 → 1.000 | same |
| contiguous 2D, dst 261 / N=1000000 | 262689 | 276304 | 262462 | 269549 | 0.999 | 1.254 [0.700-1.842] | 1.010 → 1.005 | same (one measure out of band) |

##### bufferBenchmark (ms per run; solo rounds 14, concurrent pairs 14)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| sum    Buffer    n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 0.972 | 0.959 [0.915-1.085] |  | same |
| sum    FloatArray n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 0.999 | 1.005 [0.978-1.032] |  | same |
| axpy   Buffer    n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 1.006 | 1.022 [0.990-1.047] |  | same |
| axpy   FloatArray n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 1.044 | 0.989 [0.974-1.042] |  | same |
| sum    Buffer    n=10000000 | 5.238 | 5.327 | 5.281 | 5.337 | 1.008 | 0.999 [0.974-1.037] |  | same |
| sum    FloatArray n=10000000 | 5.207 | 5.252 | 5.222 | 5.294 | 1.003 | 1.094 [0.993-1.111] |  | same (one measure out of band) |
| axpy   Buffer    n=10000000 | 7.897 | 8.146 | 8.031 | 8.221 | 1.017 | 1.050 [1.005-1.086] |  | same |
| axpy   FloatArray n=10000000 | 7.944 | 8.337 | 8.026 | 8.312 | 1.010 | 0.935 [0.919-0.958] |  | same |
| axpyC  Buffer    n=2048 | 0.001 | 0.001 | 0.001 | 0.001 | 1.011 | 1.030 [1.006-1.090] |  | same |
| axpyC  FloatArray n=2048 | 0.002 | 0.002 | 0.002 | 0.002 | 0.995 | 1.010 [0.959-1.061] |  | same |
| axpyC  Buffer    n=5000000 | 7.668 | 7.806 | 7.743 | 7.870 | 1.010 | 1.075 [1.020-1.103] |  | same (one measure out of band) |
| axpyC  FloatArray n=5000000 | 7.550 | 7.884 | 7.553 | 7.901 | 1.000 | 0.941 [0.871-1.011] |  | same |
| replicate (uninit)   n=4096 | 0.001 | 0.001 | 0.001 | 0.001 | 1.038 | 1.004 [0.973-1.105] |  | same |
| replicate (zeroed)   n=4096 | 0.001 | 0.001 | 0.001 | 0.001 | 1.003 | 0.943 [0.891-0.974] |  | same |
| ofFn  (copy of src)  n=4096 | 0.003 | 0.003 | 0.003 | 0.003 | 1.024 | 1.001 [0.960-1.031] |  | same |
| ofUFn (copy of src)  n=4096 | 0.003 | 0.003 | 0.003 | 0.003 | 0.993 | 0.987 [0.965-1.007] |  | same |
| push  (copy of src)  n=4096 | 0.009 | 0.009 | 0.009 | 0.009 | 1.000 | 0.997 [0.970-1.006] |  | same |
| zipWith (allocating) n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 0.997 | 0.980 [0.956-1.025] |  | same |
| axpy   zipWithInPlace n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 1.006 | 0.994 [0.978-1.005] |  | same |
| axpy   uget/uset      n=4096 | 0.002 | 0.002 | 0.002 | 0.002 | 1.006 | 1.000 [0.981-1.027] |  | same |
| replicate (uninit)   n=10000000 | 4.571 | 4.826 | 4.648 | 4.775 | 1.017 | 1.103 [1.002-1.182] |  | same (one measure out of band) |
| replicate (zeroed)   n=10000000 | 8.413 | 8.729 | 8.009 | 8.284 | 0.952 | 0.951 [0.910-0.981] |  | same |
| ofFn  (copy of src)  n=10000000 | 8.420 | 8.620 | 8.561 | 8.755 | 1.017 | 1.041 [1.005-1.083] |  | same |
| ofUFn (copy of src)  n=10000000 | 7.886 | 8.053 | 7.908 | 8.043 | 1.003 | 0.966 [0.928-1.018] |  | same |
| push  (copy of src)  n=10000000 | 47.68 | 49.86 | 47.69 | 48.10 | 1.000 | 1.000 [0.986-1.011] |  | same |
| zipWith (allocating) n=10000000 | 9.042 | 9.434 | 9.110 | 9.302 | 1.008 | 1.011 [0.984-1.066] |  | same |
| axpy   zipWithInPlace n=10000000 | 12.20 | 12.64 | 12.28 | 12.58 | 1.007 | 1.009 [0.947-1.031] |  | same |
| axpy   uget/uset      n=10000000 | 11.93 | 12.49 | 12.04 | 12.25 | 1.009 | 1.010 [0.985-1.024] |  | same |

##### floatArrayTensorBenchmark (ms per run; solo rounds 4, concurrent pairs 4)

| row | before best | before median | after best | after median | best ratio | pair ratio median [min-max] | same-run ratio before → after | verdict |
|---|---|---|---|---|---|---|---|---|
| matmul direct nested loops | 24.18 | 29.98 | 20.22 | 22.84 | 0.836 | 0.989 [0.976-1.008] |  | same (one measure out of band) |
| matmul direct nested loops [Buffer Float] | 25.76 | 31.54 | 21.93 | 24.53 | 0.851 | 1.047 [1.018-1.057] |  | same (one measure out of band) |
| matmul HTuple range | 27.12 | 33.17 | 21.19 | 23.87 | 0.781 | 0.992 [0.986-1.007] |  | same (one measure out of band) |
| matmul HTuple range [Buffer Float] | 28.04 | 33.20 | 21.22 | 24.11 | 0.757 | 0.984 [0.982-0.986] |  | same (one measure out of band) |
| dense inner3 direct nested loops | 0.864 | 0.955 | 0.660 | 0.717 | 0.764 | 0.985 [0.972-0.994] |  | same (one measure out of band) |
| dense inner3 direct nested loops [Buffer Float] | 0.885 | 0.962 | 0.680 | 0.752 | 0.768 | 0.995 [0.987-0.997] |  | same (one measure out of band) |
| dense inner3 direct UInt64 uget loops | 0.124 | 0.135 | 0.097 | 0.106 | 0.781 | 1.017 [0.993-1.073] |  | same (one measure out of band) |
| dense inner3 direct UInt64 uget loops [Buffer Float] | 0.124 | 0.134 | 0.098 | 0.106 | 0.786 | 1.006 [0.994-1.048] |  | same (one measure out of band) |
| dense inner3 HTuple range | 1.911 | 2.010 | 1.586 | 1.730 | 0.830 | 1.026 [0.872-1.035] |  | same (one measure out of band) |
| dense inner3 HTuple range [Buffer Float] | 1.964 | 2.043 | 1.656 | 1.923 | 0.843 | 1.036 [0.899-1.055] |  | same (one measure out of band) |
| dense inner3 HTuple enum range | 2.148 | 2.200 | 1.912 | 2.138 | 0.891 | 1.015 [0.884-1.019] |  | same (one measure out of band) |
| dense inner3 HTuple enum range [Buffer Float] | 2.002 | 2.219 | 1.897 | 2.292 | 0.948 | 1.003 [0.840-1.036] |  | same |
| dense inner3 HTuple UInt64 uget range | 1.204 | 1.371 | 1.228 | 1.392 | 1.019 | 1.013 [0.985-1.058] |  | same |
| dense inner3 HTuple UInt64 uget range [Buffer Float] | 1.173 | 1.354 | 1.209 | 1.368 | 1.030 | 1.018 [0.948-1.029] |  | same |
| dense inner3 HTuple UInt64 foldRange uget | 0.114 | 0.133 | 0.110 | 0.132 | 0.965 | 1.001 [0.951-1.010] |  | same |
| dense inner3 HTuple UInt64 foldRange uget [Buffer Float] | 0.113 | 0.131 | 0.110 | 0.132 | 0.974 | 1.004 [1.000-1.020] |  | same |
| dense inner3 HTuple UInt64 for_all uget | 10.95 | 12.80 | 11.92 | 12.64 | 1.089 | 0.986 [0.892-0.997] |  | same (one measure out of band) |
| dense inner3 HTuple UInt64 for_all uget [Buffer Float] | 10.81 | 13.71 | 11.15 | 13.49 | 1.031 | 1.008 [0.895-1.012] |  | same |
| dense inner3 HTuple UInt64 foldStepRange uget | 1.142 | 1.598 | 1.164 | 1.444 | 1.020 | 1.009 [0.984-1.018] |  | same |
| dense inner3 HTuple UInt64 foldStepRange uget [Buffer Float] | 1.147 | 1.656 | 1.153 | 1.475 | 1.005 | 1.007 [1.004-1.025] |  | same |
| dense inner3 HTuple UInt64 shape direct uget | 0.113 | 0.163 | 0.111 | 0.139 | 0.984 | 1.004 [1.001-1.036] |  | same |
| dense inner3 HTuple UInt64 shape direct uget [Buffer Float] | 0.113 | 0.162 | 0.111 | 0.140 | 0.978 | 1.001 [0.955-1.044] |  | same |

## C4: removed and renamed names (old → new), all phases

The reference for downstream users (SciLeanFMM, SciLeanFEM, SciLean, SciLeanAMR, SciLeanPPL,
LeanSpecialFunctions, NumLeanOpenCL). It merges the six per-phase tables (`### Phase 1: removed and
moved names` … `### Phase 6: …`, which stay as history) and `### Phase 7: removed and moved names`.
Rows are in phase order. The column *old* is the name before the sweep; a name that was renamed in one
phase and again later has one row, old → final (the *new* cell names the intermediate step). "Deleted" says what replaces the name. Names written without a namespace are in `NumLean`.
The *phase* column is the phase (Phases 1–3 have no step column in their tables) and, where the
per-phase table has one, the step.

| old | new | phase |
|---|---|---|
| `NumLean.Mathlib.{Calculus, Calculus.TDeriv, FiberedAddTorsor{,.Basic,.Discrete,.MProd,.Prod,.Topology}, IsContinuousLinearMap}` (`HasTDerivAt`, `tderiv`, `FiberedAddTorsor`, `IsContinuousLinearMap`, `fun x =>L[R]`) | deleted | 1 |
| `NumLean.Misc.{CuTe, CuTe.Visualize, VerifiedTensor}` (`NumLean.Cute.*`, `CuteVis.*`) | deleted | 1 |
| `NumLean.Meta.ForAll.RcoNat` (`rcoNatEntries(From)`, `mem_rcoNatEntries(From)`, `forAllInRcoNat*Loop`, `instForAllIn'RcoNat*`, `instLawfulForAllIn'RcoNat*`), `ForAllSimple` | deleted (`RcoNative` is the Nat loop backend) | 1 |
| `NumLean.Data.HTuple.RangeNotation` (`hr[…]`, `RangeParts`, HTuple meta helpers) | deleted; `hrange_axis` syntax category moved to `Data/Tensor/SliceNotation.lean` | 1 |
| `NumLean.Data.HTuple.RangeIteratorSpec` (`HTuple.Range.LawfulForInProfile`, `Std.Do.Spec.forIn'_rco_htuple`) | deleted | 1 |
| `HTuple.Range.toList`, `toList_leaf`, `toList_unit`, `toList_prod`, `length_toList`, `mem_of_mem_toList` | deleted (tests use `HTuple.Range.card`) | 1 |
| `NumLean.Data.Vector.TensorType.CopySlice` (all commented out) | deleted; `Data/Vector.lean` imports `TensorType.CopyGather` | 1 |
| `NumLean.Data.Tensor.{FinIndex, Ops}` (`Tensor.FinIndex`) | deleted (`Interfaces/RealModel.lean` no longer needs `Ops`) | 1 |
| `Layout.Compact.injective`, `Layout.row`, `Layout.col`, `shapeTreeOfTerm`, `shapeTreeOfExpr?`, `shapeTreeOfExpr`, `Tensor.extComp`, `Tensor.size_eq_card`, `Tensor.get_ofVector`, `Ragged.segment_access`, `LookupMap.table_size_eq` | deleted (`table_size_eq` → `attribute [simp] LookupMap.table_size`; `getElem_ofVector` is proved directly) | 1 |
| `size_data_of_shape_eq` (`NDArray.lean`) | deleted, proof inlined into `NDArray.toTensor?` | 1 |
| `rewriteByConv`, namespace `SciLean` of `Meta/RewriteBy.lean` | deleted / `NumLean` | 1 |
| `Visualize.str`, `Visualize.obj`, `Visualizer.toRpc`, `Visualizer.javascriptFor`, `Visualize.HighRankLayoutVis`, `generateHierarchyGraph`, `generateHierarchyGraphJson` | deleted (`Visualizer.toRpc` inlined into `Visualizable.toRpc`) | 1 |
| `edgeKindJson`, `nameJson`, `nameArrayJson`, `classNodeJson`, `classEdgeJson`, `instanceEdgeJson`, `hierarchyGraphJson`, `Visualize.javascriptMeta` | deleted (`Lean.toJson`, `Visualize.javascript`); hierarchy graph structures moved to `Meta/HierarchyGraph/Types.lean`, `Visualize.javascript` to `Meta/Visualize/JavaScript.lean`; `hierarchyGraphJsonCmd` → `printHierarchyGraphCmd` | 1 |
| `hhihi` and the `RealModel.lean` examples; bridge round-trip and defeq examples of `Interfaces/Algebra/*/Lawful.lean`, `Interfaces/Algebra/Module.lean` (was `Interfaces/Module/Lawful.lean`), `ToReal.lean`, `Data/Prod/Algebra/{Group,Ring}.lean`; scalar and `HTuple` examples | deleted / moved to `Tests/RealModel.lean`, `Tests/BridgeRoundTrip.lean`, `Tests/ComplexModel.lean`, `Tests/IntegerTensors.lean`, `Tests/TensorNormedInstances.lean`, `Tests/Complex32Tensor.lean`, `Tests/Complex64TensorAlgebraEval.lean`, `Tests/FastLiterals.lean`, `Tests/VectorSpaceDiamonds.lean` | 1 |
| `NumLean.Data.Scalars.{IEEE,Float64,Float32}.Bits` (`Float.toBits_injective`, `Float32.toBits_injective`, `Float.Model.ofBits_toBits`, `Float32.Model.ofBits_toBits`) | deleted (Batteries: `Float.toBits_inj`, `Float32.toBits_inj`, `Float.ofBits_toBits`, `Float32.ofBits_toBits`); `toNat_one_append` → `IEEE/Pack.lean` | 1 |
| `NumLean.Data.Scalars.UInt8{,.Algebra,.Basic,.HasFlatRepr}`, `Float32.Basic` | deleted; the `UInt8` instances are in `Data/Scalars/Integers.lean`; new `Data/Scalars/Real/HasFlatRepr.lean` | 1 |
| `NumLean.Interfaces.Module.Basic` | deleted (docstring now in `Interfaces/Algebra/Module.lean`) | 1 |
| `NumLean.Interfaces.Module`, `NumLean.Interfaces.Module.Lawful` | `NumLean.Interfaces.Algebra.Module` (module path only; `LawfulModuleOps`, `instLawfulModuleOpsOfModule`, `Bridge.instModuleOfOps` unchanged) | review round 1 (`r1`) |
| `export` and `Field` import of `Interfaces/Algebra/RNorm.lean` | deleted (`NormedGroup/Basic.lean` imports `Interfaces.Algebra`) | 1 |
| `getElem_copySliceSelf {m}` binder; unused-variable binders of `Vector/TensorType.lean` and `Vector/TensorAlgebra/Core.lean` | removed / renamed `_h…` | 1 |
| decLL/decLE fields (commented out), `registerTraceClass `getElem_notation` | deleted | 1 |
| `LawfulGroupOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}`, `LawfulFieldOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}` | `LawfulDivInvMonoidOps.{div_eq_mul_inv, zpow_zero, zpow_succ, zpow_neg}` (new class, parent of both) | 2 |
| `TensorScatterAddOps.toVector_tensorScatterAdd` | `LawfulTensorScatterAddOps.toVector_tensorScatterAdd` (`@[simp]` field) | 2 |
| `ArrayType.get_eq_getElem` | `ArrayType.get_eq` | 2 |
| `FinRangeView.toFin_fromFin_apply`, `FinRangeView.fromFin_toFin_apply`, `FinRangeView.entries_eq_finRange` | the fields `FinRangeView.toFin_fromFin`, `fromFin_toFin` (`@[simp]`), `FinRangeView.entries_eq` | 2 |
| `LawfulFold.entries` | `NumLean.entries` | 2 |
| `Size`, `IndexType.toSize` (`toSize := ⟨⟩`), `DefaultIndexOfRank` | deleted | 2 |
| `LawfulRealModel`, `instLawfulRealModelReal` | `LawfulRealModelOps`, `instLawfulRealModelOpsReal` | 2 |
| `[LawfulModuleOps K X]` binder of `HasFlatRepr.LawfulAddMonoidOps`, `HasFlatRepr.LawfulAddGroupOps` and their scalar instances | removed | 2 |
| `ratToFloat`, `ratToFloat32` | `Float64.ofRat`, `Float32.ofRat` (P2 gave `Float.ofRat`, P4 s2 moved it into `NumLean.Float64`) | 2 |
| own `OfNat UInt8`, `NatCast UInt8` instances | core `UInt8.instOfNat`; `attribute [instance] UInt8.natCast` | 2 |
| hand-written `Axpy K K` instances at `Float`, `Float32`, `Complex64`, `Complex32`, `ℝ`, `ℂ`, `LawfulAxpy ℝ ℝ`/`ℂ ℂ` | `Axpy.ofSMulAdd K K`, `Axpy.lawfulAxpy_ofSMulAdd` | 2 |
| `LawfulNormedAddMonoidOps`, `NormedMonoidOps`, `LawfulNormedMonoidOps`, `NormedGroupOps`, `LawfulNormedGroupOps` | deleted | 2 |
| `instLawfulNormedAddMonoidOpsOfNormedAddCommGroup`, `instNormedMonoidOpsOfNormedCommGroup`, `instLawfulNormedMonoidOpsOfNormedCommGroup`, `instNormedGroupOpsOfNormedCommGroup`, `instLawfulNormedGroupOpsOfNormedCommGroup`, `Bridge.metricSpaceOfRNorm'`, `Bridge.rnorm_div_eq_rnorm_inv_mul`, `Bridge.instNormedCommGroupOfOps` | deleted | 2 |
| `LawfulNormedAddGroupOps E [NormedAddGroupOps R E]` | `LawfulNormedAddGroupOps E [RNorm E R] [AddGroupOps E]` (binder shorthand `[NormedAddGroupOps R E]` still works) | 2 |
| `Bridge.metricSpaceOfRNorm` (four norm-law hypotheses), `Bridge.rnorm_sub_eq_rnorm_neg_add` (`rnorm_neg` hypothesis) | the same names, taking `[LawfulNormedAddGroupOps E]` | 2 |
| `NormedRingOps R K`, `NormedFieldOps R K`, their `attribute [instance 200]` lines and priority-50 blanket instances | deleted; binders `[RNorm K R] [RingOps K]` / `[RNorm K R] [FieldOps K]` | 2 |
| `instNormedRingOpsOfNormedCommRing`, `instNormedFieldOpsOfNormedField` | deleted (`RNorm K ℝ` from `instNormedAddGroupOpsOfNormedAddCommGroup`) | 2 |
| `LawfulNormedRingOps K [NormedRingOps R K]`, `LawfulNormedFieldOps K [NormedFieldOps R K]` (each with its own copy of the four norm laws) | `LawfulNormedRingOps K [RNorm K R] [RingOps K]` (extends `LawfulNormedAddGroupOps K, LawfulRingOps K`, only `rnorm_mul_le`), `LawfulNormedFieldOps K [RNorm K R] [FieldOps K]` (only `rnorm_mul`) | 2 |
| `NormedAlgebraOps`, `NormedAlgebraOps.algebraMap`, `NormedAlgebraOps.toSMul`, `LawfulNormedAlgebraOps` | `AlgebraOps`, `AlgebraOps.algebraMap`, `AlgebraOps.toSMul`, `LawfulAlgebraOps` (extends `LawfulModuleOps`; the six module fields are in `LawfulModuleOps` only) | 2 |
| `instNormedAlgebraOpsOfNormedAlgebra`, `instLawfulNormedAlgebraOpsOfNormedAlgebra` | `instAlgebraOpsOfNormedAlgebra`, `instLawfulAlgebraOpsOfNormedAlgebra` | 2 |
| `RCOps.toNormedFieldOps`, `RCOps.toNormedAlgebraOps` (parents `NormedFieldOps R K`, `NormedAlgebraOps R K`) | `RCOps.toFieldOps`, `RCOps.toRNorm`, `RCOps.toAlgebraOps` | 2 |
| `RCOps.machinePrec`, `LawfulRCOps.machinePrec_nonneg` | `ROps.machinePrec` (no complex row); `machinePrec_nonneg` deleted (`LawfulROps.toReal_machinePrec`) | 2 |
| `norm_eq_toReal_rnorm_of_rclike` | `norm_eq_toReal_rnorm` | 2 |
| `inferRCLike`, the `RCOps ℝ K` builder `rclikeOfRCOps` | one `rclikeOfRCOps (K) {R} [ROps R] … [LawfulAlgebraOps R K]`; new `LawfulROps.ofRealHom`, `instLawfulAlgebraOpsOfLawfulROps` | 2 |
| `instNormedMonoidOpsProd`, `instNormedGroupOpsProd`, `instLawfulNormedAddMonoidOpsProd`, `instNormedRingOpsProd`, `NumLean.Data.Prod.Algebra.NormedField` (`instNormedFieldOpsProd`) | deleted | 2 |
| `instLawfulNormedAddGroupOpsProd [NormedAddGroupOps R A] …`, `instLawfulNormedRingOpsProd [NormedRingOps R A] …` (own norm-law proofs) | the same names over `[RNorm A R] [AddGroupOps A]` / `[RNorm A R] [RingOps A]`; the ring one proves only `rnorm_mul_le` | 2 |
| `toReal_rnorm_prod_sq` (`Data/Prod/Algebra/Inner.lean`), `toReal_rnorm_prod_eq_norm₂` (`Mathlib/AdjointSpace/Basic.lean`) | deleted (`LawfulRNormInner.rnorm_eq_norm₂`) | 2 |
| private `star_zero'`, `star_sum'`, `reK_sum`, inline `hmap` of `toReal_inner` (`Data/Tensor/Algebra/Lawful.lean`) | `LawfulRCOps.star_zero`, `LawfulRCOps.starAddMonoidHom`, `LawfulRCOps.reAddMonoidHom`, `map_sum`, `LawfulROps.toRealHom` | 2 |
| tests `tensor_toReal_rnorm_sq_{real,real',complex,complex'}`, the `instNormedCommGroupOfOps` round trips, the `RCOps.machinePrec` complex rows | deleted | 2 |
| `NumLean.Meta.ForAll.RcoNativeStep`, `rcoNativeEntriesFrom`, `rcoNativeEntries`, `LawfulRcoNativeStep`, `mem_rcoNativeEntries`, `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`, `instRcoNativeStep{Nat,Int,UInt64,USize}` (copies in `Meta/ForAll/RcoNative.lean`) | deleted; the `NumLean.*` versions of `Interfaces/Fold/RcoNative.lean` are the only ones. The Meta `LawfulRcoNativeStep` fields (`card`, `entryEquiv`, `entries_eq_finRange`) are gone | 3 |
| `forAllInRcoNativeLoop`, `forAllInRcoNativeLoop_eq_foldl` | deleted; `foldRcoNativeLoop`, `foldRcoNativeLoop_eq_foldl` (`Interfaces/Fold/RcoNative.lean`) | 3 |
| `rcoNativeEntriesFrom_{nat,int,uint64}_{ge,nodup,mem}`, `rcoNativeEntries_{nat,int,uint64}_{nodup,mem}` (private), `instLawfulRcoNativeStep{Nat,Int,UInt64}` | `rcoNativeEntriesFrom_ge`, `rcoNativeEntriesFrom_nodup`, `rcoNativeEntriesFrom_mem`, `instLawfulRcoNativeStep` (generic over `Std.IsLinearOrder`, `Std.LawfulOrderLT`; `USize` is lawful now) | 3 |
| `rcoNativeEntries_zero_nat_map_val`, `Fold.finViewZeroNat`, `Fold.fold_zeroNat_eq_fin_foldl` | deleted (`rcoNativeEntries_nat_map_val`, `finViewNat 0 n`, `fold_nat_eq_fin_foldl 0 n`) | 3 |
| `RcoNativeStep` fields | new fields `lt_next`, `next_le_of_lt` | 3 |
| `NumLean.Meta.ForAll.ForAllIn'`, `LawfulForAllIn'` | `NumLean.ForAllIn'`, `NumLean.LawfulForAllIn'` (`Interfaces/Fold/ForAllIn.lean`) | 3 |
| `NumLean.Meta.ForAll.ForAllIn` (unprimed) and its instance | deleted (no user) | 3 |
| `NumLean.Meta.ForAll.forAllInRcoNativeMProd{2..6}Loop`, `instForAllIn'RcoNative{,MProd2..6}`, `instLawfulForAllIn'RcoNative{,MProd2..6}` | same names in `NumLean` (`Interfaces/Fold/ForAllIn.lean`; the loops, instances and `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop` are generated by `rco_native_mprod_loop n`) | 3 |
| `forAllInRcoNativeMProd{2..6}Loop_eq_foldl` | `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop` (+ `foldRcoNativeLoop_eq_foldl`) | 3 |
| `NumLean.Meta.ForAll.ForAllInProfile`, `LawfulForAllInProfile` and their instances | `NumLean.ForAllInProfile`, `NumLean.LawfulForAllInProfile` (`Data/HTuple/ForAllIn.lean`) | 3 |
| `NumLean/Meta/ForAll/{Basic,RcoNative,HTuple}.lean` | `Interfaces/Fold/ForAllIn.lean`, `Data/HTuple/ForAllIn.lean` (only `Meta/ForAll/Notation.lean` is left in `Meta/ForAll/`) | 3 |
| `for_all_fast` target `NumLean.Meta.ForAll.ForAllIn'.forAllIn'` | `NumLean.ForAllIn'.forAllIn'` | 3 |
| `inferForAllControlInfo`, `inferForAllFastControlInfo` (builtin handlers), `inferForAllControlInfoNested`, `inferForAllFastControlInfoNested`, `expandDoForAll`/`expandDoForAllFast` bodies, `elabDoForAll`/`elabDoForAllFast` bodies | `expandForAllPattern`, `forAllControlInfo`, `elabDoForAllCore`; the `meta` handlers `inferForAllControlInfo`, `inferForAllFastControlInfo`, `elabDoForAll`, `elabDoForAllFast`, `expandDoForAll`, `expandDoForAllFast` are wrappers; the two `builtin_doElem_control_info` registrations are gone | 3 |
| `NumLean/Data/Vector/RangeIterator.lean`: `Vector.Range.{cons,head_cons,tail_cons,Valid,instMembershipRcoVector}`, `forInLeafStep` copy, `ForInRank`, `instForIn'RcoVector`, `forInRange`, `card`, `linearIndex`, `Enum`, `Enum.Valid`, `instMembershipEnum`, `instForIn'Enum`, `forInEnum`, `instHasEnumRcoVector` | deleted (kept: `FoldProfile`, `HTuple.Range.foldRange`, owner decision) | 3 |
| `List.foldl_eq_of_perm_of_nodup_pairwise_commutes` | `List.foldl_eq_of_perm_of_pairwise_commutes_distinct` (no `_hnodup` argument; P3 put it in `NumLean.Fold.List`, P6 s19 moved it to `Mathlib/Data/List/Fold.lean`) | 3 |
| `Fold.List.Perm.of_nodup_of_forall_mem_iff`, `List.subtype_ext_of_map_val_eq`, private `map_finRange_add_eq_range'`, `NumLean.List.foldl_append_singleton`, `foldl_append_singleton_nil`, `flatten_map_singleton` | deleted (`List.perm_ext_iff_of_nodup`, `List.map_injective_iff.2 Subtype.val_injective`, `List.range'_eq_map_range` + `List.map_coe_finRange_eq_range`) | 3 |
| private `Fold.List.foldl_add_eq_add_sum` (×2), private `Fold.List.foldl_mul_eq_mul_prod`, `Fold.foldl_guarded_eq_filterMap`, private `RangeMonoEmbedding.foldl_guarded_eq_filterMap`, hand-written `FinRangeView.sum_entries_eq_fin_sum`, `fold_eq_fin_sum` | `List.foldl_mul_eq_mul_prod`, `List.foldl_add_eq_add_sum` (`@[to_additive]`), `List.foldl_guarded_eq_filterMap` in the new `Mathlib/Data/List/Fold.lean`; `FinRangeView.sum_entries_eq_fin_sum`, `fold_eq_fin_sum` generated by `@[to_additive]` under the same names | 3 |
| `FinRangeView` fields `fromFin`, `mem_fromFin`, `toFin`, `toFin_fromFin`, `fromFin_toFin`, `entries_eq` (with `fromFin`) | fields `size`, `equiv`, `entries_eq`; `fromFin`, `toFin`, `mem_fromFin`, `toFin_fromFin`, `fromFin_toFin` are derived; `FinRangeView.rangeIsoFin` deleted (= `view.equiv`) | 3 |
| `Fold.fold_ext` proof (about 100 lines) | same statement, proved from `fold_getElem_setElem_ext`; new `instance LawfulSetElem cont (Fin n)` (`Interfaces/SetElem.lean`) | 3 |
| `RangeEquiv`, `RangeIso`, `RangeEmbedding`, `RangeMonoEmbedding` binders `[Fold] [LawfulFold]` | only `[FoldEntries]` (`ofSubtypeEquivAll`, `fold_eq_of_pairwise_commutes`, `RangeIso.fold_eq`, `fold_eq_guarded` keep `[Fold] [LawfulFold]`) | 3 |
| `fold_htuple_outer_inner_eq_prod`, `fold_rco_outer_inner_eq_prod`, `tensorScatterAdd_eq_orderedFold`, `tensorScatterContributionSum_eq_finsetSum` | deleted | 3 |
| private `Fold.mem_prodEntries`, `prodEntries_nodup` (`LawfulFold` binders) | public `Fold.mem_prodEntries`, `Fold.prodEntries_nodup` (hypotheses on the factors' entries) | 3 |
| the inlined pairing and entries script of `htupleProdRangeIso` | `HTuple.Range.prodEquiv`, `HTuple.Range.entries_prod_eq_map_prodEntries`; `htupleProdRangeIso` is `HTuple.Range.prodRangeIso` (P3 named them `htupleProdEquiv`, `foldHTupleEntries_prod`; P6 s22 renamed them) | 3 |
| `[DecidableLT α]` binder of the declarations in `Data/HTuple/Fold.lean`, `[LawfulFold]` binder of `fold_htuple_prod_eq_outer_inner` and `fold_rco_prod_eq_outer_inner` | removed (unused) | 3 |
| `LexOrder`/`ColexOrder`/`ElementwiseOrder` `linearOrderOf`/`ltOf`/`leOf` bodies (×3) | `linearOrderOfVal`, `ltOfVal`, `leOfVal` and one-liners; the 13 × 12 scalar instances by `wrapper_linear_orders`, `wrapper_orders` | 3 |
| `NumLean.List.lexLT`, `lexLE`, `colexLT`, `colexLE`, `elementwiseLT`, `elementwiseLE` | deleted (unused) | 3 |
| the four tuple-index macro bodies in `Interfaces/SetElem.lean` | one `private meta def tupleIndexTerm` | 3 |
| `Float.ofRat`, `Float.exactFloor`, `Float.exactCeil`, `Float.exactRound`, `Float.floorInt`, `Float.two63`, `Float.exactFma`, `Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`, `Float.ofScientific_error_le`, `Float.isFinite_pi`, `Float.pi_error_le` | the same names in `NumLean.Float64` | 4 s2 |
| `Float.cellIndex`, `Float32.cellIndex` | deleted: `ROps.cellIndex` is `IEEEBinary.cellIndex` of the format primitives | 4 s2, s6 |
| instances `instROpsFloat`, `instIEEEBinaryFloat`, `instLawfulRoundingROpsFloat`, `instAxpyFloat`, `instFieldOpsFloat`, `instLawfulRoundingTensorRingOpsBufferFloat`, `instRCOpsFloatComplex64`, `instSMulFloatComplex64` (scalar), `instLawfulRoundingComplexTensorRingOpsBufferComplex64Float` | the same with `Float64` (`instROpsFloat64`, …) | 4 s2 |
| `LawfulRoundingROps.zero_add_exact`, `neg_exact`, `abs_exact`, `max_exact`, `min_exact`, `floor_exact`, `ceil_exact`, `round_exact`, `sub_floor_exact`, `floorInt_exact`, `cellIndex_exact` (fields and theorems) | `toReal_zero_add`, `toReal_neg`, `toReal_abs`, `toReal_max`, `toReal_min`, `toReal_floor`, `toReal_ceil`, `toReal_round`, `toReal_sub_floor`, `floorInt_eq`, `cellIndex_eq` | 4 s4 |
| `IEEEBinary.*_exact` theorems (same list) | `IEEEBinary.toReal_*`, except `IEEEBinary.floorInt_exact` → `IEEEBinary.floorInt_eq_floor_toReal` | 4 s4 |
| `Rounding.IsRoundingModel.zero_add_exact` (field) | `toReal_zero_add` | 4 s4 |
| `cellIndex_eq_clamp_floor` (`Rounding/LinearInterp.lean`) | `LawfulRoundingROps.cellIndex_eq_clamp_floor` (`Interfaces/Rounding/ROps.lean`) | 4 s6 |
| private `Float64.ofNat_small`, `Float32.ofNat_small` (`*/Rounding.lean`) | deleted: `IEEEBinary.ofScientific_error_le_of_table` | 4 s7 |
| private `Float.Model.UnpackedFloat.sub_spec` | deleted: `UnpackedFloat.sub_eq_add_neg` and the `add` lemmas | 4 s8 |
| private `mul_finite_err`, `div_finite_err` (`IEEE/OfScientific.lean`) | deleted: `UnpackedFloat.toReal_mul_finite_error_le`, `toReal_div_finite_error_le` | 4 s9 |
| `UnpackedFloat.mul_finite_isCanonical`, `toReal_mul_finite_error_le`, `div_finite_isCanonical`, `toReal_div_finite_error_le` in `IEEE/OfScientific.lean` | same names, in `IEEE/Ops.lean` | 4 s9 |
| `UnpackedFloat.isFinite_round`, `unpack_pack_finite_of_lt` (`IEEE/OfScientific.lean`) | same names, in `IEEE/Ops.lean` and `IEEE/Pack.lean` | 4 s9 |
| `one_le_precision`, `two_le_precision`, `unitRoundoff_eq_zpow` (`IEEE/ErrorFree.lean`), `abs_toReal_le_maxFinite`, `maxFinite_nonneg` (`IEEE/Exact.lean`) | same names, in `IEEE/Binary.lean` | 4 s10 |
| `DoubleDouble.ofF`, `toReal_ofF`, `isNormalized_ofF` | `DoubleDouble.ofFloat`, `toReal_ofFloat`, `isNormalized_ofFloat` | 4 s11 |
| `ratToUnpackedFloat` | `Float.Model.UnpackedFloat.ofRat` | 4 s12 |
| `ofBits64`, `ofBits32` | `bitsValue64`, `bitsValue32` | 4 s12 |
| `toReal_float_ofBits`, `toReal_float32_ofBits` | `Float64.toReal_ofBits`, `Float32.toReal_ofBits` | 4 s12 |
| `Complex64.signBit`, `Complex64.copySign`, `Complex32.signBit`, `Complex32.copySign` | `Float64.signBit`, `Float64.copySign`, `Float32.signBit`, `Float32.copySign` | 4 s13 |
| `npowRecComplex64`, `zpowRecComplex64`, Complex32's `NumLean.npowRec`, `NumLean.zpowRec` | deleted: Mathlib's `npowBinRec`, `zpowRec` (repeated squaring) | 4 s13 |
| `toComplex_complex`, `ofComplex_complex` | `RCOps.toComplex_eq_self`, `RCOps.ofComplex_eq_self` | 4 s14 |
| `RNorm.ofNorm` in `Real/Algebra.lean` | same name, in `Interfaces/Algebra/RNorm/Lawful.lean` | 4 s14 |
| `Complex64.pushIndex`, `Complex64.pushStrides` | `HTuple.pushTo`, `HTuple.pushAllTo`, `Tensor.Layout.pushTo` | 4 s15 |
| modules `Data/ArrayType/Impl/TensorType`, `Data/ArrayType/Impl/TensorAlgebra`, `Data/Scalars/Complex64/Impl/TensorAlgebra` | `Data/ArrayType/StridedTensorType`, `Data/ArrayType/StridedTensorAlgebra`, `Data/Scalars/Complex64/NativeTensorAlgebra` | 4 s15 |
| `Tensor.instSMulFloatComplex64`, `Tensor.instAxpyFloatComplex64`, `Tensor.instInnerFloatComplex64` | `Tensor.instSMulRealComplex64`, `Tensor.instAxpyRealComplex64`, `Tensor.instInnerRealComplex64` | 4 s16 |
| `Tensor.instSMulFloat32Complex32Tensor`, `instAxpyFloat32Complex32Tensor`, `instInnerFloat32Complex32Tensor` | generic `Tensor.instSMulReal`, `Tensor.instAxpyReal`, `Tensor.instInnerReal` | 4 s16 |
| `Tensor.realScal`, `Tensor.realAxpy` (Complex64, native) | `Complex64.realScal`, `Complex64.realAxpy`; the `Tensor.` names are now the generic defs | 4 s16 |
| `Tensor.realDot` | `Complex64.realInner` (native) / `Tensor.realInner` (generic) | 4 s16 |
| `Tensor.realScal32`, `realAxpy32`, `realDot32` | `Tensor.realScal`, `realAxpy`, `realInner` | 4 s16 |
| `Tensor.realDot32Loop`, `Tensor.realDot32Impl` | deleted: `Tensor.realInnerLoop`, `Tensor.realInnerImpl` | 4 s16 |
| `Tensor.realScalNative`, `realAxpyNative`, `realDotNative` | `Complex64.realScalNative`, `realAxpyNative`, `realInnerNative` | 4 s16 |
| `Tensor.ofBytesUnchecked`, `Tensor.elemCount` | `Complex64.ofBytesUnchecked`, `Complex64.elemCount` | 4 s16 |
| `Tensor.size_data_complex64`, `Tensor.size_data_complex32` | deleted: `x.size_data` | 4 s16 |
| module `Data/Scalars/Complex32/RealAction` | deleted: `Data/Tensor/Algebra/RealAction` (generic) | 4 s16 |
| private `congrArgTwo` (`ByteRepr/Scalars.lean`) | deleted: core's `congr`/`congrArg` (`congrArg₂` is Batteries') | 4 s17 |
| `Complex64.read`, `write`, `uread`, `uwrite`, `readImpl`, `writeImpl`, `ureadImpl`, `uwriteImpl` and the `Complex32` ones | deleted: `ByteRepr.ofEquiv` of the product instance | 4 s17 |
| `readUInt16_congr`, `readUInt32_congr`, `readUInt64_congr`, `readFloat32_congr`, `readFloat_congr` | deleted (no users; the `_congr_offset` lemmas stay) | 4 s18 |
| `blockComponent_lt` (`Data/Vector/TensorType/CopyGather.lean`), `ArrayType.block_index_lt` | `Nat.mul_add_lt_mul_of_lt_of_lt_right` (`Mathlib/Data/Nat/Block.lean`) | 5 s2 |
| `Buffer.mul_add_le_mul`, `Buffer.mul_add_le_of_lt_div`, `Buffer.mul_add_le_or`, `Buffer.add_mul_le_of_le_div` | `Nat.mul_add_le_mul_of_lt`, `Nat.mul_add_le_of_lt_div`, `Nat.mul_add_le_or_mul_add_le_of_ne`, `Nat.add_mul_le_of_le_div` | 5 s2 |
| `ArrayType.div_lt_of_lt_mul'`, `ArrayType.mod_lt_of_lt_mul'` | `Nat.div_lt_of_lt_mul_comm`, `Nat.mod_lt_of_lt_mul` | 5 s2 |
| `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt` (two copies each, `Interfaces/Fold/RcoNative.lean`), `Buffer.toNat_add_one_of_lt`, `Buffer.toNat_add_of_lt_size` | `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`, `USize.toNat_add_of_lt_size` (root namespace, `Mathlib/Data/UInt.lean`) | 5 s3 |
| `Tensor.nat_all_eq_true_iff_forall_fin` | `Nat.all_eq_true_iff_forall_fin` (`Mathlib/Data/Nat/All.lean`) | 5 s4 |
| `Tensor.decidableForallFin` | deleted (unused; core's `Nat.decidableForallFin` is the same instance) | 5 s4 |
| `Buffer.heq_of_size_eq`, `Buffer.heq_of_size_eq_of_prop` | `heq_of_forall_lt_eq`, `heq_of_forall_pred_eq` (`Mathlib/Logic/HEq.lean`) | 5 s5 |
| `Buffer.read_eq_of_offset_eq` | `ByteRepr.read_eq_of_offset_eq` | 5 s5 |
| `Buffer.congr_usizeFn`, `Buffer.congr_usizeFn₂`, private `read_congr_rel` | deleted: `by congr 1; exact …`, `hab.2` | 5 s5 |
| `readLE_congr` | deleted (`readLE_congr_offset` and the class law `ByteRepr.read_congr` remain) | 5 s5 |
| `Tensor.offsetNat`, `Tensor.offsetNat_eq` | `Buffer.getNat!`, `Buffer.getNat!_eq` (and `(b.get! i).toNat` at 294 sites) | 5 s6 |
| `LookupMap` fields `table_size`, `table_bound`; `LookupMap.Valid` (a `def`) | field `valid : LookupMap.Valid m n table`; `Valid` a `structure … : Prop` with fields `size_eq`, `getNat!_lt`; `LookupMap.table_size` is a `@[simp]` theorem | 5 s7 |
| `Ragged.start_le_end`, `Ragged.end_le_values` | `Ragged.start_le_finish`, `Ragged.finish_le_nValues` | 5 s8 |
| `Ragged.start_add_length_le_values` | deleted: `Ragged.start_add_segmentLength_le`; new `Ragged.segmentLength`, `Ragged.start_add_segmentLength` | 5 s8 |
| `Tensor.OffsetsValid` (a `def`) | `structure … : Prop`, fields `size_pos`, `getNat!_zero`, `getNat!_le_getNat!`, `getNat!_le`; `Ragged.offset_zero` is stated with `getNat!` | 5 s8 |
| `Bucketed.Certificate`, `Bucketed.LinearCertificate` (16-fold `∧`) | `structure … : Prop`, fields in `### s9` | 5 s9 |
| `Certificate.key_bound`, `permutation_bound`, `inverse_bound`, `sortedness`, `stability`, `offsets_end`, `offsets_bound`, `offsets_nondecreasing` (and the projections `keys_size`, …, `offset_span_iff`) | the fields `key_lt`, `permutation_lt`, `inverse_lt`, `sorted`, `stable`, `offsets_last`, `offsets_le`, `offsets_mono` (same names for the others) | 5 s9 |
| `Bucketed.certificate` (field), `Bucketed.inverse_permutation`, `permutation_inverse`, `sortedness`, `stability`, `offset_span_iff`, `offsets_valid` | field `Bucketed.valid`; the others deleted (`bucketed.valid.<field>`) | 5 s9 |
| `LinearCertificateChecked`, `linearCertificateChecked_iff` | deleted: `decideLinearCertificate` decides `LinearCertificate` | 5 s9 |
| `Tensor.gather_access`, `Bucketed.gather_access` | `Tensor.getElem_gather`, `Bucketed.getElem_gather` | 5 s10 |
| `Bucketed.offsets_valid_for_ragged` | `Bucketed.offsetsValid` | 5 s10 |
| `Tensor.writeBlock`, `writeBlockImpl`, `writeBlockLoop`, `size_writeBlock`, `get_writeBlock_of_not_mem`, `get_writeBlock_of_mem` | deleted: `ArrayType.copyRange x.data 0 ks off (nI * nX) _ _` and its laws; new `Bytes.copyRangeBlocks` (`ByteRepr/Native.lean`), `Buffer.copyRangeBytes_eq` | 5 s11 |
| `Tensor.atLayout_id_fromFin` | `Tensor.atLayout_id` (indexed by `FinHTuple.leafEquiv n`); new `FinHTuple.sum_fromFin` | 5 s12 |
| `Tensor.size` | deleted: `ArrayType.size t.data`; `Tensor.shape : Shape r`, `Tensor.rank : Rank` get return types | 5 s12 |
| `Matrix.EntrywiseOrder.instLattice`, `Matrix.abs_apply` (`Data/Tensor/Algebra/ToRn.lean`) | same names, `Mathlib/LinearAlgebra/Matrix/EntrywiseOrder.lean` | 5 s13 |
| `Tensor.lt_size_data`, `data_ext`, `equivFun`, `flatEquiv` (+ simp lemmas), `lt_size_data_of` (`ToRn.lean`, `Lawful.lean`) | same names, `Data/Tensor/Basic.lean`; `flatEquiv_zero` to `Algebra/Ops.lean` | 5 s13 |
| `Tensor.flatEquiv_apply` (`@[simp]`, storage element) | `Tensor.flatEquiv_apply_get` | 5 s14 |
| `Tensor.flatEquiv_apply'` (`flatEquiv x k = x.flat[k]`) | `Tensor.flatEquiv_apply` | 5 s14 |
| `Tensor.getElem_eq_getElem_flat_scalar` (`Algebra/Equiv.lean`) | `Tensor.getElem_eq_getElem_flat` (`Data/Tensor/Basic.lean`) | 5 s14 |
| `get_data_eq_getElem_flat` (`Algebra/Lawful.lean`) | same name, `Data/Tensor/Basic.lean` | 5 s14 |
| `Tensor.getElem_eq_arrayType_get`, `getElem_ofFlat_scalar`, `Tensor.getComp`, `norm_getElem_sq_eq_sum_getComp` | deleted (`get_data_eq_getElem_flat`, `getElem_eq_getElem_flat` + `flat_ofFlat`); `getComp_getElem_eq_get` stays | 5 s14 |
| modules `Data/Tensor/Algebra/AdjointSpace`, `Data/Tensor/Algebra/LawfulRNorm` | `Data/Tensor/Algebra/Lawful` (`instLawfulRNorm`, `instLawfulRNormInner`) | 5 s15 |
| `norm_eq_sqrt_re_dot`, `norm_eq_sqrt_dot`, `inner_eq_dot`, `toReal_rnorm_eq_norm₂`, `norm_toRn_eq_sqrt` | deleted (`norm_toRn_sq`; `(norm₂_eq_norm v).symm`; `LawfulRNormInner.rnorm_eq_norm₂`) | 5 s15 |
| `Tensor.toReal_rnorm_eq_sqrt_sum`, `toReal_re_inner_self`, `rnorm_eq_norm`, `dot_def` | same names, `private` | 5 s15 |
| `Tensor.inner_add_left'`, `inner_smul_left'`, `norm_smul'` | `Tensor.dot_add_left`, `dot_smul_left`, `norm_smul_eq` | 5 s15 |
| `sum_fromFin`, `card_index` (private, `MatrixRounding.lean`) | `IndexType.sum_fromFin`, `IndexType.card_eq` (public, `Interfaces/IndexType.lean`) | 5 s17 |
| `Tensor.getElem_flat_of_layout_eq`, `getElem_flat_cast`, `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_matVecMul_eq_tensorGemv`, `getElem_matMul_eq_tensorGemm` (public, `Algebra/Equiv.lean`) | same names, `private` in `Algebra/MatrixRounding.lean` | 5 s17 |
| `where` auxiliaries `axpy_error_le`, `ger_error_le` (`Data/ArrayType/ComplexTensorRounding.lean`) | `LawfulRoundingRCOps.norm_add_mul_error_le`, `norm_add_mul_mul_error_le` (`Interfaces/Rounding/RCOpsNorm.lean`) | 5 s18 |
| `Tensor.foldl_max_spec` | deleted: `Rounding.foldl_max_spec` (stated with `let m`), private `Tensor.maxEntry_spec` | 5 s19 |
| `ArrayType.getElem_tensor{Scal,Mul,Axpy,AxpySelf,Ger,Gemv,Gemm}_eval` | `ArrayType.atLayout_tensor{Scal,Mul,Axpy,AxpySelf,Ger,Gemv,Gemm}` | 5 s20 |
| `ArrayType.tensorSum_eq`, `ArrayType.tensorDot_eq` | `ArrayType.tensorSum_eq_vector_tensorSum`, `ArrayType.tensorDot_eq_vector_tensorDot` | 5 s20 |
| `ArrayType.gerColsStrided` | deleted: `ArrayType.axpyStrided` | 5 s21 |
| `map.offset.toScalar.toUSize` (24 sites) | `Tensor.Layout.offsetUSize` | 5 s21 |
| `flatTensorType?`, `canonicalShapeTreeOfIndexType?`, `shapeOfIndexType?` (meta, `Notation.lean`, `SliceNotation.lean`) | `tensorType?`, `indexShape?` + `ShapeTree.ofIndexShape` (`Data/Tensor/NotationMeta.lean`) | 5 s22 |
| `View.extractMap` | `View.flatLayout` (`@[inline]`); new `InjectiveView.injective_flatLayout` | 5 s23 |
| `NDArray.tensorShapeSize` (`ArrayType` namespace) | deleted: `TensorIndexTypeOfRank.card_eq_numel` (P5 s23 named it `size_eq_shape_size`; P6 s22 renamed it) | 5 s23 |
| `add_inj_view_inj_view`, `add_inj_view_tensor`, `sub_inj_view_inj_view`, `sub_inj_view_tensor` | `InjectiveView.add_toView`, `add_tensor_toView`, `sub_toView`, `sub_tensor_toView` | 5 s24 |
| instance names `instVMulProd__N` of the `View` products | renumbered (grouped by operation); nothing refers to them | 5 s24 |
| `FinHTuple.sum_map_entries_ofEntry` (`Interfaces/TensorIndexType.lean`, sum over `Fin ns.numel`) | `FinHTuple.sum_map_entries_ofEntry` in `FinHTuple/Fold.lean`, sum over `FinHTuple ns`; new `FinHTuple.sum_entries_zeroRange` | 6 s2 |
| `FinHTuple.sum_zeroRange_eq_fin`, `FinHTuple.sum_map_entries_zeroRange` | same names, `private` | 6 s2 |
| `List.map_flatMap'`, `List.map_append'`, `List.range_flatMap_rowMajor_outer`, `List.range_flatMap_rowMajor`, `List.map_range_rowMajor_block` (private, `FinHTuple/Fold.lean`) | deleted (core `List.map_flatMap`, `List.map_append`; the rest unused) | 6 s2 |
| `Vector.tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `getElem_tensorGemv'`, `getElem_tensorGemm'` (`Fin shape.numel` twins) | deleted; `Vector.tensorSum_eq_sum`, `tensorDot_eq_sum`, `getElem_tensorGemv`, `getElem_tensorGemm`, `getElem_tensorGer` sum over `FinHTuple`, no bound proofs | 6 s3 |
| `TensorRingOps.tensorSum_eq_sum'`, `tensorDot_eq_sum'`, `get_tensorGemv'`, `get_tensorGemm'`, `tensorSum_id`, `tensorDot_id`, private `tensor_getElem_congr` | deleted; `tensorSum_eq_sum`, `tensorDot_eq_sum`, `get_tensorGemv`, `get_tensorGemm`, `get_tensorGer` restated over `FinHTuple`; `tensorDot_id_eq_sum` stays | 6 s4 |
| `get_tensorGer_rowMajor`, `get_tensorGemv_rowMajor`, `get_tensorGemm_rowMajor` with `(by get_elem_tactic)` in the statement | same names, stated over `FinHTuple` arguments and `toFin` | 6 s4 |
| `Tensor.Layout.mem_rangeNat_id`, `Tensor.Layout.rangeNatInv_id` | new `@[simp]` lemmas (`Data/Tensor/Layout.lean`) | 6 s4 |
| the 18 rounding law fields summing over `Fin N` (`LawfulRoundingTensorRingOps`, `LawfulRoundingComplexTensorRingOps`: `tensorSum_error_le`, `tensorDot_error_le`, `tensorGemv_error_le`, `tensorGemm_error_le`) | same names, sums over `FinHTuple shape`/`cols`/`ks`; `tensorDot_id_error_le` keeps `Fin N` | 6 s6, s7 |
| the hand-written `(HTuple.Range.mem_iff_le_lt.mp h).2` (≈ 20 sites) | `HTuple.Range.lt_of_mem_zero_range` (new, `HTuple/Order.lean`) | 6 s9 |
| `HTuple.zipWith`, `HTuple.foldMap` | deleted (no user); `HTuple.add/mul/sub` are `map₂`, `neg`/`smul` are `map`; new `HTuple.get_map₂` | 6 s10 |
| hand-written `HTuple` algebra instance fields (`instSemigroup` … `instCommSemiring`), `Vector` ones, `instNumLeanRing` | same instance names, `Function.Injective.*` along `HTuple.get` / `Vector.toFn`; new `instRing`, `instCommRing` (HTuple), `get_injective`, `get_npow`, `get_natCast`, `get_intCast`, `getAddMonoidHom`, `Vector.getElem_npow`, `toFn_*` | 6 s11 |
| `HTuple.inner`, `HTuple.innerWith`, `HTuple.inner_*` | `HTuple.dot`, `HTuple.dotWith`, `HTuple.dot_*` (also `rowMajorIndex_eq_dot_rowMajorStride`, `colMajorIndex_eq_dot_colMajorStride`, `map_dot_basisTuple`) | 6 s12 |
| — | `HTuple.dot_eq_sum`, `HTuple.Index.prodEquiv`, `Fintype (HTuple.Index p)`, `HTuple.get_sum`, `get_basis`, `get_basisTuple` (new) | 6 s13 |
| `FinHTupleMap.tupleFun`, `tupleFun_apply`, `tupleFun_injective`, `tupleFun_invFun_eq`, `mem_range_iff_mem_range_tupleFun`, `invFun_tupleFun_eq_rangeInv`, `rangeInv`, `rangeInv_lt_src`, `eval_rangeInv`, `rangeInv_eval` | deleted (the `Nat`-valued `indexFun`, `rangeNat`, `rangeNatInv` forms stay) | 6 s14 |
| `FinHTuple.coe_coe`, `coe_toFin_nat`, `coe_toFin_nat'`, `coe_eq_toNat`, `ofNatLt_toNat`, `coe_ofNatLt`, `coe_val_ofNatLt`, `HTuple.coe_natCast_leaf` | deleted (`i.val.toScalar` is the normal form; `toNat_eq_val_toScalar`, `toFin_val_eq_val_toScalar`, `coe_eq_val_toScalar`, `ofNatLt_val_toScalar` stay) | 6 s15 |
| `HTuple.elementwiseLE_refl`, `elementwiseLE_trans` | the `le_refl`/`le_trans` fields of `HTuple.instElementwiseOrderPreorder`; new `Vector.instPreorderElementwiseOrder`, `HTuple.zero_elementwiseLE` (the four `elementwiseLE_zero_*` are instances of it) | 6 s16 |
| `Nat.pos_left_of_mul_pos`, `Nat.pos_right_of_mul_pos` | core `Nat.pos_of_mul_pos_right`, `Nat.pos_of_mul_pos_left` | 6 s17 |
| `UInt64.toNat_toUInt64_of_lt` | core `UInt64.toNat_ofNat_of_lt'` | 6 s17 |
| `Idx.eq_of_val_eq`, `Idx.val_eq_of_eq`, hand-written `Idx.ext` | `@[ext] Idx` (`Idx.ext`, `Idx.ext_iff`); `Idx.val_inj` is `Idx.ext_iff.symm` | 6 s17 |
| `UInt64.equivFin`, `toNat_mod_toUInt64_lt`, `div_add_mod'`, `mod_toUInt64_eq_self` (`Idx.lean`) | same names, `Mathlib/Data/UInt.lean` | 6 s17 |
| the `NumLean.Unit` instance block of `Sigma.lean` (`Zero`, `One`, `Add`, `Sub`, `Neg`, `Mul`, `Div`, `Inv`, …) | deleted: Mathlib's `PUnit` instances and the `GroupOps`/`AddGroupOps Unit` instances | 6 s17 |
| `Zero/One/Add/Sub/Neg/Mul/Div/Inv/Star.ofEquiv` (`Interfaces/Algebra/Equiv.lean`) | deleted: Mathlib's `Equiv.zero/one/add/sub/neg/mul/div/inv/star` (applied to `(proxy_equiv% T).symm` in the deriving handler); `AddGroupOps.ofEquiv`, `GroupOps.ofEquiv` stay | 6 s18 |
| `HasFlatRepr.sigmaEquivProd` | `Equiv.sigmaEquivProd` | 6 s18 |
| `RCOps.re_foldl_add_init`, `RCOps.im_foldl_add_init`; the pasted `hsre`/`hsim` of `RCOpsLoop.lean` | deleted (`List.foldl_hom`); new `Complex.re_list_sum`, `Complex.im_list_sum` (`Mathlib/Analysis/Complex/ListSum.lean`) | 6 s18 |
| `NumLean.Fold.List.foldl_eq_of_perm_of_pairwise_commutes` (`_distinct`) | `List.foldl_eq_of_perm_of_pairwise_commutes` (`_distinct`), `Mathlib/Data/List/Fold.lean`, commutation hypothesis stated literally | 6 s19 |
| `NumLean.Fold.LawfulFold.fold_eq_foldl_perm`, `…_of_pairwise_commutes` (as `LawfulFold.*` in namespace `Fold`) | `NumLean.LawfulFold.fold_eq_foldl_perm`, `…_of_pairwise_commutes` | 6 s19 |
| `NumLean.FoldMap.foldl_get_eq_foldl_filter_affectors` | `List.foldl_get_eq_foldl_filter_affectors` (`Mathlib/Data/List/Fold.lean`) | 6 s19 |
| `NumLean.FoldMap.foldl_get_eq_foldl_filter_affectors_vector` | `List.foldl_get_eq_foldl_filter_affectors_vector` | 6 s19 |
| `numel_eq_range_card_zero` (`FinHTuple/Basic.lean`) | `HTuple.Range.numel_eq_range_card_zero` (`HTuple/Range.lean`) | 6 s20 |
| `numel_leaf`, `numel_unit`, `numel_prod` | same names, after `HTuple.numel` in `HTuple/Basic.lean` | 6 s20 |
| `Fold.fold_layout_ext` | same name, `Data/Vector/LayoutMap.lean` | 6 s20 |
| `sqrt_sq_add_sq_le`, `sqrt_sq_add_sq_le_mul` | `Real.sqrt_sq_add_sq_le`, `Real.sqrt_sq_add_sq_le_mul` (`Mathlib/Analysis/SpecialFunctions/Sqrt.lean`) | 6 s20 |
| `nat_lt_of_mem_zero_div` | `Nat.lt_of_mem_zero_div` (`Mathlib/Data/Nat/Block.lean`; `grind_htuple_order →` kept by `attribute`) | 6 s20 |
| `blockComponent_lt` | deleted (no user) | 6 s20 |
| `Profile.mul_leaf`, `mul_unit`, `mul_prod`, `leaf_mul` | `Profile.tmul_leaf`, `tmul_unit`, `tmul_prod`, `leaf_tmul` | 6 s21 |
| `LawfulSetElem.getElem_setElem_neq`, `HasFlatRepr.getComp_setComp_neq` | `getElem_setElem_ne`, `getComp_setComp_ne` | 6 s21 |
| colex notation `<ₗ`, `≤ₗ` | `<ᶜ`, `≤ᶜ` (lex stays `<ˡ`, `≤ˡ`) | 6 s21 |
| `FinHTuple.card_eq_htuple_card`, field `TensorIndexTypeOfRank.size_eq_shape_size` | `FinHTuple.card_eq_numel`, `TensorIndexTypeOfRank.card_eq_numel` | 6 s22 |
| `FinHTuple.zeroRangeEquivFlatFin` | `FinHTuple.zeroRangeEquivFin` | 6 s22 |
| `FinHTuple.zeroRangeEquivFin` (to the `Nat`-range subtype) | deleted: inlined (`(zeroRangeEquivFin ns).trans (Fin.equivZeroRange ns.numel)`) | 6 s22 |
| `FinHTuple.zeroRangeRangeEquivFin` | `FinHTuple.zeroRangeEquivNatRange` | 6 s22 |
| `finEquivZeroRange` | `Fin.equivZeroRange` | 6 s22 |
| `foldHTuple`, `foldHTupleEntries`, `foldHTuple_eq_foldl`, `foldHTupleEntries_prod` | `HTuple.Range.fold`, `entries`, `fold_eq_foldl`, `entries_prod_eq_map_prodEntries` (`fold` keeps its attributes and body) | 6 s22 |
| `htupleProdEquiv`, `htupleProdRangeIso`, `entries_htuple_prod`, `fold_htuple_prod_eq_pair`, `fold_htuple_prod_eq_outer_inner` | `HTuple.Range.prodEquiv`, `prodRangeIso`, `entries_prod`, `fold_prod_eq_pair`, `fold_prod_eq_outer_inner` | 6 s22 |
| `Vector.get_tensorScatterAdd` | `Vector.getElem_tensorScatterAdd` | 6 s22 |
| `FinHTupleMap.linearize`, `FinHTupleMap.colLinearize` | `FinHTupleMap.linearizeRowMajor`, `FinHTupleMap.linearizeColMajor` | 6 s22 |
| `NumLean/Data/Prod/Algebra/Inner.lean` (module `NumLean.Data.Prod.Algebra.Inner`) | `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean` (module `NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi`; imports only Mathlib) | 7 s1 |
| `instInnerPi`, `inner_pi_def` (`Mathlib/AdjointSpace/Basic.lean`) | the same names, in `Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, next to `instInnerProd`, `inner_prod_def` | 7 s1 |
| `@[hierarchy_graph algebra_lawful]` on `class AdjointSpace` (`Mathlib/AdjointSpace/Basic.lean`, which imported `Meta.HierarchyGraph`) | `attribute [hierarchy_graph algebra_lawful] AdjointSpace` in `Interfaces/Algebra/RNorm/Lawful.lean`; `Mathlib/AdjointSpace/Basic.lean` no longer imports `Meta.HierarchyGraph` | 7 s1 |
| `real_inner_self_nonneg'` | deleted: the class field `AdjointSpace.re_inner_nonneg` | 7 s2 |
| `fromL2_inner_left`, `toL2_inner_left` | deleted (rfl twins): `AdjointSpace.ofLp_inner_left`, `AdjointSpace.toLp_inner_left`; the user `ContinuousLinearMap.hasAdjoint` uses `ContinuousLinearMap.adjoint_inner_left` of Mathlib | 7 s2 |
| `ext_inner_left'`, `inner_sub_left'`, `inner_sub_right'`, `inner_sum'` | deleted (no user) | 7 s2 |
| `ext_inner_right'`, `inner_conj_symm'`, `inner_smul_left'`, `inner_smul_right'`, `inner_add_left'`, `inner_add_right'` | `AdjointSpace.ext_inner_right`, `AdjointSpace.inner_conj_symm`, `AdjointSpace.inner_smul_left`, `AdjointSpace.inner_smul_right`, `AdjointSpace.inner_add_left`, `AdjointSpace.inner_add_right` (`protected`) | 7 s2 |
| `inner_zero_left'`, `inner_zero_right'`, `inner_neg_left'`, `inner_neg_right'`, `inner_self_eq_zero'` | `AdjointSpace.inner_zero_left`, `AdjointSpace.inner_zero_right`, `AdjointSpace.inner_neg_left`, `AdjointSpace.inner_neg_right`, `AdjointSpace.inner_self_eq_zero` (`protected`, `@[simp]`) | 7 s2 |
| `real_inner_comm'`, `isBoundedBilinearMap_inner'` | `AdjointSpace.real_inner_comm`, `AdjointSpace.isBoundedBilinearMap_inner` (`protected`) | 7 s2 |
| `Continuous.inner'`, `ContDiffAt.inner'`, `ContDiff.inner'` | `AdjointSpace.continuous_inner`, `AdjointSpace.contDiffAt_inner`, `AdjointSpace.contDiff_inner` (`protected`, `@[fun_prop]`) | 7 s2 |
| `fderivInnerCLM'`, `HasFDerivAt.inner'`, `fderiv_inner_apply'`, `deriv_inner_apply'`, `DifferentiableAt.inner'` (`Mathlib/AdjointSpace/Calculus.lean`) | `AdjointSpace.fderivInnerCLM` (a `def`), `AdjointSpace.hasFDerivAt_inner`, `AdjointSpace.fderiv_inner_apply`, `AdjointSpace.deriv_inner_apply`, `AdjointSpace.differentiableAt_inner` (`protected`) | 7 s2 |
| `Int.floor_intCast_div_natCast` (`Mathlib/Data/Int/Floor.lean`) | deleted: `Int.floor_div_natCast`, `Int.floor_intCast` | 7 s3 |
| `Nat.log2_bounds` (`Mathlib/Data/Nat/Log2.lean`) | deleted: core's `Nat.log2_self_le`, `Nat.lt_log2_self`, `Nat.log2_eq_iff` | 7 s3 |
| `Float.Model.UnpackedFloat.ofNat_exact`, `UnpackedFloat.round_exact` | `UnpackedFloat.toReal_ofNat`, `UnpackedFloat.toReal_round` | 7 s3 |
| `UnpackedFloat.conclude_exact` (`IEEE/Fma.lean`) | private `abs_sub_le_and_isNearestFloat_of_toReal_eq` | 7 s3 |
| `realAtan2.of_pos`, `realAtan2.of_neg_of_nonneg`, `realAtan2.of_neg_of_neg` | `realAtan2_of_pos`, `realAtan2_of_neg_of_nonneg`, `realAtan2_of_neg_of_neg`; new `realAtan2_eq_arg` | 7 s4 |
| `complexSqrt.zero`, `complexSqrt.mul_self`, `complexSqrt.ofReal_nonneg` | `complexSqrt_zero`, `complexSqrt_mul_self`, `complexSqrt_ofReal_of_nonneg` | 7 s4 |
| `realCbrt.of_nonneg`, `realCbrt.of_neg` | `realCbrt_of_nonneg`, `realCbrt_of_neg` | 7 s4 |
| `realCbrt.pow_three_cbrt` (`realCbrt (x ^ 3) = x`), `realCbrt.pow_three` (`realCbrt x ^ 3 = x`) | `realCbrt_pow_three`, `pow_three_realCbrt` | 7 s4 |
| private `abs_add_add_le` (`Mathlib/Rounding/DoubleWord.lean`) | deleted (no user left; Mathlib's `abs_add_three`) | 7 s5 |
| `Rounding.eq_zero_or_two_zpow_le_abs_of_lattice` (`Mathlib/Rounding/DoubleWord.lean`) | the same name, `Mathlib/Rounding/BinaryFormat.lean`, next to `abs_sub_le_of_lattice` | 7 s5 |
| `SumTree.sumLeaves` | deleted: `SumTree.eval` at `ℝ` | 7 s6 |
| `SumTree.sumLeaves_eq`, `abs_sumLeaves_le`, `sumLeaves_abs_nonneg` | `SumTree.eval_eq_sum_leaves` (any `[AddCommMonoid M]`), `SumTree.abs_eval_le`, `SumTree.eval_abs_nonneg` | 7 s6 |
| `SumTree.sumLeaves_sub` | deleted (a list induction after `eval_eq_sum_leaves`) | 7 s6 |
| `SumTree.sumLeaves_sequential`, `SumTree.sumLeaves_pairwise` | `SumTree.leaves_sequential` (with `eval_eq_sum_leaves`), `SumTree.eval_pairwise` (any `[AddCommMonoid M]`) | 7 s6 |
| `SumTree.All_sequential` (`Mathlib/Rounding/Loop.lean`) | `SumTree.all_sequential` (`Mathlib/Rounding/SumOrders.lean`, next to `sequential`) | 7 s6 |
| `Rounding.foldl_zero_add_mul_error_le` | `Rounding.dotLoop_error_le` (states `let S`, `let T`) | 7 s7 |
| `LawfulRoundingRCOps.norm_foldl_zero_add_mul_error_le` | `LawfulRoundingRCOps.norm_dotLoop_error_le` | 7 s7 |
| modules `NumLean.Rounding.LinearInterp`, `NumLean.Rounding.LogSumExp` (`NumLean/Rounding/`) | `NumLean.Algorithms.LinearInterp`, `NumLean.Algorithms.LogSumExp` (`NumLean/Algorithms/`); `NumLean/Rounding/` is gone | 7 s8 |
| `NumLean.Rounding.linearInterp`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb` | `NumLean.Tensor.linearInterp`, `linearInterp_error_le`, `linearInterp_error_le_of_perturb` | 7 s8 |
| `NumLean.Rounding.sumExp`, `logSumExpNaive`, `softmaxNaive`, `sumExpSub`, `logSumExp`, `softmax` | `NumLean.Tensor.*` | 7 s8 |
| `NumLean.Rounding.isFinite_exp_of_isFinite_sumExp`, `sumExp_error_le`, `logSumExpNaive_error_le`, `softmaxNaive_error_le`, `logSumExp_error_le(_of_huge_spread)`, `softmax_error_le(_of_huge_spread)` | `NumLean.Tensor.*` | 7 s8 |
| `NumLean.Rounding.LogSumExp.{one_le_sum_exp_sub_maxEntry, isFinite_exp_sub_of_isFinite_sumExpSub, sumExpSub_error_le(_of_huge_spread), maxEntry_sub_le_of_spread_le, logSumExp_error_le_of_sum_error_le, softmax_error_le_of_sum_error_le}` | `NumLean.Tensor.LogSumExp.*` | 7 s8 |
| `NumLean.Rounding.LogSumExpNaive.{sumRelError, sumRelError_nonneg}` | `NumLean.LogSumExpNaive.*` | 7 s8 |
| `NumLean.Rounding.LogSumExp.{sumRelError, termError, termErrorOfHugeSpread, sumRelErrorOfHugeSpread, shiftPerturbation, *_nonneg, exp_sub_error_le, exp_sub_error_le_of_huge_spread}` | `NumLean.LogSumExp.*` | 7 s8 |
| `Real.log_sum_exp_shift` | `Real.logSumExp_sub_const` (new `Real.logSumExp`, `Real.softmax` and their lemmas) | 7 s9 |
| tests `Float.logSumExpNaive_err` (`Tests/LogSumExp.lean`), `Float.unitRoundoff_le_half` (test-local), `Float.linearInterp_err` (`Tests/LinearInterp.lean`) | `Float64.logSumExpNaive_err`, `Float64.unitRoundoff_le_half`, `Float64.linearInterp_err` | 7 s11-s13 |

Names reused with a new meaning, or kept (so the old name still occurs in `NumLean/`, `Tests/`, `Benchmarks/`): `Tensor.realScal`, `Tensor.realAxpy` (P4 s16: the native `Complex64` ones moved to `Complex64.*`, the generic defs of `Data/Tensor/Algebra/RealAction.lean` took the names), `Tensor.flatEquiv_apply` (P5 s14: `flatEquiv_apply'` took the name, the old statement is `flatEquiv_apply_get`), `FinHTuple.zeroRangeEquivFin` (P6 s22: the name now belongs to the former `zeroRangeEquivFlatFin`), `List.foldl_eq_of_perm_of_pairwise_commutes` (P6 s19: now the `Mathlib/Data/List/Fold.lean` lemma with the commutation hypothesis stated literally), `Layout.Compact` (P1: kept, only `Layout.Compact.injective`, `Layout.row`, `Layout.col` were dead).

### Check of the merged table

Recorded grep, 2026-10-29: for every identifier in the *old* column that is not also in the same row's *new* column, whole-word search over `NumLean/`, `Tests/`, `Benchmarks/`, `NumLean.lean` and `Tests.lean` (code and markdown; Phase 1's earlier grep of the same kind is in its record above). Result: no old name remains except these, none a leftover:

- kept with the same meaning or only moved: `Layout.Compact`; the `NumLean.*` copies of `rcoNativeEntries(From)`, `mem_rcoNativeEntries`, `UInt64.toNat_add_one_of_lt`, `USize.toNat_add_one_of_lt`, `for_all_fast` and `instForAllIn'RcoNative`, `instLawfulForAllIn'RcoNative` (P3 deleted only the `Meta.ForAll` copies); `Fold.fold_ext`, `fold_rco_prod_eq_outer_inner`, `linearOrderOf`, `lexLE`, `colexLT`, `colexLE`, `elementwiseLT`, `elementwiseLE` (P3 changed bodies and binders; the deleted ones were the `NumLean.List.*` copies); `forInLeafStep`, `forInRange`, `forInEnum`, `Enum.Valid`, `instMembershipEnum`, `instForIn'Enum`, `linearIndex` (P3 deleted the `Data/Vector/RangeIterator.lean` copies; the `HTuple`/`FinHTuple` ones stay); `instLawfulNormedAddGroupOpsProd`, `instLawfulNormedRingOpsProd`, `rnorm_neg`, `toReal_inner` (P2: same names, new binders or hypotheses); `getElem_copySliceSelf`, `registerTraceClass` (P1: a binder removed, a core function used elsewhere); `toList_leaf`, `toList_unit`, `toList_prod`, `length_toList` (the `HTuple.toList` lemmas, not `HTuple.Range.toList_*`); `mul_prod` (`HTuple`, not `Profile.mul_prod`);
- moved with the same name (the *new* column says where): `one_le_precision`, `two_le_precision`, `unitRoundoff_eq_zpow`, `abs_toReal_le_maxFinite`, `maxFinite_nonneg`, `toReal_mul_finite_error_le`, `toReal_div_finite_error_le`, `div_finite_isCanonical`, `unpack_pack_finite_of_lt`, `RNorm.ofNorm`, `Matrix.EntrywiseOrder.instLattice`, `Matrix.abs_apply`, `data_ext`, `equivFun`, `flatEquiv`, `lt_size_data_of`, `get_data_eq_getElem_flat`, `UInt64.equivFin`, `toNat_mod_toUInt64_lt`, `div_add_mod'`, `mod_toUInt64_eq_self`, `numel_leaf`, `numel_unit`, `numel_prod`, `Fold.fold_layout_ext`, `instInnerPi`, `inner_pi_def`, `Rounding.eq_zero_or_two_zpow_le_abs_of_lattice`, and the `LogSumExp`/`LinearInterp` names of Phase 7 s8 (now in `NumLean.Tensor`);
- same name, now `private`, restated or with new binders (P5/P6): `toReal_re_inner_self`, `rnorm_eq_norm`, `dot_def`, `getElem_flat_cast`, `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_matVecMul_eq_tensorGemv`, `getElem_matMul_eq_tensorGemm`, `get_tensorGer_rowMajor`, `get_tensorGemv_rowMajor`, `get_tensorGemm_rowMajor`, `tensorSum_error_le`, `tensorDot_error_le`, `tensorGemv_error_le`, `tensorGemm_error_le`, `instSemigroup`, `instCommSemiring`, `instNumLeanRing`, `get_elem_tactic`, the `Bucketed` `Certificate` fields `keys_size`, `offset_span_iff`, `permutation_inverse` and the test lemma `offsets_valid`, `map.offset.toScalar.toUSize` (the body of `Tensor.Layout.offsetUSize`);
- new names that appear in an *old* cell because the row also lists them as new: `Tensor.Layout.mem_rangeNat_id`, `Tensor.Layout.rangeNatInv_id`.

Chains resolved: `ratToFloat`/`ratToFloat32` → `Float64.ofRat`/`Float32.ofRat` (P2 → P4 s2); the inlined script of `htupleProdRangeIso` and `htupleProdRangeIso` → `HTuple.Range.prodEquiv`, `entries_prod_eq_map_prodEntries`, `prodRangeIso` (P3 → P6 s22); `NDArray.tensorShapeSize` → `TensorIndexTypeOfRank.card_eq_numel` (P5 s23 → P6 s22); `List.foldl_eq_of_perm_of_nodup_pairwise_commutes` → `List.foldl_eq_of_perm_of_pairwise_commutes_distinct` (P3 → P6 s19). A scan of the *new* column for a name that is the *old* name of a later row finds only these four, the reused names listed under the table, and `FinRangeView.toFin_fromFin`, `fromFin_toFin` (P2 fields, P3 derived lemmas under the same names).

## C4: downstream occurrences

Occurrences, in the seven downstream repositories, of the *old* names and module paths of `## C4:
removed and renamed names (old → new), all phases`, with the replacement from that table. The
repositories were only read (`git status` is unchanged; nothing was edited). They pin earlier NumLean
commits (for example `322bccd`, `5c09e15`); the names below stop resolving when a repository bumps its
pin to the post-sweep NumLean.

**Search method.** Three throwaway Python scripts in `/tmp/s17/` (outside this repository):

1. `tokens.py` parses the C4 table of this note (backtick-aware cell split) and extracts every
   identifier and module path of the *old* column, expanding `{a, b}` groups.
2. `scan.py` and `scan3.py` grep every `*.lean` file of a repository, skipping `.lake`, `.agentcall`
   (vendored packages and worktrees) and `.git`, for (a) each qualified old name as written
   (`Float.exactFloor`, `RCOps.machinePrec`, …), (b) each distinctive unqualified old name (an
   underscore and at least 12 characters, a prime, or a long camelCase name) and (c) a few prefix
   patterns that the table spells with a group (`Meta.ForAll.*`, `Rounding.<algorithm>`, the primed
   `AdjointSpace` lemmas, `realAtan2.*`/`realCbrt.*`/`complexSqrt.*`, `sumLeaves`, …). Matching is
   whole word, so `Float.floorInt` does not match `Float64.floorInt`. Every `import NumLean.…` line
   is checked against the files of this worktree: a module that no longer exists would be reported
   (the table's module rows are covered this way).
3. `final.py` re-greps the confirmed names to produce the tables below.

**False positives, removed after reading the hits.** Short generic names are not NumLean's: for
example `l.toList`, `Array.length_toList`, `Nat.div_add_mod'`, `ROps.floorInt`, `Matrix.head_cons`,
`LinearEquiv.coe_coe`, `HasFlatRepr.getComp`, `IndexType.toFin_fromFin`, `Array.zipWith`,
`.injective`, `for_all_fast` (the macro still exists), the classes `ArrayType`, `TensorType`,
`ByteRepr`, `AdjointSpace`, `LawfulAxpy`, `LawfulRNorm`, `NormedAddGroupOps` (all kept), a local
variable `certificate`. A hit also counts as a false positive if the repository declares the same
name itself (`DECL` pass over its own `theorem/def/instance/…` lines): `ratToFloat` and `ofBits64`
of LeanSpecialFunctions, `logSumExp` of SciLeanPPL, `PrismRepr.flatEquiv` and `FaceOfDim.equivFin`
of SciLeanFEM. Hits that mention only a moved file
(`RNorm.ofNorm`, `UInt64.equivFin` in a docstring) need no change, and `open NumLean.Meta.ForAll` is
harmless: the namespace still exists (`Meta/ForAll/Notation.lean`), and `ForAllIn'`, `forAllIn'` resolve
through `open NumLean`. All seven repositories import only `NumLean` or modules that still exist, so no
`import` line breaks. Review round 1 moved `NumLean.Interfaces.Module(.Lawful)` to `NumLean.Interfaces.Algebra.Module`;
the same module-path grep (`NumLean\.Interfaces\.Module` in `*.lean`, skipping `.lake`, `.agentcall`, `.git`) over the
seven checkouts (`~/scilean/*`, `LeanSpecialFunctions`) has no hit, so no repository imports either module. The method finds qualified and distinctive unqualified names; a short generic
old name used unqualified under `open NumLean` would be missed.

### SciLeanFMM

Inspected: `/home/tskrivan/scilean/SciLeanFMM` at commit `482ef55d4fecacea2cfc622a520b6741cc1e7aee` (2026-10-23 Bump NumLean to 322bccd (GitHub pin): storage switch, rounding, G2a/G2b); 112 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

| old name (as used) | replacement (C4 table) | C4 phase | occurrences |
|---|---|---|---|
| `rcoNatEntries`, `rcoNatEntriesFrom` (used unqualified through `open NumLean.Meta.ForAll`) | deleted (C4: `RcoNative` is the Nat loop backend; the Nat-range entries are `rcoNativeEntries`, `rcoNativeEntriesFrom` of `Interfaces/Fold/RcoNative.lean`, namespace `NumLean`) | P1; P3 | 7 occurrences in 1 files, e.g. `SciLeanFMM/Spec/ForAll.lean:9`, `SciLeanFMM/Spec/ForAll.lean:28`, `SciLeanFMM/Spec/ForAll.lean:29`, `SciLeanFMM/Spec/ForAll.lean:41`, `SciLeanFMM/Spec/ForAll.lean:46` |

Also in SciLeanFMM, six files have `open NumLean NumLean.Meta.ForAll` (`SciLeanFMM/Spec/ForAll.lean:17`, `Spec/Flat/Partition.lean:21`, `Spec/Flat/TreeBuild.lean:23`, `Spec/Flat/Traversal.lean:10`, `Spec/Flat/KernelSpec.lean:19`, `Spec/Laplace2D/KernelSpec.lean:18`). The `open` itself still resolves (the namespace `NumLean.Meta.ForAll` keeps `Meta/ForAll/Notation.lean`) and their unqualified `ForAllIn'.forAllIn'` resolves to `NumLean.ForAllIn'` through `open NumLean` (C4 P3); the `Meta.ForAll` part of the `open` is redundant.

### SciLeanFEM

Inspected: `/home/tskrivan/scilean/SciLeanFEM` at commit `118d72d856c59bc8e8844ed0bb122e40117c8e48` (2026-10-24 Naming table approved (D1-D4); plan 5 Phase 7 applies it without a stop); 319 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

| old name (as used) | replacement (C4 table) | C4 phase | occurrences |
|---|---|---|---|
| `ratToFloat` | `Float64.ofRat` (`ratToFloat32`: `Float32.ofRat`) | P2; P4 s2 | 8 occurrences in 2 files, e.g. `SciLeanFEMTests/Impl/Quadrature.lean:53`, `SciLeanFEMTests/Impl/Quadrature.lean:99`, `SciLeanFEMTests/Impl/Quadrature.lean:102`, `SciLeanFEMTests/Impl/Quadrature.lean:109`, `SciLeanFEMTests/Impl/Symbolic.lean:23` |
| `LawfulRealModel`, `instLawfulRealModelReal` | `LawfulRealModelOps`, `instLawfulRealModelOpsReal` | P2 | `SciLeanFEM/Basic.lean:16`, `SciLeanFEM/Space/Basic.lean:175` |

### SciLean

Inspected: `/home/tskrivan/scilean/SciLean` at commit `7428daf3b8ceb88e8da366dd5f015348f5f9824a` (2026-10-23 Merge pull request 'SciLean: Quadrature vertical slice: statement categories for composite rules (2026-10-22)' (#17) from plan/quadrature-slice-plan into master); 283 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

| old name (as used) | replacement (C4 table) | C4 phase | occurrences |
|---|---|---|---|
| `Meta.ForAll.ForAllIn'`, `Meta.ForAll.LawfulForAllIn'` (and their projections `.forAllIn'`, `.forAllIn'_eq_foldl`, `.entries`) | `NumLean.ForAllIn'`, `NumLean.LawfulForAllIn'` (`Interfaces/Fold/ForAllIn.lean`; `ForAllIn'.forAllIn'` is the `for_all_fast` target) | P3 | 53 occurrences in 18 files, e.g. `SciLean/FiniteDifferences/Internal/Spec/Axis.lean:59`, `SciLean/FiniteDifferences/Internal/Spec/Axis.lean:60`, `SciLean/FiniteDifferences/Internal/Spec/CompactLele.lean:56`, `SciLean/FiniteDifferences/Internal/Spec/CompactSystem.lean:51`, `SciLean/FiniteDifferences/Internal/Spec/Poisson.lean:155` |
| `Meta.ForAll.forAllInRcoNatLoop`, `forAllInRcoNatMProd2Loop` and their `_eq_foldl` | deleted: `foldRcoNativeLoop`, `forAllInRcoNativeMProd{n}Loop` with `foldRcoNativeLoop_eq_foldl` (`Interfaces/Fold/RcoNative.lean`, `Interfaces/Fold/ForAllIn.lean`) | P1; P3 | 25 occurrences in 6 files, e.g. `SciLean/LinearAlgebra/Internal/Spec/LU.lean:124`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:131`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:139`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:516`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:517` |
| `Meta.ForAll.instForAllIn'RcoNat(MProd2)`, `instLawfulForAllIn'RcoNat(MProd2, MProd3)` | deleted: `NumLean.instForAllIn'RcoNative{,MProd2..6}`, `instLawfulForAllIn'RcoNative{,MProd2..6}` (`Interfaces/Fold/ForAllIn.lean`) | P1; P3 | 8 occurrences in 4 files, e.g. `SciLean/Interpolation/Internal/Spec/Lagrange.lean:44`, `SciLean/Interpolation/Internal/Spec/Lagrange.lean:45`, `SciLean/LinearAlgebra/Internal/Spec/Hessenberg.lean:413`, `SciLean/LinearAlgebra/Internal/Spec/Hessenberg.lean:414`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:514` |
| `rcoNatEntries` (docstrings) | deleted (C4: `RcoNative` is the Nat loop backend; `rcoNativeEntries`) | P1 | `SciLean/Interpolation/Internal/Spec/Lagrange.lean:36`, `SciLean/LinearAlgebra/Internal/Spec/Hessenberg.lean:404`, `SciLean/LinearAlgebra/Internal/Spec/LU.lean:511`, `SciLean/LinearAlgebra/Internal/Spec/Tridiagonal.lean:78` |
| `Tensor.get_ofVector` | deleted: `Tensor.getElem_ofVector` (`Data/Tensor/Basic.lean`) | P1 | 25 occurrences in 3 files, e.g. `SciLean/FiniteDifferences/Internal/Spec/Compact.lean:60`, `SciLean/FiniteDifferences/Internal/Spec/Compact.lean:67`, `SciLean/FiniteDifferences/Internal/Spec/Compact.lean:74`, `SciLean/FiniteDifferences/Internal/Spec/Compact.lean:98`, `SciLean/FiniteDifferences/Internal/Spec/Compact.lean:105` |
| `RCOps.toNormedFieldOps` | `RCOps.toFieldOps`, `RCOps.toRNorm` | P2 | `SciLeanTests/Generalization/Probe.lean:134`, `SciLeanTests/Generalization/Probe.lean:136`, `SciLeanTests/Generalization/Probe.lean:138` |
| `RCOps.machinePrec` | `ROps.machinePrec` | P2 | 6 occurrences in 4 files, e.g. `SciLean/FiniteDifferences/Internal/Impl/Derivatives.lean:51`, `SciLean/FiniteDifferences/Internal/Impl/Derivatives.lean:68`, `SciLean/FiniteDifferences/Internal/Impl/Derivatives.lean:175`, `SciLean/FiniteDifferences/Internal/Impl/Gradient.lean:59`, `SciLean/FiniteDifferences/Internal/Impl/Jvp.lean:59` |
| `LawfulNormedAlgebraOps` (docstring) | `LawfulAlgebraOps` | P2 | `SciLeanTests/Generalization/Probe.lean:697` |
| `toReal_rnorm_prod_eq_norm₂` (docstrings) | deleted: `LawfulRNormInner.rnorm_eq_norm₂` | P2 | `SciLean/LinearAlgebra/Internal/Spec/Norm.lean:198`, `SciLeanTests/Generalization/Probe.lean:488` |
| `Float.unitRoundoff_eq_two_zpow`, `Float.underflowBound_eq_two_zpow`, `NumLean.Float.ofScientific_error_le`, `Float.ofRat` (docstring) | the same names in `NumLean.Float64` | P4 s2 | `SciLean/FiniteDifferences/Internal/Impl/ConservationLaws.lean:129`, `SciLean/Quadrature/Internal/Spec/RoundingNatCast.lean:38`, `SciLeanTests/QuadratureComposite.lean:246`, `SciLeanTests/QuadratureComposite.lean:255` |
| `sqrt_sq_add_sq_le` (`NumLean.sqrt_sq_add_sq_le`) | `Real.sqrt_sq_add_sq_le` (`Mathlib/Analysis/SpecialFunctions/Sqrt.lean`) | P6 s20 | `SciLean/LinearAlgebra/Internal/Spec/Norm.lean:165`, `SciLean/LinearAlgebra/Internal/Spec/Norm.lean:173` |
| `inner_add_left'`, `inner_add_right'`, `inner_smul_left'`, `inner_smul_right'` | `AdjointSpace.inner_add_left`, `AdjointSpace.inner_add_right`, `AdjointSpace.inner_smul_left`, `AdjointSpace.inner_smul_right` | P7 s2 | 6 occurrences in 1 files, e.g. `SciLeanTests/Generalization/Probe.lean:317`, `SciLeanTests/Generalization/Probe.lean:346`, `SciLeanTests/Generalization/Probe.lean:354`, `SciLeanTests/Generalization/Probe.lean:360`, `SciLeanTests/Generalization/Probe.lean:361` |
| `real_inner_comm'` | `AdjointSpace.real_inner_comm` | P7 s2 | `SciLeanTests/Generalization/Probe.lean:317`, `SciLeanTests/Generalization/Probe.lean:347`, `SciLeanTests/Generalization/Probe.lean:357`, `SciLeanTests/Generalization/Probe.lean:359`, `SciLeanTests/Generalization/Probe.lean:463` |
| `inner_sub_left'` | deleted (C4 P7 s2: no user in NumLean) | P7 s2 | `SciLeanTests/Generalization/Probe.lean:357` |

### SciLeanAMR

Inspected: `/home/tskrivan/scilean/SciLeanAMR` at commit `0b8daccdfc137eb8195afba151393774edd9742c` (2026-10-23 Pin NumLean to GitHub 322bccd; port to ArrayType/Buffer, drop fixed-gap workarounds); 103 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

| old name (as used) | replacement (C4 table) | C4 phase | occurrences |
|---|---|---|---|
| `NumLean.Meta.ForAll.USize.toNat_add_one_of_lt` | `USize.toNat_add_one_of_lt` (root namespace, `Mathlib/Data/UInt.lean`) | P3; P5 s3 | `SciLeanAMR/Solve/Internal/Impl/PoissonCG.lean:60` |

### SciLeanPPL

Inspected: `/home/tskrivan/scilean/SciLeanPPL` at commit `6456c848059798ca9a6be618542e63e9729b8543` (2026-10-23 Merge pull request 'SciLeanPPL: Comparison brief: lane A vs lane C (2026-10-23)' (#5) from plan/comparison-brief-plan into master); 129 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

No occurrence.

### NumLeanOpenCL

Inspected: `/home/tskrivan/scilean/NumLeanOpenCL` at commit `2e360655e9c357446a8e3e0f4d031bce7dae2978` (2026-10-22 Bump NumLean to 5c09e15 (rounding plan merged)); 13 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

No occurrence.

### LeanSpecialFunctions

Inspected: `/home/tskrivan/Documents/LeanSpecialFunctions` at commit `063fcac78edf6804c9eb3f123819cf9450a4935d` (2026-10-22 Merge pull request 'LeanSpecialFunctions: Special functions plan, step 2: a proved polynomial-approximation checker' (#1) from plan/special-functions-plan into master); 35 `*.lean` files outside `.lake`/`.agentcall`/`.git`.

No occurrence.

Summary: SciLeanFMM 1 old name (7 occurrences), SciLeanFEM 2, SciLean 14 (about 145 occurrences,
nearly all in `Spec/` proofs about `for_all_fast` loops and in `SciLeanTests/Generalization/Probe.lean`),
SciLeanAMR 1; SciLeanPPL, NumLeanOpenCL and LeanSpecialFunctions none.

## C4: account of every finding

One row for each of the 162 findings `S1`–`S31`, `T1`–`T35`, `I1`–`I35`, `V1`–`V30`, `M1`–`M31` of
`ai/notes/numlean_sweep_findings.md`. The status is *done* (the finding was applied as written), *done, adapted*
(applied differently; the reason is in the row), *rejected* (with the owner decision or the measurement), *moot*,
or *moved to a named follow-up* (`F1`–`F11` below). "Where" gives the phase and the step: `P1`/`P2` are the
bullets of `## Phase 1 decisions`/`## Phase 2 decisions`, `P3`–`P6` the steps of the phase's decisions section
(and its "account of every finding" table), `P7` the steps of `## Phase 7 decisions`. A finding that several
phases worked on lists them all. Where a per-phase account exists (Phases 3–6) the row repeats it; the account
tables there stay as the detailed record.

| ID | status | where |
|---|---|---|
| S1 | done, adapted: `IEEEBinary.cellIndex` once, per-type defs deleted; the field `cellIndex_def` stays as an `rfl` equation (`ROps` needs it) | P4 s6 |
| S2 | done: `machinePrec` is set only in the `ROps` instances | P2 (RCOps interface part, S2) |
| S3 | done: the order of `RCOps ℝ ℂ` uses Prop equality, no `==` | P2 |
| S4 | done: one generic real action, Complex64 kernels by `implemented_by` | P4 s16 |
| S5 | done: `IEEEBinary.ofUnpacked₁`/`ofUnpacked₃` | P4 s5 |
| S6 | rejected: the per-type instance tables stay plain binding tables (no macro, no builder) | owner decision 4 |
| S7 | done: generic decimal-literal and π lemmas in `IEEE/Binary.lean`; Phase 7 states them with `precision F` | P4 s7; P7 s3 |
| S8 | done: `UnpackedFloat.sub_eq_add_neg`, all `sub` lemmas from `add` | P4 s8 |
| S9 | done: finite `mul`/`div` lemmas primary in `IEEE/Ops.lean` | P4 s9 |
| S10 | done: the three `Bits` files deleted (Batteries lemmas), `toNat_one_append` → `IEEE/Pack.lean` | P1 |
| S11 | done: the six scalar `Axpy K K` instances are `Axpy.ofSMulAdd` | P2 |
| S12 | done: `ratToFloat`/`ratToFloat32` deleted, the instances use `Float.ofRat`/`Float32.ofRat` (renamed `Float64.ofRat` in P4) | P2; P4 s2 |
| S13 | done, adapted: no real `NatCast UInt8` diamond, so deduplication only (core `OfNat UInt8`) | P2 |
| S14 | done: `DoubleDouble.normalize_spec` derived from `normalize_spec_of_exponent_le` | P4 s11 |
| S15 | done: stale docstrings fixed | P1 |
| S16 | done: the 19 library `example`s moved to `Tests/` | P1 |
| S17 | done: `signBit`/`copySign` on `Float64`/`Float32` | P4 s13 |
| S18 | done, both options: descriptor helpers as layout API, no `Impl/` folders; the per-call cost regression was fixed twice | P4 s15, s19a; P7 s18 (`HTuple.pushTo` inline wrappers) |
| S19 | done: scalar folder layout and umbrellas | P1 |
| S20 | done, adapted: `RNorm.ofNorm` moved to `Interfaces/Algebra/RNorm/Lawful.lean` | P4 s14 |
| S21 | done: precision and `maxFinite` facts in `IEEE/Binary.lean` | P4 s10 |
| S22 | done: `IEEEBinary.unitRoundoff_le_two_zpow_neg` | P4 s10 |
| S23 | done: `toReal_roundToIntMagic_of_not_tie` concludes `= round (toReal x)` | P4 s10 |
| S24 | done: Mathlib's `npowBinRec`/`zpowRec` (run-time change recorded, `Tests/ComplexPow.lean`) | P4 s13 |
| S25 | done: `Float64` in signatures and docstrings (exceptions: Init-only modules, core names) | P4 s2, s3 |
| S26 | done, adapted: `*_exact` → `toReal_*`; `floorInt_exact` → `floorInt_eq_floor_toReal`; three unrelated `_exact` names kept with reasons | P4 s4; P7 s3 |
| S27 | done: `UnpackedFloat.ofRat`, `bitsValue64/32`, `toReal_ofBits` | P4 s12 |
| S28 | done: `DoubleDouble.ofFloat`, `toReal x.hi` spelling | P4 s11 |
| S29 | done: `RCOps.toComplex_eq_self`, `RCOps.ofComplex_eq_self` | P4 s14 |
| S30 | done by S4, adapted: `realDot32Loop` gone; `realInnerLoop` stays tail-recursive (measured on the C) | P4 s16 |
| S31 | done: the Complex64 `LawfulRoundingComplexTensorRingOps` instance is one term | P4 s14 |
| T1 | rejected: the `toReal` laws stay in the `Lawful*` classes (core convention) | owner decision 3 |
| T2 | done: `LawfulRCOps.star_zero`, `starAddMonoidHom`, `reAddMonoidHom`, `map_sum` | P2 |
| T3 | done: `Certificate`/`LinearCertificate` are `Prop` structures; projection lemmas deleted | P5 s9 |
| T4 | done, adapted: statements use `flatEquiv x k`; `blockComp` stays (its C changed) | P5 s14 |
| T5 | done: the six index lemmas are private in `MatrixRounding.lean` | P5 s17 |
| T6 | rejected: `Fin (nI * nX)` kept for `flat`/`flatEquiv`/`toRn`; the lite part (the `* 1` cast behind named lemmas) is done | owner decision 6; P5 s12, s14, s17 |
| T7 | done: `Rounding.foldl_max_spec` with `let m`, one private `Tensor.maxEntry_spec` | P5 s19 |
| T8 | done: `getElem_mk` stated with `offset i` and the named bound; `atLayout_id` reindexed by `FinHTuple.leafEquiv` | P5 s12 |
| T9 | done: `Ragged.segmentLength` | P5 s8 |
| T10 | done: `set` of a tensor of tensors is `ArrayType.copyRange`; `WriteBlock` deleted | P5 s11, s26 |
| T11 | done: `View.flatLayout` (`@[inline]`), `tensorShapeSize` removed | P5 s23 |
| T12 | done, adapted by owner decision (A): both products kept, mixed instances through `Tensor.toView`, `View` products proved equal to `*ᵥ` in exact arithmetic; `Tensor.toView` `@[inline]` is follow-up F1 | P5 s25, s25.1, s25.2 |
| T13 | done: `Layout.injective_id`; one-expression bodies and `rfl` `*_def` theorems | P5 s16 |
| T14 | done, adapted: four flat-entry statements besides the storage form (the cast lemma cannot be derived) | P5 s14 |
| T15 | done: one formula per fact; `AdjointSpace.lean` and `LawfulRNorm.lean` merged into `Lawful.lean` | P5 s15 |
| T16 | done: `Mathlib/Data/Nat/Block.lean` | P5 s2 |
| T17 | done: `Mathlib/Data/UInt.lean`; the `RcoNative` and `Buffer` copies deleted | P5 s3 |
| T18 | done: `ByteRepr.ofEquiv`; the Int and Complex instances are one line | P4 s17 |
| T19 | done: `readLE_writeLE_of_lt`; the `_congr` family deleted (`readLE_congr` in P5 s5) | P4 s18; P5 s5 |
| T20 | done: `Data/Tensor/NotationMeta.lean` | P5 s22 |
| T21 | done: `gerColsStrided` deleted, `Layout.offsetUSize` | P5 s21 |
| T22 | done, adapted: `Nat.decideForallFin` instead of core's `decidableForallFin` (measured 6× slower); `valid` fields of `Prop` structures; `Checked` copy deleted | P5 s7, s8, s9, s26 |
| T23 | done: dead Tensor code deleted (`FinIndex`, `Ops`, `Layout.row/col`, `extComp`, …) | P1 |
| T24 | done: `View.lean` scratch and stale text | P1 |
| T25 | done: `Matrix.EntrywiseOrder` in the Mathlib layer; flat API out of `ToRn.lean` | P5 s13 |
| T26 | done: `Nat.all_eq_true_iff_forall_fin`, `heq_of_forall_lt_eq`, `read_eq_of_offset_eq` inlined | P5 s4, s5 |
| T27 | done: `Buffer.getNat!` (294 sites), `Tensor.offsetNat` deleted; the name of the `UInt64` read of `bucketCounts`/`bucketMaps` is follow-up F2 | P5 s6 |
| T28 | done, adapted: `gamma_nonneg`/`gemvUnderflow_nonneg` take `GammaValid` plus `N - 1 ≤ n` | P5 s18 |
| T29 | done: `norm_add_mul_error_le`, `norm_add_mul_mul_error_le` | P5 s18 |
| T30 | done: `ArrayType.atLayout_tensor*`, `tensorSum_eq_vector_tensorSum`, `tensorDot_eq_vector_tensorDot` | P5 s20 |
| T31 | rejected: `*ᵥ` stays for all three tensor products | owner decision 7 |
| T32 | done: Mathlib-style theorem names (`getElem_gather`, `offsetsValid`, `InjectiveView.add_toView`, `dot_add_left`, …) | P5 s8, s9, s10, s15, s24 |
| T33 | done, adapted: `bucketOffsets` a `for` loop, `bucketCursors` one `copyRange`; `bucketCounts`/`bucketMaps` keep the recursion (the `for` versions measured 40 % / 10 % slower) | P5 s10 |
| T34 | done: one scalar `variable` line, one section per operation, `L` for index types | P5 s24 |
| T35 | done: `Tensor.shape : Shape r`, `Tensor.rank : Rank`, `Tensor.size` deleted | P5 s12 |
| I1 | done: the normed tiers extend each other and state only their new law | P2 |
| I2 | done: `LawfulAlgebraOps` extends `LawfulModuleOps`, the module laws are stated once | P2 |
| I3 | done: `LawfulDivInvMonoidOps` | P2 |
| I4 | rejected: laws that hold for every instance stay in the `Lawful*` classes | owner decision 3 |
| I5 | done (manager default): `NormedRingOps`/`NormedFieldOps` deleted, binders `[RNorm K R] [RingOps K]` | P2 |
| I6 | done: diamond tests in `Tests/VectorSpaceDiamonds.lean`; no diamond found, no priority changed | P2 |
| I7 | done: `Size`, `DefaultIndexOfRank` deleted, `LawfulRealModel` merged into `LawfulRealModelOps` | P2 |
| I8 | done: the multiplicative normed hierarchy and its Prod instances deleted | P2 |
| I9 | rejected: the `Lawful*` classes keep their names and fields | owner decision 3 |
| I10 | done in part: the `[LawfulModuleOps K X]` binder is dropped (`Float64` resolution example in `Tests/VectorSpaceDiamonds.lean`); the rename is rejected | P2; P7 s14; rename: owner decision 3 |
| I11 | done: `NormedAlgebraOps` → `AlgebraOps`, `LawfulNormedAlgebraOps` → `LawfulAlgebraOps` | P2 |
| I12 | done, adapted: `(K:=K)`/`(r:=…)` gone from `TensorAlgebra.lean` and `ComplexTensorRingOps.lean`; the `Tensor`-namespace API is follow-up F7 | P6 s4, s7 |
| I13 | done: sum lemmas over `FinHTuple`; primed twins, `tensorSum_id`, `tensorDot_id` deleted | P6 s3–s7 |
| I14 | done: `[LawfulRingOps K]` dropped from the `CommRing` section | P6 s3, s4 |
| I15 | done: renamed `foldl_eq_of_perm_of_pairwise_commutes_distinct`, the unused `Nodup` hypothesis removed | P3 s8 |
| I16 | done: one `RcoNativeStep` | P3 s2 |
| I17 | done: step laws proved once, `USize` lawful | P3 s3 |
| I18 | done: Order copy-paste removed, no global `LT (LexOrder α)` | P3 s15 |
| I19 | done: Fold/List items first, Equiv transfer instances, `sigmaEquivProd`, `re_foldl_add_init` and the rest after | P3 s8; P6 s17, s18 |
| I20 | done: copies inside the Fold files; `fold_ext` from `fold_getElem_setElem_ext` | P3 s9, s10 |
| I21 | done: one builder `rclikeOfRCOps`, `inferRCLike` deleted | P2 |
| I22 | done: twins of class fields deleted, the fields are `@[simp]` | P2 |
| I23 | done: one tuple-index helper | P3 s16 |
| I24 | done: `IndexType` docstring | P1 |
| I25 | done: scratch code in `Interfaces` deleted | P1 |
| I26 | done: bridge round-trip `example`s moved to `Tests/BridgeRoundTrip.lean` | P1 |
| I27 | done: empty, duplicated and vague files | P1 |
| I28 | done: the `Nat` block facts and `UInt` facts to `Mathlib/Data/`, the fold lemmas to `Mathlib/Data/List/Fold.lean` as `List.*`, `LawfulFold.fold_eq_foldl_perm*`, `Fin.equivZeroRange` | P5 s2, s3; P6 s19, s22 |
| I29 | adapted, recorded: out of scope except moving `RealModel`/`ComplexModel`, which was not done (follow-up F9); `RealModel.lean` no longer imports `Data` (P1); the remaining `Interfaces` → `Data` imports are listed under F9 | P1; P7 s19 (list); follow-up F9 |
| I30 | done: `FinRangeView` stores an `Equiv` | P3 s11 |
| I31 | done: `mem_rangeNat_id`, `rangeNatInv_id` are `@[simp]` | P6 s4 |
| I32 | done: `Complex.re_list_sum`, `Complex.im_list_sum` | P6 s18 |
| I33 | done: renames and docstring fixes; the `ComplexPairOps` rename is rejected (the README names it as the Prop-mixin example) | P6 s21 |
| I34 | done: Fold binder soup (`RangeEmbedding` takes its binders on the header) | P3 s12 |
| I35 | rejected after measuring: the `for` version of `ArrayType.copyRangeLoop` is 1.23–1.65× slower | P6 s24 |
| V1 | done by deletion: `toReal_rnorm_prod_sq`, `toReal_rnorm_prod_eq_norm₂` (the law is `LawfulRNormInner`) | P2 |
| V2 | done: `LawfulNormedRingOps` extends `LawfulNormedAddGroupOps` and `LawfulRingOps` | P2 |
| V3 | done: `RangeIteratorSpec.lean` (instance-less `LawfulForInProfile`) deleted | P1 |
| V4 | done: `Preorder (ElementwiseOrder _)`; the `<` is not `<ₑ`, said in the docs | P6 s16; P7 s15 |
| V5 | done: Vector lemmas sum over `FinHTuple`; the zero-range bridges are private | P6 s2, s3 |
| V6 | done: no `(by …)` proof term in the statements of the listed files (exception: `ArrayType` class fields, Phase 5 s8) | P6 s3, s4, s8 |
| V7 | done: `getElem_tensorGemv`/`Gemm` need only `[AddCommMonoid K] [Mul K]` | P6 s3 |
| V8 | done / decided: `Range.toList` deleted; `FoldProfile` kept as the fast HTuple loop (owner decision after the Phase 3 s1 numbers) | P1; P3 s1, s7 |
| V9 | done: `Data/Vector/RangeIterator.lean` deleted | P3 s7 |
| V10 | done: `HTuple` and `Vector` algebra by `Function.Injective.*` along `get`/`toFn`; C identical | P6 s11 |
| V11 | done: the Prod `LawfulRingOps` lists only the ring fields | P2 |
| V12 | done: the Prod norm-law proofs exist once in `instLawfulNormedAddGroupOpsProd` | P2 |
| V13 | done, adapted: `add/mul/sub` are `map₂`, `neg/smul` are `map`; `zero`/`one` keep their recursion (follow-up F5 `HTuple.replicate`) | P6 s10 |
| V14 | done, adapted: HTuple-valued twins deleted; `rangeNat` stays a `Set.range` (follow-up F6) | P6 s14 |
| V15 | done: `Misc/CuTe*` deleted | P1 |
| V16 | done: `Idx.lean` and `Sigma.lean` core duplicates, `NumLean.Unit` instances, private `map_flatMap'`/`map_append'` | P6 s2, s17 |
| V17 | done: one normal form `i.val.toScalar` for the `FinHTuple h(n)` coercions | P6 s15 |
| V18 | done: `HTuple.zero_elementwiseLE`; the four per-type instances stay as one-liners | P6 s16 |
| V19 | done: restated and `.symm` lemmas, `htupleProdRangeIso` | P3 s13 |
| V20 | done: dead and commented-out code deleted | P1 |
| V21 | done: `Misc/VerifiedTensor.lean` deleted | P1 |
| V22 | done: `hr[…]` notation deleted; tests in library files moved to `Tests/` | P1 |
| V23 | done: generic facts to `Mathlib/` (`numel_*`, `Fold.fold_layout_ext`, `Real.sqrt_sq_add_sq_le`, `UInt64` facts, …) | P6 s17, s20 |
| V24 | done: stale and copy-paste docstrings; tracked `ProbeRowMajor.lean` is left to the owner (PR description) | P1; owner action |
| V25 | done: `HTuple.dot_eq_sum`; the `dot_*` lemmas are one `simp` line each | P6 s13 |
| V26 | done: `HTuple.Range.lt_of_mem_zero_range` | P6 s9 |
| V27 | done: `Profile.tmul_*` | P6 s21 |
| V28 | done: `HTuple.inner` → `HTuple.dot` | P6 s12 |
| V29 | done: `card_eq_numel`, zero-range equivalences, `HTuple.Range.fold`, `linearizeRowMajor`/`linearizeColMajor` | P6 s22 |
| V30 | done: iterator binders first, the Vector, HTuple and `Prod` `variable` sections after; `Interfaces/TensorType.lean`/`TensorScatter.lean` class fields stay (follow-up F8) | P3 s7, s14; P6 s3, s23 |
| M1 | done: `Mathlib/Calculus*`, `FiberedAddTorsor/`, `IsContinuousLinearMap.lean` deleted; `AdjointSpace/{Basic,Adjoint,Calculus,Submodule}` kept | P1; owner decision 1 |
| M2 | rejected: `Tactic/ApplyRuleSets/` is kept | owner decision 1 |
| M3 | done: `Meta/ForAll/RcoNat.lean` and `ForAllSimple` deleted | P1 |
| M4 | done / kept: the runtime stack serves `for_all_fast` (owner decision 2), split from the elaborator and documented | P3 s4, s5 |
| M5 | done: both `Inner` instances side by side in `Mathlib/Analysis/InnerProductSpace/ProdPi.lean`, no layer inversion in `AdjointSpace` | P7 s1 |
| M6 | done: `NumLean/Rounding/` → `NumLean/Algorithms/` | P7 s8 |
| M7 | done: `cellIndex_eq_clamp_floor` in `Interfaces/Rounding/ROps.lean`; the lattice lemma next to `abs_sub_le_of_lattice`; `all_sequential` next to `sequential` | P4 s6; P7 s5, s6 |
| M8 | done: stale and scratch text in `Meta`/`Tactic` (`RewriteBy` namespace, TBounds doc and imports, unused wrappers) | P1 |
| M9 | done: `RcoNative` once | P3 s2 |
| M10 | done: one elaborator for `for_all` and `for_all_fast` | P3 s6 |
| M11 | done: enumeration proofs once | P3 s3 |
| M12 | done: `MProd` arity loops generated by one macro (kept for codegen) | P3 s5 |
| M13 | done: `SumTree.sumLeaves` deleted, statements use `SumTree.eval` at `ℝ` | P7 s6 |
| M14 | done: `Int.floor_intCast_div_natCast` deleted (Mathlib's `Int.floor_div_natCast`); private `abs_add_add_le` deleted (no user left, no `abs_add_three` call needed); `realAtan2_eq_arg` proved | P7 s3, s4, s5 |
| M15 | done: `Real.abs_linearInterp_sub_le_of_mem_cell`, `Real.exp_sub_one_le_mul_exp` | P7 s5 |
| M16 | done: the hand-written JSON encoder is `Lean.toJson` | P1 |
| M17 | done by deletion (see V1) | P2 |
| M18 | done: minimal `AdjointSpace` lemma API, duplicates deleted | P7 s2 |
| M19 | adapted: the fork of Mathlib's `ProxyType.ensureProxyEquiv` stays as a stop-gap, documented in the module docstring | P7 s14 |
| M20 | moot: `FiberedAddTorsor` was deleted with M1 | P1 |
| M21 | done: `let`-named constants and `Real.logSumExp`/`Real.softmax` references in the bounds | P7 s11, s12 |
| M22 | done: `R^[n]`/`R^[n + 1]` in `LogSumExp` and `LinearInterp`, `toRealVec` | P7 s11, s12, s13 |
| M23 | done (see T7) | P5 s19 |
| M24 | done: `Real.logSumExp`, `Real.softmax` and their lemmas | P7 s9, s11, s12 |
| M25 | done: `finFoldl_zero_add_error_le_of_approx`, `IsRoundingModel.isFinite_of_isFinite_finFoldl_add` | P7 s10, s11, s12 |
| M26 | done: operations in the `Tensor` namespace (`x.softmax`, `f.linearInterp`) | P7 s8 |
| M27 | done: `AdjointSpace.*` lemmas without primes | P7 s2 |
| M28 | done: runtime loop classes in `NumLean`, only the `do`-elaborator in `Meta/` | P3 s4 |
| M29 | done: `dotLoop_error_le`, `all_sequential`, `realCbrt_pow_three`, `realAtan2_of_pos` and the other Reference lemma names | P7 s4, s6, s7 |
| M30 | done: `HasAdjoint` is annotated `: Prop`; `Tests/AdjointSpace.lean` has `example : Prop := HasAdjoint …` | P2; P7 s14 |
| M31 | moved to a named follow-up: `tbounds` rank lemmas and `tboundsCore` (low priority; the module doc was fixed in P1) | follow-up F10 |

Totals: 162 findings. Rejected by the owner's decisions: `S6`, `T1`, `T6`, `T31`, `I4`, `I9`, `M2` (decisions 1, 3, 4, 6, 7; `T6` still
got its lite part). Rejected after measuring: `I35`. Moot: `M20`. Adapted (applied differently): `S1`, `S13`, `S20`,
`S26`, `S30`, `T4`, `T12`, `T14`, `T22`, `T28`, `T33`, `I10`, `I12`, `I29`, `I33`, `V13`, `V14`, `M19`. Moved to a
named follow-up: `M31`; `I12`, `I29`, `V13`, `V14` and `V30` have a follow-up for their open part. All other
findings are done.

### Follow-ups

Optional open items; none blocks the merge, and none changes a statement or the run-time code.

- **F1** `Tensor.toView` is not `@[inline]`: each of the six mixed `Tensor`/`View` `*ᵥ` products makes one extra
  direct call (no allocation; Phase 5 `### s25.1`). Marking it `@[inline]` removes the call; no benchmark row
  measures it.
- **F2** The `UInt64`-valued reads of `bucketCounts`, `bucketMaps` and the cursor loop use `Buffer.get!`; a name for
  "read as `UInt64`" (a naming question only; Phase 5).
- **F3** `View.extractImpl` carries one inlined layout build per call (`flatLayout` is `@[inline]`); not measurable
  in any row (Phase 5 `### s23`).
- **F4** The strided `copySlice` row at `N = 64` of `copySliceBenchmark` can differ by 15–19 % between executables
  with identical machine code of the loop (a code-placement effect, reproduced on the baseline: Phase 5 `### s26`,
  Phase 7 `### s18`); read future runs of that row with this in mind.
- **F5** `HTuple.replicate`: `HTuple.zero`/`one` keep their recursion because the `ofFn` version allocates a closure
  (Phase 6 `### s10`); a specialised `HTuple.replicate` would replace the two recursions (V13).
- **F6** `rangeNat` as an image of `range` (`toScalar '' range`): about 150 uses unfold it through `Set.range`
  (Phase 6 `### s14`, V14).
- **F7** The `Tensor`-namespace API for the `TensorRingOps` calls (`xs.tensorSum (Ks := Ks) xmap`) of I12; `(Ks := Ks)`
  stays where `Ks` is in no argument or result type.
- **F8** The class fields of `Interfaces/TensorType.lean` and `Interfaces/TensorScatter.lean` repeat `{m n : Nat}
  {r : Rank} {shape : Shape r}` binders, because a `variable` does not reach class fields (V30; Phase 6 `### s23`).
- **F9** I29, `Interfaces` imports `Data`: `RealModel`/`ComplexModel` were not moved (`RealModel.lean` no longer
  imports `Data`; `ComplexModel.lean` still imports `Data.Tensor.Notation` and `Data.Tensor.Algebra.Lawful`).
  The remaining `NumLean/Interfaces` → `NumLean/Data` imports (grep `^(public )?(meta )?import NumLean.Data` over
  `NumLean/Interfaces`, 19 lines in 12 files; paths relative to `NumLean/`):

  - `Interfaces/ByteRepr.lean` imports `NumLean.Data.ByteRepr.Native`
  - `Interfaces/ComplexModel.lean` imports `NumLean.Data.Tensor.Notation`
  - `Interfaces/ComplexModel.lean` imports `NumLean.Data.Tensor.Algebra.Lawful`
  - `Interfaces/Fold/Filter.lean` imports `NumLean.Data.Vector.Basic`
  - `Interfaces/Fold.lean` imports `NumLean.Data.Prod.Fold`
  - `Interfaces/HasFlatRepr/Prod.lean` imports `NumLean.Data.Prod`
  - `Interfaces/HasFlatRepr/Sigma.lean` imports `NumLean.Data.Sigma`
  - `Interfaces/IndexType.lean` imports `NumLean.Data.Idx`
  - `Interfaces/Order.lean` imports `NumLean.Data.Scalars.Float64.Basic`
  - `Interfaces/TensorAlgebra.lean` imports `NumLean.Data.Tensor.Basic`
  - `Interfaces/TensorAlgebra.lean` imports `NumLean.Data.Vector.TensorAlgebra.Lemmas`
  - `Interfaces/TensorIndexType.lean` imports `NumLean.Data.FinHTuple`
  - `Interfaces/TensorIndexType.lean` imports `NumLean.Data.Tensor.Layout`
  - `Interfaces/TensorScatter.lean` imports `NumLean.Data.Vector.TensorScatter`
  - `Interfaces/TensorScatter.lean` imports `NumLean.Data.Tensor.Basic`
  - `Interfaces/TensorType.lean` imports `NumLean.Data.Tensor.Basic`
  - `Interfaces/TensorType.lean` imports `NumLean.Data.Tensor.Layout`
  - `Interfaces/TensorType.lean` imports `NumLean.Data.Vector.TensorType`
  - `Interfaces/TensorType.lean` imports `NumLean.Data.Vector.TensorType.CopyGather`

  Moving the models to `Data/` or a top-level `Model/` is the cheap part; the Tensor/Vector/Fold imports of
  `TensorAlgebra`, `TensorType`, `TensorScatter` and `Fold/Filter` are the substantive inversions (the classes are
  stated over `Tensor`/`Vector`); the finding says to record them (decision I29).
- **F10** M31, `Tactic/TBounds.lean`: `row_lt`/`row3_lt`/`row4_lt` and the `…_next_le` lemmas are hand-unrolled per rank,
  and `tboundsCore` builds every pair, triple and quadruple of hypotheses. One statement over a list of
  (index, extent) pairs would match the multi-index rule. Low priority, optional.
- **F11** The `IsNaN` Prop: a Prop predicate for NaN, like `IsFinite`, instead of Bool `isNaN … = true/false`
  statements. Optional, not started (owner list: "only if time permits at the end of Phase 7").

### For the PR description

- The owner runs `git rm ProbeRowMajor.lean` (the root file imports the absent `Tests.FloatArrayTensorBenchmark`; no
  target builds it) and deletes the 78 gitignored editor backups in the owner's checkout with the command in
  "Phase 1: other decisions and open items":
  `find NumLean Benchmarks \( -name '*~' -o -name '#*#' \) -print -delete`.
- `FloatArrayTensorBenchmark` and `ForAllBenchmark` did not compile before C4; they build and link again since
  Phase 3 `### s1`. All 16 `lean_exe` benchmark targets build at the final state (Phase 7 `### s18`).
- Downstream users: see `## C4: removed and renamed names (old → new), all phases` (the merged names table) and
  `## C4: downstream occurrences` (SciLeanFMM, SciLeanFEM, SciLean, SciLeanAMR; SciLeanPPL, NumLeanOpenCL and
  LeanSpecialFunctions have no occurrence). The downstream repositories were not edited.
- Run-time changes recorded in the phase decisions: Complex32 inner product sums in four lanes (owner decision 4,
  Phase 4 `### s16`); complex powers by repeated squaring (Phase 4 `### s13`); `HTuple.pushTo`/`pushAllTo` are
  `@[inline]` wrappers (Phase 7 `### s18`). The before/after benchmark tables are in Phase 7 `### s18`.

### Phase 7 close-out

#### Gate checks

Run on the final state (2026-10-29, after s18):

- `lake build NumLeanAll Tests` passes (3800 jobs) with no `warning:` and no `error:` line; the 106 `info` lines
  are replayed from `#synth`/`#check` in the tests. `lake build Tests.Audit Tests.ExactnessAxioms` passes.
- `lake exe tests` exits 0 and prints `tests done!`.
- The removed-names grep of the Phase 7 table (`### Phase 7: removed and moved names`: whole-word search of every
  old identifier and path that is not also in its row's new cell, plus the primed `AdjointSpace` names, over
  `NumLean/` (code and the two `README.md`), `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` and the root
  `README.md`) is empty; the script was checked to find a name that exists (`dotLoop_error_le`).
- `NumLean.lean` imports all 289 `.lean` modules under `NumLean/` and no absent one (a script compares the module
  paths with the `import` lines; both lists are empty).
- The proof-escape grep (the escape keywords the program rejects, spelled out in the project rules) over `NumLean/`,
  `Tests/`, `Benchmarks/`, `NumLean.lean`, `Tests.lean` has no hit, comments included.
- `grep -rl lcProof NumLean` lists the eleven files that `NumLean/Interfaces/README.md` names, plus the README itself
  (checked by `diff` of the two lists).
- No `NumLean/Mathlib` file imports a NumLean module outside `NumLean.Mathlib`: all 26 `import NumLean.…` lines under
  `NumLean/Mathlib/` are `NumLean.Mathlib.*`.
- Benchmarks: Phase 7 `### s18` (all 16 targets build; the 12 listed benchmarks before C4 vs after; the one real
  regression, native Complex64 GEMV 1x1/10x10, is fixed there).
- No new proof escape (see the grep above); the `#print`/`#guard` guards of `Tests/Audit.lean` and
  `Tests/ExactnessAxioms.lean` build.
- Every finding ID `S1`–`S31`, `T1`–`T35`, `I1`–`I35`, `V1`–`V30`, `M1`–`M31` has exactly one row in `## C4: account of
  every finding` (checked by a script that compares the ID set).

## Review round 1 (PR #18)

### r1
`comment-590` (lecopivo): `Interfaces/Module/Lawful.lean` moved to `Interfaces/Algebra/Module.lean`, with the docstring
of the deleted `Interfaces/Module.lean` (no `ModuleOps`, the operation is `SMul K X`). `Interfaces/Module.lean` and
`Interfaces/Module/` are deleted; `Interfaces/Algebra.lean` and `NumLean.lean` import the new file. No declaration or
namespace changed (`LawfulModuleOps`, `instLawfulModuleOpsOfModule`, `Bridge.instModuleOfOps` stay in `NumLean`), and
there are no deprecated aliases. Reason: the algebra hierarchy depends on it (`Algebra/NormedAlgebra/Basic.lean` imports
it, `LawfulAlgebraOps extends LawfulModuleOps`), so it belonged under `Algebra/`. `scripts/mv` does not rewrite
`public import` lines, so the five imports (`NormedAlgebra/Basic.lean`, `Data/Tensor/Algebra/{Lawful,Ops}.lean`,
`HasFlatRepr/Lawful.lean`, `NumLean.lean`) were fixed by hand; the `Tests/BridgeRoundTrip.lean` section docstring names the
new path. The tables of Phase 1 and `## C4: removed and renamed names` have the new location and a row for the module
path.
