# Cleanup C5d: topic-first layout in three tiers (2026-11-13)

Fourth of five C5 cleanup plans (order and purpose: see `cleanup_c5_removal_plan.md`). This note reorganizes the
whole library so that a human who opens a folder sees what the library offers there, and nothing else.
**No behaviour change. No public declaration is renamed, and no public statement changes.**

Today the top level is `Interfaces/` (classes) against `Data/` (instances and implementations). The two turn into
each other, one topic is spread over up to five directories, and definitions drown in theorems (1,900 definitions
against 2,400 theorems, no `Internal/` directory anywhere). The new layout is by topic, and every topic has
three tiers.

The inventory is `ai/notes/cleanup_c5_findings.md`. Its "Proposed target layout" trees were written for the old
top level: use them for **how to cut a file** (which declarations belong together), not for where files go. Line
numbers there have drifted; go by declaration names.

Base: master with `cleanup_c5_names_plan.md` merged. No other plan runs on NumLean while this one does. Never
`lake update`, never `lake clean`, never build Mathlib.

## Owner decisions (2026-11-13, fixed)

1. **Three tiers in every topic folder.**
   - **Tier 1, read:** `X.lean`. Classes, types, definitions, notation, and the headline statements: the ones that
     belong in the documentation of the thing (what it computes, its defining law, how accurate it is). One topic
     per file, at most about 300 lines. A reader who reads only tier 1 knows what NumLean offers.
   - **Tier 2, lemma library:** `XLemmas.lean` next to `X.lean` (a directory `XLemmas/` if it would exceed about
     500 lines). Public lemmas used by name or by `simp`: entry lemmas, algebra lemmas, derived laws, instances
     that are routine. Found by search, not read through.
   - **Tier 3, `Internal/`:** proofs, loop bodies and invariants, unsafe run-time code, proof toolkits, model
     theory, generators, per-type binding tables. Importable and reusable; not for reading.
2. **Top level by topic** (the tree below). `Interfaces/` and `Data/` disappear.
3. **All rounding material is in `Rounding/`**, so that the rest of the library reads as exact-arithmetic code.
   **All of today's `Data/Scalars/IEEE/` is internal** (`Rounding/Internal/IEEE/`), the class `IEEEBinary`
   included: it exists to prove things about `Float32`/`Float64`.
4. **`Interface/` means one thing:** the contract between `Tensor` and an implementation of storage and
   compute (the host CPU one here, NumLeanOpenCL elsewhere). The test for a class: would the author of an
   implementation have to provide or read it? Algebra classes, scalar classes, index and loop classes are not
   in it.
5. Kept code (decision 1 of the removal plan) moves with its topic, into tier 2 or 3.

## Target tree

Tier-1 files are listed by name; `…Lemmas` and `Internal/` exist wherever needed and are named only where the
content is not obvious.

```
NumLean/
  README.md      naming convention (today's Interfaces/README.md) + this layout rule
  Algebra/       Group  Ring  Field  Module (LawfulModuleOps, Axpy)  Normed (RNorm, Normed*Ops, AlgebraOps,
                 LawfulRNorm, LawfulRNormInner)  VMul
                 tier 2: Bridge/{Group,Ring,Field,Normed,Algebra} (Mathlib ↔ Ops), Instances/Prod, Equiv
  Scalar/        RCOps  ROps  ScalarOf  ToReal  Model (RealModelOps, ComplexModelOps)
                 Float64  Float32  Complex64  Complex32  Real      one file each: the type and its instances
                 Integers  DoubleDouble  AdaptiveFloat             type, operations, headline statements
                 tier 2: RCOpsLemmas, ROpsLemmas, Bridge/RCLike, AdaptiveFloat/{InputRange,Within,…} statements
                 Internal/: Float64/ Float32/ Complex64/ Complex32/ (binding tables, floor, C names, natives,
                 storage instances), FastLiterals, DoubleDouble/, AdaptiveFloat/
  Rounding/      Scalar (LawfulRoundingROps, LawfulRoundingRCOps, unitRoundoff)
                 ElementaryFn (ElementaryFn, ElementaryFnAccuracy)
                 ErrorFree (fastTwoSum, twoSum, twoProd, fma, roundToIntMagic: definitions + exactness)
                 Instances (Float64, Float32, Complex64, Complex32, ℝ, ℂ satisfy the contract)
                 Summation (sequential and pairwise bounds)
                 Interface (LawfulRoundingTensorRingOps and the complex one)
                 Tensor (bounds for dot, norm, matVecMul, matMul)
                 Algorithms (logSumExp/softmax error bounds)
                 tier 2: ScalarLemmas, TensorLemmas
                 Internal/: IEEE/** , ComplexScalarBounds, ComplexLoopBounds, Host (the ArrayType proofs),
                 Products, per-scalar instance proofs
  Index/         IndexType  HTuple (Profile, HTuple, h(..) notation)  FinHTuple  Shape (Rank, Shape, Index,
                 TensorIndexType)  Layout (FinHTupleMap, HTupleMap, Tensor.Layout constructors)
                 Range  Order (LexOrder, ColexOrder, ElementwiseOrder)  UntypedIndex
                 tier 2: HTupleLemmas, HTuple/{Ops,Algebra,Refines}, LayoutLemmas, RangeLemmas, Instances
                 Internal/: row/column-major bijections, FinHTupleMap injectivity and ranges, Pretty
  Loop/          Fold (Fold, FoldEntries, LawfulFold)  Range (RcoNativeStep, FinRangeView)
                 ForAll (ForAllIn', for_all / for_all_fast)  HTupleRange (foldRange, ForInProfile, .enum)
                 tier 2: FoldLemmas (scatter statements), RangeIso
                 Internal/: Commute, Embedding, Filter, RcoNative proofs, HTuple and Prod fold instances
  Storage/       ByteRepr  HasFlatRepr  Buffer  SetElem  CopyInto
                 tier 2: ByteReprLemmas, BufferLemmas, HasFlatRepr/{Lawful,Equiv,Instances}
                 Internal/: native accessors, buffer loops and invariants, OfFlatFn, product encoding, deriving
  Interface/     ArrayType  TensorType  TensorScatter  TensorAlgebra (TensorRingOps, LawfulTensorRingOps)
                 TensorKernel  ComplexTensorKernel
                 Spec/      TensorType TensorScatter TensorAlgebra TensorKernel: the Vector reference
                            definitions the laws are stated against (tier 1: they define the semantics)
                 Host.lean  which host instances exist and what they run on
                 tier 2: ArrayTypeLemmas, TensorAlgebraLemmas (entry lemmas), Spec/…Lemmas
                 Host/Internal/: Array instance, strided loops, LayoutWalk, Buffer kernels, Complex64 natives
  Kernel/        Expr  ComplexExpr  Compile (the `compile_kernel` tactic: syntax and documentation)
                 tier 2: CExpr, ComplexCExpr (C printers)
                 Internal/: Compile/{Meta,Rules,ComplexRules}, Register
  Tensor/        Basic  Notation  Convert  View  Reshape  Transpose  Append  Gather  Scatter  Map  MaxEntry
                 Ragged  Bucket  NDArray
                 Algebra/   Ops  Products  ViewProducts  Equiv  Normed  ToRn  RealImag
                 tier 2: BasicLemmas, ViewLemmas, MapLemmas, Algebra/{ProductsLemmas,Module,ViewProductsLemmas}
                 Internal/: flat access, notation elaborators, ProductEntries, view entries, certificates,
                 readBlock, RealAction
  SmallTensor/   Basic  Notation  Ops  Elementwise  Map  LinAlg  Det  Perm  Cross  Convert  Equiv
                 tier 2: GetElemLemmas, LinAlgLemmas, DetLemmas, CrossLemmas, RealSpec, Module
                 Internal/: Generate, Packed, Sum, HasFlatRepr, Scalars/ (one SmallTensorOps instance each),
                 AdaptiveFloatDet
  Algorithms/    LinearInterp  LogSumExp      tier 2: LogSumExpLemmas      Internal/
  Mathlib/       unchanged (pure mathematics, Mathlib paths)
  Meta/  Tactic/ unchanged, plus the tactic code now spread over Data/ (get_tensor_elem) and Data/Sigma
```

## Rules

1. **What goes in tier 1.** Definitions a user calls or a class a user or implementer reads, with their
   docstrings; notation; and per definition at most the statements that characterize it. A theorem is tier 1
   only if removing it would leave the reader not knowing what the definition means or guarantees. When in
   doubt, tier 2. A tier-1 file that would exceed about 300 lines is cut by topic, not by moving definitions to
   tier 2.
2. **Proofs out of tier 1.** A tier-1 theorem whose proof is longer than about 10 lines keeps its statement and
   docstring in the tier-1 file with the proof `:= Internal.<name> …`; the proof lives under `Internal/` as a
   theorem of the same name in namespace `NumLean.Internal.<original namespace>`. Short proofs stay inline. Tier-2
   files keep their proofs inline unless the file exceeds about 500 lines, then the long ones go the same way.
   No other new declarations.
3. **Definitions with run-time bodies.** The logical definition (what it means) is tier 1; an
   `@[implemented_by]`/`@[extern]`/unsafe body is under `Internal/`. Generated code is unchanged: IR tests and
   `scripts/codegen_check.py` pass unchanged.
4. **Instances.** An instance that a reader should know exists (a scalar satisfies a contract; `Tensor` is a
   module) is listed in tier 1, one line, with its construction in tier 2 or 3. Routine instances are tier 2.
5. **Imports follow the tree, not the tiers:** any file may import `Internal/` files. A topic may depend on topics
   that are conceptually below it; `Rounding/` is a topic, not a level (its scalar part is below
   `Scalar/DoubleDouble`, its tensor part above `Tensor/`). No import cycles are solved by merging tiers.
6. **Moves with the tool.** Whole files move with `NumLean/scripts/mv` (it fixes the imports). A split is: new
   file, cut and paste of whole declarations in order; `variable` lines, `open`s, `namespace`s and attributes
   travel with them so that every elaborated public declaration is unchanged (rule 2 excepted).
7. **No shims**, no re-export files at old paths. Downstream imports only `NumLean`, except SciLean's
   `NumLean.Data.Scalars.IEEE.ErrorFree` and `NumLean.Mathlib.Rounding.ErrorFreeGrid`: the first becomes
   `NumLean.Rounding.ErrorFree`; record it under `## Downstream imports`.
8. **Module docstrings.** Every tier-1 file starts with what it offers and where its lemmas are. Every tier-2 and
   tier-3 file says in one or two lines what it holds and which tier-1 file it serves. No history.
9. **Umbrellas are generated** (`scripts/fix-imports.sh`). Each topic has `Topic.lean` importing its tiers 1 and 2;
   `NumLean.lean` imports the topics.
10. **Not in scope:** renames of declarations, changes of statements, the design experiments left for later (see
    the dedup plan), new lemmas. A cut that cannot be made without changing a public declaration is placed
    elsewhere; if none works, record it under `## Not split`.
11. Each phase records in this note the tree it produced, with tier-1 line counts per file.
12. **No stops for decisions (owner, 2026-11-14).** Phases 2-7 run to completion without waiting for the owner.
    Where a choice comes up (a tier-1 file over its limit, where a declaration belongs, an exception to a rule),
    take the most conservative option consistent with the Phase 1 model (option (a)), record it under the phase's
    decisions in this note, and go on. A tier-1 total above an estimate is not a reason to stop while every file is
    within 300 lines. Stop only for a genuinely major problem: the build cannot be made green, or the target tree
    cannot be followed. The owner reviews everything afterwards.

## Phase 1: `Rounding/` (pilot) [done]

Workflow-step-build: changed

The messiest topic first; its result is the model for the others.

- Sources: `Interfaces/Rounding/` (1.8k lines), `Data/Scalars/IEEE/` (5.2k), the per-scalar `Rounding.lean` and
  `TensorRounding.lean`, `Data/ArrayType/{TensorRounding,ComplexTensorRounding}`,
  `Data/Tensor/Algebra/{Rounding,MatrixRounding}`, the error bounds of `Algorithms/LogSumExp.lean`.
  `Mathlib/Rounding/` stays.
- Tier 1 as in the tree, eight files. `Scalar.lean` holds the two classes and `unitRoundoff`; the 26 derived
  theorems now in `Interfaces/Rounding/ROps.lean` go to `ScalarLemmas.lean` except the ones that state the standard
  model. `ErrorFree.lean` holds the definitions and one exactness statement each; `roundToIntMagic` with them.
  `Instances.lean` has one line per scalar. `Tensor.lean` and `Algorithms.lean` are statements with proofs by rule 2.
- `IEEE/**` moves as a whole to `Rounding/Internal/IEEE/`; its internal reorganization (findings S3, S9, G13: split
  of `Binary.lean`, `Model/`) happens there, with the 400-line limit not applied to it.
- Whatever the rest of the library needs from IEEE without caring about rounding (`IsFinite`, literals,
  `floorInt`, `ofBits`) is found by the build: such a definition goes to `Scalar/` tier 1 or
  `Scalar/Internal/`, and only its rounding facts stay here. List these under `## IEEE pieces used outside rounding`.
- Until the later phases run, the rest of the library stays under `Interfaces/` and `Data/` and imports the new
  paths.

**Planned stop (answered):** the owner accepted `NumLean/Rounding/` as the model, option (a); see
`### Phase 1 decisions`. Later phases follow it and do not stop again.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; tests, IR tests and
`scripts/codegen_check.py` unchanged; no tier-1 file of `Rounding/` over 300 lines (the earlier 'about 1,000 lines in
total' is superseded, see `### Phase 1 decisions`); outside `Rounding/` no declaration has `Rounding` or an error bound in its statement (search; exceptions
listed); the tree recorded.

### Phase 1 decisions

- **Owner's answer to the planned stop (decision phase-1/gate-1, 2026-11-14): option (a).** The owner reviewed
  `NumLean/Rounding/` (PR #29) and accepts it. The layout and the 1,565-line tier 1 are the model for later phases.
  'At most about 1,000 lines' in the exit criterion was an estimate and is superseded by the per-file limit of 300
  lines (rule 1). The planned stop is answered and is not asked again; Phase 1 is judged against its other exit
  criteria.
- **`Interface` is two tier-1 files.** The tree lists one `Rounding/Interface.lean` for the classes
  `LawfulRoundingTensorRingOps` and `LawfulRoundingComplexTensorRingOps`. Together they are about 500 lines (the
  real class 235, the complex class 268), over the 300-line limit of rule 1, so they are cut by topic into
  `Rounding/Interface.lean` (real scalars, componentwise bounds) and `Rounding/ComplexInterface.lean` (complex
  scalars, norm-form bounds). The two classes differ in their constants and in the form of the statements, so
  neither file needs the other's fields. Both `tensorDot_id_error_le` lemmas are in `Rounding/Internal/Products.lean`
  (see below). `Interfaces/Rounding/` and its umbrella are gone; importers name the specific modules.
- **Rule 2 against definitions of the same file (`ErrorFree.lean`).** `Rounding/ErrorFree.lean` defines
  `fastTwoSum`, `twoSum`, `twoProd`, `exactProductBound`, `magicConstant` and `roundToIntMagic`, and states their
  exactness; `Internal/` cannot import it. So the namesakes `NumLean.Internal.IEEEBinary.<name>` in
  `Rounding/Internal/IEEE/ErrorFree.lean` state the public theorems with those definitions unfolded: the `let`s of
  the body instead of `(twoSum a b).1`, `(twoSum a b).2` (`let s := a + b; let a' := s - b; …`),
  `twoPow F (p-1) + twoPow F (p-2)` instead of `magicConstant F`, the power `2 ^ (emin F + 2 p - 1)` instead of
  `exactProductBound F`. The internal file does not mention the definitions, and each tier-1 theorem is
  `:= Internal.IEEEBinary.<name> …`, accepted by definitional unfolding. The public statements are unchanged
  (checked by comparing the elaborated types with the old ones). `toReal_fma_of_isBinaryFloat` moved the same way
  from `Internal/IEEE/Fma.lean`, whose namesake `twoProd_spec` uses.
  *Limit, for the owner's review:* this suits small non-recursive definitions, whose unfolding is short and
  readable. A recursive or large definition cannot be unfolded in a statement; it would need the definitions in a
  separate file (tier 1 or `Internal/`) that both the tier-1 file and its internal proofs import.
- **G13's moves in `AdaptiveFloat`/`DoubleDouble` are not made.** The findings move `abs_fst_add_abs_snd_twoProd_le`,
  `twoProd_hunder` (now `mul_eq_zero_or_exactProductBound_le_of_onGrid`), `isNonzero`, `signOf` and the private
  `abs_twoSum_snd_le` next to the error-free transformations. They are declared in the `AdaptiveFloat` and `DoubleDouble` namespaces, so moving them to
  `NumLean.IEEEBinary` would rename them (rule 10). They stay where they are; Phase 2 places them with those
  topics.
- **`tensorDot_id_error_le` lives in `Rounding/Internal/Products.lean`.** Step s9 put both lemmas in tier-2
  `Rounding/TensorLemmas.lean`. The proofs of the tier-1 bounds in `Rounding/Tensor.lean` (`Internal/Products`,
  `Internal/Norm`) use them, and `TensorLemmas.lean` holds the variants of those bounds and imports
  `Rounding/Tensor.lean`, so keeping them there is an import cycle. The two lemmas moved to
  `Internal/Products.lean` with names and statements unchanged; `TensorLemmas.lean` imports it.
- **The LinearInterp error bounds are in `Rounding/Algorithms.lean`.** The Sources list of this phase names the
  error bounds of `Algorithms/LogSumExp.lean` but not those of `Algorithms/LinearInterp.lean`
  (`Tensor.linearInterp_error_le`, `linearInterp_error_le_of_perturb`). They are moved too, because the exit
  criterion's search (no declaration with `Rounding` or an error bound in its statement outside `Rounding/`)
  would otherwise find them. `Algorithms/LinearInterp.lean` keeps `Tensor.linearInterp`; the proofs are in
  `Rounding/Internal/LinearInterp.lean`.
- **The `logsumexp`/`softmax` error constants are tier 2.** `Rounding/Algorithms.lean` states the six headline
  bounds (`Tensor.logSumExpNaive_error_le`, `softmaxNaive_error_le`, `logSumExp_error_le(_of_huge_spread)`,
  `softmax_error_le(_of_huge_spread)`). The constants they are written with (`LogSumExpNaive.sumRelError`,
  `LogSumExp.termErrorOfHugeSpread`, `sumRelErrorOfHugeSpread`, `shiftPerturbation`, `termError`, `sumRelError`)
  cannot be in that file: the lemmas the headline proofs use (`*_nonneg`, `Tensor.sumExp_error_le`,
  `LogSumExp.exp_sub_error_le…`, `Tensor.LogSumExp.*`) are about them, so they must be in a file that those proofs
  (`Rounding/Internal/LogSumExp.lean`) import. They are in `Rounding/AlgorithmsLemmas.lean` with those lemmas, and
  `Algorithms.lean` imports it; its module docstring gives each constant's formula. The private `sumExp_facts` went
  with its users, the naive proofs, to `Internal/LogSumExp.lean`. `Algorithms/LogSumExp.lean` keeps the six
  functions and their `Spec` and `Exact` sections; its exact section needs no `Rounding` import.

### Done (Phase 1)

Tree of `NumLean/Rounding/` and `NumLean/Scalar/` (lines from `wc -l`; tier 1 = the contract, tier 2 =
`*Lemmas`, tier 3 = `Internal/`):

```
Rounding/
  Scalar.lean                 tier 1   243  unitRoundoff, underflowBound, LawfulRoundingROps, LawfulRoundingRCOps, the standard model
  ElementaryFn.lean           tier 1   108  ElementaryFn(₂), eval, ElementaryFnAccuracy
  ErrorFree.lean              tier 1   145  fastTwoSum, twoSum, twoProd, roundToIntMagic and one exactness statement each, fma
  Instances.lean              tier 1   122  one instance per scalar and per tensor storage, the headline values u, η
  Interface.lean              tier 1   235  LawfulRoundingTensorRingOps
  ComplexInterface.lean       tier 1   268  LawfulRoundingComplexTensorRingOps
  Tensor.lean                 tier 1   178  dot, matVecMul, matMul, rnorm bounds (statements, rule 2)
  Algorithms.lean             tier 1   266  linearInterp, logSumExp, softmax bounds (statements, rule 2)
  ScalarLemmas.lean           tier 2   257
  ElementaryFnLemmas.lean     tier 2    86
  ErrorFreeLemmas.lean        tier 2   134
  TensorLemmas.lean           tier 2   331  variants of the tensor bounds, maxEntry/minEntry laws
  SmallTensorLemmas.lean      tier 2    56
  AlgorithmsLemmas.lean       tier 2   502  logsumexp/softmax error constants and lemmas
  Internal/                   tier 3  7289  (IEEE/ 5166 with its umbrella, the rest 2123)
    IEEE.lean                              umbrella
    IEEE/{Binary,Constants,StandardModel,Grid,TwoPow,Fma,ExactOps,RoundingFamily,Literals,OfIEEEBinary,
          Exact,ErrorFree,OfBits}.lean     the IEEEBinary layer
    IEEE/Model/{Basic,Mantissa,Round,Pack,Ops,Fma,Sqrt,Compare,OfScientific,Floor}.lean   Float.Model proofs
    Float64.lean, Float32.lean             per-type facts behind the instances
    Instances.lean                         the complex instance proofs
    Host.lean, ComplexHost.lean            tensor kernel laws at every ArrayType storage
    ComplexScalarBounds.lean, ComplexLoopBounds.lean
    Products.lean, Norm.lean               proofs of the tensor bounds (and tensorDot_id_error_le)
    LinearInterp.lean, LogSumExp.lean      proofs of the algorithm bounds
Scalar/
  Internal/FloatModel.lean    tier 3   106  the Float.Model functions the ROps instances of Float64/Float32 run
```

- **Tier 1** is 1,565 lines in total, above the 'about 1,000' of the exit criterion; no file is over 300 (the
  largest is `ComplexInterface.lean` with 268). The reason: the fields of the two tensor rounding classes, 503
  lines in `Interface.lean` and `ComplexInterface.lean`, are tier 1 by rule 1 (they are the contract), and
  `Algorithms.lean` (266) and `Tensor.lean` (178) hold the statements of the bounds with their docstrings. Without
  the two classes the total is about 1,060.
- **Tier 2** is 1,366 lines. `AlgorithmsLemmas.lean` is 502 lines, two over the tier-2 limit of 500 that
  `scripts/lint-layout.sh` reports in Phase 7.
- `Summation.lean` was not created. Its content would be `Rounding.foldl_add_error_le` and `pairwise_error_le` in
  `NumLean/Mathlib/Rounding/SumOrders.lean`, which stays by the Phase 1 text, and a scalar-level restatement would
  be a new lemma (rule 10).
- The decisions taken in this phase are in `### Phase 1 decisions`; the IEEE pieces moved out of `Rounding/` are in
  `## IEEE pieces used outside rounding`, and what remains outside with `Rounding` or an error bound in its
  statement is in `## Rounding outside Rounding/`.
- Checks run at the end of the phase: `lake build NumLeanAll Tests` with no warnings, `lake test`,
  `bash Tests/CodegenFixtures/run.sh`, and `scripts/codegen_check.py` on the five `Benchmarks/CBaseline/*.spec.json`
  (the modules `Benchmarks.FmaBenchmark`, `Benchmarks.DoubleDoubleBenchmark`, `Tests.AdaptiveFloatIR`,
  `Benchmarks.SmallTensor.FemQuad` and `P2P` built first, the last two with their `:c.o.export` and
  `:c.o.noexport` targets): all pass.

## Phase 2: `Algebra/` and `Scalar/` [done]

Workflow-step-build: changed

- `Interfaces/Algebra/**` (26 files) → `Algebra/` tier 1 as in the tree: a class file holds the `XOps` and
  `LawfulXOps` classes; the Mathlib bridges (today's `*/Lawful.lean`) → `Algebra/Bridge/` (findings S6).
  `Data/Prod/Algebra/*` → `Algebra/Instances/Prod.lean`. `Interfaces/Algebra/README.md` → `Algebra/README.md`.
- `Interfaces/Algebra/RCLike/Basic.lean` (550) → `Scalar/{RCOps,ROps,ScalarOf}.lean` + lemma files;
  `RCLike/Lawful.lean` → `Scalar/Bridge/RCLike.lean`, its ℝ instances to `Scalar/Real.lean` (S5).
  `Interfaces/{ToReal,RealModel,ComplexModel}` → `Scalar/`.
- Concrete scalars: `Scalar/Float64.lean` etc. show the type and list its instances; `Algebra.lean` tables,
  `Basic`, `Floor`, `CNames`, storage instances, native kernels → `Scalar/Internal/<Scalar>/` (S14, S17).
- `DoubleDouble`, `AdaptiveFloat`: tier 1 one file each (type, operations, the specification statements);
  `InputRange`, `Within` and the other statement files tier 2; `Grow`, `Mul`, `Sum`, `Sign`, `Check` bodies and
  proofs under `Scalar/Internal/` (G9, G12). `AdaptiveFloat/{Scalar,Det}` no longer import `SmallTensor` (G8): the
  small-tensor parts wait for Phase 6 in place.

**Exit criterion:** as Phase 1 without the rounding search; no tier-1 file over 300 lines in the two folders; the
tree recorded.

### Phase 2 decisions

- **Bridges.** The module bridges (`instLawfulModuleOpsOfModule`, `Bridge.instModuleOfOps`) are in
  `Algebra/Bridge/Algebra.lean`, together with the algebra bridges (`instAlgebraOpsOfNormedAlgebra`,
  `Bridge.instAlgebraOfOps`, `Bridge.instNormedAlgebraOfOps`).
- **`NormedLemmas`.** The three lemmas on `LawfulRNorm` (`rnorm_zero`, `rnorm_neg`, `rnorm_nonneg`) are tier-2
  `Algebra/NormedLemmas.lean`; the classes are tier-1 `Algebra/Normed.lean`.
- **ℝ and ℂ.** The algebraic instances of ℝ and ℂ (`ROps ℝ`, `LawfulROps ℝ`, `RCOps ℝ ℂ`, `Axpy` at ℝ and ℂ,
  `LawfulRCOps ℂ`) are in tier-1 `Scalar/Real.lean` itself (phase text, S5): they bind Mathlib's functions and are the
  reference semantics of the rounded scalars. The storage instances of ℝ (`HasDefaultFlatRepr`, `RealModelOps`,
  `ComplexModelOps`) are internal, `Scalar/Internal/Real/{HasFlatRepr,RealModel}.lean`. `Real.lean` cannot import
  them (they import it), so its module docstring lists them and the rounding instances of `Rounding/Instances.lean`.
- **Concrete-scalar listing files.** `Scalar/{Float64,Float32,Complex64,Complex32}.lean` declare nothing: the type is
  in `Internal/<S>/Basic.lean` (phase text). Each shows the type in its docstring, lists the instances with the file
  that has them and imports the internal files.
- **What stays under `Data/Scalars/`.** `FastLiterals.lean` and `Complex64/NativeKernels.lean` stay until the
  lakefile may follow (Phase 7): they are roots of precompiled `lean_lib`s. The tensor-level
  `Complex64/{TensorAlgebra,NativeTensorAlgebra,RealAction}.lean` wait for Phase 4. `AdaptiveFloat/{SmallTensorOps,Det}.lean`
  wait for Phase 6 (below).
- **`Integers`.** `Scalar/Integers.lean` is tier 1 as a whole.
- **`DoubleDouble` and `AdaptiveFloat` are two tier-1 files each**, the type with its operations
  (`Scalar/DoubleDouble.lean`, `Scalar/AdaptiveFloat.lean`) and the specification statements
  (`Scalar/DoubleDoubleSpec.lean`, `Scalar/AdaptiveFloatSpec.lean`): the internal proofs need the definitions, and
  the statements need the proofs; a recursive or large definition (`grow`, `foldComps`, `mul`) cannot be unfolded in
  a statement (Phase 1 limit note).
- **`Internal` namesakes.** A spec theorem that an internal proof uses has its proof as a namesake in
  `NumLean.Internal.<Topic>`, and the tier-1 theorem is `:= Internal.<Topic>.<name> …`. `DoubleDouble`:
  `normalize_spec` (in `Internal/DoubleDouble/Add.lean`, called by `add_spec_of_*` and by `mul_spec`), `mulF_spec`,
  `mul_spec` (`Internal/DoubleDouble/Mul.lean`). `AdaptiveFloat`: `grow_spec`, `size_grow_le`, `onGrid_grow`,
  `magSum_grow_le` (called by `growAll_spec`), `scale_spec` (called by `mulInvariant_step`), and the long proofs
  `sign_eq_sign_eval`, `sum_spec`, `neg_spec`, `mul_spec`, in `Internal/AdaptiveFloat/{Grow,Sign,Sum,Mul}.lean`,
  declared in place as `_root_.NumLean.Internal.AdaptiveFloat.<name>` so that their binders are those of the public
  statement. `eval_eq_zero_iff`, `isNonoverlapping_iff` and `sub_spec` (short, no internal user) moved whole;
  `Internal/AdaptiveFloat/Check.lean` is gone.
- **G13 placements.** `abs_twoSum_snd_le` is in `Internal/DoubleDouble/Add.lean`; the list models `growAll`,
  `scaleParts`, `mulFold`, `mulExponent`, `TwoProdOK` and the `twoProd` facts `abs_fst_add_abs_snd_twoProd_le` and
  `mul_eq_zero_or_exactProductBound_le_of_onGrid` stay in `Internal/AdaptiveFloat/{Sum,Mul}.lean` with the proofs
  that use them; `isNonzero`, `signOf`, `growList`, `grow.loop`, `foldComps.loop` and `growBound`, which do not
  mention the type, are in `Internal/AdaptiveFloat/Loops.lean`, below it. Names do not change (rule 10).
- **`InputRange`** is tier 2 as a whole (`SupportsDegree`, `detMagExp` and `detSize` included).
- **Small-tensor parts of `AdaptiveFloat`.** The `SmallTensorOps` instance (`Data/Scalars/AdaptiveFloat/SmallTensorOps.lean`)
  and `Det.lean` wait in place for Phase 6; `Scalar/AdaptiveFloat/Instances.lean` does not import `SmallTensor`.
- **`Tensor.toCn_apply_eq_toRn` and `Tensor.toRn_zero`** (`Data/Tensor/Algebra/ToRn.lean`) keep
  `[LawfulRoundingROps K]`: a smaller class would change their statements (rule 10). This answers the open point of
  `## Rounding outside Rounding/`.

### Done (Phase 2)

Tree of `NumLean/Algebra/` and `NumLean/Scalar/` (lines from `wc -l`; tier 1 = the contract, tier 2 = lemma and
bridge files, tier 3 = `Internal/`):

```
Algebra/
  Group.lean                  tier 1    92  AddMonoidOps, MonoidOps, AddGroupOps, GroupOps and their Lawful classes
  Ring.lean                   tier 1    49  SemiringOps, RingOps and their Lawful classes
  Field.lean                  tier 1    54  FieldOps, LawfulFieldOps
  Module.lean                 tier 1    52  LawfulModuleOps, Axpy, LawfulAxpy
  VMul.lean                   tier 1    44  VMul
  Normed.lean                 tier 1   151  RNorm, LawfulRNorm(Inner), Normed*Ops, AlgebraOps and their Lawful classes
  NormedLemmas.lean           tier 2    37
  Equiv.lean                  tier 2    36  Group operations along an Equiv
  Bridge/{Group 140, Ring 110, Field 67, Normed 101, Algebra 105}.lean   tier 2   Mathlib bridges, both directions
  Instances/Prod.lean         tier 2   253  the operation classes at X × Y
Scalar/
  ToReal.lean                 tier 1    62  ToReal
  RCOps.lean                  tier 1   184  RCOps, ComplexPairOps, LawfulRCOps
  ScalarOf.lean               tier 1    75  ComplexOf, RealScalarOf, ComplexScalarOf
  ROps.lean                   tier 1   219  ROps, IsFinite, LawfulROps
  Model.lean                  tier 1   109  RealModelOps, ComplexModelOps and their Lawful classes
  Real.lean                   tier 1   204  ROps ℝ, RCOps ℝ ℂ, Axpy, LawfulRCOps ℂ
  Float64.lean                tier 1    27  listing file (declares nothing)
  Float32.lean                tier 1    27  listing file
  Complex64.lean              tier 1    23  listing file
  Complex32.lean              tier 1    22  listing file
  Integers.lean               tier 1    43  storage and SemiringOps instances of the unsigned integers
  DoubleDouble.lean           tier 1   120  DoubleDouble, ofFloat, normalize, add, mulF, mul
  DoubleDoubleSpec.lean       tier 1    86  normalize_spec, add_spec, mulF_spec, mul_spec
  AdaptiveFloat.lean          tier 1   258  AdaptiveFloat, ofFloat, grow, sum, neg, sub, scale, mul, sign
  AdaptiveFloatSpec.lean      tier 1   159  grow_spec, sum_spec, mul_spec, sign_eq_sign_eval, …
  RCOpsLemmas.lean 60, ROpsLemmas.lean 112, RealLemmas.lean 97, DoubleDoubleLemmas.lean 83,
  AdaptiveFloatLemmas.lean 96                                                          tier 2
  Bridge/RCLike.lean          tier 2   281  RCLike ↔ RCOps, rclikeOfRCOps
  AdaptiveFloat/{Within 201, InputRange 192, Instances 74}.lean                        tier 2
  Internal/                   tier 3  3309
    FloatModel.lean 106; Real/ 47; Float64/ 317; Float32/ 297; Complex64/ 337; Complex32/ 338
    DoubleDouble/{Add 288, Mul 298}.lean
    AdaptiveFloat/{Loops 147, Sign 69, Sum 243, Grow 387, Mul 435}.lean
```

- **Tier 1** is 2,060 lines in 21 files (`Algebra/` 442 in 6, `Scalar/` 1,618 in 15); the largest is
  `Scalar/AdaptiveFloat.lean` with 258, so no tier-1 file is over 300. **Tier 2** is 2,045 lines in 17 files
  (`Algebra/` 849, `Scalar/` 1,196). **Internal** is 3,309 lines in 32 files (`AdaptiveFloat/` 1,281,
  `DoubleDouble/` 586, `Complex32/` 338, `Complex64/` 337, `Float64/` 317, `Float32/` 297, `FloatModel` 106,
  `Real/` 47). `Internal/AdaptiveFloat/{Grow,Mul}.lean` (387, 435) are the only files over 300 outside tier 1.
- **Still under `Data/Scalars/`** (914 lines in 8 files): `FastLiterals.lean` (87) and `Complex64/NativeKernels.lean`
  (82), roots of precompiled `lean_lib`s (lakefile, Phase 7); `Complex64.lean` (14, imports the four `Complex64/` files)
  with `Complex64/{TensorAlgebra 93, NativeTensorAlgebra 159, RealAction 104}.lean`, tensor-level, Phase 4;
  `AdaptiveFloat/{Det 349, SmallTensorOps 26}.lean`, which import `SmallTensor`, Phase 6.
- `Interfaces/Algebra/` is gone; its README is `Algebra/README.md`.
- **Docstrings and paths.** Every file under `Algebra/`, `Scalar/` and `Data/Scalars/` starts with a module
  docstring (before `@[expose] public section`) that names no plan rule or phase. A grep for the 85 `.lean` files
  that Phase 2 deleted or renamed (since `dd469e6`) finds no stale path outside `ai/notes` and `perf`. Left for
  Phase 7: three declaration docstrings (`Algebra/Normed.lean` twice, `Algebra/Instances/Prod.lean`) still say
  "design rule N"; they are not module docstrings.
- Checks run at the end of the phase: `lake build NumLeanAll Tests` with no warnings, `lake test`,
  `bash Tests/CodegenFixtures/run.sh`, and `scripts/codegen_check.py` on the five `Benchmarks/CBaseline/*.spec.json`
  (the modules `Benchmarks.FmaBenchmark`, `Benchmarks.DoubleDoubleBenchmark`, `Tests.AdaptiveFloatIR`,
  `Benchmarks.SmallTensor.FemQuad` and `P2P` built first, the last two with their `:c.o.export` and
  `:c.o.noexport` targets): all pass. The type dumps taken at each step (name, type and, for definitions, value and
  inlining attributes) were identical before and after, apart from the `NumLean.Internal.*` namesakes.

## Phase 3: `Index/` and `Loop/` [done]

Workflow-step-build: changed

- `Data/HTuple/**`, `Data/FinHTuple/**`, `Data/Prod/{Order,Fold}`, `Interfaces/{IndexType,TensorIndexType,Order,
  UntypedIndex}`, `Data/Tensor/{Rank,Shape,Index,Layout}` → `Index/` (findings H9, H10, T3, T14). Tier 1 is eight
  files for about 6k lines of source: `HTuple/Basic.lean` (958) gives `HTuple.lean` (profile, type, notation,
  the operations a user calls) and lemma files; the row/column-major bijection proofs, `FinHTupleMap` injectivity
  and range proofs go to `Index/Internal/`.
- `Interfaces/Fold/**`, `Data/HTuple/{Fold,ForAllIn,RangeIterator}`, `Data/Prod/Fold`, `Data/FinHTuple/Fold`,
  `Meta/ForAll/Notation` → `Loop/` as in the tree (H17). The kept fold theory is `Loop/Internal/`.

**Exit criterion:** as Phase 2 for these two folders.

### Phase 3 decisions

- **`numel` and its `@[csimp]` stay in tier 1 (exception to rule 2).** `Index/Range.lean` keeps `numel`, `numelRec`,
  `numelRec_eq_numel`, `numelImpl` and `numel_eq_numelImpl` together (the `csimp` lemma has a 4-line proof, but it
  must be visible in every module that compiles `numel`, so that generated code is unchanged). The `numel_*` simp
  lemmas are in `Index/RangeLemmas.lean`.
- **The `h(..)`/`hp(..)` notation is cut from `Index/HTuple.lean` into `Index/HTupleNotation.lean`.** With the notation
  in, `Index/HTuple.lean` had 370 lines (rule 1: about 300); without it 307 (including its docstring). The notation file is tier 1 (it is
  notation, rule 1) and every former importer of `Data/HTuple/Basic.lean` imports it.
- **`HTuple.Index.toFin_ofFin` stays in tier 1 with its proof (about 22 lines; exception to rule 2).** The tier-1
  `equivFin` uses it, and `ofFin`/`toFin` are recursive, so an `Internal` theorem of the same name could not state it
  (the Phase 1 limit note). It is under Phase 7's 25-line lint threshold.
- **`HTuple.pushTo`, `pushAllTo` and their `*Rec` functions** (run-time descriptor helpers of the native kernels) are in
  `Index/Internal/Descriptor.lean`; they are not part of the contract of `HTuple`.
- **`joinEquiv`** is in `Index/HTupleLemmas.lean` (its proof uses `join_split`, `split_join`).
- **The `grind_htuple_order` tactic files are in `Index/Internal/`** (`GetElemTacticInit.lean`, `GetElemTactic.lean`)
  for now; Phase 6 moves the tactic code to `Tactic/`. `GetElemTactic.lean` imports `Index/HTuple/Order`,
  `Index/RangeLemmas` (`mem_rco_mono`) and `Index/Internal/RowMajor`, so the tactic sees the same lemmas as before.
- **Range membership.** `Range.instMembershipRcoHTuple`, `instMembershipRccHTuple`, `mem_iff_le_lt`, `card` and
  `linearIndex` are in tier-1 `Index/Range.lean`, which therefore imports `Index/HTuple/Order` (the `≤ₑ` and `<ₑ` of
  the membership). `Index/HTuple/{Ops,Algebra}.lean` no longer import `Index/Range{,Lemmas}`: they do not use
  `numel` or the row-major functions, and the import would be a cycle.
- **`FinHTuple`.** `Index/FinHTuple.lean` (223 lines with its docstring) keeps `ext` and `val_mem_zero_shape` (the
  tier-1 definitions `leafEquiv`, `unitEquiv`, `zeroRangeEquiv` use them); the other lemmas are in
  `Index/FinHTupleLemmas.lean`. It imports only Index modules; the modules outside `Index/` that reached the loop
  material through `Data/FinHTuple/Basic` (`Data/FinHTuple/{Fold,FinHTupleMap}`, `Data/SmallTensor/Basic`,
  `Meta/GetElemSetElemLinter`) import the `Data.HTuple` umbrella directly for now. The import closures of all
  modules, before and after, were compared: none lost a module, and no module under `Index/` reaches `Data/HTuple`,
  `Data/FinHTuple`, `Interfaces/Fold`, `Data/Prod` or `Meta/ForAll`.
- **Shape.** `Index/Shape.lean` (238 lines with its docstring) merges `Data/Tensor/{Rank,Shape,Index}.lean` and the
  class part of `Interfaces/TensorIndexType.lean`. It declares no instance (done-when): the
  `Decidable (Shape.SameExceptLeading s t)` instance goes to `Index/ShapeLemmas.lean` with the three `Shape` lemmas,
  and the module docstring lists the instances of `Index/Instances/TensorIndexType.lean`. `Data/Tensor/Layout`,
  `LayoutWalk` and `SmallTensor/Basic`, which reached the loop material through `Data/Tensor/Rank`, import the
  `Data.FinHTuple` umbrella directly for now. `Index/Instances/TensorIndexType.lean` imports `Data/Tensor/Layout`
  (`Tensor.layout_id_fromFin`) until `Tensor.Layout` moves.
- **`HTupleMap` and `Layout`.** `Index/HTupleMap.lean` (tier 1, 176 lines) is the moved `Data/HTuple/HTupleMap.lean`; it is
  separate because `HTupleMap`, `FinHTupleMap` and `Tensor.Layout` together exceed 300 lines. `Index/Layout.lean`
  (tier 1, 156 lines) holds the structure `FinHTupleMap`, its evaluation, the `get_tensor_elem_tactic` extension and the
  predicates (`Injective`, `Bijective`, `range`, `rangeNat`, `indexFun`, `rangeNatInv`). The constructors with their
  `eval_*` lemmas (244 lines) would make it exceed 300 lines, so they are cut by topic into the tier-1
  `Index/LayoutConstructors.lean` (269 lines). The `injective_*`/`bijective_*` theorems are in
  `Index/Internal/LayoutInjective.lean`, the lemmas on ranges in `Index/Internal/LayoutRange.lean`. Former importers of
  `Data/FinHTuple/FinHTupleMap.lean` import all four; `Tests/ForAllNotation` and `Tests/HTupleCoercions`, which reached
  the loop material through it, import the `Data.HTuple` umbrella directly for now.
- **`Tensor.Layout`.** `abbrev Tensor.Layout` with its docstring is in `Index/Layout.lean` (201 lines). `Layout.id`,
  `rowMajor`, `colMajor`, `contiguous1D` and `swap` are `FinHTupleMap` constructors: they are in
  `Index/LayoutConstructors.lean` (294 lines), because `Index/Layout.lean` cannot import it. The three lemmas on
  `Layout.id` are in the tier-2 `Index/LayoutLemmas.lean`, `Layout.pushTo` and `offsetUSize` in
  `Index/Internal/Descriptor.lean` (unchanged). None of the `FinHTupleMap` simp lemmas `eval_mk`, `evalFin_val`,
  `getElem_val`, `getElem_isLt` moves to `LayoutLemmas.lean`: the constructors (`eval_point`) and
  `Internal/LayoutInjective.lean` use them, and both come before `LayoutLemmas.lean`. `Index/Instances/TensorIndexType.lean`
  imports `Index/LayoutLemmas` (so `Layout.id` and the lemmas stay in the closure of its importers). The modules
  that reached the loop material through `Data/Tensor/Layout` (`Data/Vector/{LayoutMap,TensorType,TensorScatter,
  TensorAlgebra/Core,TensorAlgebra/Lemmas}`, `Interfaces/TensorType`) import `Data.FinHTuple` directly for now.
- **`Loop/` start.** `Loop/Fold.lean` (tier 1, whole, 50 lines) is the moved `Interfaces/Fold/Basic.lean`. `Loop/Range.lean`
  (tier 1, 135 lines) has `RcoNativeStep`, `LawfulRcoNativeStep`, `rcoNativeEntriesFrom`, `rcoNativeEntries` and
  `FinRangeView` with `fromFin`, `toFin`, `fold_eq_fin_foldl`, `ofEntries`; the run-time loop, the `Std.Rco` instances
  and the scalar `RcoNativeStep` instances are in `Loop/Internal/RcoNative.lean`, the view laws, `finViewNat` and
  `Fin.equivZeroRange` in `Loop/RangeLemmas.lean`. In the declaration dump one auxiliary proof term of
  `instFoldRcoNative` is `_proof_2` instead of the shared `rcoNativeEntries._proof_1` (it now lives in another module);
  no run-time code changes. The `Interfaces/Fold.lean` umbrella and the other former importers import all pieces.
- **`for_all`.** `Loop/ForAll.lean` (tier 1, 112 lines) has `ForAllIn'`, `LawfulForAllIn'`, the syntax `forAllKeyword` and
  `doForAll` and the registered handlers; `Loop/Internal/ForAllElab.lean` has the meta helpers
  (`mkMProdMkN`, `expandForAllPattern`, `expandForAllFinBinder`, `forAllControlInfo`, `elabDoForAllCore` and the two
  private ones) and `Loop/Internal/ForAllRcoNative.lean` the macro `rco_native_mprod_loop`, its five uses and the
  base `Std.Rco` instances. The cut is as in the step; `ForAllElab.lean` needs `public meta import Lean` (the
  helpers are `meta` and the old module got Lean's meta imports through `Interfaces.Fold`). Importers of
  `Meta/ForAll/Notation.lean` that reached the `Interfaces.Fold` umbrella through it (`Data/Tensor/Basic`,
  `Data/Vector/LayoutMap`) import `Interfaces.Fold` directly for now.
- **`Loop/` is done (Phase 3).** `NumLean/Loop.lean` is the generated topic umbrella (rule 9: every `Loop/**` module, nothing
  else, filled by `scripts/fix-imports.sh`). It replaces `Meta/ForAll.lean` as the loop entry point. The umbrellas
  `Data/HTuple.lean`, `Data/FinHTuple.lean`, `Data/Prod.lean`, `Interfaces/Fold.lean` and `Meta/ForAll.lean` are
  deleted, with their `HAND_KEPT` entries. Their importers import `NumLean.Loop` and the specific `Index/` modules.
  The import lists were chosen by a script: it replaced each umbrella by its imports (the `Index/` modules
  explicitly, the loop modules as `NumLean.Loop`), then dropped every added import whose removal did not change the
  import closure (compared with the closure before the step, with the moved modules renamed). No module lost a module.
  `Data/HTuple/{Fold,ForAllIn}`, `Data/Prod/Fold` and `Data/FinHTuple/Fold` are `Loop/Internal/{HTupleFold,
  HTupleForAllIn,ProdFold}.lean` and the tier-2 `Loop/HTupleRangeLemmas.lean`; `Loop/HTupleRange.lean`'s docstring lists
  their instances.
- **`Index/Instances/`** holds the instances that a reader should know exist but that are routine to build (rule 4):
  `IndexType` for `Fin`, `Unit` and products (`Instances/IndexType.lean`), the orders and operation classes at products
  (`Instances/Prod.lean`, from `Data/Prod/Order.lean`) and the `TensorIndexType`/`RowMajor` instances
  (`Instances/TensorIndexType.lean`, with the `Tensor.layout_id_fromFin` lemma, so it imports `Index/LayoutLemmas`).
  The class files list them in their docstrings.
- **Tier-1 count.** The plan estimated eight tier-1 files for `Index/`; there are 11, because the notation
  (`HTupleNotation`), `HTupleMap` and `LayoutConstructors` were cut by topic to keep every file within about 300 lines
  (rule 12: a total above the estimate is not a reason to stop while every file is within the limit). The only tier-1 file
  above 300 is `Index/HTuple.lean` with 307 lines, of which 22 are its module docstring.
- Split of `Data/HTuple/Basic.lean`: the type dump (name, type, value, attributes: simp, inline, reducibility,
  instance, `csimp`) of its 253 public declarations is identical to the union of the dumps of the seven new
  modules (apart from the auxiliary `match_N` and `eq_N` names).
- **`Loop/HTupleRange.lean` stays one tier-1 file (about 260 lines), with `.enum` in it.** The profile classes
  (`ForInProfile`, `FoldProfile`, `EnumForInProfile`) and their one-line structural instances are the loop API; moving
  them to `Internal/` would make every user import an Internal file. `Std.Rco.HasEnum` and `Std.Rco.enum` (from
  `Data/RangeEnum.lean`) sit before the namespace `NumLean`, in front of the `.enum` part that uses them.

### Done (Phase 3)

Tree of `NumLean/Index/` and `NumLean/Loop/` (lines from `wc -l`; tier 1 = the contract, tier 2 = lemma and instance
files, tier 3 = `Internal/`):

```
Index/
  IndexType.lean              tier 1    84  IndexType (class), toFin/fromFin
  Order.lean                  tier 1   234  LexOrder, ColexOrder, ElementwiseOrder, the relations and notation
  UntypedIndex.lean           tier 1    62  UntypedIndex
  HTuple.lean                 tier 1   307  HTuple.Profile, HTuple, decEq, map, dot, toList, Index, ofFn, get, set, join, split
  HTupleNotation.lean         tier 1   102  the h(..) and hp(..) syntax, macros, unexpanders
  Range.lean                  tier 1   147  numel (+ csimp), row/column-major index and stride, range membership, card, linearIndex
  HTupleMap.lean              tier 1   176  HTupleMap and its constructors
  FinHTuple.lean              tier 1   223  FinHTuple, equivFin, zeroRangeEquiv, toFin/ofFin at a leaf
  Shape.lean                  tier 1   238  Tensor.Rank/Shape/Index, TensorIndexType(OfRank), RowMajor (classes)
  Layout.lean                 tier 1   201  FinHTupleMap, eval, tactic extension, Injective, range, Tensor.Layout
  LayoutConstructors.lean     tier 1   294  id, const, comp, strided1D, rowMajorMap, pair, cast, … and Tensor.Layout.id, swap
  HTupleLemmas 317, RangeLemmas 238, FinHTupleLemmas 118, ShapeLemmas 48, LayoutLemmas 34    tier 2
  HTuple/{Ops 162, Algebra 476, Order 347, Refines 319}.lean                                  tier 2
  Instances/{IndexType 130, Prod 107, TensorIndexType 220}.lean                               tier 2
  Internal/                   tier 3   915
    Descriptor 79; GetElemTacticInit 20; GetElemTactic 36; RowMajor 158; Pretty 107;
    LayoutInjective 262; LayoutRange 253
Loop.lean                     topic umbrella (generated)  30
Loop/
  Fold.lean                   tier 1    50  FoldEntries, Fold, entries, LawfulFold
  Range.lean                  tier 1   134  RcoNativeStep, LawfulRcoNativeStep, rcoNativeEntries, FinRangeView
  ForAll.lean                 tier 1   112  ForAllIn', LawfulForAllIn', the for_all/for_all_fast syntax and handlers
  HTupleRange.lean            tier 1   269  loops over HTuple ranges, Std.Rco.HasEnum, enum
  FoldLemmas 216, RangeLemmas 141, RangeIso 166, HTupleRangeLemmas 122                         tier 2
  Internal/                   tier 3  1413
    RcoNative 255; Commute 68; Embedding 188; Filter 40; ForAllElab 180; ForAllRcoNative 138;
    HTupleFold 235; HTupleForAllIn 165; ProdFold 144
```

- **Tier 1** is 2,633 lines in 15 files (`Index/` 2,068 in 11, `Loop/` 565 in 4); the largest are `Index/HTuple.lean` (307,
  with a 22-line docstring) and `Index/LayoutConstructors.lean` (294), so no tier-1 file is over about 300. **Tier 2**
  is 3,161 lines in 16 files (`Index/` 2,516 in 12, `Loop/` 645 in 4); no file is over 500. **Internal** is 2,328
  lines in 16 files (`Index/` 915 in 7, `Loop/` 1,413 in 9); no file is over 300.
- **Files over 300 outside tier 1:** `Index/HTuple/Algebra.lean` (476), `Index/HTuple/Order.lean` (347),
  `Index/HTuple/Refines.lean` (319) and `Index/HTupleLemmas.lean` (317), all tier 2 and within the limit of 500.
- **None of the source paths of the phase exists** (`Data/HTuple/**`, `Data/FinHTuple/**`, `Data/Prod/{Order,Fold}`,
  `Data/Prod.lean`, `Data/RangeEnum.lean`, `Interfaces/{IndexType,TensorIndexType,Order,UntypedIndex}`,
  `Interfaces/Fold/**`, `Interfaces/Fold.lean`, `Data/Tensor/{Rank,Shape,Index,Layout}`, `Meta/ForAll/**`,
  `Meta/ForAll.lean`). No file under `Index/` imports a `Loop/` module.
- **Docstrings and paths.** Every file under `Index/` and `Loop/` starts with a module docstring (before
  `@[expose] public section`); a grep for the old modules finds no stale path outside `ai/notes` and `perf`. The
  syntax kind and namespace `NumLean.Meta.ForAll` stay by the plan.
- **Importers of `NumLean.Loop` outside `Loop/`** (the loop material they reached through the deleted umbrellas):
  `Data/SmallTensor/Basic`, `Data/Tensor/{Basic,LayoutWalk}`, `Data/Vector/TensorScatter`,
  `Meta/GetElemSetElemLinter`, `Tests/{ForAllNotation,HTupleGetElemTactic}`. The other modules that used an umbrella import
  the specific `Loop/` or `Index/` modules that keep their import closure (checked by a script, see
  `### Phase 3 decisions`).
- Checks run at the end of the phase: `lake build NumLeanAll Tests` with no warnings (3968 jobs), `lake test`
  (passes), `bash Tests/CodegenFixtures/run.sh` (passes), `scripts/codegen_check.py` on the five
  `Benchmarks/CBaseline/*.spec.json` (the modules `Benchmarks.FmaBenchmark`, `Benchmarks.DoubleDoubleBenchmark`,
  `Tests.AdaptiveFloatIR`, `Benchmarks.SmallTensor.FemQuad` and `P2P` built first, the last two with their
  `:c.o.export` and `:c.o.noexport` targets): all five exit 0 (adaptive float 19 functions, double-double 10, fma 55,
  small-tensor FEM 3, P2P 2, none with a violation), and `Benchmarks.ForAllBenchmark` and
  `Benchmarks.FloatArrayTensorBenchmark` build. The declaration dumps taken at each step (name, type and, for
  definitions, value and attributes) were identical before and after, apart from auxiliary `match_N`/`eq_N`/`_proof_N`
  names (see `### Phase 3 decisions`); s1, s3, s10 and s12 took none (whole-file moves or whole-declaration cuts), and
  s14 (module docstrings only) and s15 (no Lean file changed) needed none. The import closures of all modules were
  compared before and after in s5, s6, s7, s8, s9, s11 and s13; s10 and s12 rewrote importers with `sed` and checked
  them with targeted `lake build`s instead.

## Phase 4: `Storage/` and `Interface/` [done]

Workflow-step-build: changed

- `Interfaces/ByteRepr.lean`, `Data/ByteRepr/**`, `Interfaces/HasFlatRepr/**`, `Data/Buffer/**` (without its tensor
  kernels), `Interfaces/{SetElem,CopyInto}` → `Storage/`. `Buffer/InPlace.lean` (896) and `Ops.lean` (640): the
  operations with signatures and docstrings in `Buffer.lean`, their lemmas in `BufferLemmas`, loops and invariants
  in `Storage/Internal/` (T5, T10, T16).
- `Interfaces/{ArrayType,TensorType,TensorScatter,TensorAlgebra,TensorKernel,ComplexTensorKernel}` →
  `Interface/`; the 55 theorems of `ArrayType.lean` and the entry lemmas of `TensorAlgebra.lean` → tier 2 (A4).
- `Data/Vector/{TensorType*,TensorScatter,TensorAlgebra/**,LayoutMap}` → `Interface/Spec/` (A14, T13);
  `Data/Vector/{Ops,Algebra}` → `NumLean/Mathlib/` or `Algebra/Instances/` by content.
- `Data/ArrayType/**` (without the rounding files), `Data/Tensor/LayoutWalk.lean`, `Data/Buffer/{ArrayType,
  TensorKernel}`, the `Array` instance, `Data/Scalars/Complex64/{TensorAlgebra,NativeTensorAlgebra,RealAction}` →
  `Interface/Host/Internal/`; `Interface/Host.lean` lists the instances (T8, A12).

**Exit criterion:** as Phase 2; `Interface/` tier 1 is readable by an implementer without opening `Internal/`
(every class method has a docstring or a law that refers to `Interface/Spec/`).

### Phase 4 decisions

- **`Interfaces/ArrayType.lean` (55 theorems) is split in three:** tier 1 `Interface/ArrayType.lean` (module docstring,
  `ArrayType.flatten`, the class, the `attribute [simp]` block; no theorem), tier 2 `Interface/ArrayTypeLemmas.lean`, and
  `Interface/Host/Internal/Array.lean` (the `ArrayType (Array K) K` instance). The three `copyRangeLoop` lemmas
  (`size_copyRangeLoop`, `getElem_copyRangeLoop`, `copyRangeLoop_zero`) are the invariants of the `Array` instance's loop
  and go with it, so 52 of the 55 theorems are tier 2 (`flatten_block_index`, `toArray_size_ofFnBlocks_default`,
  `getElem_toArray_ofFnBlocks_default` and the `namespace ArrayType` block `toArray_injective` … `get_congr`).
- **Importers of the old module** (`Data/SmallTensor/Packed`, `Data/Buffer/ArrayType`, `Data/Buffer/InPlace`,
  `Data/Tensor/Basic`, `Scalar/Model`, `Interfaces/HasFlatRepr/Basic`, `Tests/ArrayType`) import all three new modules, so
  that their import closure and the `Array` instance stay visible.
- **`ByteRepr` is split in `Storage/`.** Tier 1 `Storage/ByteRepr.lean` has the class, `byteSize`, `alignOf`, `roundUp`
  with `roundUpImpl` and the `@[csimp]` lemma `roundUp_eq_roundUpImpl` (the csimp stays in tier 1, like `numel`'s in
  Phase 3, because it must be visible wherever `roundUp` is compiled), `Uninitialized` and the builder `ofEquiv`;
  tier 2 `Storage/ByteReprLemmas.lean` has `size_uwrite`, `read_congr`, `read_eq_of_offset_eq`, `read_write_of_disjoint`
  and the six `roundUp` lemmas. The element access that `Buffer` uses (`ureadElem`, `uwriteElem`, `readElem`, `writeElem`
  with their `unsafe` `*Impl` bodies and three lemmas) is `Storage/Internal/ByteReprElem.lean`; the C layout of products
  (`prodSize` … the instance `ByteRepr (X × Y)`) is `Storage/Internal/ByteReprProd.lean`; the scalar instances are
  `Storage/Internal/ByteReprScalars.lean` (from `Data/ByteRepr/Scalars.lean`) and the lemmas of the native accessors
  are `Storage/Internal/NativeLemmas.lean` (from `Data/ByteRepr/Lemmas.lean`). The `unsafe` bodies stay with their
  `implemented_by` definitions, so both are internal.
- **`Data/ByteRepr/Native.lean` stays where it is.** It is the root of the precompiled `lean_lib NumLean.Data.ByteRepr.Native`
  (the lakefile is not changed); it moves in Phase 7, as `FastLiterals` and `NativeKernels` did in Phase 2. The umbrella
  `Data/ByteRepr.lean` is deleted, with its `HAND_KEPT` entry; its importer `Data/Buffer/Basic` imports the modules it
  stood for, and the other importers of the moved modules import the replacements that keep their import closure.

- **`Data/Vector/Basic.lean` goes to `Storage/SetElem.lean`.** Its two instances (`SetElem (Vector α n) Nat α …`,
  `LawfulSetElem (Vector α n) Nat`) sit at the end of `Storage/SetElem.lean`, next to the `Fin n` instances, with the
  `Init.Data.Vector.{Lemmas,OfFn,Zip}` imports; the trailing empty `namespace Vector` is dropped. `Interfaces/CopyInto.lean`
  becomes `Storage/CopyInto.lean`; the theorem `setElem_fin` stays with its instance in tier 1 (a whole-file move). Tier-1 files of `Index/` and `Loop/` import `Storage/SetElem.lean`, which imports only
  `Lean` and `Init`, so there is no cycle.
- **`Interfaces/HasFlatRepr/` is split and moved (T10).** Tier 1 `Storage/HasFlatRepr.lean` has the bound lemmas, the
  classes `HasFlatRepr` and `HasDefaultFlatRepr`, the `attribute [simp]` block and the scalar instance
  `HasFlatRepr R Rs 1`; tier 2 `Storage/HasFlatReprLemmas.lean` has the other theorems of `Basic.lean`. `Lawful.lean`
  and `Equiv.lean` move to `Storage/HasFlatRepr/`, `Sigma.lean` to `Storage/HasFlatRepr/Instances.lean`; the product
  encoding (`Prod.lean`), `OfFlatFn.lean` and `Deriving.lean` move to `Storage/Internal/{HasFlatReprProd,OfFlatFn,
  HasFlatReprDeriving}.lean`. `Basic.lean`, the directory and the umbrella `Interfaces/HasFlatRepr.lean` are deleted
  (the umbrella's importer `Scalar/Internal/Real/HasFlatRepr` imports the eight new modules); importers of `Basic` import
  `Storage/HasFlatRepr` and `Storage/HasFlatReprLemmas`, which keeps their import closure (checked by a script).
- **Exception to rule 4: the scalar instance `HasFlatRepr R Rs 1` stays in tier 1.** Every importer of the class uses it;
  in `HasFlatRepr/Instances.lean` it would put the product and sigma instances (`ProdFold`, `Data.Sigma`) into the closure
  of all of them. Its `simp`-based proofs are unchanged; because the tier-2 simp lemmas (`fromVector_toVector`, …) are
  not in scope in tier 1, the auxiliary proofs `HasFlatRepr.instOfNatNat._proof_N` are numbered one higher from
  `_proof_16` on (same statements), and the auxiliary lemma `GetElem.getElem.hcongr_8` is generated in
  `Storage/HasFlatRepr.lean`; every other constant of the declaration dump is identical.
- **`Buffer` is cut by topic into three tier-1 files (rule 1).** The operations of `Data/Buffer/{Basic,Ops,InPlace}.lean`
  are about 550 lines together, and their bodies need byte helpers that themselves need the type and `Buffer.Rel`, so one
  `Buffer.lean` with `Internal/` files before it is not possible. `Storage/Buffer.lean` has the type, element access and
  conversions (`Rel`, `Buffer`, `ofByteArray`, `size`, `liftIdx`, `liftSize`, `get`, `uget`, `toArray`, `ofArray`,
  `emptyWithCapacity`, `unsafeToByteArray`, `getD`, `get!`, `getNat!`); `Storage/BufferOps.lean` the updates and
  size-changing operations; `Storage/BufferBuild.lean` construction and maps; each has its `*Lemmas.lean` and the loops in
  `Storage/Internal/`. `Storage/BufferLemmas.lean` has the `Inhabited` and `Repr` instances (routine, rule 4) and every
  theorem of `Basic.lean` (nothing in `Storage/Buffer.lean` is a theorem).
- **The run-time bodies `getDImpl`, `getBangImpl` and `getNatBangImpl` stay in `Storage/Buffer.lean`,** directly before
  their `@[implemented_by]` definitions (an exception to rule 3, like `growImpl` in `Scalar/AdaptiveFloat.lean`): they
  take a `Buffer` and use `unsafeToByteArray`, which this file defines, so no `Internal/` file can come between the type
  and them.

- **`Data/Buffer/Ops.lean` is split into `Storage/BufferOps.lean`, `Storage/BufferOpsLemmas.lean` and
  `Storage/Internal/BufferOps.lean` (T5).** The internal file has the byte helpers with their laws (`trimBytes`, `pushBytes`,
  `popBytes`, `appendBytes`, `extractBytes`, `copyRangeBytes`, the `rel_*` lemmas) and the run-time body `setBangImpl`; tier 1 has
  the ten operations (`set`, `set!`, `uset`, `swap`, `push`, `reserve`, `pop`, `append`, `extract`, `copyRange`) with their
  docstrings; tier 2 has all laws and the `*_ofByteArray` equations. The only theorem in tier 1 is `set_ofByteArray`, which the
  body of `swap` uses (its proof of the new bound). `Buffer.ind`, which the bodies of `swap`, `append` and `copyRange` use, is in
  `Storage/BufferLemmas.lean`. The importers `Data/Buffer/InPlace` and the umbrella `Data/Buffer.lean` import the three new files.

- **`Data/Buffer/InPlace.lean` is split into `Storage/BufferBuild.lean`, `Storage/BufferBuildLemmas.lean` and three internal
  files (T5).** Tier 1 has `toUninit`, `uninit`, `size_uninit` (the bodies of `ofUFn`, `ofFn`, `map`, `zipWith`, `replicate` and
  `ofFnBlocks` use it; the only theorem in tier 1), `ofUFnInPlace`, `ofFnInPlace`, `ofUFn`, `ofFn`, `replicateInPlace`, the
  in-place maps `mapUIdxInPlace`, `mapIdxInPlace`, `mapInPlace`, `zipWithInPlace`, `map`, `zipWith`, `replicate`,
  `ofFnBlocksInPlace` and `ofFnBlocks`; tier 2 has `uninit_ext`, `size_toUninit` and the laws of these operations. The loops,
  invariants and `unsafe` bodies (612 lines) are cut by the three topics of the step into
  `Storage/Internal/BufferBuild.lean` (`uninitImpl` and the fill with a function of the index),
  `Storage/Internal/BufferBuildMap.lean` (the maps that reuse the memory, `mapIdxInPlaceGen` with its two laws) and
  `Storage/Internal/BufferBuildBlocks.lean` (the block-wise construction); no definition that tier 1 provides was needed by an
  internal piece. The declaration dump is identical except that auxiliary `_proof_N` lemmas (the extracted `lcProof` terms of the
  `unsafe` bodies) and `PSigma.casesOn._arg_pusher` are now generated once per module instead of once for the whole file, so the
  numbering changes and a few more of them exist; the definitions refer to the same statements.

- **The `Vector` specifications move to `Interface/Spec/` (A14, T13).** `Data/Vector/LayoutMap.lean` →
  `Interface/Spec/LayoutMap.lean` (`Tensor.Layout.map`, `map₂`) with `LayoutMapLemmas.lean` (`Fold.fold_layout_ext`,
  `getElem_map`, the private `ne_apply_of_disjoint_range`, `getElem_map₂`); `Data/Vector/TensorType.lean` and
  `Data/Vector/TensorType/CopyGather.lean` → `Interface/Spec/TensorType.lean` (`copySlice`, `copySliceSelf`, `swapSliceSelf`,
  `copyGather`) with `TensorTypeLemmas.lean`; `Data/Vector/TensorScatter.lean` → `Interface/Spec/TensorScatter.lean` (the four
  definitions) with `TensorScatterLemmas.lean`. `LayoutMap` is a fifth `Spec/` file: the building block of the other
  specifications (`map₂` is the body of `copySliceSelf` and `swapSliceSelf`). Importers of the old modules import the two
  files that replace each (closure checked by a script); `Data/Vector.lean` stays hand-kept and now imports `Interface.Spec.*`
  from outside its directory.
  The declaration dump is identical except that the bound `destination.2 : destination.1 < m` in the statements of
  `getElem_tensorScatterAdd` and `tensorScatterAddAt_eq_initial_add_contributionSum` is an auxiliary `_proof_N` lemma of the
  lemma file now, not the one of `tensorScatterAddAt` (same statement; the new aux lemmas are per module).

- **`Data/Vector/TensorAlgebra/**` moves to `Interface/Spec/` (A14).** `Core.lean` is cut into `Spec/TensorAlgebra.lean` (the
  definitions `tensorSum`, `tensorAxpy`, `tensorAxpySelf`, `tensorScal`, `tensorDot`, `tensorMul`, `tensorGemv`, `tensorGer`,
  `tensorGemm`, `tensorGemvNew`, `tensorGemmNew`) and `Spec/TensorKernel.lean` (`tensorMap`, `tensorZip`, the specification of the
  kernel-map classes); `Lemmas.lean` into `Spec/TensorAlgebraLemmas.lean` and `Spec/TensorKernelLemmas.lean` (`getElem_tensorMap`,
  `getElem_tensorZip` and their `_eval` forms); `Foldl.lean` moves whole to `Spec/TensorAlgebraFoldl.lean`. It stays a separate
  tier-2 file: with it, `TensorAlgebraLemmas` would have about 530 lines. `TensorAlgebraFoldl` imports both lemma files, so its
  importers (the rounding host proofs and the tensor kernels) keep the closure of the old `Foldl`. The umbrella
  `Data/Vector/TensorAlgebra.lean` and the directory are deleted, and `Data/Vector.lean` imports the five modules; its
  `HAND_KEPT` entry now says that it imports `Interface.Spec.*` from outside its directory.
  The declaration dump is identical except for auxiliary `_proof_N` lemmas: `tensorMap`, `tensorZip` and `getElem_tensorMap_eval`
  now have their own (they reused `tensorAxpy._proof_N` and `tensorSum_eq_sum._proof_N` within the old module); same statements.
- **`Data/Vector/{Ops,Algebra}.lean` are placed by content; `Data/Vector/` and its umbrella `Data/Vector.lean` are
  deleted.** The `One (Vector α n)` instance, `attribute [instance] Vector.instMul`, `attribute [simp] Vector.getElem_mul`,
  `getElem_instOne` and all of `Algebra.lean` (`npow`, `toFn` and its lemmas, `toFnAddMonoidHom`, the transferred Mathlib
  instances) go to `NumLean/Mathlib/Data/Vector/Algebra.lean`, which imports only Mathlib. The six order instances on
  `ElementwiseOrder`, `LexOrder` and `ColexOrder (Vector α n)` need `Index/Order`, so they go to
  `Index/Instances/Vector.lean`, next to the orders of products in `Index/Instances/Prod.lean`. `Tests/HTupleRangeRank3`
  imports what the umbrella gave it.
- **Tensor classes in `Interface/`.** `Interfaces/{TensorType,TensorScatter,TensorKernel,ComplexTensorKernel}.lean` are
  whole moves to `Interface/`. Their short entry lemmas stay with them: the phase text sends to tier 2 only those of
  `ArrayType` and `TensorAlgebra`. `Interfaces/TensorAlgebra.lean` (590 lines) is cut at `namespace TensorRingOps`:
  `Interface/TensorAlgebra.lean` (tier 1, 241 lines: docstring, `TensorRingOps`, `LawfulTensorRingOps`) and
  `Interface/TensorAlgebraLemmas.lean` (tier 2: every lemma of the namespace). The importers of the old module import both.
- **`Complex64` native tensor instances** `Data/Scalars/Complex64/{TensorAlgebra,NativeTensorAlgebra,RealAction}.lean` move
  as whole files to `Interface/Host/Internal/Complex64/`. The merge and deduplication of finding A12 are not made: they
  would change declarations (rule 10). `Data/Scalars/Complex64/NativeKernels.lean` stays, being the root of the precompiled
  `lean_lib NumLean.Data.Scalars.Complex64.NativeKernels`; the lakefile changes in Phase 7. The umbrella
  `Data/Scalars/Complex64.lean` (which would import only `NativeKernels`) is deleted; the regenerated `Data/Scalars.lean`
  imports `NativeKernels` directly and no longer reaches the moved modules (nothing imports `Data/Scalars.lean` but the
  root `NumLean.lean`).
- **`Interface/Host.lean`** is a tier-1 listing file that declares nothing: its docstring lists every host instance with its
  storage, file and what it runs, and `scripts/fix-imports.sh` fills its imports with every `Interface/Host/Internal/**`
  module.
- **Readability of `Interface/` tier 1 (docstrings only).** Every class docstring of `Interface/*.lean` names the
  `Interface/Spec/` file of its specification and points to `Interface/Host.lean` for the instances; `ArrayType`'s
  specification is its own view `toArray`, so its law fields (`get_eq`, `toArray_set`, …) are stated against `toArray`
  and not against a `Vector.*` definition. `ArrayType`'s data fields all have a docstring, as has
  `TensorScatterAddOps.tensorScatterAdd`; every `def` of the tier-1 `Interface/Spec/` files has one. No statement in a
  tier-1 file of `Interface/` outside `Host/` mentions a declaration of an `Internal/` module: the only mentions of
  `Internal/` paths were in the module docstring of `ArrayType.lean`, now replaced by a pointer to `Interface/Host.lean`.
- **The generic `TensorType` host instance has `low` priority (found by the final build).** After the moves, the import order
  of `NumLean.lean` reaches `Interface/Host/Internal/TensorType.lean` after `Scalar/Model.lean`, and instance search for
  `TensorType Ks` with a `ComplexModelOps R K Ks` in scope returned the generic instance instead of the model's field
  `ComplexModelOps.toTensorType` (`Tests/ComplexModelDiamonds`, line 141). Before the phase the generic instance happened to be
  registered first. It now says `(priority := low)`, like the other generic instances of `Interface/Host/Internal/`
  (`TensorRingOps`, `TensorScatterAddOps`, `TensorKernelOps`, `ComplexTensorKernelOps`), so that a storage-specific instance wins
  whatever the order of the imports; the docstring of `Interface/Host.lean` no longer lists `TensorType` as the exception. No
  statement changes.
- **Placement summary.** `Interfaces/{ByteRepr,SetElem,CopyInto}`, `Interfaces/HasFlatRepr/**`, `Data/ByteRepr/**` (except `Native`)
  and `Data/Buffer/**` (with `Data/Vector/Basic`) → `Storage/`; `Interfaces/{ArrayType,TensorType,TensorScatter,TensorAlgebra,
  TensorKernel,ComplexTensorKernel}` → `Interface/`; `Data/Vector/{LayoutMap,TensorType*,TensorScatter,TensorAlgebra/**}` →
  `Interface/Spec/`; `Data/Vector/{Ops,Algebra}` → `Mathlib/Data/Vector/Algebra.lean` and `Index/Instances/Vector.lean`;
  `Data/ArrayType/**`, `Data/Tensor/LayoutWalk`, `Data/Buffer/{ArrayType,TensorKernel}`, the `Array` instance and
  `Data/Scalars/Complex64/{TensorAlgebra,NativeTensorAlgebra,RealAction}` → `Interface/Host/Internal/`. The two precompiled
  roots stay: `Data/ByteRepr/Native.lean` and `Data/Scalars/Complex64/NativeKernels.lean` (Phase 7).
- **Tier-3 file over 500.** `Interface/Host/Internal/StridedTensorAlgebra.lean` (515 lines, a whole-file move) and
  `Interface/Host/Internal/TensorAlgebra.lean` (410) are the walk loops of the generic `TensorRingOps` instance; they are not
  cut: they are definitions and loops with `unsafe` bodies next to their `implemented_by` definitions, which stay together
  (rule 3), and the step moved them whole. Phase 5 and 6 do not touch them.

### Done (Phase 4)

Tree of `NumLean/Storage/` and `NumLean/Interface/` (lines from `wc -l`; tier 1 = the contract, tier 2 = lemma and instance
files, tier 3 = `Internal/`), with the two files that Phase 4 created outside them:

```
Storage/
  ByteRepr.lean               tier 1   168  ByteRepr (class), byteSize, alignOf, roundUp (+ csimp), Uninitialized, ofEquiv
  Buffer.lean                 tier 1   189  Buffer type, Rel, liftIdx/liftSize, get/uget, toArray/ofArray, getD/get!/getNat!
  BufferOps.lean              tier 1   156  set, set!, uset, swap, push, reserve, pop, append, extract, copyRange
  BufferBuild.lean            tier 1   155  uninit, ofFn, ofUFn, replicate, in-place and allocating maps, ofFnBlocks
  HasFlatRepr.lean            tier 1   211  HasFlatRepr, HasDefaultFlatRepr, the scalar instance
  SetElem.lean                tier 1   130  SetElem, LawfulSetElem and the Fin and Vector instances
  CopyInto.lean               tier 1    45  CopyInto
  ByteReprLemmas 90, BufferLemmas 185, BufferOpsLemmas 260, BufferBuildLemmas 219, HasFlatReprLemmas 201   tier 2
  HasFlatRepr/{Lawful 172, Equiv 87, Instances 31}.lean                                                     tier 2
  Internal/                   tier 3  2491
    ByteReprElem 96; ByteReprProd 147; ByteReprScalars 140; NativeLemmas 310; BufferOps 284; BufferBuild 207;
    BufferBuildMap 210; BufferBuildBlocks 244; HasFlatReprProd 262; HasFlatReprDeriving 292; OfFlatFn 299
Interface/
  ArrayType.lean              tier 1   159  ArrayType (class), flatten
  TensorType.lean             tier 1   160  TensorType
  TensorScatter.lean          tier 1    52  TensorScatterAddOps and its lawful class
  TensorAlgebra.lean          tier 1   246  TensorRingOps, LawfulTensorRingOps
  TensorKernel.lean           tier 1   185  TensorKernelOps, LawfulTensorKernelOps
  ComplexTensorKernel.lean    tier 1   204  ComplexTensorKernelOps and its lawful class
  Host.lean                   tier 1    57  listing of the host instances (declares nothing)
  Spec/{LayoutMap 76, TensorType 93, TensorScatter 80, TensorAlgebra 201, TensorKernel 53}.lean                tier 1
  ArrayTypeLemmas 293, TensorAlgebraLemmas 372                                                                tier 2
  Spec/{LayoutMapLemmas 222, TensorTypeLemmas 115, TensorScatterLemmas 93, TensorAlgebraLemmas 393,
        TensorKernelLemmas 73, TensorAlgebraFoldl 144}.lean                                                   tier 2
  Host/Internal/              tier 3  2455
    Array 121; Buffer 67; BufferTensorKernel 108; LayoutWalk 242; TensorType 98; StridedTensorType 197;
    TensorAlgebra 410; StridedTensorAlgebra 515; TensorScatter 96; TensorKernel 113; StridedTensorKernel 132;
    Complex64/{TensorAlgebra 93, NativeTensorAlgebra 159, RealAction 104}
Index/Instances/Vector.lean              58  the order instances on Vector (from Data/Vector/Ops)
Mathlib/Data/Vector/Algebra.lean        163  the Vector algebra (from Data/Vector/{Ops,Algebra}), imports only Mathlib
```

- **Tier 1** is 2,620 lines in 19 files (`Storage/` 1,054 in 7, `Interface/` 1,566 in 12, of which `Spec/` 503 in 5); the largest
  are `Interface/TensorAlgebra.lean` (246) and `Storage/HasFlatRepr.lean` (211), so no tier-1 file is over 300. The theorems
  in tier 1 are all recorded in `### Phase 4 decisions`: `roundUp_eq_roundUpImpl` (the `@[csimp]` lemma) in `Storage/ByteRepr.lean`,
  `set_ofByteArray` in `Storage/BufferOps.lean`, `size_uninit` in `Storage/BufferBuild.lean`, the seven bound lemmas that the
  class statements use in `Storage/HasFlatRepr.lean`, `setElem_fin` in `Storage/SetElem.lean` (a whole-file move), and the
  entry lemmas of `Interface/{TensorType,TensorKernel,ComplexTensorKernel}.lean` (four each); `Interface/Spec/` tier 1 has none. **Tier 2** is 2,950 lines in 16 files (`Storage/` 1,245 in 8, `Interface/` 665 in 2,
  `Interface/Spec/` 1,040 in 6); no file is over 500. **Tier 3** is 4,946 lines in 24 files (`Storage/Internal/` 2,491 in 11,
  `Interface/Host/Internal/` 2,455 in 13). All of it is 10,516 lines in 59 files.
- **Files over 300 outside tier 1:** `Interface/Spec/TensorAlgebraLemmas.lean` (393) and `Interface/TensorAlgebraLemmas.lean` (372),
  both tier 2 and within the limit of 500; and, tier 3, `Interface/Host/Internal/StridedTensorAlgebra.lean` (515),
  `Interface/Host/Internal/TensorAlgebra.lean` (410) and `Storage/Internal/NativeLemmas.lean` (310), moved whole
  (see `### Phase 4 decisions`).
- **None of the source paths of the phase exists** (`Interfaces/{ByteRepr,HasFlatRepr*,ArrayType,TensorType,TensorScatter,
  TensorAlgebra,TensorKernel,ComplexTensorKernel,SetElem,CopyInto}`, `Data/ByteRepr{,/Lemmas,/Scalars}`, `Data/Buffer{,/**}`,
  `Data/Vector{,/**}`, `Data/ArrayType{,/**}`, `Data/Tensor/LayoutWalk`, `Data/Scalars/Complex64{,/TensorAlgebra,
  /NativeTensorAlgebra,/RealAction}`), except the two precompiled roots `Data/ByteRepr/Native.lean` and
  `Data/Scalars/Complex64/NativeKernels.lean`. Of `Interfaces/` only `README.md`, `Kernel.lean` and `Kernel/` remain (Phase 5).
- **Docstrings and paths.** Every file under `Storage/` and `Interface/` starts with a module docstring (before
  `@[expose] public section`); a grep for the old modules finds no stale path outside `ai/notes` and `perf`.
- Checks run at the end of the phase (in `.agentcall/cleanup-c5-layout-plan-phase`): `lake build NumLeanAll Tests` with no
  warnings (3,979 jobs; the first run failed in `Tests/ComplexModelDiamonds`, fixed by the `low` priority of the generic
  `TensorType` instance, see `### Phase 4 decisions`), `lake test` (passes, ends with `tests done!`), `bash
  Tests/CodegenFixtures/run.sh` (passes), `scripts/codegen_check.py` on the five `Benchmarks/CBaseline/*.spec.json` (the modules
  `Benchmarks.FmaBenchmark`, `Benchmarks.DoubleDoubleBenchmark`, `Tests.AdaptiveFloatIR`, `Benchmarks.SmallTensor.FemQuad` and
  `P2P` built first, the last two with their `:c.o.export` and `:c.o.noexport` targets): all five exit 0 (adaptive float 19
  functions, double-double 10 loops and one wrapper, fma 55, small-tensor FEM 3, P2P 2, none with a violation), and the
  seven buffer, kernel and BLAS benchmark modules (`Benchmarks.BufferBenchmark`, `KernelMapBenchmark`,
  `GemmBatchConjBenchmark`, `Blas1FixedCostBenchmark`, `Complex64GemvBenchmark`, `CopySliceBenchmark`, `ReserveBenchmark`)
  build. The declaration dumps taken at each step (name, type and, for definitions, value, attributes and `@[csimp]` entries) were
  identical before and after, apart from auxiliary `_proof_N`, `eq_N` and `_arg_pusher` constants, which are generated once per
  module and so change names or number when a file is cut (s4, s7, s9, s10; see `### Phase 4 decisions`); s6 lost `Buffer.ind`
  from the dump (it moved to `BufferLemmas.lean`), and the steps that only moved whole files, or only changed docstrings (s14,
  s15, s16), took none. The import closures of all modules were compared before and after in every step that removed a
  module (s1 to s14), with the moved modules renamed and the umbrellas expanded; the only loss is the one recorded for
  `NumLean.Data.Scalars` in s14 (nothing imports it but `NumLean.lean`).
- **Left for later phases.** `NumLean/Interfaces/README.md` line 79 still names `InPlace.lean` (now `Storage/BufferBuild.lean`);
  Phase 7's stale-reference pass replaces it. The two precompiled roots (`Data/ByteRepr/Native.lean`,
  `Data/Scalars/Complex64/NativeKernels.lean`) move with the lakefile in Phase 7.


## Phase 5: `Kernel/` and `Tensor/` [done]

Workflow-step-build: changed

- `Interfaces/Kernel/**` → `Kernel/` (K3, K15).
- `Data/Tensor/**` → `Tensor/` as in the tree (T1, T2, T9, T11, T12, A9, A10, A11, K4, K8): `Basic.lean` (494) →
  `Basic` (about 200 lines), `Convert`, lemmas, `Internal/Flat`; `View.lean` (665) → `View`, `Algebra/ViewProducts`,
  lemmas; `Algebra/Lawful.lean` (660) → `Algebra/Normed` (the instances one should know) + `Algebra/Module` (tier
  2); `VMul.lean` → `Algebra/Products`; `Equiv.lean` keeps the equivalences; `BatchConjMatMul`, `ViewMatMul` →
  lemma files and `Internal/`; `Map` + `ComplexMap` → `Map.lean`; notation elaborators → `Tensor/Internal/Notation/`
  with `Notation.lean` documenting the syntax.
- `Interfaces/` and `Data/` are empty after this phase except `SmallTensor` and what Phase 6 moves; delete what is
  empty.

**Exit criterion:** as Phase 2; the kernel-map and GEMM benchmarks build and run.

### Phase 5 decisions

- **Kernel placement.** Tier 1: `Kernel/Expr`, `Kernel/ComplexExpr`, `Kernel/Compile`. Tier 2: `Kernel/CExpr`,
  `Kernel/ComplexCExpr` (C printers). `Kernel/Internal/Register`, `Kernel/Internal/Compile/{Meta,ComplexRules}`.
  `NumLean/Kernel.lean` is the generated topic umbrella and the import entry point of `compile_kernel` (it keeps the
  `public meta import`s of `Kernel.Compile` and `Kernel.Internal.Compile.ComplexRules`).
- **`compile_kernel` cut.** The tactic driver (`CompileKernelGoalArgs`, `compileKernelGoalArgs?`, `evalCompileKernel`) is a
  fourth internal file `Kernel/Internal/Compile/Tactic.lean`, next to the tree's `Internal/Compile/{Meta,Rules,ComplexRules}`
  (`Rules` holds the `KernelExpr` rules and no longer imports `ComplexExpr`); the tier-1 `Kernel/Compile.lean` holds only the
  `compile_kernel` syntax and its documentation, and publicly imports `Tactic`, `Rules` and `ComplexRules`. The umbrella
  `NumLean/Kernel.lean` `public meta import`s `Compile`, `Tactic`, `Rules` and `ComplexRules`.
- **Expression lemmas.** The `@[simp]` `rfl` equations `eval_*` and the `*_iff` lemmas are tier 2: `Kernel/ExprLemmas.lean`
  (16 `KernelExpr.eval_*`, `isKernel₁_iff`, `isKernel₂_iff`) and `Kernel/ComplexExprLemmas.lean` (10 + 18 `eval_*`,
  `isComplexKernel₁_iff`, `isRealKernel₁_iff`). `Expr` (113 lines) and `ComplexExpr` (216) keep the inductives, `eval` and the
  `Is*Kernel` predicates. The rule files, `Interface/{TensorKernel,ComplexTensorKernel}` and the tests import the lemma files.
- **Single-topic tensor files.** `Data/Tensor/{Reshape,Append,Transpose,Gather,Scatter,Lookup,Ragged,HasFlatRepr}` moved whole to
  `Tensor/` (tier 1), `CopyInto` to `Tensor/Instances/CopyInto` (a routine instance, rule 4, as `Index/Instances/`),
  `KernelEntries` to `Tensor/Internal/KernelEntries` (proof toolkit of the kernel classes' entry lemmas). The two hand-kept
  umbrellas `Data/Tensor.lean` and `Data/Tensor/Algebra.lean` are deleted with their `HAND_KEPT` entries (Phase 7 generates the
  topic umbrellas). `Lookup.lean` stays a tier-1 file of its own: `Interface/Spec/TensorType` imports it and `Gather` imports
  `Interface/TensorType`, so merging the two is an import cycle. `HasFlatRepr.lean` is a tier-1 file the tree does not name: the
  flat length of nested tensors that `Reshape`'s `curry`/`uncurry` and `SmallTensor/Convert` use. `readBlockImpl`/`readBlock`
  (an `@[implemented_by]` pair, rule 3) are in `Tensor/Internal/ReadBlock.lean`. `Tensor/Internal/` is the one tier-3 directory
  of the topic.
- **`Data/Tensor/Basic.lean` cut.** Into `Tensor/Basic` (205 lines: structure, indexing, setting, `ext`, `replicate`, `ofFn`),
  `Tensor/Convert` (`ofVector`/`toVector`, `ofArray`/`toArray`, `atLayout`, `data_ext`, `equivFun`, `flatEquiv`),
  `Tensor/Internal/Flat` (`flat`, `ofFlat`, `uget`, `uset`, `flatEquiv_apply`) and `Tensor/BasicLemmas` (tier 2: the `head`/`last`
  simp lemmas, `LawfulSetElem`, `Inhabited` and `ToString` instances, the `Nat`/`Fin` index lemmas, the `atLayout` lemmas).
  Chain: `Basic` → `Convert` → `Internal/Flat` → `BasicLemmas`. `Basic` keeps the old import list, so every importer's closure is
  kept (checked by a script against `git archive HEAD`: no module lost a module). Exceptions (declarations a later tier-1 proof
  needs, kept in front of it in `Basic`): `getElem_eq_get` (proofs of `getElem_replicate`, `getElem_ofFn`, `getElem_set_ne`,
  `getElem_ofArray`), `getElem_mk` and `getComp_getElem_eq_get` (simp lemmas used by `ext` and `getElem_set_eq`), `setElem_eq_set`
  (`getElem_set_eq`, `getElem_set_ne`). Every former importer of `Data.Tensor.Basic` now imports `Tensor.BasicLemmas` (the top of
  the chain, which keeps the closure including the instances and simp lemmas); narrowing them to `Basic` or `Convert` is left to
  the later steps that touch each file.
- **`Data/Tensor/View.lean` cut.** Into `Tensor/View` (294 lines, tier 1: the three structures, the layouts, `extract`, `set`,
  `fill`, `toView`/`asView`/`mkView`, the operators, `View.dot`, `View.sum`), `Tensor/ViewLemmas` (tier 2: `index`, `data_toView`,
  `data_mkView`, `index_toView`, `getElem_extract`, `InjectiveView.getElem_set`/`getElem_set_ne` with their private helpers, and
  `InjectiveView.{add,sub}_{toView,tensor_toView}`; no later tier-1 body needs any of them) and `Tensor/Algebra/ViewProducts`
  (226 lines, tier 1: the nine matrix products of views and their `VMul` instances). `View` keeps the old import list, so every
  importer's closure is kept (checked by a script; `ViewProducts` imports `View`). Exception to rule 3: `extractImpl` stays
  directly before `extract` in `View.lean`, because it takes a `View` (as `Buffer.getDImpl`). `Data/Tensor/Algebra/ViewMatMul.lean`
  moved whole to `Tensor/Algebra/ViewProductsLemmas.lean` (tier 2, 323 lines, below the limit of 500; its helpers are private
  and go with their users): this is the reading of "`ViewMatMul` → lemma files and `Internal/`". Importers: `Ragged`, `Scatter`,
  `SliceNotation` import `Tensor.View`, `Transpose` imports `Tensor.ViewLemmas` (it uses `View.index` and `getElem_extract`),
  `ViewProductsLemmas` imports `View` and `ViewProducts`.
- **`Map` + `ComplexMap` cut.** `Data/Tensor/Map.lean` and `Data/Tensor/ComplexMap.lean` become `Tensor/Map.lean` (tier 1, 139
  lines: one docstring and two sections, `Real` and `Complex`, each with its `variable` block, with the eight definitions `map`,
  `zipWith`, `mapMax`, `mapSum`, `cmap`, `czipWith`, `cmapMax`, `cmapSum` and no theorem) and `Tensor/MapLemmas.lean` (tier 2, 159
  lines: the `Lawful` sections of both files as two sections with their own `variable` blocks; the proofs are not merged, rule 10).
  `Map` imports `NumLean.Kernel` publicly, so `compile_kernel` works as a default argument in modules that import only it
  (`Tests/TensorMapImport`, which now also imports `MapLemmas`, to keep the old closure). `Data/Tensor/MaxEntry.lean` moved whole to
  `Tensor/MaxEntry.lean` (tier 1) and imports `Map` and `MapLemmas`. Importers (`Algorithms/LogSumExp`, `Rounding/TensorLemmas`,
  four tests, including their `public meta import`s) import `Map` and `MapLemmas`, or `MaxEntry`; closures checked by script.
- **`Tensor/Algebra/` moves.** `VMul` → `Algebra/Products`, `Ops` and `ToRn` keep their names, `ComplexModel` → `Algebra/RealImag`
  (`ofReal`, `re`, `im`). `ScalarOf` (two routine instances) is tier 2 in `Tensor/Instances/ScalarOf`; `RealAction` (the real
  action of a complex tensor, with its `unsafe` loop) and `ProductEntries` are tier 3 in `Tensor/Internal/`.
- **`Data/Tensor/Algebra/Lawful.lean` cut (A11).** Four ways, by whole declarations in order, the import chain
  `Module` → `Normed` → `NormedRCLike` → `NormedLemmas`: `Tensor/Algebra/Module.lean` (tier 2, 279 lines: the entry and
  flat-data laws of `0`, `1`, `+`, `-`, `•`, `axpy`, the instances `instLawfulModuleOps`, `instLawfulAxpy`,
  `instLawfulAddMonoidOps`, `instLawfulAddGroupOps`, `instAddMonoid`, `instAddCommGroup`, `instModule`, which the module
  docstring of the tier-1 `Ops.lean` lists one per line (rule 4), `dot_eq_sum_data`, `axpy_zero`, `dot_zero_right`,
  `sum_fin_flat`); `Tensor/Algebra/Normed.lean` (tier 1, 291 lines: sections `Normed` and `NormedReal`, the normed,
  complete, `NormedSpace` and `InnerProductSpace` instances over a NumLean scalar, `toRn_*`, `norm_toRn`,
  `toRnIsometryEquiv`, with the private helpers; the 'Normed tier' design comment is its module docstring);
  `Tensor/Algebra/NormedRCLike.lean` (a second tier-1 file, 128 lines, cut by topic because one normed file would have
  about 370 lines: the instances over a Mathlib `RCLike` scalar, `instLawfulRNorm`, `instLawfulRNormInner`,
  `inner_eq_sum_inner`, `inner_eq_sum_star`, `norm_eq_sqrt_sum`); `Tensor/Algebra/NormedLemmas.lean` (tier 2: `dot_zero_left`,
  the two `toRnIsometryEquiv` simp lemmas, `dist_getElem_le_dist`, `continuous_getElem`). Instance bodies and their order
  are unchanged (`instInnerProductSpaceRCLike` is still the one found at `ℝ` and `ℂ`); a declaration dump of the old module
  equals that of the four, apart from the auxiliary `_proof_1` names. `Module` imports only the algebra modules, `Normed`
  the analysis ones. The importers (`Data/Tensor/Algebra/Equiv`, `Scalar/Model`, `Scalar/Internal/Real/RealModel`,
  `Tests/Axpy` with its `public meta import`) import `NormedLemmas`, the top of the chain; closures checked by script.
- **`Equiv` and `BatchConjMatMul` cut.** `Tensor/Algebra/Equiv.lean` (tier 1, 173 lines) keeps the equivalences (`toEuclidean`,
  `linearEquivFun`, `matrixEquiv`, `euclideanEquiv`, the real image) and no `getElem_*` product lemma. The product entry lemmas
  (section `MatrixEquiv` of `Equiv` and all of `BatchConjMatMul`, with the `matrixEquiv_*` equations) are in tier-2
  `Tensor/Algebra/ProductsLemmas.lean` (216 lines), attributes unchanged (A10's `@[simp]` inconsistency is not touched). The
  'Internal/' part of `BatchConjMatMul` in the phase text is `Tensor/Internal/ProductEntries.lean`, which already holds the index
  calculations. `Rounding/Internal/Products` and `Tensor/Algebra/ViewProductsLemmas` import `ProductsLemmas`. `Data/Tensor/Algebra/` is
  deleted.
- **Notation layout.** The three notation files moved whole (only import lines changed, the import kinds are kept):
  `Data/Tensor/NotationMeta.lean` → `Tensor/Internal/Notation/Meta.lean`, `Data/Tensor/Notation.lean` →
  `Tensor/Internal/Notation/Elab.lean` (`X^[…]`, `⊞ x => …`, `⊞[…]`, unexpanders, delaborators) and
  `Data/Tensor/SliceNotation.lean` → `Tensor/Internal/Notation/Slice.lean` (`x[a:b, i]&`). The elaborators keep their attributes in
  the same file as their syntax. Tier-1 `Tensor/Notation.lean` (75 lines) declares nothing, publicly imports the three, and documents
  every syntax form with examples from `Tests/TensorNotation` and `Tests/TensorSliceFallback`; users import
  `NumLean.Tensor.Notation`. The library modules (`Algorithms/{LinearInterp,LogSumExp}`, `Scalar/Model`,
  `Data/SmallTensor/Notation` with its `public meta import`) and three tests import `Internal.Notation.Elab` directly, so their
  closure does not grow by the slice notation and `View`.
- **`Bucket` cut.** `Data/Tensor/Bucket.lean` is cut by whole declarations into tier-1 `Tensor/Bucket.lean` (152 lines: `structure
  Bucketed`, `mk?`, `mkLinear?`, `sourceMap`, `gather`, `toRagged`, `raggedBucket`, `bucket?` and their lemmas; its module docstring says
  what the certificate guarantees), `Tensor/Internal/BucketCertificate.lean` (`sourceAt`/`keyAt` with their `macro_inline` note,
  `Tables`, `Certificate`, `LinearCertificate` with their decision procedures and instances, `toCertificate`) and
  `Tensor/Internal/BucketSort.lean` (`KeysInRange`, `bucketCounts`, `bucketOffsets`, `bucketCursors`, `bucketMaps`). Names,
  attributes and bodies are unchanged. `Bucket` publicly imports `Tensor/{Gather,Ragged}` and the two internal files, so the old
  closure is kept. `bucketBenchmark` builds and runs to completion after the cut (best of 8, N = 10⁶: `bucket?` 61.5 ns/key,
  `Bucketed.mkLinear?` 51.8 ns/key, `bucketCounts` 1.9, `bucketMaps` 7.6; no same-run baseline was taken, the earlier notes record
  `mkLinear?` between 40 and 75 ns/key on this machine depending on the clock).
- **`NDArray` cut.** `Tensor/NDArray.lean` (157 lines, tier 1) keeps the structure, `mk?`, `emptyWithCapacity`, `pushShape`, `push`,
  `append`, `toNDArray`, `NDArray.toTensor?`, `NDArray.withTensor`, `toTensor?_toNDArray` and `withTensor_eq_some`;
  `Tensor/NDArrayLemmas.lean` (tier 2) has the `@[simp]` equations, the failure and round-trip lemmas of `toTensor?`
  (`toNDArray_of_toTensor?_eq_some` with its proof inline: an `Internal` namesake would be an import cycle), the
  `withTensor_*` lemmas and the `Growth` section. Importers import both.
- **Emptied directories (end of Phase 5).** `NumLean/Data/Tensor/` and `NumLean/Interfaces/Kernel/` are gone, and no `.lean` file
  imports `NumLean.Data.Tensor*` or `NumLean.Interfaces.Kernel*`. `NumLean/Interfaces/` holds only `README.md` (Phase 7 moves it);
  `NumLean/Data/` holds only `SmallTensor{,.lean}`, `Sigma.lean`, `Scalars{,.lean}` and `ByteRepr/Native.lean` (Phase 6 moves what is
  left). Every file under `Kernel/` and `Tensor/` starts with a module docstring before its section line; the tier-1 files list the
  instances a reader should know (`Tensor/Basic` those of `BasicLemmas`, `HasFlatRepr` and `Instances/`; `Algebra/Normed` and
  `NormedRCLike` theirs), and the paragraph on the `meta` import of the rule procedures stands once, in `Kernel.lean`. The stale
  paths of the removed modules were replaced in the READMEs, tests, benchmarks and docstrings.
- **Importers keep their closure with the top of a chain, not the narrowest module.** Every former importer of `Data.Tensor.Basic`
  imports `Tensor.BasicLemmas`, of `Algebra.Lawful` `Tensor.Algebra.NormedLemmas`, of `Algebra.Equiv` and `BatchConjMatMul`
  `Tensor.Algebra.ProductsLemmas`, of `Map` and `ComplexMap` `Tensor.Map` and `Tensor.MapLemmas`; narrowing is left to the later
  phases that touch the importers (Phase 6 for `Algorithms/` and `SmallTensor/`). Tier 3 files over 300 lines were moved whole
  (`Internal/Notation/Elab` 367, `Kernel/Internal/Compile/ComplexRules` 326); the one tier-2 file over 300 is
  `Algebra/ViewProductsLemmas` (323, limit 500).
- **No fix was needed in the final checks:** every command of the exit criterion passed on the first run, so no statement or
  proof changed in the last two steps.

### Done (Phase 5)

Tree of `NumLean/Kernel/` and `NumLean/Tensor/` (lines from `wc -l`; tier 1 = the contract, tier 2 = lemma and instance files,
tier 3 = `Internal/`):

```
Kernel.lean                   umbrella   38  the topic umbrella, public meta imports of the compile_kernel modules
Kernel/
  Expr.lean                   tier 1    113  KernelExpr, eval, IsKernel predicates
  ComplexExpr.lean            tier 1    216  ComplexKernelExpr, RealKernelExpr, eval, IsComplexKernel predicates
  Compile.lean                tier 1     62  the `compile_kernel` syntax and its documentation
  CExpr 110, ComplexCExpr 88 (the C printers), ExprLemmas 84, ComplexExprLemmas 139                      tier 2
  Internal/                   tier 3    813
    Register 28; Compile/{Meta 177, Rules 170, ComplexRules 326, Tactic 112}
Tensor/
  Basic.lean                  tier 1    205  Tensor, get/set, ext, replicate, ofFn
  Convert.lean                tier 1    155  ofVector/toVector, ofArray/toArray, atLayout, equivFun, flatEquiv
  Reshape 135, Append 120, Transpose 72, Gather 47, Scatter 39, Lookup 125, Ragged 169, Bucket 152, NDArray 157,
  HasFlatRepr 126, Map 139, MaxEntry 98, Notation 75 (declares nothing), View 294                         tier 1
  Algebra/                    tier 1   1393
    Equiv 173, Ops 151, Products 148, RealImag 44, ToRn 232, ViewProducts 226, Normed 291, NormedRCLike 128
  BasicLemmas 95, MapLemmas 159, NDArrayLemmas 196, ViewLemmas 201                                        tier 2
  Instances/{CopyInto 47, ScalarOf 30}                                                                    tier 2
  Algebra/{Module 279, NormedLemmas 85, ProductsLemmas 216, ViewProductsLemmas 323}                       tier 2
  Internal/                   tier 3   1676
    Flat 138; KernelEntries 67; ReadBlock 44; RealAction 124; ProductEntries 241; BucketCertificate 256; BucketSort 85;
    Notation/{Meta 86, Elab 367, Slice 268}
```

- **Tier 1** is 3,892 lines in 27 files (`Kernel/` 391 in 3, `Tensor/` 3,501 in 24; of the `Tensor/` files, `Algebra/` is 1,393
  in 8); the largest are `Tensor/View.lean` (294) and `Tensor/Algebra/Normed.lean` (291), so no tier-1 file is over 300.
  **Tier 2** is 2,052 lines in 14 files (`Kernel/` 421 in 4, `Tensor/` 1,631 in 10); no file is over 500. **Tier 3** is 2,489
  lines in 15 files (`Kernel/Internal/` 813 in 5, `Tensor/Internal/` 1,676 in 10). With the umbrella `Kernel.lean` (38) it is 8,471
  lines in 57 files.
- **Files over 300 outside tier 1:** `Tensor/Internal/Notation/Elab.lean` (367) and `Kernel/Internal/Compile/ComplexRules.lean`
  (326), tier 3, moved whole; `Tensor/Algebra/ViewProductsLemmas.lean` (323), tier 2, within the limit of 500 (see
  `### Phase 5 decisions`). The cuts of this phase left in tier 1 only the exceptions recorded in `### Phase 5 decisions` (the four lemmas of
  `Tensor/Basic.lean`, `extractImpl` in `Tensor/View.lean`); `Tensor/Map.lean` has no theorem, and the single-topic files moved whole keep
  the lemmas that sit with their definitions.
- **None of the source paths of the phase exists** (`Interfaces/Kernel/**`, `Data/Tensor/**`: `NumLean/Data/Tensor/` is deleted).
  `NumLean/Interfaces/` holds only `README.md` (Phase 7 moves it); `NumLean/Data/` holds only `SmallTensor{,.lean}`, `Sigma.lean`,
  `Scalars{,.lean}` and `ByteRepr/Native.lean`. No `.lean` file imports `NumLean.Data.Tensor*` or `NumLean.Interfaces.Kernel*`.
- **Docstrings and paths.** Every file under `Kernel/` and `Tensor/` starts with a module docstring (before
  `@[expose] public section`) with no plan, rule or phase vocabulary; a grep of `.lean`, `.md`, `.sh`, `.py` and `.json` outside
  `ai/notes` and `perf` for the removed modules finds only legitimate names (`Tests.ViewMatMul`, `Tests.BatchConjMatMul`,
  `Storage/HasFlatRepr/Lawful.lean`, `Scalar/Internal/*/ComplexModel.lean`, `Tests/ComplexModel.lean`).
- Checks run at the end of the phase (in `.agentcall/cleanup-c5-layout-plan-phase`, commit `eab5143`): `lake build NumLeanAll
  Tests` with no warnings (3,994 jobs); `lake test` (passes, ends with `tests done!`); `bash Tests/CodegenFixtures/run.sh`
  (passes); `scripts/codegen_check.py` on the five `Benchmarks/CBaseline/*.spec.json` (the modules `Benchmarks.FmaBenchmark`,
  `Benchmarks.DoubleDoubleBenchmark`, `Tests.AdaptiveFloatIR`, `Benchmarks.SmallTensor.FemQuad` and `P2P` built first, the last two
  with their `:c.o.export` and `:c.o.noexport` targets): all five exit 0 with the counts of Phase 4 (adaptive float 19 functions,
  double-double 10 loops and one wrapper, fma 55, small-tensor FEM 3, P2P 2, none with a violation).
- **Kernel-map and GEMM benchmarks.** `kernelMapBenchmark` and `gemmBatchConjBenchmark` build and run with `--lines new` and
  `--lines ref` (exit 0, lines in the `kernel n ns_per_op` format). `scripts/c_baseline.sh --rounds 8 --cpu 11` against
  `Benchmarks/CBaseline/{kernel_map,gemm_batch_conj}.budget` (records appended to `perf/kernels/`, clean tree, all 8 rounds
  gated, `ok: true`): `kernel_map` ratios new/ref `map_owned` 1.000 and 1.084 (n = 10³ and 10⁶, budget 1.1), `map_shared` 0.969
  and 0.985 (1.1), `logsumexp` 0.717 and 0.814 (1.05), `softmax` 0.712 and 0.799 (1.05), `load_max` 4.12; `gemm_batch_conj` ratios
  `bmm_small_f64` 0.898, `bmm_large_f64` 0.989, `conj_tn_f64` 0.984, `conj_nt_f64` 0.929, `matmul_f64` 0.830, `matmul_thin_f64`
  0.800, `bmm_small_c64` 0.812, `bmm_large_c64` 0.985, `conj_tn_c64` 1.037 (budget 1.05), `conj_nt_c64` 0.967, `matmul_c64`
  0.954, `matmul_thin_c64` 0.928 (budget 1.0 for the rest), `load_max` 11.55 (the gate passed at the start of every round; a
  load spike inside a round is the reason to re-run on an idle machine if a ratio near its budget matters).
- The other benchmark modules `bucketBenchmark`, `ndArrayPushBenchmark`, `tensorOpsBenchmark`, `sliceRangeOpsBenchmark`,
  `copySliceBenchmark` and `floatArrayTensorBenchmark` build; `bucketBenchmark` and `ndArrayPushBenchmark` also ran to completion
  after their steps (s12, s13). The declaration comparisons taken at each step (name level for s5, s6, s7, s10, s12, a full
  dump of type and value for s9) were identical before and after, apart from auxiliary `_proof_N` names; steps that only moved
  whole files or changed docstrings took none. The import closures of all modules were compared with a script against
  `git archive HEAD` in every step that removed a module (s1 to s13): no module lost a module.
- **Left for later phases.** `NumLean/Interfaces/README.md` still has its old layout and line 79 still names `InPlace.lean` (now
  `Storage/BufferBuild.lean`); Phase 7 moves it and replaces both. The importers of the moved modules import the top of each
  chain (see `### Phase 5 decisions`); `Data/SmallTensor/**` and `Algorithms/**` are Phase 6.


## Phase 6: `SmallTensor/` and `Algorithms/` [done]

Workflow-step-build: changed

- `Data/SmallTensor/**` (the former `STensor`, renamed by the names plan) → `SmallTensor/` as in the tree (G4, G6,
  G7, G8): the per-scalar `SmallTensorOps` instances under `SmallTensor/Internal/Scalars/`, `AdaptiveFloat` determinant theorems as statements in `DetLemmas` with proofs in
  `Internal/AdaptiveFloatDet`.
- `Algorithms/LogSumExp.lean` (925) → definitions and exact-arithmetic statements in `LogSumExp.lean`, lemmas,
  `Internal/`; its error bounds are already in `Rounding/Algorithms.lean` (H13).
- `Data/Sigma.lean` → `Meta/Deriving/Algebra/SigmaOps.lean`; `get_tensor_elem` tactic code → `Tactic/` (H12, H15).
- `NumLean/Interfaces/` and `NumLean/Data/` no longer exist.

**Exit criterion:** as Phase 2; small-tensor tests and IR tests unchanged.

### Phase 6 decisions

- `Data/Sigma.lean` → `Meta/Deriving/Algebra/SigmaOps.lean` (H15): the algebra operations on `(_ : X) × Y` and the `Sigma.mk_*` simp lemmas are used only by the `deriving` handler in `Meta/Deriving/Algebra.lean`, which stays a file with content of its own (not an umbrella of the new directory).
- `get_tensor_elem_tactic` (`Index/Internal/GetElemTactic{,Init}.lean`) → `Tactic/GetTensorElem{,Init}.lean` (H12). The `macro_rules` extension for `FinHTupleMap` stays in `Index/Layout.lean`: Phase 3 made it part of the tier-1 offer of `Layout`, and the default arguments of `LayoutConstructors` and every importer of `Layout` rely on it; moving it into `Tactic/` would make all of them import a `Tactic` module after `Layout`.
- `Data/SmallTensor/**` and the two `AdaptiveFloat` small-tensor files move whole into `SmallTensor/` (s3). Placement: tier 1 `{Basic,Notation,Ops,Elementwise,Map,LinAlg,Det,Perm,Cross,Convert,Equiv}.lean` keep their names; tier 2 `RealSpec.lean` keeps its name and `GetElem.lean` → `GetElemLemmas.lean`; `Generate`, `Packed`, `Sum`, `HasFlatRepr` → `Internal/`; `Real`, `Float64`, `Float32` → `Internal/Scalars/`; `Exact.lean` → `Internal/Scalars/Rat.lean`; `Data/Scalars/AdaptiveFloat/SmallTensorOps.lean` → `Internal/Scalars/AdaptiveFloat.lean`; `Data/Scalars/AdaptiveFloat/Det.lean` → `Internal/AdaptiveFloatDet.lean`. `Data/Scalars.lean` now imports only `FastLiterals` and `Complex64/NativeKernels` and no longer reaches the `AdaptiveFloat` files; only `NumLean.lean` imports it.
- `Generate.lean` moves whole: G6's helper deduplication changes code (rule 10), and the generated code must stay identical.
- G4's `Index.lean` is not created, because the tree has no such file: `ix1`/`ix2` stay in `Basic`, `toFin1`/`toFin2` in `Notation`, `flatIndex`/`unflatten` in `Internal/HasFlatRepr`, and the bridge lemmas would be new.
- The `GetElem` instances are in `GetElemLemmas`, listed in the `Basic.lean` docstring.
- `Equiv.lean` is cut by whole declarations into three modules (s5): tier-2 `Module.lean` holds `instAddCommGroup` and `instModule` (they do not use `equivFun`, so they come before it, and `Equiv` imports them); tier-1 `Equiv.lean` keeps `equivFun` and the section `Linear` and lists the two instances in its docstring (rule 4); tier-2 `LinAlgLemmas.lean` holds the section `Exact` (the sum forms and the images of `dot`, `matVecMul`, `matMul`, `trace`, `ddot` under `vecEquiv`/`matrixEquiv`) and imports `Equiv`. Every former importer of `Equiv` (`Det`, `Cross`, `Map`, `RealSpec`) imports `LinAlgLemmas`, the top of the chain, so no importer's closure loses a module (checked against `git archive HEAD`-style closures). The declaration dump of the old module equals the union of the three, apart from auxiliary names.
- The exact laws of `Det.lean` and `Perm.lean` are cut by whole declarations into tier-2 `DetLemmas.lean` (s6): the sections `Exact` and `Inverse` of `Det` (`detFn_eq_det`, `det_eq_det`, `ite_parity_eq`, `matrixEquiv_inv`, `matrixEquiv_matMul_inv`, `matrixEquiv_inv_matMul`) and `Exact` of `Perm` (`permFn_eq_permanent`, `perm_eq_permanent`, `perm_eq_sum_prod`). `Det` and `Perm` keep the definitions and the section `Dispatch`/`Recursion`, and import only `Internal/Sum`, `Notation`, `Ops` (`Perm`: `Det`); `DetLemmas` imports `Det`, `Perm`, `LinAlgLemmas` and the Mathlib modules of the old files. Every other former importer (`Cross`, `Map`, `RealSpec`, `Internal/AdaptiveFloatDet`, `Tests/AdaptiveFloat`, `Tests/AdaptiveFloatDet`) imports `DetLemmas`. G7's `DetSpec` content goes in `DetLemmas`; `map_det`/`map_perm` go to `MapLemmas` in s8.
- The exact laws of `Cross.lean` are cut by whole declarations into tier-2 `CrossLemmas.lean` (s7): `swapFirstTwo_eq` (a 13-line proof used only by `cofactorFn_eq`, so it comes first and leaves tier 1) and the section `Exact` (`cofactorFn_eq`, `matrixEquiv_snocRow_last`, `matrixEquiv_snocRow_castSucc`, `dot_cross`, `dot_cross_row`, `vecEquiv_cross₃`). `Cross.lean` keeps `swapFirstTwo`, `cofactorFn`, `crossFn`, `cross`, `cross₃`, the sections `Components` and `Rows` and `cross₃_eq_cross`, none of which needed a moved lemma, and imports only `Det`, `Notation`, `Ops`. `CrossLemmas` imports `Cross`, `DetLemmas`, `LinAlgLemmas` and Mathlib's `LinearAlgebra.CrossProduct`; its only former importer, `Map`, imports it.
- `Map.lean` is cut at `### Ring homomorphisms` into tier-1 `Map.lean` (`map`, `toReal` and their `getElem` laws, `toReal_real`; imports only `Basic`, `GetElemLemmas`, `Internal/Scalars/Real`, `Scalar/ToReal`, so that `DetLemmas` can import it without a cycle, G7) and tier-2 `MapLemmas.lean` (the sections `RingHom` and `Rat`: `matrixEquiv_map`, `vecEquiv_map`, `map_det`, `map_perm`, `map_dot`, `map_cross`, `toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`; imports `Map`, `DetLemmas`, `CrossLemmas`, `LinAlgLemmas`, `Internal/Scalars/Rat`) (s8). The tree names no `MapLemmas`; G7 would spread these ten lemmas over `LinAlgLemmas`, `DetLemmas` and `CrossLemmas`, and one suffix cut keeps them together and in order (rule 12, conservative option). `Internal/AdaptiveFloatDet`, the only other importer of `Map`, imports `MapLemmas`.
- `Internal/AdaptiveFloatDet.lean` is cut (s9): it keeps the Laplace induction under its names (`signedFold_spec`, `altSum_spec`, `sumAll_spec`, `laplaceTerm_spec`, `laplaceFn_spec`, `detFn_spec`, `permFn_spec`: the Phase 2 placement of G13), and imports only the tier-1 `Det`, `Perm`, `Internal/Sum`, the `Scalar/AdaptiveFloat*` modules and Mathlib; `EntriesWithin` and the eight theorems on `SmallTensor` (`within_det`, `eval_det`, `nonoverlapping_det`, `sign_det`, `size_det_eq_zero_iff`, `within_perm`, `eval_perm`, `nonoverlapping_perm`) move, statements unchanged and in namespace `NumLean.AdaptiveFloat`, to the end of `DetLemmas.lean`, which reads the phase text as "theorem statements in `DetLemmas`, proofs in `Internal/AdaptiveFloatDet`" for the induction (the corollaries are about 10 lines each and stay inline). `EntriesWithin` is a tier-2 definition, like `InputRange` in Phase 2. `DetLemmas` now imports `Internal/AdaptiveFloatDet`, tier-1 `Map` and the `AdaptiveFloat` modules; `Tests/AdaptiveFloat` and `Tests/AdaptiveFloatDet` import `DetLemmas` and `MapLemmas` instead of `Internal/AdaptiveFloatDet`, and no tier-1 `SmallTensor` file reaches `Internal/AdaptiveFloatDet` or a `Scalar/AdaptiveFloat*` module.
- `Algorithms/` is unchanged: after Phase 1, `LogSumExp.lean` is 148 lines of definitions, `Spec` equations and exact statements (`LinearInterp.lean` is 38), so `LogSumExpLemmas` and `Algorithms/Internal/` are not created. Its error bounds are in `Rounding/Algorithms.lean` (H13), as Phase 1 decided.
- `NumLean/Data/` still holds the precompiled `lean_lib` roots `ByteRepr/Native.lean`, `Scalars/FastLiterals.lean` and `Scalars/Complex64/NativeKernels.lean`, with the umbrella `Data/Scalars.lean`, and `NumLean/Interfaces/` holds `README.md`. They move in Phase 7 with the lakefile and the README, as Phases 2, 4 and 5 recorded; this phase may not change `lakefile.lean`. The sentence "`NumLean/Interfaces/` and `NumLean/Data/` no longer exist" of the phase text is therefore met in Phase 7.
- Importers keep the top of each chain (`DetLemmas`, `CrossLemmas`, `MapLemmas`, `LinAlgLemmas`); they are not narrowed further, so that no importer's closure loses a module.

### Done (Phase 6)

Tree of `NumLean/SmallTensor/` (lines from `wc -l`; tier 1 = the contract, tier 2 = lemma files, tier 3 = `Internal/`):

```
SmallTensor.lean              umbrella   56  the topic umbrella: tiers and files
SmallTensor/
  Basic 115, Notation 190, Ops 174, Elementwise 90, Map 83, LinAlg 121, Det 161, Perm 88, Cross 125,
  Convert 195, Equiv 116                                                                          tier 1  1,458
  GetElemLemmas 133, Module 45, LinAlgLemmas 71, DetLemmas 248, CrossLemmas 137, MapLemmas 99,
  RealSpec 110                                                                                    tier 2    843
  Internal/                                                                                       tier 3  1,402
    AdaptiveFloatDet 274, Generate 578, HasFlatRepr 149, Packed 129, Sum 141
    Scalars/{AdaptiveFloat 27, Float32 24, Float64 28, Rat 27, Real 25}
Algorithms/                   LinearInterp 38, LogSumExp 148                       unchanged, see `### Phase 6 decisions`
Meta/Deriving/Algebra/SigmaOps.lean       132   from `Data/Sigma.lean`
Tactic/GetTensorElem.lean 37, GetTensorElemInit.lean 20      from `Index/Internal/GetElemTactic{,Init}.lean`
```

- **Tier 1** is 1,458 lines in 11 files; the largest is `SmallTensor/Convert.lean` (195), so no tier-1 file of `SmallTensor/` or
  `Algorithms/` is over 300. **Tier 2** is 843 lines in 7 files, **tier 3** 1,402 lines in 10 files; with the umbrella (56) it is 3,759 lines
  in 29 files. `Algorithms/` is 186 lines in 2 files.
- **Files over 300 outside tier 1:** only `SmallTensor/Internal/Generate.lean` (578), tier 3, moved whole (the generated code must stay
  identical; see `### Phase 6 decisions`). The largest tier-2 files are `DetLemmas.lean` (248) and `Internal/AdaptiveFloatDet.lean` (274).
- **Cuts of the phase.** `Equiv` into `Equiv`, `Module`, `LinAlgLemmas`; `Det` and `Perm` into the definitions and `DetLemmas`; `Cross` into
  `Cross` and `CrossLemmas`; `Map` into `Map` and `MapLemmas`; `AdaptiveFloat/Det` into the Laplace induction (`Internal/AdaptiveFloatDet`)
  and the statements (`DetLemmas`); `packedOps` from `Exact` into `Internal/Packed`. Declaration dumps of the old and new modules were
  identical in every cut, apart from auxiliary `_proof_N`/`match_N`/`eq_N` names and the module names inside private names; the import
  closures of all modules were compared with a script against `git HEAD` in s5 to s9: no module lost a module.
- **None of the source paths of the phase exists** (`Data/SmallTensor{,.lean}`, `Data/Scalars/AdaptiveFloat{,/}`, `Data/Sigma.lean`,
  `Index/Internal/GetElemTactic{,Init}.lean`). `NumLean/Interfaces/` holds only `README.md` and `NumLean/Data/` only `ByteRepr/Native.lean`,
  `Scalars.lean`, `Scalars/FastLiterals.lean` and `Scalars/Complex64/NativeKernels.lean` (Phase 7 moves them with the lakefile). No `.lean`
  file imports `NumLean.Data.SmallTensor*`, `NumLean.Data.Scalars.AdaptiveFloat*`, `NumLean.Data.Sigma` or `NumLean.Index.Internal.GetElemTactic*`.
- **Docstrings and paths.** Every file under `SmallTensor/` starts with a module docstring (before `@[expose] public section`) with no plan,
  rule or phase vocabulary; `Basic.lean` lists the instances with their files; a grep of `.lean`, `.md`, `.sh`, `.py` and `.json` outside
  `ai/notes` and `perf` for the removed paths finds nothing.
- Checks run at the end of the phase (in `.agentcall/cleanup-c5-layout-plan-phase`, on top of commit `9697eb3`): `lake build NumLeanAll Tests`
  with no warnings (3,999 jobs); `lake test` (passes, ends with `tests done!`); `bash Tests/CodegenFixtures/run.sh` (passes);
  `scripts/codegen_check.py` on the five `Benchmarks/CBaseline/*.spec.json` (the modules `Benchmarks.FmaBenchmark`,
  `Benchmarks.DoubleDoubleBenchmark`, `Tests.AdaptiveFloatIR`, `Benchmarks.SmallTensor.FemQuad` and `P2P` built first, the last two with
  their `:c.o.export` and `:c.o.noexport` targets): all five exit 0 with the counts of Phase 5 (adaptive float 19 functions, double-double 10
  loops and one wrapper, fma 55, small-tensor FEM 3, P2P 2, none with a violation).
- **Left for later phases.** `NumLean/Interfaces/README.md` is still the old layout, with the `SmallTensor` section updated to the new
  paths; Phase 7 moves it. Tests keep their names (`Tests/SmallTensor*.lean`); Phase 7 moves them into `Tests/SmallTensor/`.
- **Docstring nits left by the gate** (comments only, for the Phase 7 stale-reference pass): `SmallTensor/RealSpec.lean` (line 17) says the
  generic laws are in `Equiv.lean` and `Det.lean`, they are in `LinAlgLemmas.lean` and `DetLemmas.lean`; `Internal/AdaptiveFloatDet.lean`
  (line 20) says it serves `Det.lean` and `Perm.lean`, it serves `DetLemmas.lean`; the heading of the "bridge to `ℝ`" section in
  `Tests/SmallTensorExact.lean` (line 37) names `Map.lean`, but the `map_det`… lemmas it tests are in `MapLemmas.lean`.

## Phase 7: Tests, umbrellas, map, check [done]

- **`Tests/`** (R4): directories that mirror the topics (`Tests/Rounding/`, `Tests/Tensor/`, …, `Tests/IR/`), with
  `scripts/mv`; `lakefile.lean` and `Tests.lean` follow; `lake test` runs the same tests as before.
- **Umbrellas** generated for every topic (rule 9).
- **`NumLean/README.md`**: the naming convention moves here from `Interfaces/README.md` together with one page on
  the layout (the three tiers, the meaning of each top-level folder). The rest of the old README is the docs
  plan's; until then it is kept as `ai/notes/interfaces_readme_old.md`.
- **`AGENTS.md`**: the tree, one line per folder and per tier-1 file, generated from module docstrings.
- **`scripts/lint-layout.sh`**: reports tier-1 files over 300 lines, tier-2 files over 500, and files outside
  `Internal/` and `Mathlib/` with a proof longer than 25 lines. It prints a report and does not fail the build.
- **Stale references.** Re-run the old-path grep over `.lean`, `.md`, `.sh`, `.py`, `.json` (outside `ai/notes`) once
  the last move is done, fix the three Phase 6 docstring nits (`### Done (Phase 6)`), and replace the three "design rule N" declaration docstrings of `Algebra/` by the property
  they refer to. Known leftover from Phase 4: `NumLean/Interfaces/README.md` (line 79) still says "`InPlace.lean` has
  `Buffer.uninit`, …"; it is now `Storage/BufferBuild.lean`.
- This note: `## Not split`, `## Downstream imports`, `## IEEE pieces used outside rounding`, and the table "topic:
  tier-1 files, tier-1 lines, tier-2 lines, internal lines".

**Exit criterion:** `lake build NumLeanAll Tests` and `lake test` with no new warnings; benchmarks build;
`scripts/fix-imports.sh` leaves the tree unchanged; tier 1 of the whole library at most about 15,000 lines;
the downstream repositories build against this branch with only the import change of rule 7 (gate snapshot), or
the reason they cannot be checked is recorded.

### Phase 7 decisions

- **Precompiled roots leave `Data/` (s1).** The three `lean_lib` roots move whole and unchanged (rule 6), and the
  `lean_lib`s of `lakefile.lean` take the new module names with their options (`precompileModules := true`;
  `moreLinkLibs := #[libNumLeanNative]` for `NativeKernels`):
  - `NumLean/Data/ByteRepr/Native.lean` → `NumLean/Storage/Internal/Native.lean` (next to its lemmas in
    `Storage/Internal/NativeLemmas.lean`);
  - `NumLean/Data/Scalars/FastLiterals.lean` → `NumLean/Scalar/Internal/FastLiterals.lean`;
  - `NumLean/Data/Scalars/Complex64/NativeKernels.lean` → `NumLean/Interface/Host/Internal/Complex64/NativeKernels.lean`
    (the raw bindings of `c/complex64_tensor_ops.c`; only `Host/Internal/Complex64/{NativeTensorAlgebra,RealAction}`
    use them, so the tree puts them with those files; `Interface/Host.lean` imports it).
  The umbrella `NumLean/Data/Scalars.lean` is deleted (only `NumLean.lean` imported it, and the root imports both of its
  modules). `NumLean/Data/` no longer exists. The shared libraries are now
  `libNumLean_NumLean_Storage_Internal_Native.so`, `…_Scalar_Internal_FastLiterals.so` and
  `…_Interface_Host_Internal_Complex64_NativeKernels.so`. The import closure of every module is unchanged, apart from the three
  renamed modules and the deleted umbrella.

- **Tests directories (s2).** A test goes in the directory of its subject's topic (`Tests/Tensor/`, `Tests/SmallTensor/`,
  `Tests/Kernel/`, …); `Tests/IR/` holds the tests whose subject is the generated code (`CodegenCheck`, the `*IR` and
  `*Compiler` tests). The `SmallTensor` prefix of the file names is dropped (`Tests/SmallTensor/Det.lean`); namespaces
  and `#guard_msgs` outputs are unchanged. The first half moves the tensor, small-tensor, kernel and IR tests.
- **The rest of `Tests/` (s3).** The other tests go in the directory of their subject: `Algebra/`, `Scalar/`, `Rounding/`,
  `Algorithms/`, `Index/`, `Loop/`, `Storage/`, `Interface/`, `Meta/`, `Tactic/`, `Mathlib/`. `Tests/Rounding.lean` is
  `Tests/Rounding/Instances.lean`: it tests the rounding instances, and `Rounding/Rounding.lean` would repeat the directory.
  Four files stay at the top of `Tests/`: `Util.lean` (helpers shared by several directories), `Audit.lean` (the trust audit
  of the whole library), `BatteriesCompat.lean` (name clashes of the whole library with Batteries) and `CodegenFixtures/`
  (the fixtures of `scripts/codegen_check.py`, not Lean). The four `lean_lib Tests.*` entries of `lakefile.lean` are
  `Tests.Loop.{HTupleRangeIterators,HTupleRangeRank3,ForAllNotation}` and `Tests.Index.TupleOrderNotation`.
- **Umbrellas (s4).** `scripts/fix-imports.sh` has no hand-kept umbrella left (`HAND_KEPT` is empty). Rule 9 is read as:
  every folder `NumLean/Foo/` that has a module `NumLean/Foo.lean` without content of its own has an umbrella that imports
  every module of `Foo/`, `Internal/` included, as `Loop.lean` has since Phase 3. The reason is the closure: `NumLean` keeps
  exactly its modules (checked against `git archive HEAD` with a script: the set of modules in the closure of `NumLean` is
  the same, 515 modules; and the closure of every module except the regenerated umbrellas is the same, once the ten new
  umbrellas are left out). A folder `Foo/Bar/` whose `Foo/Bar.lean` has content of its own (`Index/HTuple/`,
  `Storage/HasFlatRepr/`, `Scalar/AdaptiveFloat/`, `Meta/HierarchyGraph/`, `Meta/Deriving/Algebra/`) is not stood for by that
  file, so the umbrella of `Foo/` imports its modules too; `Interface/Host.lean`, `Rounding/Internal/IEEE.lean`,
  `Mathlib/{Rounding,AdjointSpace}.lean`, `Meta/Visualize.lean` and `Tactic/ApplyRuleSets.lean` still stand for their folders.
  The root `NumLean.lean` imports the 14 topic umbrellas (`Algebra`, `Algorithms`, `Index`, `Interface`, `Kernel`, `Loop`,
  `Mathlib`, `Meta`, `Rounding`, `Scalar`, `SmallTensor`, `Storage`, `Tactic`, `Tensor`) and no other module. The ten new
  umbrellas (`NumLean/{Algebra,Algorithms,Index,Interface,Mathlib,Rounding,Scalar,Storage,Tactic,Tensor}.lean`) have a module
  docstring and `@[expose] public section`, and `NumLean/Meta.lean` got a docstring. `Meta.lean`,
  `Meta/Visualize.lean` (now with `JavaScript`) and `Tactic/ApplyRuleSets.lean` (now with `Attr`, `Core`, `RuleProc`, `Types`) are
  regenerated; they import more modules than before, so the closure of each of these three umbrellas grew, and no module
  imports them except through `NumLean`.

- **Tiers and `scripts/lint-layout.sh` (s5).** The script prints the report and exits 0 (2 on a usage error); it is not in
  the build. The rules are in its header: the tiered topics are `Algebra`, `Scalar`, `Rounding`, `Index`, `Loop`, `Storage`,
  `Interface`, `Kernel`, `Tensor`, `SmallTensor` and `Algorithms`; `Mathlib/`, `Meta/`, `Tactic/` and the topic umbrellas
  are not tiered. Tier 3 is a path with an `Internal/` component. Tier 2 is a file named `*Lemmas.lean`, a file under a folder
  `*Lemmas/`, `Bridge/` or `Instances/`, a file under a folder `Foo/` whose namesake `Foo.lean` has content of its own
  (`Index/HTuple/`, `Storage/HasFlatRepr/`, `Scalar/AdaptiveFloat/`), and the eight files that are tier 2 without that naming
  (`Algebra/Equiv`, `Loop/RangeIso`, `Interface/Spec/TensorAlgebraFoldl`, `Kernel/CExpr`, `Kernel/ComplexCExpr`,
  `Tensor/Algebra/Module`, `SmallTensor/Module`, `SmallTensor/RealSpec`). Tier 1 is every other file of a tiered topic,
  `Interface/Spec/*` and listing files such as `Interface/Host.lean` included. Lines are counted as `wc -l`. The proof
  length of part 3 is a heuristic (the lines after the one on which the statement ends with `:=`, up to the next non-blank
  line at column 0), so it is a pointer to long proofs and not a measure. The tier-1 file counts agree with the
  `### Done (Phase N)` records (103 files), and so do the line counts, apart from edits made after the records: `Rounding/`
  1,567 (record 1,565: `Scalar` and `Interface` +1 each, docstring and path edits of Phases 2 and 4), `Scalar/` 1,634 (1,618:
  `Integers` +11, the ten `Storage` and `Host` imports that replaced the `Data.Buffer` umbrella in Phase 4 and one more line;
  `Model` +3, `Real` +1, `AdaptiveFloat` +1: imports and docstrings of Phases 2 to 6), `Interface/` 1,569 (1,566: `TensorKernel`
  and `ComplexTensorKernel` +1 each, the import of `Kernel/ExprLemmas` in Phase 5; `Host` +1, the import of `NativeKernels` in
  Phase 7, s1). At the end of s5 tier 1 of the library is 14,435 lines in 103 files; the only tier-1 file over 300 lines is
  `Index/HTuple.lean` (307, as recorded in Phase 3) and the only tier-2 file over 500 is `Rounding/AlgorithmsLemmas.lean` (502).
- **`NumLean/README.md` (s6).** It starts with the naming convention, the first 18 lines of the old `NumLean/Interfaces/README.md`
  verbatim, followed by a layout page (the three tiers, what goes where, one line per folder). The rest of the old README is
  `ai/notes/interfaces_readme_old.md` (the docs plan's): its first line says where the naming convention is, and the sentence that
  named `InPlace.lean` names `NumLean/Storage/BufferBuild.lean`; nothing else changed. `NumLean/Interfaces/` no longer exists.
  The references outside `ai/notes` point to the new places (`lakefile.lean`, `ai/skills/lean-performance/codegen-checks.md`,
  `Tests/Scalar/AdaptiveFloat.lean`), and the root `README.md` points to `NumLean/README.md`.

- **Stale references (s7).** Grep over `.lean`, `.md`, `.sh`, `.py`, `.json` outside `ai/notes` (git-tracked and untracked
  files), patterns `NumLean[./](Interfaces|Data)[./]`; `(Interfaces|Data)/<old folder>` for the old folders `Algebra`,
  `Rounding`, `Fold`, `Kernel`, `Tensor`, `Scalars`, `HTuple`, `FinHTuple`, `Prod`, `Buffer`, `Vector`, `ArrayType`,
  `ByteRepr`, `HasFlatRepr`, `SmallTensor`, `Sigma`; `STensor`, `GetElemTactic`, `Interfaces/README`; and a check that
  every backticked `NumLean/….lean`, `Tests/….lean`, `Benchmarks/….lean` and `c/…` path exists. Result: no stale hit. Legitimate
  names that the patterns match: the test module `Tests.Tactic.HTupleGetElemTactic` (the test keeps its name),
  `Data/Vector/Algebra.lean` in the docstring of `NumLean/Mathlib.lean` (a path relative to `NumLean/Mathlib/`, which exists),
  and the placeholder `NumLean/Foo.lean` in `scripts/fix-imports.sh`. The three Phase 6 docstring nits and the three
  "design rule N" docstrings of `Algebra/` are fixed.
- **`AGENTS.md` (s8).** It is generated by `scripts/lint-layout.sh --agents > AGENTS.md`, which shares the tier rules of the report
  (the report prints one more line when `AGENTS.md` differs from the generated text). The tree has one line per folder of `NumLean/`,
  `Internal/` and the folders of `Mathlib/` included, and, below its folder, one line per tier-1 file; the files of the untiered `Meta/`
  and `Tactic/` are listed like tier-1 files, and `Mathlib/` has folder lines only. A description is the heading of a module docstring
  (with its first sentence when the heading is a single word), cut to 150 characters; a folder takes it from its namesake or umbrella
  `Foo.lean`, and a folder without one gets its tiers and file count (`tier 3, 10 files`). For this, 17 files got a docstring
  (docstring-only edits: the files of `Meta/` and `Tactic/` that had none, and `Mathlib/AdjointSpace.lean`), and the heading of
  `Loop.lean` names the topic. The order is the byte order of the paths: the files of a folder, then its subfolders.

### Done (Phase 7)

Tree of `Tests/` (140 Lean files, all imported by `Tests.lean`; the lakefile's four `lean_lib Tests.*` entries and the `lean_exe tests` follow the new names):

```
Tests/
  Algebra 5, Algorithms 2, Index 6, Interface 15, IR 6, Kernel 3, Loop 5, Mathlib 1, Meta 3, Rounding 8,
  Scalar 20, SmallTensor 22, Storage 8, Tactic 2, Tensor 31                          137 files in 15 directories
  Util.lean, Audit.lean, BatteriesCompat.lean                                         3 files at the top
  CodegenFixtures/                                                                    9 files, not Lean (the fixtures of `scripts/codegen_check.py`)
```

- **Tests (s2, s3).** A test is in the directory of its subject's topic; `Tests/IR/` has the tests of the generated code (`CodegenCheck` and the
  `*IR` and `*Compiler` tests); the `SmallTensor` prefix of the file names is dropped; `Tests/Rounding.lean` is `Tests/Rounding/Instances.lean`.
  Only `Util` (shared helpers), `Audit` (the trust audit of the whole library) and `BatteriesCompat` (clashes of the whole library with Batteries)
  stay at the top. Namespaces and `#guard_msgs` outputs are unchanged; `lake test` runs the same tests as before.
- **Umbrellas (s4).** `NumLean.lean` (17 lines) imports exactly the 14 topic umbrellas `NumLean/{Algebra,Algorithms,Index,Interface,Kernel,Loop,
  Mathlib,Meta,Rounding,Scalar,SmallTensor,Storage,Tactic,Tensor}.lean` (605 lines in all, 10 of them new in this phase). Each umbrella imports every
  module of its folder, `Internal/` included, so the module set of the closure of `NumLean` is the same 515 modules as before. `HAND_KEPT` of
  `scripts/fix-imports.sh` is empty, so `Meta.lean`, `Meta/Visualize.lean` and `Tactic/ApplyRuleSets.lean` are regenerated; the other umbrellas
  that stand for a folder are `Interface/Host.lean`, `Rounding/Internal/IEEE.lean`, `Mathlib/{Rounding,AdjointSpace}.lean`.
- **New files.** `NumLean/README.md` (76 lines: the naming convention and the layout page), `AGENTS.md` (209 lines, generated by
  `scripts/lint-layout.sh --agents`), `scripts/lint-layout.sh` (393 lines: the tier report and the file-map generator),
  `ai/notes/interfaces_readme_old.md` (the rest of the old `NumLean/Interfaces/README.md`, 1,353 lines, until the docs plan). The three
  precompiled roots moved (s1): `Storage/Internal/Native.lean`, `Scalar/Internal/FastLiterals.lean` and
  `Interface/Host/Internal/Complex64/NativeKernels.lean`, with their `lean_lib`s.
- **`NumLean/Interfaces/` and `NumLean/Data/` no longer exist** (`ls NumLean/Interfaces NumLean/Data` fails for both), which completes the Phase 6
  sentence that they still held `README.md` and the three roots with `Scalars.lean`; the old-path grep outside `ai/notes` finds nothing (s7).
- **Tier 1** is 14,435 lines in 103 files (the Done records give the same file counts, and the same lines up to the edits listed in `### Phase 7
  decisions`), under the "about 15,000" of the exit criterion; the table per topic is in `## Tiers by topic`. The report of
  `scripts/lint-layout.sh` has one tier-1 file over 300 lines (`Index/HTuple.lean`, 307), one tier-2 file over 500 (`Rounding/AlgorithmsLemmas.lean`,
  502) and 17 proofs over 25 lines, all in tier-2 files; all of them are in `## Not split`.
- **Docstrings (s7, s8).** The six stale docstring references, the three Phase 6 nits and the three "design rule N" docstrings are fixed; 17
  files of `Meta/`, `Tactic/` and `Mathlib/AdjointSpace.lean` got a module docstring for `AGENTS.md`.
- **Downstream.** The resolution check of `## Downstream imports` finds that all 227 `import NumLean…` lines of the nine downstream repositories (59 distinct
  modules) resolve through the tables of Phases 1 to 7 to modules that exist on this branch. The repositories were **not built against this
  branch**, and cannot be in this check: they get NumLean from git, pinned to tags or commits of `github.com/scilean/NumLean` in their lakefiles
  and manifests (`NumLeanOpenCL`: `v4.35.0`; `NumLeanSparse`: a commit; `NumLeanSpecialFunctions`: a commit of `master`; `SciLean` and `SciLeanFEM`: toolchain tags).
  Building them against this branch means changing those manifests and rebuilding their dependencies, and downstream repositories may not be edited
  here. The gate snapshot that the exit criterion names is therefore open: each downstream repository has to change its import lines by the tables
  (rule 7) and its pin, and be built, when this branch is merged and tagged.
- **Checks run at the end of the phase** (in `.agentcall/cleanup-c5-layout-plan-phase`, on top of commit `74d07e5`, working tree clean):
  - `lake build NumLeanAll Tests`: 4,008 jobs, completes; no `warning` or `error` line in the log (the build only replayed the cached modules,
    which print their `#guard_msgs` and linter messages: no warning among them).
  - `lake test`: passes, ends with `tests done!` (134 lines of output, no warning, error or failure).
  - Benchmarks: `lake build` of the 22 `lean_exe` of the lakefile except `tests` (`floatArrayTensorBenchmark`, `kernelMapBenchmark`,
    `gemmBatchConjBenchmark`, `bufferBenchmark`, `complex64GemvBenchmark`, `prodIndexBenchmark`, `scalarCompareBenchmark`, `floorBenchmark`,
    `fmaBenchmark`, `doubleDoubleBenchmark`, `tensorOpsBenchmark`, `blas1FixedCostBenchmark`, `sliceRangeOpsBenchmark`, `copySliceBenchmark`,
    `forAllBenchmark`, `shortRowBenchmark`, `ndArrayPushBenchmark`, `bucketBenchmark`, `reserveBenchmark`, `smallTensorFemBenchmark`,
    `smallTensorP2PBenchmark`, `adaptiveFloatDetBenchmark`): 7,531 jobs, all built and linked.
  - `scripts/fix-imports.sh`: no `updated:` line; `git status --porcelain` is empty before and after (read-only git only).
  - `bash scripts/lint-layout.sh`: tier 1 is 103 files and 14,435 lines; the report has no 'out of date' line, and
    `scripts/lint-layout.sh --agents | cmp - AGENTS.md` is silent.
  - `bash Tests/CodegenFixtures/run.sh`: exit 0, 54 `ok:` lines and no failure.
  - `python3 -I scripts/codegen_check.py --spec Benchmarks/CBaseline/<spec>.json` on the five specs, after building `Benchmarks.FmaBenchmark`,
    `Benchmarks.DoubleDoubleBenchmark`, `Tests.IR.AdaptiveFloatIR` and `Benchmarks.SmallTensor.FemQuad` and `.P2P` with their `:c.o.export` and
    `:c.o.noexport` targets (3,754 jobs): all five exit 0 with the counts of Phase 6 (adaptive float 19 functions, double-double 10 loops and one
    wrapper, fma 55, small-tensor FEM 3, P2P 2, none with a violation).
  - The phase is not marked `[done]` here: the program marks it. The gate review passed; only the downstream gate snapshot above stays open.
- **Left for a later docs pass (gate).** `NumLean/Mathlib/Analysis/InnerProductSpace/ProdPi.lean` still says "design rule 4" three times
  (lines 9, 22, 33). The Phase 7 item named only the `Algebra/` docstrings, so it was not touched; replace the phrase by the property it
  refers to, as was done for `Algebra/`.

## Not split

Rule 10: every cut that was not made because a public declaration would change (a rename, a changed statement, changed
generated code), or because the cut would break an import chain or a tier rule. Each entry says what was left, why, and the
phase decision that took it. The second half lists the current findings of `bash scripts/lint-layout.sh`.

**Cuts, merges and moves that were not made**

- **`Rounding/Summation.lean` was not created** (the tree named it). Its content would be `Rounding.foldl_add_error_le` and
  `pairwise_error_le` in `NumLean/Mathlib/Rounding/SumOrders.lean`, which stays by the Phase 1 text, and a scalar-level
  restatement would be a new lemma (rule 10). Phase 1, `### Done (Phase 1)`.
- **`NumLean/Mathlib/Rounding/**` is not moved into `Rounding/`.** It is the pure-ℝ toolkit (no NumLean type), which stays by the
  Phase 1 text; it is the first exception of `## Rounding outside Rounding/`.
- **G13: `abs_fst_add_abs_snd_twoProd_le`, `twoProd_hunder` (now `mul_eq_zero_or_exactProductBound_le_of_onGrid`), `isNonzero`,
  `signOf` and `abs_twoSum_snd_le` are not moved next to the error-free transformations.** They are declared in the `AdaptiveFloat`
  and `DoubleDouble` namespaces; moving them to `NumLean.IEEEBinary` renames them (rule 10). They are in
  `Scalar/Internal/{DoubleDouble,AdaptiveFloat}/` (Phase 1 and Phase 2 decisions, "G13").
- **`Rounding/ErrorFree.lean`: the internal proofs state the exactness theorems with the definitions unfolded** (the `let`s of
  `twoSum`, the powers for `magicConstant` and `exactProductBound`), because `Internal/` cannot import the tier-1 file that
  defines them. The Phase 1 limit: this suits small non-recursive definitions only.
- **`DoubleDouble` and `AdaptiveFloat` keep their definitions and their `*Spec` statements in separate tier-1 files**
  (`Scalar/DoubleDouble{,Spec}.lean`, `Scalar/AdaptiveFloat{,Spec}.lean`). The recursive or large definitions (`grow`, `foldComps`,
  `mul`) cannot be unfolded in a statement (the Phase 1 limit), so the specification theorems stay in tier 1 as
  `:= Internal.<Topic>.<name> …` and the proofs, with namesakes in `NumLean.Internal.<Topic>`, are in
  `Scalar/Internal/{DoubleDouble,AdaptiveFloat}/`. Phase 2 decisions, "`DoubleDouble` and `AdaptiveFloat` are two tier-1 files each".
- **`Tensor.toCn_apply_eq_toRn` and `Tensor.toRn_zero` keep `[LawfulRoundingROps K]`** in `Tensor/Algebra/ToRn.lean`: a smaller class
  changes their statements (rule 10). Phase 2 decisions; second exception of `## Rounding outside Rounding/`.
- **`HTuple.Index.toFin_ofFin` keeps its proof (22 lines) in `Index/HTuple.lean`** (exception to rule 2): `equivFin` uses it and
  `ofFin`/`toFin` are recursive, so an `Internal` theorem of the same name could not state it. It is an equation-compiler theorem
  (arms `| pat => …`), which the proof-length heuristic of `scripts/lint-layout.sh` skips. Phase 3 decisions.
- **`Index/HTuple.lean` has 307 lines** (22 of them its module docstring). The `h(..)`/`hp(..)` notation was cut into
  `Index/HTupleNotation.lean` (370 → 307); the rest is the type and its operations, and moving definitions to tier 2 is against rule 1.
  It is the only tier-1 file over 300. Phase 3 decisions, "Tier-1 count".
- **Run-time definitions stay next to their csimp lemmas and `implemented_by` bodies, in tier 1** (exceptions to rule 3, so that the
  generated code is unchanged): `numel` with `numelRec`, `numelRec_eq_numel`, `numelImpl` and `numel_eq_numelImpl` in
  `Index/Range.lean` (Phase 3); `roundUp` with `roundUpImpl` and `roundUp_eq_roundUpImpl` in `Storage/ByteRepr.lean`; `getDImpl`,
  `getBangImpl` and `getNatBangImpl` in `Storage/Buffer.lean`, because they take a `Buffer` and no `Internal/` file can come
  between the type and them (Phase 4); `extractImpl` in `Tensor/View.lean`, directly before `extract` (Phase 5); `growImpl` in
  `Scalar/AdaptiveFloat.lean` (Phase 2).
- **The scalar instance `HasFlatRepr R Rs 1` stays in `Storage/HasFlatRepr.lean`** (exception to rule 4): in
  `HasFlatRepr/Instances.lean` it would bring the product and sigma instances into the closure of every importer. Phase 4.
- **The `macro_rules` extension of `get_tensor_elem_tactic` for `FinHTupleMap` stays in `Index/Layout.lean`**, not in
  `Tactic/GetTensorElem.lean`: Phase 3 made it part of the tier-1 offer of `Layout`, and the default arguments of
  `LayoutConstructors` and every importer of `Layout` need it. Phase 6 decisions.
- **`Loop/HTupleRange.lean` stays one tier-1 file (about 260 lines)**, with `.enum`: the profile classes and their one-line
  structural instances are the loop API, and moving them to `Internal/` would make every user import an Internal file. Phase 3.
- **`Interface/Host/Internal/{StridedTensorAlgebra (515 lines), TensorAlgebra (410)}.lean` are not cut.** They are the walk loops of
  the generic `TensorRingOps` instance, definitions and `unsafe` bodies next to their `implemented_by` definitions (rule 3); the
  step moved them whole. Phase 4 decisions, "Tier-3 file over 500". Neither is tier 1 or 2, so the lint does not report them.
- **The merge and deduplication of finding A12 are not made** for `Interface/Host/Internal/Complex64/{TensorAlgebra,
  NativeTensorAlgebra,RealAction}.lean`: they move whole, because the merge would change declarations (rule 10). Phase 4.
- **`Interface/Spec/TensorAlgebraFoldl.lean` is not merged into `TensorAlgebraLemmas.lean`**: the merged file would have about 530
  lines. It stays a tier-2 file of its own and imports both lemma files. Phase 4.
- **`Tensor/Lookup.lean` is not merged into `Tensor/Gather.lean`**: `Interface/Spec/TensorType` imports `Lookup` and `Gather`
  imports `Interface/TensorType`, so the merge is an import cycle. Phase 5 decisions, "Single-topic tensor files".
- **`Tensor/MapLemmas.lean`: the `Lawful` sections of `Map` and `ComplexMap` are kept as two sections** with their own `variable`
  blocks; their proofs are not merged (rule 10). Phase 5.
- **The tier-3 files over 300 lines are moved whole**: `Tensor/Internal/Notation/Elab.lean` (367), `Kernel/Internal/Compile/
  ComplexRules.lean` (326) (Phase 5), `Scalar/Internal/AdaptiveFloat/{Grow (387),Mul (435)}.lean` (Phase 2: the long proofs `grow_spec`, `size_grow_le`,
  `onGrid_grow`, `magSum_grow_le` and `mul_spec` of the `AdaptiveFloat` specification, with the list models they use; the Phase 2 record
  calls them "the only files over 300 outside tier 1"), and `SmallTensor/Internal/Generate.lean` (578).
  **`SmallTensor/Internal/Generate.lean` moved whole and G6's deduplication of its helpers was not made**: it changes code (rule 10),
  and the generated code must stay identical. Phase 6 decisions.
- **G4's `SmallTensor/Index.lean` is not created**: the tree has no such file; `ix1`/`ix2` stay in `Basic`, `toFin1`/`toFin2` in
  `Notation`, `flatIndex`/`unflatten` in `Internal/HasFlatRepr`, and the bridge lemmas would be new. Phase 6 decisions.
- **`Algorithms/` has no `LogSumExpLemmas.lean` and no `Internal/`**: after Phase 1, `LogSumExp.lean` is 148 lines of definitions, `Spec`
  equations and exact statements, and `LinearInterp.lean` is 38. Its error bounds are in `Rounding/Algorithms.lean`. Phase 6 decisions.

**Findings of `bash scripts/lint-layout.sh` (Phase 7, s9)**

- **Tier-1 files over 300 lines: `Index/HTuple.lean` (307).** See above.
- **Tier-2 files over 500 lines: `Rounding/AlgorithmsLemmas.lean` (502).** The six headline bounds of `Rounding/Algorithms.lean` need the
  constants `LogSumExpNaive.sumRelError`, `LogSumExp.termErrorOfHugeSpread`, `sumRelErrorOfHugeSpread`, `shiftPerturbation`,
  `termError`, `sumRelError` and the lemmas about them, which therefore cannot be in that file (its internal proofs import them).
  The file is two lines over a limit that the plan states as "about 500", and cutting it would split the lemmas that share those
  constants. Phase 1 decisions, "The `logsumexp`/`softmax` error constants are tier 2".
- **Proofs over 25 lines outside `Internal/` and `Mathlib/`: 17, all in tier-2 files, none in tier 1.** Rule 2 keeps the proofs of
  a tier-2 file inline unless the file exceeds about 500 lines. Each file is below that except `AlgorithmsLemmas.lean`.
  - `Index/HTuple/Order.lean` (347 lines): `elementwiseLE_iff_get` (31), `elementwiseLT_iff_get` (31), the characterizations of the
    elementwise orders by entries.
  - `Index/RangeLemmas.lean` (238): `mem_rco_mono` (31), used by the `grind_htuple_order` tactic files.
  - `Interface/Spec/LayoutMapLemmas.lean` (222): `fold_layout_ext` (34, a statement about `Fold`) and `getElem_map₂` (102), the entry law of the `Vector`
    specification `Layout.map₂`; `Interface/Spec/TensorScatterLemmas.lean` (93): `getElem_tensorScatterAdd` (40), the
    per-destination specification of the ordered scatter.
  - `Loop/FoldLemmas.lean` (216): `fold_getElem_setElem_ext` (97) and `fold_ext` (27), the scatter statements of `Fold`;
    `Loop/HTupleRangeLemmas.lean` (122): `sum_zeroRange_eq_fin` (28, private).
  - `Rounding/AlgorithmsLemmas.lean` (502): `exp_sub_error_le` (27), `sumExpSub_error_le_of_huge_spread` (30), `sumExpSub_error_le`
    (36), `logSumExp_error_le_of_sum_error_le` (57), `softmax_error_le_of_sum_error_le` (44): the file is the lemma library of
    the `logsumexp` and `softmax` bounds, as above; the last two could be moved to `Rounding/Internal/` as namesake proofs (rule 2)
    if a later pass wants the file below 500.
  - `Rounding/TensorLemmas.lean` (331): `minEntry_spec` (33, private), the `minEntry` counterpart of `maxEntry_spec`, moved
    whole from `Tensor/MaxEntry.lean` in Phase 1.
  - `Scalar/AdaptiveFloat/Within.lean` (201): `GrowBudget.growFactor_pow_le` (31), a lemma on the side conditions of `Within`;
    the file is tier 2 as a whole (Phase 2).
  - `SmallTensor/CrossLemmas.lean` (137): `cofactorFn_eq` (30), the cofactor identity among the exact laws of `Cross` (Phase 6, s7).
  The proof lengths are the heuristic of `scripts/lint-layout.sh` (the lines after the one that ends the statement); the longest, `getElem_map₂`
  (102) and `fold_getElem_setElem_ext` (97), are the candidates if the owner wants long proofs out of tier 2 as well.

## Tiers by topic

The output of `bash scripts/lint-layout.sh` (part 4) at the end of Phase 7, s9; lines are counted with `wc -l`. The tier rules are in the
header of the script and in `### Phase 7 decisions`.

| topic | tier-1 files | tier-1 lines | tier-2 lines | internal lines |
|---|---:|---:|---:|---:|
| Algebra | 6 | 442 | 850 | 0 |
| Algorithms | 2 | 186 | 0 | 0 |
| Index | 11 | 2,068 | 2,574 | 859 |
| Interface | 12 | 1,569 | 1,705 | 2,537 |
| Kernel | 3 | 391 | 421 | 813 |
| Loop | 4 | 565 | 645 | 1,413 |
| Rounding | 8 | 1,567 | 1,368 | 7,289 |
| Scalar | 15 | 1,634 | 1,196 | 3,457 |
| SmallTensor | 11 | 1,458 | 843 | 1,402 |
| Storage | 7 | 1,054 | 1,245 | 2,771 |
| Tensor | 24 | 3,501 | 1,631 | 1,676 |
| **total** | **103** | **14,435** | **12,478** | **22,217** |

The tier-1 total of the library is 14,435 lines in 103 files: about the 14,400 expected from the Done records and under the "about
15,000" of the exit criterion; the largest tier-1 file is `Index/HTuple.lean` (307). `Mathlib/`, `Meta/` and `Tactic/` are not tiered, and
neither are the topic umbrellas `NumLean/<Topic>.lean`: they have 5,940, 1,613, 852 and 605 lines.

## Downstream imports

Phase 1 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*` and `.agentcall`) for the old modules.
`NumLeanSpecialFunctions` is the only repository that imports them; the other repositories (`SciLean*`,
`NumLeanSparse`, `NumLeanOpenCL`) have no import of a moved module. The old module becomes:

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Data.Scalars.IEEE.Binary` | `NumLean.Rounding.Internal.IEEE.Binary` for the class `IEEEBinary`, `instToReal` and the unpack lemmas; the rest of the old file is split by section: `…IEEE.Constants` (`toReal_zero`, `toReal_one`, `toReal_machinePrec`, `unitRoundoff_eq`, …), `…IEEE.StandardModel` (`isFinite_add`, `add_error_le`, …), `…IEEE.Grid` (`precision`, `emin`, `maxFinite`, `isBinaryFloat_toReal`, `isNearestFloat_*`, `toReal_*_of_isBinaryFloat`), `…IEEE.TwoPow` (`twoPow`, `TwoPowInRange`), `…IEEE.Fma` (the laws of `IEEEBinary.fma`), `…IEEE.ExactOps` (`neg`, `abs`, `max`, `min`, comparisons), `…IEEE.RoundingFamily` (`floor`, `ceil`, `round`, `cellIndex`), `…IEEE.Literals` (decimal literals), `…IEEE.OfIEEEBinary` (`LawfulRoundingROps.ofIEEEBinary`) | `Data/Scalars/IEEE/{Faithful,PolyEval,ConvertBinary}.lean` |
| `NumLean.Data.Scalars.IEEE.Fma` (the model specification `fma_spec`) | `NumLean.Rounding.Internal.IEEE.Model.Fma`. The new `NumLean.Rounding.Internal.IEEE.Fma` is a different file: the laws of `IEEEBinary.fma`, from the old `Binary` | `Data/Scalars/IEEE/Convert.lean` |
| `NumLean.Data.Scalars.IEEE.Pack` | `NumLean.Rounding.Internal.IEEE.Model.Pack` | `Data/Scalars/IEEE/Convert.lean` |
| `NumLean.Data.Scalars.IEEE.OfBits` | `NumLean.Rounding.Internal.IEEE.OfBits` | `Data/Scalars/IEEE/OfBits.lean`, `Mathlib/PolyApprox/Kernels/{ExpCore,Log1p,Sin}.lean`, and the tests `SpecialTables`, `FloatLogAccuracy`, `FloatExpAccuracy`, `PolyApprox/Dyadic` (public and meta imports) |
| `NumLean.Data.Scalars.IEEE.Exact` | `NumLean.Rounding.Internal.IEEE.Exact` | `Data/Scalars/IEEE/Exact.lean` |
| `NumLean.Data.Scalars.IEEE.ErrorFree` | `NumLean.Rounding.ErrorFree` (the definitions and the exactness statements); `NumLean.Rounding.ErrorFreeLemmas` for the other lemmas, e.g. `fastTwoSum_spec_of_exponent_le` and the `twoSum` grid lemmas | `Data/Scalars/IEEE/ErrorFree.lean` |
| `NumLean.Data.Scalars.Float64.Rounding`, `…Float32.Rounding` | `NumLean.Rounding.Instances` for the instances and the headline values `Float64.unitRoundoff_eq_two_zpow`, …; `NumLean.Rounding.Internal.Float64` / `Float32` for the per-type facts (the `IEEEBinary` instance, `ofScientific_error_le`, `isFinite_pi`, `pi_error_le`) | `Data/Scalars/Float{64,32}/{NonFinite,FloatFacts}.lean`, `Float32/Convert.lean`, `SpecialFunctions/Internal/Float64/{Exp,Log}/Basic.lean`, the tests `Faithful` and `PolyEval` |
| `NumLean.Interfaces.Rounding.Elem` | `NumLean.Rounding.ElementaryFn` (the functions and the class `ElementaryFnAccuracy`); `NumLean.Rounding.ElementaryFnLemmas` for the nine theorems (`eval_eq_ofReal`, `exp_error_le`, …) | test `ElemLaws` |
| `NumLean.Data.ArrayType.TensorRounding`, `…ComplexTensorRounding` | `NumLean.Rounding.Internal.Host`, `NumLean.Rounding.Internal.ComplexHost` | `NumLeanOpenCL/Data/Ring/Admissible.lean` (a row added in Phase 7, s9: the Phase 1 grep did not list this importer) |

`NumLean.Rounding.Internal.IEEE` (the umbrella) imports every module of the `IEEE/` rows, so it replaces any of them
where the split target is unclear. The other moved modules have no importer in these repositories: for completeness,
`Interfaces.Rounding.{ROps,RCOps}` → `NumLean.Rounding.Scalar` (and `ScalarLemmas`),
`Interfaces.Rounding.{TensorRingOps,ComplexTensorRingOps}` → `NumLean.Rounding.{Interface,ComplexInterface}`,
`Interfaces.Rounding.{RCOpsNorm,RCOpsLoop}` → `NumLean.Rounding.Internal.{ComplexScalarBounds,ComplexLoopBounds}`,
`Data.ArrayType.{TensorRounding,ComplexTensorRounding}` → `NumLean.Rounding.Internal.{Host,ComplexHost}`,
`Data.Scalars.*.TensorRounding` → `NumLean.Rounding.Instances`,
`Data.Tensor.Algebra.{Rounding,MatrixRounding}` → `NumLean.Rounding.{Tensor,TensorLemmas}`, and the error bounds of
`Algorithms.{LinearInterp,LogSumExp}` → `NumLean.Rounding.Algorithms` (with `AlgorithmsLemmas`). The files of
`NumLeanSpecialFunctions` have to change the import lines only; no declaration is renamed.

Phase 2 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself)
for `NumLean.Interfaces.Algebra.*`, `Interfaces.{ToReal,RealModel,ComplexModel}`, `Data.Prod.Algebra.*` and
`Data.Scalars.*`. Importers are `NumLeanSpecialFunctions`, `NumLeanOpenCL`, `NumLeanSparse`, `SciLean` and
`SciLeanFEM`; no other repository imports a module that Phase 2 moved. The old module becomes:

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Interfaces.Algebra.RCLike.Basic` | `NumLean.Scalar.{RCOps,ROps,ScalarOf}`, and `NumLean.Scalar.{RCOpsLemmas,ROpsLemmas}` for the lemmas on `LawfulRCOps` and `LawfulROps` | `NumLeanSpecialFunctions/Interfaces/Algebra/RCLike/Basic.lean` (its docstring also names the old module path) |
| `NumLean.Interfaces.RealModel`, `…ComplexModel` | `NumLean.Scalar.Model` | `SciLean/Basic.lean`, `SciLeanFEM/Basic.lean` (`RealModel` only) |
| `NumLean.Data.Scalars.Float64`, `…Float32` (umbrellas) | `NumLean.Scalar.Float64`, `NumLean.Scalar.Float32` (they import the five or six internal files) | `NumLeanOpenCL/Data/Scalar/{Basic,Basic64}.lean`, `NumLeanSparse` (`NumLeanSparseBench/Main.lean` and 30 tests) |
| `NumLean.Data.Scalars.Complex32` (umbrella) | `NumLean.Scalar.Complex32` | `NumLeanOpenCL/Data/Scalar/Basic.lean` |
| `NumLean.Data.Scalars.Complex64` (umbrella) | `NumLean.Scalar.Complex64`; the tensor-level modules `NativeKernels`, `NativeTensorAlgebra`, `RealAction` and `TensorAlgebra` stayed in the old `Data/Scalars/Complex64/` folder until Phase 4 deleted its umbrella (see the Phase 4 table), so a client that wants the tensor instances imports both `NumLean.Scalar.Complex64` and the `Interface.Host.Internal.Complex64` modules | `NumLeanOpenCL/Data/Scalar/Basic64.lean` |
| `NumLean.Data.Scalars.Float{64,32}.Basic` | `NumLean.Scalar.Internal.Float{64,32}.Basic` (the type `Float{64,32}`) | `NumLeanSpecialFunctions/Data/Scalars/Float{64,32}/{Bits,Scale2,MagicRound}.lean` |
| `NumLean.Data.Scalars.Real` | `NumLean.Scalar.Real`; `NumLean.Scalar.Internal.Real.{HasFlatRepr,RealModel}` for the storage and model instances | `NumLeanSparse` tests `CooTensor`, `CscMatrix`, `CsrMatrix`, `SparseVector` |
| `NumLean.Data.Scalars.Integers` | `NumLean.Scalar.Integers` | `NumLeanSparse/Internal/CooTensor/Sort.lean`, test `SparseVector` |
| `NumLean.Data.Scalars.{Float64,Float32,Complex64,Complex32}.TensorRounding` (moved in Phase 1; the Phase 1 table has no importer for it, but `NumLeanOpenCL` has one) | `NumLean.Rounding.Instances` | `NumLeanOpenCL/Data/Ring/Admissible.lean` |
| `NumLean.Data.Scalars.FastLiterals` | `NumLean.Scalar.Internal.FastLiterals` (Phase 7, s1) | `NumLeanSpecialFunctions/Data/Scalars/FastLiterals.lean` |

The other moved modules have no importer in these repositories: for completeness,
`Interfaces.Algebra.{Group,Ring,Field}` (`.Basic`, `.Lawful`) → `NumLean.Algebra.{Group,Ring,Field}` and
`NumLean.Algebra.Bridge.{Group,Ring,Field}`; `Interfaces.Algebra.{Module,Axpy}` → `NumLean.Algebra.Module` (with
`Algebra.Bridge.Algebra`); `Interfaces.Algebra.MatrixOps` → `NumLean.Algebra.VMul`; `Interfaces.Algebra.Equiv` →
`NumLean.Algebra.Equiv`; `Interfaces.Algebra.{RNorm,NormedGroup,NormedRing,NormedField,NormedAlgebra}` →
`NumLean.Algebra.{Normed,NormedLemmas}` and `NumLean.Algebra.Bridge.{Normed,Algebra}`; `Interfaces.ToReal` →
`NumLean.Scalar.ToReal`; `Interfaces.Algebra.RCLike.Lawful` → `NumLean.Scalar.{Bridge.RCLike,Real,RealLemmas}`;
`Data.Prod.Algebra.*` → `NumLean.Algebra.Instances.Prod`; `Data.Scalars.DoubleDouble.{Basic,Add,Mul}` →
`NumLean.Scalar.{DoubleDouble,DoubleDoubleLemmas,DoubleDoubleSpec}` and `NumLean.Scalar.Internal.DoubleDouble.{Add,Mul}`;
`Data.Scalars.AdaptiveFloat.{Basic,Check,Grow,Sign,Sum,Mul,Within,InputRange,Scalar}` →
`NumLean.Scalar.{AdaptiveFloat,AdaptiveFloatLemmas,AdaptiveFloatSpec}`, `NumLean.Scalar.AdaptiveFloat.{Within,InputRange,Instances}`
and `NumLean.Scalar.Internal.AdaptiveFloat.{Loops,Grow,Sign,Sum,Mul}`; `Data.Scalars.Float{64,32}.{Algebra,Floor,CNames,HasFlatRepr,RealModel}`
and the `Complex{64,32}` namesakes → `NumLean.Scalar.Internal.<Scalar>.<same name>`. The `AdaptiveFloat.Det` module
stays at `NumLean.Data.Scalars.AdaptiveFloat.Det` (with the new `…SmallTensorOps`) until Phase 6. The files of the
downstream repositories have to change the import lines only; no declaration is renamed.

Phase 3 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself) for
`NumLean.Data.{HTuple,FinHTuple,Prod,RangeEnum,Tensor.{Rank,Shape,Index,Layout}}`, `NumLean.Interfaces.{IndexType,
TensorIndexType,Order,UntypedIndex,Fold}` and `NumLean.Meta.ForAll`. Only two repositories import a module that Phase 3
moved (`NumLeanSparse` and `SciLean`, one file each); the others have no such import. The old module becomes:

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Interfaces.Fold.RcoNative` | `NumLean.Loop.Range` for the classes `RcoNativeStep`, `LawfulRcoNativeStep` and the enumeration `rcoNativeEntries`; `NumLean.Loop.Internal.RcoNative` for `foldRcoNativeLoop`, the `Std.Rco` instances and the instances of `Nat`, `Int`, `UInt64`, `USize`; `NumLean.Loop.RangeLemmas` for `Fin.equivZeroRange` | `NumLeanSparse/NumLeanSparse/Internal/IndexArray/IndexInteger.lean` |
| `NumLean.Interfaces.Fold.ForAllIn` | `NumLean.Loop.ForAll` for the class `ForAllIn'`, `LawfulForAllIn'` and `ForAllIn'.run_forAllIn'`; `NumLean.Loop.Internal.ForAllRcoNative` for the `Std.Rco` instances and `rco_native_mprod_loop` | `SciLean/SciLean/Internal/Spec/Loop.lean` |

`NumLean.Loop` (the umbrella) imports every `Loop/` module and replaces `NumLean.Interfaces.Fold` and
`NumLean.Meta.ForAll`. The other moved modules have no importer in these repositories: for completeness,
`Interfaces.IndexType` → `NumLean.Index.IndexType` (class) and `NumLean.Index.Instances.IndexType` (instances);
`Interfaces.Order` → `NumLean.Index.Order`; `Interfaces.UntypedIndex` → `NumLean.Index.UntypedIndex`;
`Data.Prod.Order` → `NumLean.Index.Instances.Prod`; `Data.HTuple.Basic` → `NumLean.Index.{HTuple,HTupleNotation,
HTupleLemmas,Range,RangeLemmas}`, `NumLean.Index.HTuple.Refines` and `NumLean.Index.Internal.Descriptor`;
`Data.HTuple.{Ops,Algebra}` → `NumLean.Index.HTuple.{Ops,Algebra}` (the refinement parts in `…Refines`);
`Data.HTuple.Order` → `NumLean.Index.HTuple.Order` (with `Index.Range{,Lemmas}` for the range membership and
`Index.Internal.RowMajor` for the row/column-major bijections); `Data.HTuple.Range` → `NumLean.Index.Range{,Lemmas}`;
`Data.HTuple.{GetElemTactic,GetElemTacticInit}` → `NumLean.Index.Internal.{GetElemTactic,GetElemTacticInit}`;
`Data.HTuple.HTupleMap` → `NumLean.Index.HTupleMap`; `Data.FinHTuple.Basic` → `NumLean.Index.FinHTuple{,Lemmas}`;
`Data.FinHTuple.Pretty` → `NumLean.Index.Internal.Pretty`; `Data.FinHTuple.FinHTupleMap` → `NumLean.Index.{Layout,
LayoutConstructors}` and `NumLean.Index.Internal.{LayoutInjective,LayoutRange}`; `Data.Tensor.{Rank,Shape,Index}` and
`Interfaces.TensorIndexType` → `NumLean.Index.{Shape,ShapeLemmas}` and `NumLean.Index.Instances.TensorIndexType`;
`Data.Tensor.Layout` → `NumLean.Index.{Layout,LayoutConstructors,LayoutLemmas}` and `NumLean.Index.Internal.Descriptor`
(`Layout.pushTo`, `offsetUSize`); `Interfaces.Fold.Basic` → `NumLean.Loop.Fold`; `Interfaces.Fold.Fin` →
`NumLean.Loop.Range` (`FinRangeView`) and `NumLean.Loop.RangeLemmas`; `Interfaces.Fold.{RangeIso,Lemmas}` →
`NumLean.Loop.{RangeIso,FoldLemmas}`; `Interfaces.Fold.{Commute,Embedding,Filter}` →
`NumLean.Loop.Internal.{Commute,Embedding,Filter}`; `Meta.ForAll.Notation` → `NumLean.Loop.ForAll` and
`NumLean.Loop.Internal.ForAllElab`; `Data.HTuple.RangeIterator` and `Data.RangeEnum` → `NumLean.Loop.HTupleRange`;
`Data.HTuple.{Fold,ForAllIn}`, `Data.Prod.Fold`, `Data.FinHTuple.Fold` → `NumLean.Loop.Internal.{HTupleFold,
HTupleForAllIn,ProdFold}` and `NumLean.Loop.HTupleRangeLemmas`; the umbrellas `Data.HTuple`, `Data.FinHTuple` and
`Data.Prod` → the specific `Index/` modules and `NumLean.Loop`. The two files above have to change the import lines
only; no declaration is renamed. (`SciLean/ai/notes/design.md` also names an older path, `NumLean/Meta/ForAll/RcoNat.lean`,
in prose; it is not an import.)

Phase 4 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself) for
`NumLean.Interfaces.{ByteRepr,HasFlatRepr*,ArrayType,TensorType,TensorScatter,TensorAlgebra,TensorKernel,
ComplexTensorKernel,SetElem,CopyInto}` and `NumLean.Data.{ByteRepr*,Buffer*,Vector*,ArrayType*,Tensor.LayoutWalk,
Scalars.Complex64*}`. Three repositories import a module that Phase 4 moved: `NumLeanOpenCL` (12 files), `NumLeanSparse`
(3) and `NumLeanSpecialFunctions` (2); the others (`SciLean*`) have no such import. The old module becomes:

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Data.Buffer` (umbrella) | the ten `NumLean.Storage.{Buffer,BufferLemmas,BufferOps,BufferOpsLemmas,BufferBuild,BufferBuildLemmas}` and `NumLean.Storage.Internal.{BufferOps,BufferBuild,BufferBuildMap,BufferBuildBlocks}`, and `NumLean.Interface.Host.Internal.Buffer` for the `ArrayType (Buffer K) K` instance | `NumLeanOpenCL/Data/CLBuffer/Basic.lean`, `NumLeanSpecialFunctions/SpecialFunctions/Internal/Float64/{Exp,Log}/Table.lean` |
| `NumLean.Data.Buffer.InPlace` | `NumLean.Storage.BufferBuild` (the operations) and `NumLean.Storage.BufferBuildLemmas` (the laws); the loops are in `NumLean.Storage.Internal.BufferBuild{,Map,Blocks}`, which `BufferBuild` imports | `NumLeanOpenCL/Data/CLBuffer/{Copy,Replicate}.lean`, `NumLeanSparse/Internal/IndexArray/Storage.lean`, `NumLeanSparse/Internal/Compressed/Kernels.lean` |
| `NumLean.Data.Buffer.Ops` | `NumLean.Storage.BufferOps` and `NumLean.Storage.BufferOpsLemmas` (byte helpers in `NumLean.Storage.Internal.BufferOps`) | `NumLeanOpenCL/Data/CLBuffer/PushPop.lean` |
| `NumLean.Data.Vector.TensorType` | `NumLean.Interface.Spec.TensorType` and `NumLean.Interface.Spec.TensorTypeLemmas` (`Vector.copySlice`, `copySliceSelf`, `swapSliceSelf` and their entries) | `NumLeanOpenCL/Data/CLBuffer/Layout.lean` |
| `NumLean.Data.Vector.TensorType.CopyGather` | `NumLean.Interface.Spec.TensorType` and `NumLean.Interface.Spec.TensorTypeLemmas` (`Vector.copyGather`, `getElem_copyGather`; the file is merged into `Spec/TensorType`) | `NumLeanOpenCL/Data/CLBuffer/Gather.lean` |
| `NumLean.Interfaces.TensorAlgebra` | `NumLean.Interface.TensorAlgebra` (the classes) and `NumLean.Interface.TensorAlgebraLemmas` (the lemmas of `TensorRingOps`) | `NumLeanOpenCL/Data/Ring/Instances.lean` |
| `NumLean.Interfaces.TensorScatter` | `NumLean.Interface.TensorScatter` | `NumLeanOpenCL/Data/Ring/Instances.lean` |
| `NumLean.Data.ArrayType.TensorType` | `NumLean.Interface.Host.Internal.TensorType` | `NumLeanOpenCL/Data/Tensor/TensorType.lean` |
| `NumLean.Data.ArrayType.TensorAlgebra` | `NumLean.Interface.Host.Internal.TensorAlgebra` | `NumLeanOpenCL/Data/Ring/Basic.lean` |
| `NumLean.Data.ArrayType.TensorScatter` | `NumLean.Interface.Host.Internal.TensorScatter` | `NumLeanOpenCL/Data/Ring/Scatter.lean` |
| `NumLean.Data.Scalars.Complex64` (the umbrella that Phase 2 left) | `NumLean.Interface.Host.Internal.Complex64.NativeKernels` (moved in Phase 7, s1) and `NumLean.Interface.Host.Internal.Complex64.{TensorAlgebra,NativeTensorAlgebra,RealAction}`; `NumLean.Scalar.Complex64` for the scalar | `NumLeanOpenCL/Data/Scalar/Basic64.lean` |
| `NumLean.Interfaces.HasFlatRepr.Prod` | `NumLean.Storage.Internal.HasFlatReprProd` | `NumLeanSparse/NumLeanSparseTests/GatherRun.lean` |

(The imports of `NumLean.Data.ArrayType.{TensorRounding,ComplexTensorRounding}` and `NumLean.Data.Scalars.Complex64.TensorRounding`
in `NumLeanOpenCL/Data/Ring/Admissible.lean` are Phase 1 rows.) The other moved modules have no importer in these
repositories: for completeness, `Interfaces.ByteRepr` → `NumLean.Storage.{ByteRepr,ByteReprLemmas}` and
`NumLean.Storage.Internal.{ByteReprElem,ByteReprProd}`; `Data.ByteRepr.{Lemmas,Scalars}` →
`NumLean.Storage.Internal.{NativeLemmas,ByteReprScalars}` (`Data.ByteRepr.Native` stays, and the umbrella `Data.ByteRepr` is
replaced by these modules); `Interfaces.HasFlatRepr.Basic` → `NumLean.Storage.{HasFlatRepr,HasFlatReprLemmas}`;
`Interfaces.HasFlatRepr.{Lawful,Equiv,Sigma}` → `NumLean.Storage.HasFlatRepr.{Lawful,Equiv,Instances}`;
`Interfaces.HasFlatRepr.{OfFlatFn,Deriving}` → `NumLean.Storage.Internal.{OfFlatFn,HasFlatReprDeriving}` (and the umbrella
`Interfaces.HasFlatRepr` → all of them); `Interfaces.{SetElem,CopyInto}` → `NumLean.Storage.{SetElem,CopyInto}` (with the
`Vector` instances of `Data.Vector.Basic`); `Data.Buffer.Basic` → `NumLean.Storage.{Buffer,BufferLemmas}`;
`Data.Buffer.{ArrayType,TensorKernel}` → `NumLean.Interface.Host.Internal.{Buffer,BufferTensorKernel}`;
`Interfaces.ArrayType` → `NumLean.Interface.{ArrayType,ArrayTypeLemmas}` and `NumLean.Interface.Host.Internal.Array`;
`Interfaces.{TensorKernel,ComplexTensorKernel}` → `NumLean.Interface.{TensorKernel,ComplexTensorKernel}`;
`Data.Vector.{LayoutMap,TensorScatter}` → `NumLean.Interface.Spec.{LayoutMap,LayoutMapLemmas}` and
`NumLean.Interface.Spec.{TensorScatter,TensorScatterLemmas}`; `Data.Vector.TensorAlgebra.{Core,Lemmas,Foldl}` →
`NumLean.Interface.Spec.{TensorAlgebra,TensorKernel}`, `…{TensorAlgebraLemmas,TensorKernelLemmas}` and
`…TensorAlgebraFoldl` (the umbrella `Data.Vector.TensorAlgebra` → all five); `Data.Vector.{Ops,Algebra}` →
`NumLean.Mathlib.Data.Vector.Algebra` and `NumLean.Index.Instances.Vector` (the umbrella `Data.Vector` → the `Interface.Spec`
modules above and these two); `Data.ArrayType.{StridedTensorType,StridedTensorAlgebra,StridedTensorKernel,TensorKernel}` →
`NumLean.Interface.Host.Internal.<same name>` (the umbrella `Data.ArrayType` → the five modules it stood for);
`Data.Tensor.LayoutWalk` → `NumLean.Interface.Host.Internal.LayoutWalk`;
`Data.Scalars.Complex64.{TensorAlgebra,NativeTensorAlgebra,RealAction}` →
`NumLean.Interface.Host.Internal.Complex64.<same name>`. The files of the downstream repositories have to change the import
lines only; no declaration is renamed.

Phase 5 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself) for
`NumLean.Data.Tensor*` and `NumLean.Interfaces.Kernel*`. Three repositories import a module that Phase 5 moved: `NumLeanSparse`
(18 imports in 16 files), `NumLeanOpenCL` (6 files), and `SciLeanFMM` (1); `NumLeanSpecialFunctions` and the other `SciLean*`
repositories have no such import, and nothing imports `NumLean.Interfaces.Kernel*`. The old module becomes (to keep the closure
of the old module, import the module marked "top"):

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Data.Tensor.Basic` | `NumLean.Tensor.Basic` (the structure, `get`/`set`, `ext`, `replicate`, `ofFn`), `NumLean.Tensor.Convert` (`ofVector`/`toVector`, `ofArray`/`toArray`, `atLayout`, `equivFun`, `flatEquiv`), `NumLean.Tensor.Internal.Flat` (`flat`, `uget`, `uset`) and `NumLean.Tensor.BasicLemmas` (the routine lemmas and instances; top: it imports the other three) | `NumLeanSparse/{CsrMatrix,SparseVector,CooTensor}.lean`, `NumLeanSparse/Internal/{Gather/Kernels,SparseVector/{OfDense,Kernels},Compressed/Pattern}.lean` |
| `NumLean.Data.Tensor.Algebra.Equiv` | `NumLean.Tensor.Algebra.Equiv` (`linearEquivFun`, `matrixEquiv`, `toEuclidean`, `euclideanEquiv`) and `NumLean.Tensor.Algebra.ProductsLemmas` (the entry lemmas `getElem_matMul`, … and `matrixEquiv_mulVec`, …; top) | `NumLeanSparse/SparseMatrixProduct.lean`, `SciLeanFMM/Spec/Laplace2D/TensorSpec.lean` |
| `NumLean.Data.Tensor.Algebra.Lawful` | `NumLean.Tensor.Algebra.Module` (the `AddCommGroup` and `Module` instances), `…Normed` (`NormedAddCommGroup`, `CompleteSpace`, `NormedSpace`, `InnerProductSpace` over a NumLean scalar), `…NormedRCLike` (the instances over a Mathlib `RCLike` scalar) and `…NormedLemmas` (top) | `NumLeanSparse/Internal/SparseVector/{Dot,Algebra}.lean` |
| `NumLean.Data.Tensor.View` | `NumLean.Tensor.View` (the views and `extract`, `set`, the operators), `NumLean.Tensor.ViewLemmas` (`index`, `getElem_extract`, `getElem_set`, …) and `NumLean.Tensor.Algebra.ViewProducts` (`View.matMul`, …) | `NumLeanSparse/Internal/Compressed/Segment.lean` |
| `NumLean.Data.Tensor.Append`, `…Gather`, `…Lookup`, `…Ragged`, `…Transpose`, `…HasFlatRepr`, `…Bucket` | `NumLean.Tensor.<same name>` (`Bucket` is cut: the certificates and the counting sort are in `NumLean.Tensor.Internal.Bucket{Certificate,Sort}`, which `Bucket` imports) | `Append`: `NumLeanSparse/CooTensor.lean`, `Internal/CooTensor/ToDense.lean`; `Gather`: `NumLeanSparse/Gather.lean`, `NumLeanOpenCL/Data/CLTensor/Lookup.lean`; `Lookup`: `NumLeanSparse/Internal/Gather/Kernels.lean`, `NumLeanOpenCL/Data/CLBuffer/Gather.lean`; `Ragged`: `NumLeanSparse/Internal/IndexArray/Raw.lean`; `Transpose`: `NumLeanSparse/CsrCscConversion.lean`; `HasFlatRepr`: `NumLeanOpenCL/Data/Tensor/Transfer.lean`; `Bucket`: `NumLeanSparse/Internal/CooTensor/Sort.lean` |
| `NumLean.Data.Tensor.Notation` | `NumLean.Tensor.Notation` (declares nothing and imports all three; documents the syntax) or, for the `X^[…]`, `⊞` and `⊞[…]` elaborators alone, `NumLean.Tensor.Internal.Notation.Elab` (which imports `…Meta`) | `NumLeanOpenCL/Data/Tensor/TensorType.lean` |
| `NumLean.Data.Tensor.SliceNotation` | `NumLean.Tensor.Notation` or `NumLean.Tensor.Internal.Notation.Slice` (the `x[a:b, i]&` elaborator; imports `…Meta` and `Tensor.View`) | `NumLeanOpenCL/Tests/OpenCLTests/{TensorTypeCounts,EndToEndMatrix}.lean` |

The other moved modules have no importer in these repositories: for completeness, `Data.Tensor.{Map,ComplexMap}` →
`NumLean.Tensor.Map` and `NumLean.Tensor.MapLemmas`; `Data.Tensor.MaxEntry` → `NumLean.Tensor.MaxEntry`;
`Data.Tensor.{Reshape,Scatter,NDArray}` → `NumLean.Tensor.{Reshape,Scatter,NDArray}` (and `NDArrayLemmas`);
`Data.Tensor.NotationMeta` → `NumLean.Tensor.Internal.Notation.Meta`; `Data.Tensor.CopyInto` → `NumLean.Tensor.Instances.CopyInto`;
`Data.Tensor.KernelEntries` → `NumLean.Tensor.Internal.KernelEntries`; `Data.Tensor.Algebra.{Ops,ToRn}` →
`NumLean.Tensor.Algebra.{Ops,ToRn}`; `…VMul` → `NumLean.Tensor.Algebra.Products`; `…ComplexModel` → `NumLean.Tensor.Algebra.RealImag`;
`…ScalarOf` → `NumLean.Tensor.Instances.ScalarOf`; `…RealAction` → `NumLean.Tensor.Internal.RealAction`; `…ViewMatMul` →
`NumLean.Tensor.Algebra.ViewProductsLemmas`; `…BatchConjMatMul` → `NumLean.Tensor.Algebra.ProductsLemmas`;
`Interfaces.Kernel.{Expr,ComplexExpr,Compile,CExpr,ComplexCExpr}` → `NumLean.Kernel.<same name>` (the `eval_*` and `*_iff` lemmas of
the first two are in `NumLean.Kernel.{Expr,ComplexExpr}Lemmas`), `Interfaces.Kernel.{Register,CompileMeta,ComplexCompile}` →
`NumLean.Kernel.Internal.Register` and `NumLean.Kernel.Internal.Compile.{Meta,ComplexRules}` (the `KernelExpr` rules of the old
`Compile` are in `…Internal.Compile.Rules`, the driver in `…Internal.Compile.Tactic`), and the umbrella `Interfaces.Kernel` →
`NumLean.Kernel`, which keeps the `public meta import`s that `compile_kernel` needs in an importing module. The files of the downstream
repositories have to change the import lines only; no declaration is renamed. The grep covered `.lean` imports only; the prose
mentions of old paths in downstream notes are not imports.

Phase 6 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself) for
`NumLean.Data.SmallTensor*`, `NumLean.Data.Scalars.AdaptiveFloat*`, `NumLean.Data.Sigma` and `NumLean.Index.Internal.GetElemTactic*`
(and the pre-rename `NumLean.Data.STensor*`): no repository imports any of them (`NumLeanOpenCL`, `NumLeanSparse`,
`NumLeanSpecialFunctions`, `SciLean`, `SciLeanAMR`, `SciLeanDocs`, `SciLeanFEM`, `SciLeanFMM`, `SciLeanGeometry`, `SciLeanPPL`: 0 files each).
The old module becomes (to keep the closure of the old module, import the module marked "top"):

| Old module | New module(s) | Imported by |
|---|---|---|
| `NumLean.Data.SmallTensor` (umbrella) | `NumLean.SmallTensor` | none |
| `NumLean.Data.SmallTensor.{Basic,Notation,Ops,Elementwise,LinAlg,Convert}` | `NumLean.SmallTensor.<same name>` | none |
| `NumLean.Data.SmallTensor.GetElem` | `NumLean.SmallTensor.GetElemLemmas` (the `GetElem` instances and their simp lemmas) | none |
| `NumLean.Data.SmallTensor.{Generate,Packed,Sum,HasFlatRepr}` | `NumLean.SmallTensor.Internal.<same name>` | none |
| `NumLean.Data.SmallTensor.{Real,Float64,Float32}` | `NumLean.SmallTensor.Internal.Scalars.<same name>` | none |
| `NumLean.Data.SmallTensor.Exact` | `NumLean.SmallTensor.Internal.Scalars.Rat` (`instSmallTensorOpsRat`) and `NumLean.SmallTensor.Internal.Packed` (`packedOps`) | none |
| `NumLean.Data.SmallTensor.Equiv` | `NumLean.SmallTensor.Equiv` (`equivFun`, `linearEquivFun`, `vecEquiv`, `matrixEquiv`), `…Module` (`AddCommGroup`, `Module`) and `…LinAlgLemmas` (the exact contraction laws; top) | none |
| `NumLean.Data.SmallTensor.Det` | `NumLean.SmallTensor.Det` (`det`, `inv`) and `…DetLemmas` (`det_eq_det`, `matrixEquiv_inv`, … and the exact `AdaptiveFloat` theorems; top) | none |
| `NumLean.Data.SmallTensor.Perm` | `NumLean.SmallTensor.Perm` (`perm`) and `…DetLemmas` (`perm_eq_permanent`, …; top) | none |
| `NumLean.Data.SmallTensor.Cross` | `NumLean.SmallTensor.Cross` (`cross`, `cross₃`) and `…CrossLemmas` (`cofactorFn_eq`, `dot_cross`, `vecEquiv_cross₃`; top) | none |
| `NumLean.Data.SmallTensor.Map` | `NumLean.SmallTensor.Map` (`map`, `toReal`) and `…MapLemmas` (`map_det`, `toReal_det`, …; top) | none |
| `NumLean.Data.SmallTensor.RealSpec` | `NumLean.SmallTensor.RealSpec` | none |
| `NumLean.Data.Scalars.AdaptiveFloat.SmallTensorOps` | `NumLean.SmallTensor.Internal.Scalars.AdaptiveFloat` | none |
| `NumLean.Data.Scalars.AdaptiveFloat.Det` | `NumLean.SmallTensor.DetLemmas` (`EntriesWithin` and the eight theorems on `SmallTensor`; top) and `NumLean.SmallTensor.Internal.AdaptiveFloatDet` (the Laplace induction `detFn_spec`, `permFn_spec`, …) | none |
| `NumLean.Data.Sigma` | `NumLean.Meta.Deriving.Algebra.SigmaOps` | none |
| `NumLean.Index.Internal.GetElemTactic`, `…GetElemTacticInit` | `NumLean.Tactic.GetTensorElem`, `NumLean.Tactic.GetTensorElemInit` | none |

`NumLean.Data.Scalars` (the umbrella) no longer imports an `AdaptiveFloat` file; only `NumLean.lean` imports it. The files of the
downstream repositories, if one imports a moved module later, have to change the import lines only; no declaration is renamed.

Phase 7 (rule 7). Read-only grep of `~/scilean/*` (excluding `.lake*`, `.agentcall`, `packages` and NumLean itself) for
`NumLean.Data.ByteRepr.Native`, `NumLean.Data.Scalars.FastLiterals`, `NumLean.Data.Scalars.Complex64.NativeKernels` and
`NumLean.Data.Scalars` (the umbrella). Only `NumLeanSpecialFunctions` imports one of them. The old module becomes:

| Old module | New module | Imported by |
|---|---|---|
| `NumLean.Data.ByteRepr.Native` | `NumLean.Storage.Internal.Native` | none |
| `NumLean.Data.Scalars.FastLiterals` | `NumLean.Scalar.Internal.FastLiterals` | `NumLeanSpecialFunctions/Data/Scalars/FastLiterals.lean` |
| `NumLean.Data.Scalars.Complex64.NativeKernels` | `NumLean.Interface.Host.Internal.Complex64.NativeKernels` | none |
| `NumLean.Data.Scalars` (umbrella, deleted) | `NumLean.Scalar.Internal.FastLiterals` and `NumLean.Interface.Host.Internal.Complex64.NativeKernels`, the two modules it imported | none |

The file of `NumLeanSpecialFunctions` has to change the import line only; no declaration is renamed. Since Phase 7, s4, a
module `NumLean.<Topic>` exists for every topic (the umbrella that imports every module of the folder): `Algebra`, `Algorithms`,
`Index`, `Interface`, `Kernel`, `Loop`, `Mathlib`, `Meta`, `Rounding`, `Scalar`, `SmallTensor`, `Storage`, `Tactic` and `Tensor`. The lakefiles of the downstream repositories (`NumLeanSpecialFunctions`, `NumLeanOpenCL`, `SciLeanDocs`,
`SciLeanFEM`, `SciLeanFMM`) still cite `NumLean/Interfaces/README.md` for the flags `-mfma -ffp-contract=off`; that file is gone, and the
section 'Using NumLean from another Lake project' is now in `ai/notes/interfaces_readme_old.md` (comments only, no import changes).

The README has a new place: the naming convention and the layout page are in `NumLean/README.md`, the rest of the old
`NumLean/Interfaces/README.md` is `ai/notes/interfaces_readme_old.md` (the docs plan's), and the file map of `NumLean/` is `AGENTS.md`
(generated by `scripts/lint-layout.sh --agents`). The folder `NumLean/Interfaces/` no longer exists, and neither does `NumLean/Data/`. A
downstream package imports `NumLean`, a topic umbrella `NumLean.<Topic>`, or the specific modules of the tables above. The three
precompiled modules `NumLean.Storage.Internal.Native`, `NumLean.Scalar.Internal.FastLiterals` and
`NumLean.Interface.Host.Internal.Complex64.NativeKernels` are in the closure of `NumLean`, and the lakefile of NumLean builds them with
`precompileModules := true` under their new names (s1).

**Resolution check (Phase 7, s9).** A read-only script (`/tmp/s9/resolve.py` with `/tmp/s9/imports.py`; kept in `/tmp`, not committed) takes
every `import NumLean…` line (also `public import` and `public meta import`) of the `.lean` files of `~/scilean/*` except NumLean itself,
excluding `.lake*`, `.agentcall` and `packages`. A module that exists on this branch resolves by itself. Any other import is looked up in the
"Old module" column of the tables of Phases 1 to 7 above (the `{a,b}` and `…X` shorthands expanded, `<same name>` filled in), and it resolves
if every `NumLean.…` module of the "New module(s)" cell exists as a file of this branch.

| Repository | import lines | distinct modules | exist unchanged | resolved by a table row | unresolved |
|---|---:|---:|---:|---:|---:|
| `NumLeanOpenCL` | 64 | 26 | 37 | 27 | 0 |
| `NumLeanSparse` | 81 | 20 | 22 | 59 | 0 |
| `NumLeanSpecialFunctions` | 49 | 18 | 5 | 44 | 0 |
| `SciLean` | 4 | 3 | 2 | 2 | 0 |
| `SciLeanAMR` | 5 | 1 | 5 | 0 | 0 |
| `SciLeanDocs` | 3 | 1 | 3 | 0 | 0 |
| `SciLeanFEM` | 2 | 2 | 1 | 1 | 0 |
| `SciLeanFMM` | 14 | 2 | 13 | 1 | 0 |
| `SciLeanGeometry` | 5 | 2 | 5 | 0 | 0 |
| total (`SciLeanPPL` has none) | 227 | 59 distinct overall | 93 | 134 | 0 |

(The columns "exist unchanged" and "resolved" count import lines. Of the 59 distinct modules, 7 exist unchanged: `NumLean`,
`NumLean.Mathlib.{Data.Fin.Foldl,Data.Nat.All,Rounding.Approx,Rounding.BinaryFormat,Rounding.ErrorFreeGrid}` and `NumLean.Meta.CodegenCheck`;
52 are old modules resolved by a table row.) **Every import resolves: no unresolved import.** The check found two gaps in the tables, both
fixed in this step: the Phase 1 table had no row for `NumLean.Data.ArrayType.{TensorRounding,ComplexTensorRounding}` (imported by
`NumLeanOpenCL/Data/Ring/Admissible.lean`; the row is added), and the Phase 2 row of `NumLean.Data.Scalars.Complex64` still said that this
umbrella stays, which Phase 4 undid (the row now points to the Phase 4 table). The check does not build the downstream repositories: that is
the gate snapshot of the exit criterion, and it is outside this step.

## IEEE pieces used outside rounding

Phase 1, step s2. These `Float.Model` functions and helpers are run by the `ROps` instances of `Float64` and
`Float32`, so they do not belong under `Rounding/`. All of them are in `NumLean/Scalar/Internal/FloatModel.lean`
(namespaces, names, attributes and bodies unchanged, so the generated code is unchanged); their correctness
facts stay in `NumLean/Rounding/Internal/IEEE/`.

| Declaration | Old file | New file | Users |
|---|---|---|---|
| `Float.Model.UnpackedFloat.ofRat` | `IEEE/OfRat.lean` (deleted) | `Scalar/Internal/FloatModel.lean` | `Float64.ofRat`, `Float32.ofRat` (`Scalar/Internal/Float{64,32}/Algebra.lean`) |
| `NumLean.IEEEBinary.ofUnpacked₁` (`@[inline]`) | `IEEE/OfUnpacked.lean` (deleted) | `Scalar/Internal/FloatModel.lean` | `Float{64,32}.exactFloor`/`exactCeil`/`exactRound`/`floorInt` (`Scalar/Internal/Float{64,32}/Floor.lean`) |
| `Float.Model.UnpackedFloat.floorInt`, `ceilInt`, `roundInt`, `floorToIntegral`, `ceilToIntegral`, `roundToIntegral` | `IEEE/Model/Floor.lean`, section `## The model functions` | `Scalar/Internal/FloatModel.lean` | `exactFloor`/`exactCeil`/`exactRound`/`floorInt` of `Float64` and `Float32` through `ofUnpacked₁`; exactness proofs stay in `Rounding/Internal/IEEE/Model/Floor.lean`, which imports the new module |
| `NumLean.IEEEBinary.cellIndex` (`@[inline]`) | `IEEE/Model/Floor.lean` | `Scalar/Internal/FloatModel.lean` | the `cellIndex` field of the `ROps` instances of `Float64` and `Float32` (`Scalar/Internal/Float{64,32}/Algebra.lean`); `IEEEBinary.cellIndex_def` (rounding) says it is `rfl` |

`NumLean/Scalar/Internal/Float{64,32}/{Algebra,Floor}.lean` import `NumLean.Scalar.Internal.FloatModel` and no
`NumLean.Rounding.*` module. Under `Scalar/Internal/{Float64,Float32,Complex64,Complex32,Real}/` no file imports a
`NumLean.Rounding.*` module any more: the `Rounding.lean` and `TensorRounding.lean` files are gone, their content is
in `Rounding/Instances.lean` and `Rounding/Internal/`.

`DoubleDouble` and `AdaptiveFloat` (`Scalar/DoubleDouble*.lean`, `Scalar/AdaptiveFloat*.lean`,
`Scalar/AdaptiveFloat/`, `Scalar/Internal/{DoubleDouble,AdaptiveFloat}/`) keep importing rounding modules: `twoSum`,
`twoProd` and `IEEEBinary.toRat` are rounding material (error-free transformations and the exact value of a float),
not scalar code.

**Check (Phase 7, s9): still true.** Every file named above exists: `Scalar/Internal/FloatModel.lean`,
`Scalar/Internal/Float{64,32}/{Algebra,Floor}.lean`, `Rounding/Internal/IEEE/Model/Floor.lean`; `IEEE/OfRat.lean` and
`IEEE/OfUnpacked.lean` are gone (`ls NumLean/Rounding/Internal/IEEE/` has `Binary Constants ErrorFree Exact ExactOps Fma Grid Literals Model OfBits
OfIEEEBinary RoundingFamily StandardModel TwoPow`). The four declarations are in `FloatModel.lean` (`def ofRat` at line 31, `floorInt`,
`ceilInt`, `roundInt` at 40 to 53, `floorToIntegral`, `ceilToIntegral`, `roundToIntegral` at 62 to 72, `@[inline] def ofUnpacked₁` at 83 and
`@[inline] def cellIndex` at 97). Their users are as listed: `Float.Model.UnpackedFloat.ofRat` in `Float64/Algebra.lean:19` and
`Float32/Algebra.lean:30`, `IEEEBinary.ofUnpacked₁` in `Float64/Floor.lean` (lines 46 to 68) and `Float32/Floor.lean` (30 to 52), and the field
`cellIndex := IEEEBinary.cellIndex …` in `Float64/Algebra.lean:110` and `Float32/Algebra.lean:111`. The importers of
`NumLean.Scalar.Internal.FloatModel` are those four files, `Rounding/Internal/IEEE/Model/Floor.lean` and the umbrella `Scalar.lean`
(`grep -rln "import NumLean.Scalar.Internal.FloatModel" NumLean`). `FloatModel.lean` imports only `Init.Data.Float.Model.Unpacked.{Operations,Round}`.
No file under `Scalar/Internal/{Float64,Float32,Complex64,Complex32,Real}/` imports a rounding module:
`grep -rnE "import NumLean\.(Rounding|Mathlib\.Rounding)" NumLean/Scalar/Internal/{Float64,Float32,Complex64,Complex32,Real} NumLean/Scalar/Internal/FloatModel.lean`
finds nothing (exit status 1). The rounding imports of `Scalar/` are the ones the last paragraph says: `Scalar/DoubleDouble.lean`
(`NumLean.Rounding.ErrorFreeLemmas`), `Scalar/AdaptiveFloat/InputRange.lean` (`NumLean.Rounding.Internal.IEEE.OfBits`),
`Scalar/Internal/AdaptiveFloat/Loops.lean` (`NumLean.Rounding.ErrorFreeLemmas`, `NumLean.Rounding.Internal.IEEE.OfBits`) and
`Scalar/Internal/DoubleDouble/Add.lean` (`NumLean.Mathlib.Rounding.DoubleWord`); the other files of those folders reach rounding
through these. No path of this section changed since Phase 1, so none is corrected.

## Rounding outside Rounding/

Exit criterion of Phase 1: outside `NumLean/Rounding/` no declaration has `Rounding` or an error bound in its
statement. Only the type counts, not docstrings or proofs.

**Search.** `lake env lean /tmp/scr/Exit.lean` (the script is below) walks the environment of `NumLean`, skips the
modules `NumLean.Rounding.*`, and lists every constant whose type mentions `unitRoundoff`, `underflowBound`, a name
`NumLean.Rounding.*`, `NumLean.LawfulRounding*`, `NumLean.ElementaryFnAccuracy*`, `NumLean.IEEEBinary*`,
`cmulRelErr`, `cmulAbsErr` or `cdotAbsErr`, or whose name contains `_error_le` or ends in `_backward`. It writes
`module :: name :: mentioned names` to `/tmp/scr/exit_hits.txt`.

```lean
import NumLean
import Lean
open Lean Elab Command Meta

/-- constants mentioned in a type -/
def mentions (e : Expr) : NameSet := e.foldConsts {} fun c s => s.insert c

def isRoundingName (n : Name) : Bool :=
  let s := n.toString
  s == "NumLean.unitRoundoff" || s == "NumLean.underflowBound" ||
  s.startsWith "NumLean.Rounding." || s.startsWith "NumLean.LawfulRounding" ||
  s.startsWith "NumLean.ElementaryFnAccuracy" || s.startsWith "NumLean.IEEEBinary" ||
  s.startsWith "NumLean.cmul" || s.startsWith "NumLean.cdotAbsErr"

run_cmd do
  let env ← getEnv
  let mut hits : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternal || n.isImplementationDetail then continue
    if n.toString.contains '_' && (n.toString.splitOn "._").length > 1 && (n.toString.splitOn "._proof").length > 1 then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!.toString
    if !m.startsWith "NumLean." || m.startsWith "NumLean.Rounding." then continue
    let ms := mentions ci.type
    let why := ms.toList.filter isRoundingName
    let nm := n.toString
    let bound := nm.endsWith "_error_le" || nm.endsWith "_backward" || (nm.splitOn "_error_le").length > 1
    if !why.isEmpty || bound then
      hits := hits.push s!"{m} :: {n} :: {why.take 3}"
  let sorted := hits.qsort (· < ·)
  IO.FS.writeFile "/tmp/scr/exit_hits.txt" ("\n".intercalate sorted.toList)
```

**Moves** (statements unchanged; each checked by comparing the stored type before and after, up to the hygiene
names of the instance binders and the auto-generated `_proof_N` constants):
- `Data/Tensor/MaxEntry.lean` → `Rounding/TensorLemmas.lean`: the `[LawfulRoundingROps K]` part of `MaxEntry`,
  `Tensor.isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`, `isFinite_minEntry`,
  `toReal_minEntry_le_toReal`, `exists_toReal_minEntry_eq` and the private `maxEntry_spec`, `minEntry_spec`. Their only
  users are `Rounding/` (`AlgorithmsLemmas`, `Internal/LogSumExp`) and tests; the exact part of
  `Algorithms/LogSumExp.lean` uses none of them. `MaxEntry.lean` keeps `maxEntry`, `minEntry`, their folds and the
  exact-model laws, and no longer imports a `Rounding` module.
- `Data/SmallTensor/Elementwise.lean` → new `Rounding/SmallTensorLemmas.lean`: `SmallTensor.isFinite_getElem_min`,
  `toReal_getElem_min`, `isFinite_getElem_max`, `toReal_getElem_max`, `isFinite_getElem_abs`, `toReal_getElem_abs`.
  Their users are tests only. `Elementwise.lean` no longer imports a `Rounding` module.

**Exceptions** (the search lists exactly these after the moves):
- `NumLean/Mathlib/Rounding/**` (`SumTree`, `Nonoverlapping`, `BinaryFormat`, `ErrorFreeGrid`, `SumOrders`, `Model`,
  `Gamma`, `Approx`, `Loop`, `Kernels`, `DoubleWord`): the pure-ℝ toolkit, which stays by the Phase 1 text.
- `NumLean/Scalar/DoubleDouble*.lean`, `Scalar/AdaptiveFloat*.lean`, `Scalar/AdaptiveFloat/`
  (`Within`, `InputRange`, `Instances`), `Scalar/Internal/{DoubleDouble,AdaptiveFloat}/` and
  `SmallTensor/DetLemmas.lean` (its `AdaptiveFloat` section) and `SmallTensor/Internal/AdaptiveFloatDet.lean`: scalars whose specification is a rounding bound (`IEEEBinary`,
  `unitRoundoff`, `twoSum_spec`, …). They keep importing `Rounding/` (`twoSum`, `twoProd`, `IEEEBinary.toRat` are
  rounding material); Phase 2 placed them with `Scalar/` (they were `Data/Scalars/{DoubleDouble,AdaptiveFloat}/`).
- `NumLean/Tensor/Algebra/ToRn.lean`: `Tensor.toCn_apply_eq_toRn` and `Tensor.toRn_zero`. Both take
  `[LawfulRoundingROps K]` only because it is the class that provides `toReal 0 = 0` for a real storage scalar;
  the exact image `toRn` stays with the other `toRn` lemmas. Phase 2 decided to keep the class: a smaller one would
  change the statements (rule 10); see `### Phase 2 decisions`.
