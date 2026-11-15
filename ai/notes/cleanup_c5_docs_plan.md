# Cleanup C5e: documentation and readable statements (2026-11-13)

Last of five C5 cleanup plans (order and purpose: see `cleanup_c5_removal_plan.md`). After the layout plan every
declaration is in the right file; this note makes the files read well: documentation that says what things are,
signatures without repeated binder blocks. **No behaviour change, no renames, no moves.**

The inventory is `ai/notes/cleanup_c5_findings.md` (entries S1, S12, S20, K10, A5, A19, G15, G16, H13, H18, H21,
T5, T17, A10). File paths there are from before the layout plan (which moved every module into the topic-first,
three-tier layout): find the declarations by name. The naming convention is in `NumLean/README.md` and the rest of
the old `Interfaces/README.md` in `ai/notes/interfaces_readme_old.md`; where Phase 1 below says
`NumLean/Interfaces/README.md`, it means these two.

Base: master with `cleanup_c5_layout_plan.md` merged. Never `lake update`, never `lake clean`, never build Mathlib.

## Rules

1. **Documentation describes the code as it is.** No plan, phase, rule or gap numbers, no dates, no "prototype",
   "formerly", "new", "old", "moved from", no benchmark tables. What a design reason is worth keeping is stated as
   the reason ("unrolled, because the generic loop is not inlined"), without its history.
2. **A README is read in two minutes.** File maps and lists of names belong in `AGENTS.md`; explanations of the
   mathematics that a user needs belong in the manual or in the module docstring of the file that states the
   theorems.
3. **Binders shared by a section go into `variable`.** A declaration's own signature keeps only what is specific
   to it. The elaborated type of every declaration is unchanged up to the order of *implicit and instance*
   binders; the order of explicit arguments never changes. If a `variable` would add an unused binder to a
   declaration (Lean includes only mentioned variables, but instance binders can be pulled in), cut the section
   smaller.
4. Public theorem statements do not change, except that a local notation may replace a repeated long term.
5. No downstream edits.

## Phase 1: README files

- `NumLean/Interfaces/README.md` (1364 lines, S1): keep the naming convention (its first 18 lines, with the names
  as the names plan left them) and at most a page on how the `XOps`/`LawfulXOps`/`LawfulRoundingXOps` tiers fit
  together. Everything else leaves: file maps and name lists → `AGENTS.md` (it has the generated map from the
  layout plan; add only what the map lacks); the chapter "Finite-precision guarantees" (about 400 lines, the one
  chapter written for humans) → `ai/notes/manual_finite_precision.md`, unchanged, for the manual; benchmark
  numbers, "known leftovers", removed-names history and plan references are deleted.
- `NumLean/Interfaces/Algebra/README.md` (376 lines) → about 120: why `Ops`, `ToReal` and `Lawful` are separate, and
  how the Mathlib bridges work.
- `README.md` (root): what NumLean is, a ten-line example that compiles (kept as a test so it cannot rot), how to
  build, the `-mfma -ffp-contract=off` requirement for downstream lakefiles, and where the manual and `AGENTS.md`
  are. At most a screen.
- The workflow reads `NumLean/Interfaces/README.md` as project documentation: after this phase it must still
  state the naming rules completely.

**Exit criterion:** `Interfaces/README.md` at most about 120 lines; root README example builds; no information that
exists nowhere else was deleted except history (the phase record lists what was deleted).

### Phase 1 record

- The chapter `## Finite-precision guarantees` moved verbatim (409 lines) from `ai/notes/interfaces_readme_old.md` to `ai/notes/manual_finite_precision.md`; its internal links to other sections are left as they were.

## Phase 2: Docstrings

- **Plan and history words** (about 70 places: K10, A19, G15, S12, H13, H21, T17): "rule 3 of the plan", "Phase 4
  decisions", "gap N15", "prototype `Cx.cdot_err`", "(prototype `lse_err`)", "decided 2026-10-23", the dated
  profiling table in `STensor/Float64.lean` (one sentence with the conclusion stays). Search for more with the
  word list of rule 1 over `NumLean/`, `Tests/`, `Benchmarks/`.
- **Module docstrings**: every module under `NumLean/` has one (154 of 346 had none before the layout plan; the
  moved files got theirs there). Two to five lines: what the file offers. Umbrellas: one line.
- **Docstrings larger than the code** (A13 and similar): shortened to what the declaration does and what the
  caller must guarantee.
- Plain comments that are documentation of a declaration become its docstring; commented-out code is deleted.

**Exit criterion:** builds with no new warnings; the word-list search returns only justified hits (listed);
every module has a module docstring (a script or a search confirms).

## Phase 3: Binders and statements

Workflow-step-build: changed

- **GEMM/GEMV signature block** (A5; retyped about 90 times in 11 files): `variable` blocks per section in the
  class file, the entry-lemma files, the `ArrayType` and `Vector` specification files and the rounding files.
- **Kernel files** (K4, K6), **STensor/AdaptiveFloat** (G16), **scalars** (S20), **HTuple** (H18: `{α : Type u}` on
  60 declarations of `HTuple/Ops.lean`), **Buffer** (T5: `(f : (i : USize) → i.toNat < m → K)` about 30 times),
  `LogSumExp` (H13: one binder line restated 6 times).
- **Statements**: `RCOps.toComplex z` written 156 times in the two complex bound files → a local notation;
  `open scoped Bridge in` 27 times in one file → one section-level `open`.
- **Check** (rule 3): for each file, the output of `#print` (or an `#check` list generated by script) of every
  public declaration before and after agrees up to implicit/instance binder order. Record the files where the
  order of implicit binders changed.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; tests, IR tests and
`scripts/codegen_check.py` unchanged; the downstream repositories build against the branch (gate snapshot) —
explicit-argument order is what they depend on.

## Phase 4: Simp attributes of the product entries

- `getElem_matMul`, `getElem_matVecMul`, `getElem_outer` are not `@[simp]` while the batch/conjugate twins and the
  STensor twins are (A10). Make the family uniform in the direction of the twins **only if** the build, the tests
  and the downstream snapshot stay green with no proof getting slower by more than noise; otherwise leave the
  attributes and record which proofs break.
- This note: totals for C5 (lines before and after under `NumLean/`, files over 400 lines, modules without a
  docstring), from all five plans.

**Exit criterion:** builds with no new warnings; tests unchanged; the totals written.
