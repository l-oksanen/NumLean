# Porting the kernel language into NumLean: proposal (2026-11-21)

A proposal, not yet a decided plan. Branch `kernel-port`, worktree `~/Documents/NumLean-kernel-port`.

Sources read: NumLeanKernel `main` (7f11771, the GPU line) and `cpu-c` (932286c, the CPU line), which forked at
`ceb1803`; their `README.md`, `PLAN.md`, `PLAN-CPU.md`; NumLeanOpenCL `numlean/fma`; NumLeanAD `exp/kernel-ad`
(`ai/notes/numleankernel_requests.md`); NumLean `master` (fd77f9cb). Both kernel lines are still moving, so line
numbers below are of those commits.

## 1. What exists

About 24 700 lines of library code and 7 300 of tests (cpu-c, the superset except three GPU-only `Lib` files):

| Part | Lines | State |
|---|---|---|
| `IR/` (types, expressions, statements, semantics, `KFun`, `vcgen`) | 2 900 | stable; neither line has changed it since the fork except `IR/Axes` (GPU, additive) |
| `Notation/` (`kernel%`, `kernel_fn`, `workgroup%`) | 1 800 | stable |
| `Launch/` (five kernel shapes' launches, three analyses, machine semantics, OpenCL printer) | 7 900 | most of the debt |
| `Scatter/` (store kernels, colourings, relations, layout bridge) | 3 000 | half shape-specific, half general |
| `Lib/` (BLAS-like kernels and their proofs) | 3 800 | the product; proofs are per shape |
| `CPU/` (`@[kernel_extern]`, host C printer, `boundsWhen`) | 4 000 | cpu-c only |
| `NumLeanKernelOpenCL/` | 1 300 | launch drivers, all `unsafe` |

No `sorry`, no axiom, no `native_decide`. Nothing uses the module system; everything is in namespace `KernelLang`.

## 2. The debt, in order of cost

1. **Five kernel shapes.** `Kernel` (per element), `GroupKernel`, `WKernel`, `StoreKernel`, `AccKernel`. Each has
   its own reference semantics, its own class (`KernelOps`, `GroupKernelOps`, `WKernelOps`, `StoreKernelOps`,
   `AccKernelOps`), its own top-level printer per target (8 written, with the signature assembly copy-pasted in
   three), its own instance of each integer analysis, its own launch body per backend and precision, and its own
   case in `@[kernel_extern]`. `Stmt.store` with `Sig.outs` already exists and only `WStmt.step` uses it.
   `GroupKernel` has no user outside its own tests. `Lib/Update.lean` writes `dest` in raw de Bruijn terms
   because `kernel%` cannot target a `StoreKernel`.
2. **Three integer analyses, about 5 000 lines of soundness.** The interval analysis per launch
   (`Launch/Range.lean`, soundness 1 354 lines), the polynomial magnitude bound per kernel (`Launch/Bound.lean`,
   1 294 + 614 + 202), the signed polynomial bounds with launch conditions (`CPU/Bounds.lean`, 620 + 903 + 165).
   The three traversals are parallel copies, each re-instantiated per shape. Still unproved: the interval variants
   for `WKernel`, `StoreKernel`, `AccKernel`, and `WKernel.allInBounds`. The CPU fast path (`boundsWhen`) exists
   for per-element kernels only; work-group programs pay 1.65 ms per launch for `gemmReg`.
3. **The printer works on text.** `Expr.toC` returns a `String`; common subexpressions are shared by wrapping
   subterms in control characters and parsing the text back (`Print.lean:269-345`); aliasing is decided by
   `splitOn` on printed text; the host target is a function that matches helper names (`"k_load"`, …) and
   rewrites them. `PCfg` has 14 fields, four added for the host. The OpenCL source depends on the numbers of a
   launch (to drop bounds tests), which is why the device needs a plan cache keyed by kernel address and numbers.
4. **Launch plumbing.** `OutT` is `Unit` for outputs that are not `real` or `arr`. `Outs` are tensors of reals
   only. In-place update is a separate method (`runInPlace`) that aliases the first input with the output. A
   kernel family must be bound to a constant by hand or the plan cache misses (`@[csimp]` tables in three `Lib`
   files). Device notions sit in the core (`KHandle`, `Kernel.launchRank` limited to 2 or 3 axes, `PCfg.nl`).
5. **Universe and primitives.** `Expr`, `Stmt`, `Body`, `WStmt` are in `Type 2` because `FnSpec.spec`
   quantifies over every model. The AD work carries this through (`PrimRule : Type 2`) and finds primitives by
   their name string.
6. **Two facilities called "kernel".** NumLean's `KernelExpr` / `compile_kernel` (element-wise maps found from
   a lambda) and the kernel language do not know each other. NumLeanOpenCL prints `KernelExpr` with its own
   printers into `kmap.cl`.
7. **Fallback to the interpreter is quiet on the device** and looks like a hang.

## 3. Proposed design

### 3.1 One kernel shape

Decided with the user (2026-11-21): **drop the per-element `Kernel`, keep `WKernel` and call it `Kernel`; one
`kernel%`.** The proposal extends this to all five shapes.

```lean
structure Kernel where
  sig    : Sig                 -- params; bufs (read); outs (stored to, typed)
  shared : List Ty             -- work-group local arrays
  ssize  : List Nat
  laxes  : List Nat            -- the shape of a work-group; `[]` or `[1]` for "no groups"
  body   : Prog …              -- today's `WStmt`: steps, private variables, uniform loops
```

What the other shapes become:

| Today | In the one shape |
|---|---|
| `Kernel out`, body `… return e` | one work item per group, one step `store out[gid] := e`. A derived constructor `Kernel.ofBody` |
| `GroupKernel` | deleted; nothing to port |
| `StoreKernel` (`count`, `dest`, `val`) | one step `for s in [0:count] do store out[dest] := val`, written in `kernel%` |
| `AccKernel` | a store kernel that reads its destination, launched once per colour class. `Scatter/Colour.lean` (colourings, checkers, `lattice_conflictFree`) is general and is kept |

Four things the unified shape must have that `WKernel` lacks today:

* **No proof argument in the simple case.** `run` takes `(h : k.Independent … := by kernel_independent)`. For
  `Kernel.ofBody` independence is one theorem (the store index is the work item's position), so
  `kernel% … => return e` launches as it does now. The tactic applies the structural rules that exist
  (`raceFree_of_allSteps`, `stepSafe_of_noShared`, `stepSafe_of_disjoint`, `independent_of_inj`).
* **Typed outputs.** `Sig.outs : List Ty` is already typed; `Outs` becomes one tensor per output with elements of
  its type (reals, small arrays, integers). `OutT` and its `Unit` cases go away, and integer outputs (a
  connectivity, a sparsity pattern) come for free.
* **Reading an output.** A body may load from an output: it sees the contents before the launch. The stores are
  still computed from the initial contents, so `Stores.run` and independence do not change. `StoreKernel.InPlace`
  and `evalLive_eq` become the general theorem "a backend may read and write the one buffer". `runInPlace` and the
  aliasing argument `hb : k.sig.bufs = .real :: bs` go away.
* **A launch without initial contents** when every element is stored exactly once (`Covers`, proved structurally
  for `ofBody`): the output starts uninitialised on the device. This also removes the copy of a shared zero
  tensor that the reductions pay today.

One class, `KernelOps R` with `run` and `run_eq`, and one launch grid type (`Grid`: the extents of the axes).
`Kernel.launchRank`'s limit of 2 or 3 axes moves to the OpenCL driver, where it belongs.

### 3.2 One integer analysis

Keep the signed-polynomial analysis of `CPU/Bounds.lean` as the base and run it on the one shape. Per kernel,
once: for every integer a set of lower and upper bounds (polynomials in the numbers of a launch), and a list of
conditions on those numbers. From it:

* the machine width: the magnitude bound is the larger of the two sides (today's `Bound.Poly` as a corollary);
* loads and stores in bounds: the conditions `0 ≤ i`, `i < size`;
* both for shared arrays, whose sizes are literals, so those are decided when the kernel is built.

To add, each of which the plans already list as owed: the quotient rule of `Bound.BV`, the conditions of
`if`/`select` (needed for `gemmReg`'s guarded loads), a proved element range of an integer buffer as an atom
(`AnyBuf.withRange`), one flag per load instead of one for the kernel.

The interval analysis per launch is **not ported**. What it alone covers today (`spmv`, integer vectors) either
gets a rule in the one analysis or runs the semantics. One soundness proof against the machine semantics of one
shape replaces about 5 000 lines over three analyses and five shapes.

A launch whose check fails runs the semantics. That is the only sound choice, since `run` is logically the
semantics for every input. It must print a message on every backend, and a kernel for which no bound exists
(a counter updated in a loop) is an error where it is defined when it is tagged for a backend.

### 3.3 Code generation through a small C tree

```
Kernel  ──lower──▶  C.Fn (a small typed tree: expressions, statements, declarations)  ──print──▶  OpenCL C
        (shared)                                                                       ──print──▶  host C
```

* `lower` is written once: the signature of the entry function (buffers, sizes, extents, parameters split into
  machine values; today's `HostSig`, `SigC`, and three copies), private variables, steps, shared arrays, the
  loop over work items, and the two variants of each load (tested or not).
* Common subexpressions are shared on the tree. The control-character text parser goes.
* A dialect is a small record: type names, how to read the position of a work item, address-space qualifiers,
  barriers, the spelling of the helpers. Host C and OpenCL C are two values of it; CUDA and Metal are later ones.
* The source no longer depends on the numbers of a launch (the flags are arguments), so a device compiles a
  kernel once and the plan cache is keyed by the kernel alone.

The trusted base is then stated once: `lower`, the dialect printers, the C compiler, the launch driver.

### 3.4 Primitives and the universe

Try `Type 1` first (the quantified binders are `Type 1` objects; not compiled yet). The better fix is a primitive
table: `Expr.call` holds a key, and the meaning in every model comes from a registered table, so the IR is in
`Type` and the AD rules are found by a key instead of a name string. It changes `Expr.call` and `KFun` only, but
it touches every induction over `Expr`, so do it in the same step as 3.1 or not at all.

### 3.5 The old `KernelExpr`

Rename, do not delete: `KernelExpr` → **`MapExpr`**, `ComplexKernelExpr` → `ComplexMapExpr`, `IsKernel₁` →
`IsMap₁`, `compile_kernel` → `compile_map`, folder `NumLean/Kernel/MapExpr/`. It is the expression of an
element-wise map, found from a lambda; `Tensor.map` and `TensorKernelOps` keep taking it.

Then connect it: `MapExpr.toKernel` gives the kernel of the map in the IR (a few lines; complex scalars as
`real[2]`, as `PLAN-CPU.md` proposes). After that NumLeanOpenCL's `kmap.cl`, `kcmap.cl` and both of its
expression printers can be replaced by launches of generated kernels, and NumLean's `toCExpr`, `KernelCNames`
and the four `CNames.lean` files reduce to the hexadecimal literal printer that the kernel printer needs anyway.

Alternatives considered for the name: `ScalarExpr` (says less about what it is for), `InlineExpr` (suggests
inlining), `Pointwise` (not a noun for a tree).

### 3.6 Names and layout

Namespace **`NumLean.KernelLang`** (the user, 2026-11-21: keep `KernelLang`), with the structure
`NumLean.KernelLang.Kernel`: `Expr`, `Stmt`, `Ty`, `Sig`, `Prog`, `k.run`. The other repositories change
`namespace KernelLang` to `namespace NumLean.KernelLang`. The names that would collide with NumLean's (`Grid`,
`Layout`, `Range`, `Rel`) stay inside it.

```
NumLean/Kernel/
  MapExpr/     the present Kernel/ (maps found from lambdas, `compile_map`). It is below `Tensor/` in the
               import order (`Tensor/Operations.lean` imports `NumLean.Kernel.MapExpr`); everything else here
               is above it
  IR/          Ty, Var, Expr, Stmt, Prog, Sig, Kernel; Eval; KFun and primitives; Axes; WP
  Notation/    `kernel%`, `kernel_fn` (front end in Internal/)
  Machine/     the semantics on machine integers; the one analysis; soundness in Internal/
  Run/         buffers and outputs on tensors, `Independent`, `Covers`, `KernelOps`, the layout bridge
  Codegen/     the C tree, `lower`, the dialects (host C, OpenCL C)
  Host/        `@[kernel_extern]`: the attribute, the run-time bodies
  Lib/         functions to call from kernels (LinAlg, UInt, IVec) and kernels with proofs (Blas, Update,
               Reduce, Gemm, GemmTile, Gather)
  Scatter/     colourings, relations with their transpose, certified index structures
```

`vecFamily`, `smallTensorOpsOfVector` and `SmallTensorOps Int` go to `NumLean/SmallTensor/`. The certified index
structures (`InjIdx`, `RowPtr`) should be built on `IndexArray` (`ai/notes/index_storage_plan.md`), not on
`Tensor Int32`.

## 4. What goes where

| | NumLean | NumLeanOpenCL |
|---|---|---|
| IR, semantics, notation, `KFun` | all | |
| Analysis, machine semantics, soundness | all | |
| `lower`, the C tree, **both** dialect printers | all (pure functions; the OpenCL text is pinned by tests without a device) | |
| The check of a launch, the argument list of a launch | all (one definition for both backends) | |
| Host backend (`@[kernel_extern]`) | all | |
| `Lib/` kernels and every theorem, including the bridges to `tensorAxpy`, `tensorSum`, `tensorGemmNew` (today in `Tests/`) | all | |
| Layout normalisation (`Axes.norm`, proved) | all; it replaces the unproved `numleanopencl_layout.c` | uses it |
| Colourings, relations | all | `toDevice` wrappers |
| Device scalars `CL K`, `SmallTensorOps (CL K)` | | all |
| The launch driver: `launchRaw`, program cache, device-resident integer buffers, `KernelOps (CL K)` | | all (what is left of `NumLeanKernelOpenCL/`, about 400 lines after 3.1) |
| Tests: semantics, theorems, printed text, host bit-for-bit | all | device against host bit for bit |

The reason to keep the OpenCL printer in NumLean: it shares everything but the dialect record with the host
printer, and a change of `lower` must be checked against both.

Not ported: `GroupKernel` and its lemmas; `Launch/Range.lean` and its soundness; `Kernel.loadsInBounds`;
`StoreKernel` and `AccKernel` as structures; the plan cache keyed by launch numbers; the stale `exp/*` branches.

## 5. Order of work

Each phase ends with `lake build` and the tests passing, no `sorry`, zero warnings, a commit.

| Phase | Content | Depends on |
|---|---|---|
| 0 | Rename `KernelExpr` → `MapExpr`, move to `Kernel/MapExpr/`. Mechanical; NumLeanOpenCL follows with a rename | nothing |
| 1 | Move `IR/` and `Notation/` as they are: module system, namespace, exact imports instead of `import NumLean`, the `SmallTensor` instances, the AD lemmas of request R4, the token `out` made non-reserved (R3). Tests of the semantics move too | 0 |
| 2 | The one shape (3.1), `kernel%` for it, primitives (3.4). `Lib/` kernels restated; their proofs ported (the `WKernel` proofs carry over; the per-element and store-kernel proofs need the `ofBody` and loop lemmas once) | 1 |
| 3 | Machine semantics, the one analysis, its soundness (3.2) | 2 |
| 4 | Codegen (3.3) with pinned text for both dialects | 2 |
| 5 | Host backend; bit-for-bit tests; the timings of `PLAN-CPU.md` reproduced | 3, 4 |
| 6 | NumLeanOpenCL: the driver on the new launch, `MapExpr.toKernel`, `NumLeanKernelOpenCL/` deleted | 3, 4 |
| 7 | `TensorRingOps` from kernels on the host and on the device, with `LawfulRoundingTensorRingOps` | 5, 6, and the `fma` laws in `LawfulRoundingROps` |

Phases 0 and 1 conflict with nothing: no file of `IR/` or `Notation/` has been changed by both lines. After
phase 1 both kernel repositories can import the IR from NumLean and delete their copy.

Phase 2 changes the per-shape wrappers under both agents (the launch body, the top level of a printer and the
check of a launch for each shape). What is stated on `Expr`/`Stmt`, and the `Lib` kernels with their proofs,
carries over with small changes (section 6).

## 6. Decisions

Decided by the user on 2026-11-21:

* **No `-march=native` in NumLean's lakefile.** The package keeps `-mfma -ffp-contract=off`. The tiles of the
  matrix product are chosen at run time (`hostHasAVX512`); how a user opts into a wide build is open.
* **`LawfulTensorRingOps` is never wanted on floats.** A kernel-backed instance on floats has to satisfy
  `LawfulRoundingTensorRingOps` only, so the kernels are free to fuse and to choose the order of additions.
  What NumLean lacks for it: `LawfulRoundingROps` (`Rounding/Scalar.lean`) has no field for `ROps.fma`. The fact
  exists one layer down (`Rounding/Internal/IEEE/Fma.lean`: `isFinite_fma`, `fma_error_le`,
  `isNearestFloat_fma`). Add the `fma` laws to `LawfulRoundingROps`, then prove the kernel bounds with fused
  terms. This is a prerequisite of phase 7 and independent of phases 0 to 6.
* **The interval analysis is dropped** (3.2); `spmv`-like kernels run the semantics until the one analysis has
  element ranges.
* **The two agents continue.** Most of what they write carries over with small changes: the `Lib` kernels and
  their proofs, and everything stated on `Expr`/`Stmt` (the walk of `boundsWhen` and its soundness, the
  expression and statement printers). What does not carry over is thin: the per-shape wrappers (a `hostCheck`,
  a `toHostC` top level, a launch body per shape; `CPU/StoreBounds*.lean` is 240 lines). So no stop is needed;
  the one thing to avoid is new per-shape infrastructure (a sixth shape, a new class, a new analysis).

* **Names**: as proposed in 3.5 and 3.6, with the namespace `NumLean.KernelLang`. The per-element constructor is
  `Kernel.ofBody`, the program of a work item is `Prog`, one `kernel%`, one class `KernelOps`.

## 6b. Found while porting

* **Primitives tie the IR to the analysis and to the printer.** `FnSpec`/`Prim` carries an interval rule
  (`range`, `range_sound`, stated with `Range.Itv`) and a tag that is a small format language of the text printer
  (`"\{0@{k}}"`, `"#set:{k}"`, `"(I)((U)({0@}) + (U)({1@}))"`). So `Notation/` imports `Lib/IVec.lean`, which
  imports `Launch/Internal/Soundness.lean`, the soundness of the interval analysis that is to be dropped.
  Phase 1 moves the interval type and its arithmetic lemmas next to the IR and keeps the rule as it is. Phases 3
  and 4 replace both fields: a primitive is a name and a meaning; its rule for the analysis and its lowering are
  given where the analysis and the code generator are (this is the table of 3.4).
* **`MapExpr` cannot share an umbrella with the language**: `Tensor/Operations.lean` needs `compile_map`, and
  the language needs tensors. `NumLean/Kernel/MapExpr.lean` is the umbrella of the first (with the
  `public meta import`s that make the tactic run); `NumLean/Kernel.lean` imports both.



## 7. Risks

* Phase 2 is a redesign of the centre while two lines of work depend on it. Mitigation: phases 0 and 1 first,
  and the agents moved onto NumLean's IR before phase 2 starts.
* The proofs of `gemmReg` and the reductions (about 2 500 lines) follow the present `WStmt.eval` closely. The
  one shape should keep `WStmt.eval` as it is and add to it (typed outputs, readable outputs), not rewrite it.
* The inline-`extern` mechanism of the host backend cannot contain `#` (no pragma, no include) and cannot be run
  by `#eval`. NumLean already builds a native library with precompiled modules, so the generated-file mechanism
  (B in `PLAN-CPU.md`) is closer here than it was there; it is needed for threads, not before.
* The speed results (the host `matMul32` at OpenBLAS's level with AVX-512, element-wise device kernels at the
  level of the hand-written ones) were measured on the present printers. Phase 5 and 6 must reproduce them before
  the old code is deleted.

## 8. Log

* 2026-11-21, phase 0 done (not committed). `NumLean/Kernel/*` moved to `NumLean/Kernel/MapExpr/` (`Basic`,
  `BasicLemmas`, `Complex`, `ComplexLemmas`, `C`, `ComplexC`, `Compile`, `Internal/`), with the umbrella
  `Kernel/MapExpr.lean`. Renamed: `KernelExpr` → `MapExpr` (and `Real…`, `Complex…`), `IsKernel…` → `IsMap…`,
  `KernelCNames` → `MapCNames`, `compile_kernel` → `compile_map`, the meta helpers likewise. The classes
  `TensorKernelOps`, `ComplexTensorKernelOps` keep their names. NumLeanOpenCL needs the same renames when it
  moves to this branch.
* 2026-11-21, phase 1 done (not committed), from NumLeanKernel `main` at `5e85b51`:
  * `Kernel/IR/` (15 files, unchanged except the header: `module`, `public import`, `@[expose] public section`,
    `namespace NumLean.KernelLang`), plus `IR/Interval.lean` and `IR/IntervalLemmas.lean` (the interval
    arithmetic taken out of `Launch/Range.lean` and `Launch/Internal/Soundness.lean`, section 6b).
  * `Kernel/Notation/` (the front end is `public meta section`; `Notation.lean` meta-imports the entry points).
  * `Kernel/Lib/`: `UInt`, `IVec`, `IVecLemmas`, `LinAlg`, `Fma`.
  * `vecFamily` and `smallTensorOpsOfVector` are not ported: `instSmallTensorOpsInt` is
    `SmallTensor.packedOps (Array ℤ)` in `SmallTensor/Scalars.lean`. The device scalars of NumLeanOpenCL can use
    `packedOps (Array (CL K))` in the same way.
  * Tests: `Tests/Kernel/IR/{Examples,Vcgen}.lean`, `Tests/Kernel/Notation/{EditorInfo,Errors}.lean`. In
    `EditorInfo` the name filter and the pinned text follow the new namespace. In `Errors` the two
    `workgroup%` examples name `WKernel`, which is not here yet; they check only the error of the front end.
  * `lake build NumLeanAll Tests` passes; the layout, trusted-code and module-docstring checks are clean.
    The test executable was not run (the ported tests are checked when they are compiled).
  * Not needed after all: request R3 (the token `out`) is not in the ported grammar; the lemmas of request R4
    are on `main` already and came with the files.
  * The scripts used are not in the repository: a header converter for library files and one for tests.
* 2026-11-21. The user: the two agents keep working on their own copies; this branch takes from them what they
  have done (cherry-picks by content, since the files are converted). Commits use the author
  `skrivantomas@seznam.cz`.
* 2026-11-21, phase 2, step 1 (the names, and the work-group model as it is):
  * The per-element structure is `ElemKernel out` (it was `Kernel out`); `WKernel` is **`Kernel`**, `WStmt` is
    **`Prog`**, `WState` is `GroupState`, `WKernelOps` is `KernelOps` (one class).
  * `IR/Prog.lean` (from `Launch/WorkGroup.lean`, with `Bufs.append`, `Bufs.set` of `Launch/Group.lean`,
    `Bufs.sizeAt`, `Bufs.dimAt` of `Launch/Bound.lean` and the syntactic step checks `Stmt.sharedReads`,
    `sharedStores`, `Prog.stepsOK` of `Launch/WorkGroup/Device.lean`), `IR/Steps.lean` (`derive_steps`; the
    declarations it adds are exported with their bodies, which the module system needs for the `rfl` proofs
    about steps in other modules).
  * `Run/`: `Stores`, `StoresLemmas` (the list part of `Scatter/Store*.lean`), `Buffers`, `BuffersLemmas`
    (`AnyBuf`, `Ins` of `Launch/Tensor*.lean`), `Tensor`, `TensorLemmas`, `SharedLemmas`
    (`Launch/WorkGroup/Tensor*.lean`, `SharedLemmas.lean`).
  * `Lib/`: `Gemm`, `GemmLemmas`, `GemmRegLemmas`, `Reduce`, `ReduceLemmas`, `ReduceRun`: the kernels and their
    proofs build unchanged (2 500 lines of proofs), so `workgroup%` works on the renamed types.
  * Not ported: `GroupKernel`, the interval analysis, the printers, the machine semantics.
  * Tests `GemmTheorems` and `ReduceTheorems` wait for `Scatter/Relation` (sums over the reals).
* **The per-element kernel in the one shape (design, to do next).** `ElemKernel out` stays as the type that
  `kernel% … return e` gives, with its specification `ElemKernel.evalAt` (the theorems of the per-element `Lib`
  kernels are about it and carry over). What changes is underneath: `ElemKernel.toKernel : Kernel`
  (`Kernel.ofBody`: one work item per group, one step that stores the result at its own position) and one
  theorem, "the launch of `toKernel` is the tensor of `evalAt`". `ElemKernel.run` is then a definition on top of
  `Kernel.run`, with no class of its own: a backend, an analysis and a printer see `Kernel` only. Needed for it:
  (a) outputs of any element type in `Kernel.evalTensor` and `Outs` (today reals only: `Write.realAt`);
  (b) a renaming of the signature of expressions and statements (`params` shifted behind `lid`, `group`), with
  its evaluation lemma; (c) `Body.toStmt` (the result stored); (d) independence and coverage of `toKernel`,
  proved once.
* 2026-11-21, found while designing `ElemKernel.toKernel`: **the launch axes mean two different things.** A
  per-element body reads the extents and its indices on the axes of the launch from the context (`Expr.odim`,
  `Expr.gaxis`, `Ctx.odims`). A work-group program gets the indices of its group as its first parameters
  (`Kernel.asig`), and its context has no extents: `wctx` leaves `odims` empty, so `odim` is `1` and `gaxis` is
  computed from an empty list inside a step. So `toKernel` is not a renaming of the signature. Two ways:
  1. **Translate** (chosen for now, because it leaves `Prog.eval` and every proof about it as they are, so the
     work of the two agents keeps porting unchanged): `toKernel` has a work-group of one work item on each of
     `r` axes (`laxes := replicate r 1`, `r` the number of axes the body reads, `1` if none), the extents of the
     launch as its first `r` integer parameters, and its body is the per-element body with `odim j` replaced by
     that parameter, `gaxis r j` by the index of the group along the axis `j` (a parameter of `asig`, which a
     device hands over), and `gid` by the group index. `ElemKernel.run` passes the extents. A body that reads
     axes of two different numbers computes the others from the position by the formula of `axisIndex`.
  2. **One meaning** (cleaner, later): the context of a step has the extents of the grid of groups, the indices
     of the group are `gaxis`, and `asig` goes away. It changes `wctx`, `Prog.eval` and the statements of the
     proofs of `Lib/Gemm` and `Lib/Reduce`, so it should be done when the agents' kernels are in.
  Needed for 1: a substitution of the signature of expressions and statements (parameters and buffers renamed,
  `gid`, `odim`, `gaxis` replaced by expressions) with its evaluation lemma for `eval` and `writes`;
  `Body.toStmt`; outputs of any element type; independence and coverage of `toKernel`.
* 2026-11-21. The user: do the principled option (2), not the translation. **Done: one meaning of the launch.**
  * `IR/Prog.lean`: the position of a group in the launch is read from the context, as in every statement:
    `wctx gdims params bufs g δ sh lid` has `gid := g` and `odims := gdims`; `wsig` has the parameters
    `lid :: counters d ++ params` (no `group`), `usig` has `counters d ++ params`; `Kernel.body : Prog sig shared 0
    (counters laxes.length)`; `Kernel.asig` and `Kernel.gparams` are gone; `Prog.eval`, `Prog.RaceFree` and
    `Stmt.StepSafe` take the extents `gdims` of the grid. The grid of groups may have any number of axes (a
    device needs as many as the work-group has; that is the driver's concern).
  * `workgroup%`: `group` is `Expr.gid` and the names after `groups [gy, gx]` are `Expr.gaxis 2 0`,
    `Expr.gaxis 2 1` (`Scope.launch`), not parameters. In a work-group program `gid` is now the position of the
    group (it was `group * l + lid`); no kernel of `Lib/` used it.
  * The proofs of `Lib/Gemm` and `Lib/Reduce` are adapted (two subagents). What changed in statements: the index
    of a group along the first axis has no `% extent` (`Gemm.gy gyn gxn g = g / gxn`; `Reduce.gidx` is gone, the
    index is `g`); `Gemm.Lemmas.dest_inj` and `reg_dest_inj` lost the hypotheses that the groups are in the grid
    (the destination determines the group for every `g`); `regCtx` lost `wy wx`. Nothing got weaker.
  * **For the work of the two agents** this is the adaptation every ported work-group proof needs: an argument
    `gdims` for `eval`/`RaceFree`/`StepSafe`/`wctx`/`uctx`, the group indices out of the parameter environments,
    `axisIndex`/`axisStride` in the `simp` sets where `axisEnv` served the group. The AD work (`NumLeanADKernel`)
    needs the same.
  * `IR/SigMap.lean`, `SigMapLemmas.lean`: renaming of a signature (`Expr.mapSig`, `Stmt.mapSig`), `Body.toStmt`
    (a body that stores its result), `Body.writes`, and the theorems that renaming keeps `eval` and `writes`.
  * `IR/ElemKernel.lean`, `ElemKernelLemmas.lean`: **`ElemKernel.toKernel`** (one work item per group, one step,
    the body with its parameters behind `lid`, the result stored at `gid`), `ElemKernel.itemStores`, and
    `ElemKernel.Lemmas.evalGroup_toKernel`: the group `g` of `toKernel` issues exactly the stores of the work
    item `g`. With one meaning of the launch this is a renaming and a short proof, which is the evidence that the
    unification is sound.
  * Next: outputs of any element type on tensors, `ElemKernel.run` as a definition on `Kernel.run` with its
    theorem (the tensor of `evalAt`), independence and coverage of `toKernel`; then `kernel%` for both forms.
* 2026-11-21, later. **A per-element kernel runs through the one kernel, proved.**
  * Outputs are flat buffers of scalars: `Write.scalarsAt` (a store of a small array is the stores of its
    components), `Kernel.outStores` is defined with it. `Write.realAt` is gone (the AD work uses it: it becomes
    `scalarsAt`, with `Write.Lemmas.scalarsAt_real`). So `KernelOps` stays a class over tensors of reals, and a
    kernel may store small arrays.
  * `Run/ElemKernel.lean`: `Ty.outWidth`, `Ty.scalar`, `ElemKernel.Lemmas.outStores_toKernel` (what the launch
    stores), **`ElemKernel.Lemmas.independent_toKernel`** (independence, for every per-element kernel, once), and
    `ElemKernel.runFlat` (one `Kernel.run`, no proof from the caller, no class of its own).
    `Run/ElemKernelLemmas.lean`: **`getElem_runFlat`**: the scalars of the result are the scalars of
    `ElemKernel.evalAt`. `ElemKernel.toKernel` is reducible, so that its signature is seen as the signature of
    the per-element kernel.
  * One keyword: `kernel% … => … return e` is an `ElemKernel`, `kernel% … -> [outputs] … => …` is a `Kernel`
    (`workgroup%` is gone).
  * The user asked whether the unification is a mistake. The answer after writing the bridge: no. With one
    meaning of the launch the bridge is a renaming, 150 lines of definitions and 250 of proofs, and the per-element
    specification (`evalAt`) is untouched. The surface keeps two types (`ElemKernel` for a body that returns,
    `Kernel` for a program that stores); underneath there is one.
  * Owed next, in this order: (1) the typed result of a per-element launch over an index type `J`
    (`ElemKernel.run … J : Tensor R J` or `Tensor (SmallTensor R s) J`, a view of the flat storage, with
    `getElem_run = evalAt`); it needs `axesSize sh.toList = nJ` and NumLean's flat/small-tensor conversions;
    (2) the `init` of `runFlat` is a tensor of zeros that the launch overwrites: a launch without initial
    contents (`Covers`); (3) reading an output in place; (4) the per-element `Lib` kernels (`Blas`, `Gemv`,
    `GemmTile`, `Gather`) and the store kernels (`Update`, `UpdateN`) as programs; (5) `Scatter/` (relations,
    colourings), then the tests that wait for them.
* 2026-11-21. **The requests of reverse mode** (`NumLeanAD-exp-kernel/ai/notes/numleankernel_reverse_requests.md`,
  written against NumLeanKernel `e1a7af5`), read against this branch. They move up in the order of work.
  * N1, a launch that updates a buffer in place, for `run` and `runAll`: this is item (3) above, and it is next
    after the typed result. The request settles its form: **no expression that reads an output**; an input is
    declared to be the storage of an output, under a proposition (`StoreKernel.InPlace` generalised to `Kernel`:
    a work item reads the aliased buffer only where no other work item stores, and not after its own store
    there). Section 3.1 of this plan proposed a body that loads from an output; that is dropped.
  * N2, integer buffers in programs: the semantics has them (`Expr.load` is typed by the buffer, `AnyBuf.ints`).
    What is missing is in parts that are not ported yet, so it is a requirement on them from the start: the
    header of the program form of `kernel%` (also `back : rel[s]`), the one analysis (the range of a buffer as an
    atom, already in 3.2), both dialects, both drivers (a buffer kept on the device).
  * N3, the index maps of a relation as IR, with the item and the slot as argument expressions and the lemma
    `eval = the field of Rel`: needs `Scatter/Relation` here first (item (5) above moves before the remaining
    `Lib` kernels), then the bundle (`AccessPattern`) in NumLean, since the lemmas about `shiftIdx` and the table
    buffers are ours.
  * N4, a local function without a launch: the statement notation with a header of given locals, giving a
    `Stmt S Γ`. The alternative the note offers (`Stmt.substGid`) is close to `Stmt.mapSig` of `IR/SigMap.lean`:
    a substitution of `gid`/`gaxis` by expressions with its evaluation lemma.
  * N5, what must stay: all five hold here (a load outside is zero and a store outside is dropped; `runAll`;
    private small arrays; staged loops are unrolled sequences; a buffer may be an input and the initial output).
  * The contract on constructors: none of `Expr`, `Stmt`, `Ty` was added or changed; `WStmt` is `Prog` with the
    same constructors. **But the AD code does not build against this branch as it is**, and its agent should be
    told what changed around the IR: the namespace `NumLean.KernelLang` and modules; `WKernel`/`WStmt`/`WState`
    are `Kernel`/`Prog`/`GroupState`, the old `Kernel` is `ElemKernel`; `wsig` has no `group` parameter and
    `Kernel.asig`/`gparams` are gone (the group is `Expr.gid`/`Expr.gaxis`); `Prog.eval`, `RaceFree`, `StepSafe`,
    `wctx`, `uctx` take `gdims`; `Write.realAt` is `Write.scalarsAt`; `workgroup%` is `kernel%`.
* 2026-11-21. **The user's priorities.** (1) The goal of the port is NumLean's kernel classes written in the
  kernel language: `TensorRingOps` first, then `TensorKernelOps`, `TensorScatterAddOps`, `TensorType`. (2) The AD
  work is kept in mind, not served first. (3) Buffers of integers should be NumLean's `IndexArray`, with a
  variant that carries a bound on its values (the range the analysis needs; today `AnyBuf.ints` with an
  `IntStore` over `Tensor Int32`/`Int64` and `AnyBuf.withRange`). Open with it: an `IndexArray` holds natural
  numbers, and the relations use `-1` for "nothing" (N5); "nothing" would be an index at or beyond the size.
* **Where the operations are (NumLeanKernel `main` at `5d4bd83`).** `NumLeanKernel/Ops/` has every operation of
  `TensorRingOps` over layouts of any rank, with its equality with NumLean's over the reals: `axpyRef_eq_tensorAxpy`,
  `scalRef_eq_tensorScal`, `mulRef_eq_tensorMul`, `axpySelfRef_eq_tensorAxpySelf`, `sumRef_eq_tensorSum`,
  `dotRef_eq_tensorDot`, `gemvRef_eq_tensorGemv`, `gerGathered_eq_tensorGer`, `gemmRef_eq_tensorGemm`,
  `gemmNewRef_eq_tensorGemmNew` (7 100 lines in `Ops/` and `Lib/`). On `cpu-c` (`779c917`) `tensorGemm` through
  layouts is compiled to C. The updates (`axpy`, `scal`, `mul`, `axpySelf`, `ger`, scatter) are **store kernels**
  launched in place, and their proofs are written against `StoreKernel` (`countAt`, `destAt`, `valAt`,
  `Independent`, `InPlace`): 130 uses in `Ops/` and `Lib/`.
* **So `StoreKernel` is kept as a front type, as `ElemKernel` is** (this revises section 3.1, which made it a
  program written in `kernel%`). `StoreKernel.toKernel` is the program (one work item per group, one step:
  `for s in [0:count] do store out[dest] := val`), with the theorem that its launch issues `StoreKernel.stores`.
  The proofs of the agents then port as they are, and a backend still sees `Kernel` only.
* **Order of work towards the classes.**
  1. The in-place launch of `Kernel` (`run`, `runAll`): an input declared to be the storage of an output, under
     the proposition of N1. `StoreKernel.InPlace` and `evalLive_eq` are its instance for store kernels.
  2. `StoreKernel` on `Kernel` (`toKernel`, the bridge theorem, `run` and `runInPlace` as definitions).
  3. The typed result of a per-element launch (`ElemKernel.run … J`), needed by the gathers and `gemmBatch`.
  4. `Scatter/Layout`, the `Lib` kernels over layouts (`Update`, `UpdateN`, `ScatterN`, `ScatterOpN`, `GerN`,
     `ReduceN`, `Gather`, `GemmBatch`, `Slice`, `Blas`, `Gemv`) and `Ops/` with the `_eq_tensor…` theorems.
  5. The one analysis, code generation, the host backend (phases 3 to 5), so that an instance does not interpret.
  6. The instances: `TensorRingOps` from `Ops/`; `TensorKernelOps` from `MapExpr.toKernel` (an `ElemKernel`);
     `TensorType` from `Slice`/`Gather`; `TensorScatterAddOps` from `ScatterN`. On floats the law is
     `LawfulRoundingTensorRingOps`, which needs the `fma` laws in `LawfulRoundingROps`.
* 2026-11-21. **The user: the port must follow NumLean's file structure** (`ai/skills/code-structure/SKILL.md`):
  what is not interesting to read or to search goes to `Internal/`. Done for what is ported:
  * `IR/Internal/`: `SigMap`, `SigMapLemmas`, `Subst`, `SubstLemmas`, `SubstLoadsLemmas` (the renaming and the
    substitution of signatures: machinery of the bridges, not an API), `ElemKernel` (what a group of
    `ElemKernel.toKernel` stores), `Loads` (`Ctx.AgreeOn` and the two long proofs; `IR/LoadsLemmas.lean` states
    the theorems). `Body.writes` is in `IR/Eval.lean`; `Ty.outWidth`, `Ty.scalar` in `IR/ElemKernel.lean`.
  * `Run/Internal/`: `GroupState` (the state of a group step by step, split out of `Run/TensorLemmas.lean`, which
    keeps the rules of independence and the theorems about `run`), `SharedLemmas`, `ElemKernel`, `StoreKernel`.
  * `Lib/Internal/`: `GemmTiled`, `GemmReg`, `Reduce` (the step-by-step proofs, 1 900 lines). `Lib/GemmLemmas.lean`
    and `Lib/ReduceLemmas.lean` are for now lists of the theorems to use, with the imports; the statements should
    move into them (`:= Internal.…`).
  * Still against the rubric (proofs over 25 lines in tier 1 or 2, from `scripts/lint-layout.sh`): `norm_spec`,
    `posZ_layoutInts`, `posZ_axesInts` (`IR/AxesLemmas`), `writes_target_mem`, `mem_writes_groupFor`,
    `perm_groupFor_positions` (`IR/EvalLemmas`), `Itv.mem_mul` (`IR/IntervalLemmas`), `spec_forRange`
    (`IR/WPLemmas`), `independent_of_inj` (`Run/Stores`), `runLive_eq`, `runArray_getD` (`Run/StoresLemmas`).
    Rule for what is ported from now on: definitions in `X.lean`, the theorems a user needs in `XLemmas.lean`,
    everything else in `Internal/`, at the time of the port and not afterwards.
* Also done since the last entry: `IR/Loads.lean` (`Expr.Loads`, `Stmt.Loads`, in-bounds as an instance),
  `Kernel.InPlace` and `Kernel.runInPlace` (the loads of a work item from the aliased buffer are where nobody
  stores or at its own destination before it stores; this is stronger than the insensitivity that
  `StoreKernel.InPlace` was on the GPU line, and rigorous: a location that is loaded and stored by another work
  item is a race even when the result does not depend on it); `StoreKernel` on `Kernel` (`toKernel`,
  `outStores_toKernel`, `independent_toKernel`, `StoreKernel.run`, `getElem_run`); `Grid` carries
  `n = axesSize dims`; `Run/Layout.lean`, `LayoutLemmas.lean` (the bridge to NumLean's layouts, from `main`
  `5d4bd83`, with `IR/Axes*` refreshed from it).
  Owed in this group: `StoreKernel.runInPlace` (the transfer of `StoreKernel.InPlace` to `Kernel.InPlace`); the
  `…_inPlace` theorems of the layout kernels have to be proved again for the loads form (14 of them, all "the
  value loads the output at its own destination only").
* 2026-11-21, later. **The launch API is in place, and `Lib/` is ported** (from `main` `5d4bd83`).
  * `StoreKernel.runInPlace` on `Kernel.runInPlace` (`StoreKernel.Lemmas.inPlace_toKernel`); the criterion
    `StoreKernel.Lemmas.inPlace_of_own` with the tactic `inplace_of_own`; `Stmt.Loads` lemmas for derived forms
    (`loads_mono`, `Prim.Lemmas.loads_call`, `loads_loadN_one`). The re-proved `…_inPlace` theorems (12) lost
    their injectivity and stride hypotheses: under the loads form a kernel that loads the output at its own
    destination only may always store in place; injectivity is what independence needs.
  * `ElemKernel.run` (reals) and `ElemKernel.runArr` (small arrays): tensors over an index type that share the
    storage of the flat result, with `getElem_run`, `getElem_runArr`.
  * `Lib/`: `Update`, `UpdateN`, `ScatterOpN`, `ScatterN`, `GerN`, `ReduceN`, `ReduceReal`, `Blas`, `Gemv`,
    `Gather`, `Slice`, `GemmBatch` (definitions in `Lib/X.lean`, proofs in `Lib/Internal/X.lean`, a list of the
    theorems in `Lib/XLemmas.lean`), `Scatter/Relation`. Eight subagents did the mechanical ports, each with
    `ai/notes/kernel_port_guide.md` as its brief; statements changed only where the guide says.
  * The no-load lemmas of the index expressions of `IR/Axes.lean` (`Expr.Lemmas.loads_layoutPos`, `loads_posAt`,
    …) are in `Lib/Internal/UpdateN.lean`; they belong next to `IR/AxesLemmas.lean`.
  * Not done of the launch API: in place for `runAll` (several outputs); a launch without initial contents
    (`runFlat` starts from zeros).
  * In progress: `Ops/` (the operations of `TensorRingOps` over layouts with `_eq_tensor…`).
  * Tests still to port: the theorem tests of `Tests/KernelTests/` that need no device (`GemmTheorems`,
    `ReduceTheorems`, `RelationTheorems`, `PDETheorems`, `BlasTheorems`, `UpdateRank`, …); they form a chain of
    imports and are best ported together after `Ops/`.

## 9. The overnight run (user, 2026-11-21 evening)

The user's instructions for an unattended run; this session oversees and delegates to subagents.

1. Port the main logic of NumLeanKernel to NumLean.
2. Implement the kernels and the instances for `Float32`, `Float64`, `Complex32`, `Complex64`: `TensorRingOps`
   and the other kernel classes, with `LawfulRoundingTensorRingOps`.
3. Once the ground work is done, port NumLeanOpenCL to the new NumLean.
4. Update NumLeanAD to the new version, with the forward and reverse mode of kernels.
5. When all is done: profile every kernel, compare with cuBLAS and OpenBLAS, optimise over shapes, layouts and
   scalar types.

Decisions: commit continuously and push `kernel-port`; merge into `master` only when a substantial amount of
work is done and green (this session's judgement). **No stopgap for OpenCL**: build the one analysis and the
two-dialect code generator first; the GPU side comes later in the night. Do not touch the worktrees of the other
agents (`NumLeanKernel*`, `NumLeanAD-exp-kernel`, `NumLeanOpenCL*`): read them and port from them; new worktrees
and branches `kernel-port` for NumLeanOpenCL and NumLeanAD. The rules stay: no `sorry`, no new axiom, zero
warnings, the tiers of `ai/skills/code-structure/SKILL.md`; what cannot be proved is left out and listed here.

Snapshots ported from: NumLeanKernel `gemm-batch` `38e699d` (GPU line), `cpu-c` `87d17f4` (CPU line).

Streams (each a subagent; this section is updated as they report):

| Stream | Content | State (2026-11-21, after the first night wave) |
|---|---|---|
| A | `Ops/` | **done**: every operation of `TensorRingOps` (`ea90edc0`) |
| A2 | the theorem tests without a device | **done**: 41 modules `Tests/Kernel/` (`cc07be48`); the device halves go to NumLeanOpenCL |
| A3 | the ports brought to the rubric | **done** (`720d5cf9` … `704b1afa`): no long proof outside `Internal/` in the ported folders |
| B | `Kernel/Machine/`: machine integers, `Kernel.bound`, `Kernel.width`, soundness | **done** (`623acc16`, `afc3f884`): `Kernel.Lemmas.evalGroupW_eq_evalGroup`, `storesW_eq_stores` |
| B2 | `Kernel/Machine/InBounds`: the conditions under which loads and stores are in bounds, sound for `Stmt.InBounds` | **done** (`f3991db5`, extended to the reductions `5c244fd8`) |
| C | `Kernel/Codegen/`: the C tree, lowering, the host C and OpenCL C dialects | **done** (`ba38fde8` … `ccd6ee49`): 608 compiled host programs agree with the interpreter |
| D | `Rounding/`: the `fma` laws, bounds of fused folds | **done** (`3fe63e7d`) |
| E | `Kernel/Host/`: `@[kernel_extern]` on the code generator | **done, first stage** (`d63e8591` … `356fec86`): `@[kernel_extern]`, the trusted statement `Host.Compiled.store`, 82+514 launches bit for bit. Open: no `KernelOps` instance at the floats, the remaining compiled operations, the speed of the reductions and of gemm |
| F1 | `Kernel/Ring/`: `TensorRingOps` from `Ops/`, `LawfulRoundingTensorRingOps` for it | **done** (`378df1c2` … `57a457c8`); needs `AddZeroExact`, proved for IEEE floats |
| F2 | `Kernel/Complex/`: complex scalars as `real[2]`, complex kernels and operations | **done** (`6ddae303` … `08fb718f`): `Cx.tensorRingOps`, lawful, unfused |
| F3 | the instances of the four scalars on the host; `TensorKernelOps` from `MapExpr`; `TensorType`, `TensorScatterAddOps` | **`TensorRingOps` done** (branch `kp-switch`, 2026-11-21): the dispatch is the tensor algebra of `Float32`, `Float64` (the instance) and of `Complex32`, `Complex64` (the code of the instance); see "The state after the switch" below. `TensorScatterAddOps` (exact, four scalars), `TensorType.copySlice` (exact), `MapExpr.elemKernel` **done** (branch `kp-iface`, see "The remaining interfaces" below); `TensorKernelOps` instance not replaced |
| G | NumLeanOpenCL | stage 1 **done** (branch `kernel-port` `a7077ad`: builds, 39 test groups pass on the RTX 5070 Ti); stage 2 **done** (NumLeanOpenCL `9955e28`): `KernelOps (CL Float32/64)`, 23 kernel test groups on the device; findings in its `ai/notes/codegen_opencl_findings.md` |
| H | NumLeanAD (forward mode first, then reverse) | **done**: forward mode and pattern reverse mode (NumLeanAD `d37618c`) |
| I | benchmarks against OpenBLAS and cuBLAS, tuning | **GPU side** (2026-11-22): one launch per method on the device (`sumByLanes`, `dotByLanes`, `gemvNewByLanes`, `gerByEntry`, `gemmNew` with `gemmRegB`: batch, `alpha`, aligned loads, tile by size), `ai/notes/kernel_device_parity.md`; OpenBLAS side open |
| J | the adversarial project (`~/Documents/NumLeanFalse`) on the new NumLeanOpenCL: run every attack | last |

Known gaps recorded by the streams: `Kernel.bound` has no bound for a counter, for `int[n]` values, for integers
loaded from shared arrays; "every `ElemKernel.toKernel`/`StoreKernel.toKernel` has a bound" is checked per kernel
by tests, not proved in general. Not ported and wanted by tests: `StoreKernel.scatter`/`rows`, `InjIdx`,
`RowPtr` (to be built on `IndexArray`), colourings, `AccKernel`. `Update.Lemmas.mulS_independent` is missing
in `Lib/Internal/Update.lean`.

Added by the user after leaving: the four scalars (`Float32`, `Float64`, `Complex32`, `Complex64`) **on the GPU
too** (stream G, after the driver); and stream J. The downstream ports build against a stable checkout of this
branch, `~/Documents/NumLean-kp-stable` (detached, moved forward by this session at green states), not against
this worktree, where several agents build at once.

### Open after the first night wave

* A launch without initial contents: `Tensor.ofFn fun _ => 0` in `runFlat`/`zeros` is one push per element on a
  device.
* `toKernel` builds a new `Kernel` per launch, so the caches of a backend miss.
* Store kernels and in-place updates on buffers of `real[2]`.
* The host `dot` and `sum` are slow: lanes with a stride walk the whole array per work item.
* The host gemm reaches 18–31 GFLOP/s against 250–300 of the tiled kernel of the CPU line, which is not ported
  yet.
* The fixed cost of a host launch is 0.23 µs, and the axis normalisation costs about 1 µs per `Ops` call.
* PoCL faults with barriers under the `all_in` branch.
* `Kernel.bound` gives `i64` for plain `Int32` index buffers and nothing for `int[d]` and the integer primitives.
* The tokens `h(` and `hp(` shadow `h(x)`.

### The state after the switch of the instances (2026-11-21)

Streams A to F2, G (stages 1 and 2) and H are done as the table says; of F3 the tensor algebra is done.

**What the tensor algebra of the four scalars is now.**

* `Float32`, `Float64`: the instances `TensorRingOps (Buffer Float32) Float32`, `TensorRingOps (Buffer Float64) Float64`
  are `KernelLang.Host.tensorRingOpsAuto32`, `tensorRingOpsAuto64` (`NumLean/Kernel/Host/Auto.lean`, made instances
  there; default priority over the generic `instTensorRingOpsOfArrayType`). `RealModelOps Float64 (Buffer Float64)`
  and its `Float32`, `Complex64`, `Complex32` relatives are in `NumLean/Scalar/Model/Float.lean` (above the kernel
  language; `Scalar/Model.lean` keeps the classes and the instances of `ℝ`, `ℂ`). The rounding instances are
  `Host.Lemmas.lawfulRoundingTensorRingOpsAuto64/32` (`Rounding/Instances.lean`; the scalar instances moved to
  `Rounding/ScalarInstances.lean`, which the kernel language imports). Only the rounding law is promised.
* `Complex32`, `Complex64`: the instances are the generic one under the names `instTensorRingOpsBufferComplex32`,
  `instTensorRingOpsBufferComplex64` (`Interface/Host/ComplexTensorAlgebra.lean`), and the code that runs for them
  is `Host.Cx.tensorRingOpsAuto32`, `tensorRingOpsAuto64`, attached by two `@[csimp]` theorems in
  `Scalar/Model/Float.lean`. A swap and not an instance of its own, because the complex dispatch is equal to the
  generic instance: the logical instance can stay below the kernel language, where every module sees the same
  one (no diamond to guard, no proof or test changes), and only the code is replaced; for the reals no such
  equality holds (the kernels fuse and reorder), so there the dispatch has to be the instance itself. The price:
  a module that does not import `Scalar/Model/Float.lean` runs the loops (the same bits, slower).
* **What the dispatch does**: the size of the call is compared first (below the threshold of the method the
  generic loop runs, and the layout is not looked at); from it on, consecutive memory through a shape of one axis
  or a matrix runs the compiled kernel (chunk reductions, launches on the operands, the product by tiles); strided
  updates of one axis and the other layouts a kernel serves well run it from higher thresholds; the layouts a
  kernel serves badly (strided sums and dot products, shapes of several axes that are not consecutive memory, a
  batch of products) always run the generic loop. The complex dispatch is by size only.
* **Under the interpreter of Lean every call runs the generic loops** (`Host.nativeCode`,
  `NumLean/Kernel/Host/NativeCode.lean`: `false` under `#eval`, `true` in a compiled program; the constants
  `X.cpu` of `@[kernel_extern (wide := …)]` are guarded by it). A compiled kernel is C inside the C of its module
  and cannot be called there. So `#eval` and a compiled program may differ in the last bits of a `Float64` result
  above the thresholds; both satisfy the rounding laws.
* No module of `NumLean/` resolves the tensor algebra of a float by instance search below `Host/Auto.lean`
  (it would get the generic instance): checked by a scan of the environment in
  `Tests/Scalar/FloatTensorRingOpsDiamonds.lean`, with the `with_reducible_and_instances rfl` checks of the
  instance, the parent of the model and the structure of the rounding instance.
* Retired: the native C of the complex `dot`, `gemv`, `gemm` (`c/complex64_tensor_ops.c` keeps `realScal`,
  `realAxpy`, `realDot`, the real action on `Complex64` tensors; the plain Lean loops are equal for `scal` and
  `inner` and 15 to 20 % slower for `axpy`, so the C file, `libNumLeanNative` and the lakefile block stay).
  Later retired too, by the decision of the owner: the real action runs the compiled kernels `scalFlatS`,
  `axpyFlatS` above 20, 16 elements and NumLean's loops below (`Kernel/Host/RealActionCode.lean`, `@[csimp]`);
  `c/`, `libNumLeanNative` and the lakefile blocks are gone (numbers in `ai/notes/kernel_host_benchmarks.md`).

**Open.**

* **The device replacement is not at parity**: the instances of `CL Float32/64` on the GPU (NumLeanOpenCL) still
  need the launch counts and the kernels of the host work (in progress on a branch of its own: `Kernel/Ops/**`,
  `Ring/TensorRingOps*`, `Lib/**`).
* **Complex lanes** (`Kernel/Complex/**Lanes*`, `Cx.tensorRingOpsLanes`): in progress; not yet what the complex
  dispatch runs.
* **`gemv` and `gemm` as launches on the operands**: their launches still read tuples (two to four launches per
  call, 0.25 to 0.7 us), which is why their thresholds are high.
* **Fresh outputs are filled before they are stored into** (`Host.Compiled.zeroT`, one bulk fill): a launch
  without initial contents (`Covers`) is not done.
* **The 32-bit index text of `Codegen`** computes an index with the wrap of the semantics and is not vectorised;
  the host runs the 64-bit text (`ai/notes/kernel_host_benchmarks.md`).
* **The tokens `h(` and `hp(`** shadow `h(x)`.
* The real action on `Complex64` tensors by kernels (`cscale`/`cupdN` or the real kernels on the flat storage),
  which would remove the last C file; `TensorKernelOps` of the host from `MapExpr` (see "The remaining interfaces"); the two-sided add-zero law as a field of `LawfulRoundingROps` in the place of the hypotheses
  `AddZeroExact` (every instance can prove it: `ofIEEEBinary`, the exact models, the device scalars by transfer;
  not done here because it changes the signatures of `Ring/TensorRingOpsLemmas.lean` and `Ring/Internal/**`, which
  another branch is editing).
* `Tests.lean` imports every test module that has no `main` of its own, but its `main` does not yet call
  `runRing`, `runComplex`, `runGemmTile`, `runChunk` (`Tests/Kernel/Host/run.sh` runs them).

### The remaining interfaces: `TensorScatterAddOps`, `TensorKernelOps`, `TensorType` (2026-11-22, branch `kp-iface`)

**`TensorScatterAddOps`.** The law (`LawfulTensorScatterAddOps`, `Vector.tensorScatterAdd`) fixes the order:
every destination receives its contributions in the row-major order of the indices. It is kept exactly, so the
float scalars now have the exact lawful instance. The destinations are given by an affine layout, not an index
array, so no sort or colouring is needed: on the normalised axes of the two layouts (`Ops.scatterAxes`) the axes
split into those along which the destination moves (`ScatterAdd.kept`) and those along which it does not
(`ScatterAdd.red`). When at most one axis is of the second kind and the destination strides of the first kind pass
`ScatterAdd.injCheck` (nested strides, descending or ascending), the contributions to the destination of the
indices `u` are exactly the positions `(u, t)`, `t = 0, 1, …` in order (`ScatterAdd.Lemmas.fold_eq`), so **one work
item per destination folds them in order**: the store kernel `scatterRedN p` (`Lib/ScatterRed.lean`), launched in
place by `Ops.scatterAddRed`; `Ops.Lemmas.toVector_scatterAddRed`: its `Vector` is `Vector.tensorScatterAdd`, in
every model. Host: `Host.scatterAddAuto` (NumLean's loop below 256 indices, where the plan
does not apply, for injective destinations, and for a large source read across the cache; the compiled launch
otherwise), equal to the generic loop (`Host.Lemmas.scatterAddAuto_eq`). The instances
`instTensorScatterAddOpsBuffer{Float32,Float64,Complex32,Complex64}` are the generic instance under a name
(`Interface/Host/FloatTensorScatter.lean`, with `LawfulTensorScatterAddOps`); their code is the dispatch by
`@[csimp]` (`Kernel/Host/ScatterAddCode.lean`, imported by `Scalar/Model/Float.lean`). The complex scalars run the
real dispatch on the real and then the imaginary parts of the flat storage (`Cx.scatterAddVia`,
`Cx.Lemmas.toVector_scatterAddVia`, from `ComplexPairArith.re_add`, `im_add`). Not served by the launch (NumLean's
loop runs): two summed axes that the normalisation cannot merge, destination strides that `injCheck` rejects
(overlapping layouts such as `i + j`). Speed: `ai/notes/kernel_host_benchmarks.md`, "The ordered scatter-add".

**`TensorKernelOps`.** The present host instance never prints the tree: it runs the Lean function `f`
(`Buffer.mapInPlace`, natively compiled by Lean), and the tree is data of a call, so no compiled code can be found
for it there. Added: `MapExpr.toIR`, `MapExpr.elemKernel` (`Lib/Map.lean`: the per-element kernel of a tree, its
literals as parameters; `MapExpr.Lemmas.evalAt_elemKernel`: the element is `MapExpr.eval`, in every model),
`Ops.mapK`, `Ops.zipK` (`Ops.Lemmas.toVector_mapK`: `xs.toVector.map f` when `IsMap₁ k params f`), and the compiled
`Host.mapK`, `Host.zipK` for a tree that is a constant compiled by `@[kernel_extern]` (`Tests/Kernel/Host/Map.lean`,
bit for bit over every constructor). On the host they are 5 to 13 times NumLean's loop for arithmetic maps of
10^4 to 10^6 entries and equal for maps bound by `exp`, but a launch costs about 150 ns (NumLean's loop: 6 ns at 16
entries). The instance is **not** replaced: it would need a table from trees to compiled codes filled where a tree
is a constant (a command or an attribute at the call site), which does not exist.

**`TensorType`.** Exact laws (data movement). `copySlice` through two layouts is one launch in place of the store
kernel `updN .set r` (`Lib/Update/Layout.lean`, `Ops.copySliceR`, `Ops.Lemmas.toVector_copySliceR`). `Host.tensorTypeAuto32`,
`…64` are NumLean's generic `TensorType` with `copySlice` by `Host.copySliceAuto` (NumLean's loop under the
below 512 entries, and when the normalised axes are one axis: two contiguous layouts, where NumLean's
loop is one `memcpy`, or a strided vector, where its loop is as fast), equal to the
generic instance; the instances `instTensorTypeBufferFloat32`, `…64` (`Interface/Host/FloatTensorType.lean`) take
it as their code by `@[csimp]` (`Kernel/Host/CopyCode.lean`). `copyGather`, `copySliceSelf`, `swapSliceSelf` and the
complex scalars stay NumLean's loops.

**For the GPU driver (NumLeanOpenCL).**

* Scatter-add: launch `scatterRedN p` on the device with the integers `Ops.scatterInts A sOff dOff` and the grid
  `Ops.scatterGrid A` for `A = Ops.scatterAxes srcMap dstMap` when `ScatterAdd.ok A` (one thread per destination; a
  work item's reads are coalesced across threads when the axis along which the destination moves is the innermost
  of the source, the opposite of the host's preference). The theorem `Ops.Lemmas.toVector_scatterAddRed` is about
  any `KernelOps R`, so the device instance has the **exact** law with the order of the specification
  (`LawfulTensorScatterAddOps`), with no atomics. Where `ok` fails, a device needs the sequential fold (one work
  item) or a host round trip; a bucketing by destination (`Tensor/RadixSort.lean`) would be the next step for
  index arrays, which `TensorScatterAddOps` does not take. Complex: `Cx.scatterAddVia` with the device real
  scatter-add, two launches on the parts.
* Maps: `MapExpr.elemKernel k` is the kernel of the tree `k` that `kmap.cl` prints today; launch it with
  `k.kernelParams params` (`Ops.mapK`, `Ops.zipK` are the launches; their theorems hold for every `KernelOps`).
  The device cache keys on the kernel object, which depends only on the shape of the tree (literals are
  parameters). The complex trees (`ComplexMapExpr`) have no kernel yet.
* Copies: `updN .set r` with `Ops.axpyInts srcMap dstMap` on `Ops.axpyGrid srcMap dstMap` (`Ops.copySliceR`), exact.

**Open.** Complex maps (`ComplexMapExpr` → `real[2]` kernels); a registry or a command that compiles the tree of a
`compile_map` call site so that `TensorKernelOps` of the host can run it; the reductions `tensorMapSum`,
`tensorMapMax` (their law fixes the sequential order: one work item); `copySliceSelf`, `swapSliceSelf` (a swap
reads a location another slot of the same work item stores to: not a `StoreKernel.InPlace` kernel; it needs a
general `Kernel` that loads both entries before storing), `copyGather`; complex `TensorType`; a scatter-add of two
summed axes that do not merge (a second loop in `scatterRedN`); the fixed cost of a launch of `scatterRedN`
(about 0.5 us: the normalisation and the tuples; a launch on the operands as in `Host/Direct.lean` would cut it).

### The merged state: `kernel-backend` merged into `kernel-port` (2026-11-22, branch `kp-merge-backend`)

`kernel-backend` (from `kernel-port` `525f84d3`; it contains `kernel-compile` and `plan/index-storage-plan`) was
merged into `kernel-port` by a merge commit, both histories kept; `kernel-port` `8c116e30` (no hand-written C) was
merged again on top, and `kp-complex-tuning` (`106e361a`, the complex cutoffs from the tables). The branch notes stay the reference for their parts: **`ai/notes/kernel_backend_plan.md`**
(tuning tables, the generic launch, the `HasCode` decision) and **`ai/notes/kernel_compile_plan.md`**
(`compile_ofFn`, `Tensor.ofFnK`). What the merged branch is:

* **The dispatch of the host is a tuning table** (`Kernel/Tuning.lean`, `Kernel/Host/Tuning.lean`): `Host.choice32`,
  `choice64` are `Choice.ofTable Host.Tuning.current.f32/f64`, read once when the program starts
  (`NUMLEAN_TUNING_HOST`, else `NUMLEAN_TUNING`: `default`, `native`, a path). The default tables make the
  decisions of the measured thresholds (`Tests/Kernel/Host/Tuning.lean`). `Host.tensorRingOpsAuto` is
  `Host.leafSplit` (from `kernel-port`) of the dispatch by the table: both kept, `Host.Lemmas.leafSplit_eq` and the
  rounding laws unchanged.
* **The data movement is in the table too** (added at the merge): keys `scatterAdd` and `copySlice` (class `fast`;
  the dispatch reads the floor of the method, `Table.threshold`), defaults the measured `256` and `512`
  (`Host.scatterAddThreshold32/64`, `Host.copyThreshold32/64`, moved to `Host/Tuning.lean`). They drive
  `Host.tensorScatterAddOpsAuto32/64`, `Host.Cx.tensorScatterAddOpsAuto32/64` (the complex scalars share the
  real key: they run the real dispatch on their parts) and `Host.tensorTypeAuto32/64`. Both dispatches are equal
  to NumLean's loops for every threshold, so a file changes their speed only. The tuner (`lake exe numleanTune
  [--out DIR] [--print] [host]`, `Tools/Tune/Host.lean`) measures them (`moveOps`: the sums of the rows of an
  `n/4 x 4` matrix, a transpose); on the Ryzen 9 9950X3D it puts both near 3000 (scatter-add) and 8000–12000
  (copy) entries, above the defaults.
* **The complex cutoffs are in the table** (`kp-complex-tuning`): tables `c32`, `c64` of the same file
  (`Host.Cx.Cutoffs.ofTable`: the floor of every method; the keys `gemmCols`, `gemvRows` for the conditions of the
  matrix products); defaults `Host.Tuning.complexCutoffs32/64`, the measured cutoffs; the tuner measures them.
* **Not in the table**: the cutoffs of the real action on `Complex64` (`Host/RealActionCode.lean`: 20 and 16
  complex elements, from `kernel-port` `8c116e30`), and `Host.mapK`/`zipK` (no dispatch: the instance of
  `TensorKernelOps` is not replaced). Each is a constant of its file; the same pattern (a key, the constant as
  default, `Table.threshold`) applies when wanted.
* **`compile_ofFn` and `Tensor.ofFnK`** (`Kernel/Compile.lean`, `Kernel/OfFn.lean`, `Kernel/Compile/Internal/*`):
  the body of an `ofFn` is translated to an `ElemKernel` with its proof and, at `Float32`/`Float64`, compiled by
  `@[kernel_extern]` and launched on its operands. `Benchmarks/OfFnKBench.lean` (`lake exe ofFnKBench`) checks every
  case bit for bit.
* **The index storage plan** (`LookupMap`, `Offsets`, `Ragged`, `SparseMatrix` on `IndexArray`) came with it.
  `Tensor.scatterAdd` is now the scatter-add through a `LookupMap`; the layout form it replaced is
  `TensorScatterAddOps.tensorScatterAdd` (what it was under a name), which the host tests now call.
* **The models no longer carry the kernel classes** (`kernel-backend` `445e9bc3`): `RealModelOps`,
  `ComplexModelOps` do not extend `TensorKernelOps`/`ComplexTensorKernelOps`; code that wants them takes the class
  as an instance argument of its own.
* `libNumLeanNative` is gone (`kernel-port`); the executables of `kernel-backend` (`numleanTune`,
  `indirectBenchmark`, `ofFnKBench`) link nothing extra.

**For the ongoing work.** The GPU driver's `KernelOps` instance is untouched by the merge: `Tensor.ofFnK` launches
its kernel through `KernelOps R` at a generic scalar, so on a device it is one launch of the `ElemKernel` (the
compiled C is only for the host scalars). The decided static registry `HasCode` (`kernel_backend_plan.md`, stage
2) is not built yet; it is how `TensorKernelOps` of the host would find compiled code for the tree of a
`compile_map` call site ("The remaining interfaces" above). A device backend tunes itself with its own
`Tuning.Spec` (its table type, `NUMLEAN_TUNING_<BACKEND>`) and its own tuner in `numleanTune`'s list. The removal
of the models' `TensorKernelOps` means a device model must give its kernel instances separately.
