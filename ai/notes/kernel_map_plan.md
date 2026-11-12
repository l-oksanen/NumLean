# Kernel map and reduce: `TensorKernelOps` and `compile_kernel` (2026-11-11)

Element-wise maps and map-reductions over tensors that a backend can run as **one** kernel. The user writes
`x.map fun v => 2 * ROps.sin v + ROps.exp v`; a default-argument tactic `compile_kernel` turns the lambda into a
small expression tree with a proof that the tree computes the lambda. A host storage runs the lambda as a tight
loop and ignores the tree; a device storage (NumLeanOpenCL, separate plan) prints the tree as one kernel.
Source of the decisions: `~/Documents/PersonalManager/projects/NumLeanGaps.md` § 2 (gap S6 = NumLeanOpenCL O9 =
SciLean N8; also LeanAD G15/G29, Sympert S4 for the real case).

Base: master at or after `ce79220`. Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

## Checked on master, 2026-11-11 (`ce79220`)

- `RealModelOps R Rs` (`NumLean/Interfaces/RealModel.lean:18`) extends `ROps R`, `ArrayType Rs R`,
  `HasDefaultFlatRepr R Rs`, `TensorType Rs`, `TensorRingOps Rs R`, `Axpy R R`. Instances: `Float64`
  (`Data/Scalars/Float64/RealModel.lean`), `Float32` (`Data/Scalars/Float32/RealModel.lean`), `ℝ`
  (`Data/Scalars/Real/RealModel.lean`, noncomputable, `Array ℝ`). `LawfulRealModelOps` follows it.
- `TensorRingOps Ks K` (`NumLean/Interfaces/TensorAlgebra.lean:27`) is the pattern to copy: storage-level
  methods on `Tensor K (Fin n)` with a `Layout shape h(n)` per operand, no laws; `LawfulTensorRingOps` (line 100)
  states each method against the vector body; the generic instance is
  `instTensorRingOpsOfArrayType` (`Data/ArrayType/TensorAlgebra.lean:280`, `priority := low`).
- `apply_rulesets` lives in `NumLean/Tactic/ApplyRuleSets/` (`Attr`, `Core`, `Elab`, `RuleProc`, `Types`):
  `register_ruleset`, `@[<ruleset> prio]` on theorems, `ruleproc` for meta rules. Nothing in core uses it yet.
- Prior work, archived (read with `git show <branch>:<path>`, do not check out):
  - NumLean `archive/experimental`: `NumLean/Experimental/Data/KernelExpr/{Basic,HasKernelExpr,Register}.lean`.
    Typed `KernelExpr R t` (real/nat/int, element index, array reads, casts, `ifLt`), `WellFormed`, `eval`,
    `HasKernelExpr x i ctx e kernel` on `FloatArray`, ruleset `compile_kernel_expr`, ruleprocs for literals and
    captured arrays.
  - NumLeanOpenCL `archive/prototype`: the same for `Float32`, and `Data/Float32Array/Map.lean`
    `mapFinIdx … (_hkernel : ∀ x i h, HasKernelExpr x i ctx (f i x h) kernel := by apply_rulesets [compile_kernel_expr])`.
- Element-wise code today: `Tensor.ofFn fun i => f x[i]`, or `Buffer.map`/`mapInPlace`/`zipWithInPlace`
  (`Data/Buffer/InPlace.lean:488-566`) at the buffer level. `Tensor.maxEntry` (`Data/Tensor/MaxEntry.lean:29`,
  `Fin.foldl` of `ROps.max` on `n + 1` entries), `sumExpSub`, `logSumExp`, `softmax`
  (`Algorithms/LogSumExp.lean:98-107`) are written per element; on `CLBuffer` that is O(n) launches
  (6999 for `softmax` at n = 1000, NumLeanOpenCL `NUMLEAN_GAPS.md` § "A vectorized element-wise `map` hook").

## Design rules (fixed)

1. **Baby version.** Expressions are one-liners over the element value: real scalar only. Constructors:
   `var` (the i-th input element), `param` (a captured scalar), `lit`, `add`, `sub`, `mul`, `div`, `neg`, `abs`,
   `sqrt`, `exp`, `log`, `sin`, `cos`, `min`, `max`, each meaning the `ROps` operation. No element index, no array
   reads, no `ifLt`, no casts, no complex scalars (the archived versions have the first four; later plans).
2. **Indexed by arity, total.** `KernelExpr (K : Type) (nvar nparam : Nat)`, `var : Fin nvar → …`,
   `param : Fin nparam → …`; `eval (k) (vars : Fin nvar → K) (params : Fin nparam → K) : K` is total, no
   `WellFormed` predicate.
3. **Captured scalars are parameters.** `compile_kernel` turns every maximal subterm of type `K` that does not
   mention the bound variables and is not a literal into a `param`, collected in order. `fun v => ROps.exp (v - m) / s`
   compiles to one tree with two parameters, so a backend compiles it once and passes `m`, `s` as arguments.
4. **Structural only, exact on floats.** Each rule matches one `ROps` operation and its constructor. No `ring_nf`,
   no reassociation, no `2 * x ↦ x + x`; the proof `∀ vars, k.eval vars params = f vars` holds at `Float64` by
   unfolding. Unsupported terms fail elaboration with an error that names the subterm. No silent fallback to a
   per-element path.
5. **Methods take the function and the tree.** `TensorKernelOps` methods take `f`, `k`, `params` and the proof.
   Host instances run `f` (specialized, no tree interpretation); device instances use `k`. Laws (`Lawful*`) are
   stated about `f` only, so they never mention `eval`.
6. **One class, inside `RealModelOps`.** `class TensorKernelOps (Ks : Type) (K : Type) [ROps K] [ArrayType Ks K]
   [HasDefaultFlatRepr K Ks]`, methods on `Tensor K (Fin n)` with layouts, no laws, like `TensorRingOps`;
   `LawfulTensorKernelOps` beside it; a generic `priority := low` instance on every `ArrayType` (the host loop);
   `RealModelOps` extends `TensorKernelOps Rs R`, `LawfulRealModelOps` extends the lawful class. Name may change
   in Phase 2 only to follow the existing naming of `TensorRingOps`; record it.
7. **Reductions: max and sum only.** Map-then-reduce over one input. `max` on `n + 1` entries, law = `Fin.foldl`
   of `ROps.max` over `f` (as `Tensor.maxEntry`); `sum` law = `tensorSum` of the mapped tensor (no new float law).
8. **Full types, no abbrevs** for the callback and method types; reuse `Buffer.map`/`mapInPlace` and the layout
   machinery of `TensorRingOps` rather than new loops.

## Phase 1: `KernelExpr` and `compile_kernel` [done]

- `NumLean/Interfaces/Kernel/Expr.lean` (planner may adjust the path): `KernelExpr K nvar nparam` per rules 1–2,
  `eval`, `@[simp]` eval equations, `KernelExpr.toCExpr : KernelExpr K nvar nparam → String` printing a C/OpenCL
  expression with `v0…`, `p0…` names and the scalar's function names supplied by a small argument (reference
  printer for the device backend and for tests).
- `IsKernel` (one definition, any arity): `∀ vars, k.eval vars params = f vars`, with `f : (Fin nvar → K) → K`
  and convenience forms for `nvar = 1, 2` that take `K → K` and `K → K → K`.
- `compile_kernel` tactic: a ruleset `compile_kernel` on `apply_rulesets`, one rule theorem per constructor
  (revive and simplify the archived rules, dropping index/array/cast cases), a `ruleproc` for literals
  (`OfNat`, `OfScientific` at `Float64`/`Float32`/`ℝ`), and the parameter rule of rule 3. Macro `compile_kernel`
  for use as a default argument.
- Tests (`Tests/KernelExpr.lean`): `fun v => 2 * ROps.sin v + ROps.exp v`; `fun v => ROps.exp (v - m) / s` gives two
  parameters in order `m, s`; a binary `fun a b => ROps.max a (b * c)`; a literal-heavy example at `Float32`;
  the printed C expressions as `#guard` strings; one `fail_if_success` showing the error on an unsupported term
  (for example `if v < 0 then … else …`).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; the tests above pass; axiom check
standard only on `IsKernel` proofs produced by the tactic.

**Settled in Phase 1 (record):**
- Modules: `NumLean/Interfaces/Kernel/{Expr,CExpr,Register,Compile}.lean`. Callers import
  `NumLean/Interfaces/Kernel.lean` (or `NumLean`), never `Compile` alone: its `public meta import` of `Compile` is
  what lets the rule procedures run in the caller's module. `Register` holds only `register_ruleset compile_kernel`.
- `lit (c : K)` holds the scalar itself; `KernelCNames.cFloat64`/`cFloat32` print it as an exact C99 hex constant
  (`0x1.4p+1`, `f` suffix at `Float32`; `INFINITY`, `NAN`, signed zero handled).
- Literals are recognised syntactically (`KernelExpr.isKernelLiteral`): `OfNat.ofNat` and `OfScientific.ofScientific`
  with raw literals, and their negation, so `-2.5` is one `lit`.
- Parameters: on the root goal, the maximal subterms of type `K` without the inputs that are not literals, walked
  left to right through arguments of type `K` only, deduplicated syntactically, in order of first occurrence;
  `params := ![…]`, `nparam` their count. `fun v => v * (2 * c)` has the one parameter `2 * c`.
- Rule priorities: parameter collection (`high + 2`, never closes a goal) > literal (`high`) > parameter
  (`default + 1`) > the structural theorems (`default`) > the unsupported-term error (`0`), which names the innermost
  unhandled subterm (or says that a closed term is not among given parameters). Matching is at `.reducible`
  transparency; the tactic runs `apply_rulesets (maxDepth := 1000) (assumption := false)`.
- `KernelExpr K nvar nparam` has 16 constructors (`var param lit add sub mul div neg abs sqrt exp log sin cos min max`),
  `deriving Repr` only, no `BEq`/`Hashable` on purpose: `Float` `==` identifies `-0` and `0` and makes NaN unequal
  to itself, so a cache of compiled kernels (the device backend) must key on the printed `toCExpr` string, never on
  the tree. `eval` is
  structural with `@[simp]` `rfl` lemmas `eval_var … eval_max`. `IsKernel`, `IsKernel₁`, `IsKernel₂` are plain `def`s
  (not `abbrev`), with `IsKernel.eval_eq`, `isKernel₁_iff`, `isKernel₂_iff`. `toCExpr` is fully parenthesised and
  names inputs `v{i}`, parameters `p{i}`; the name tables are `KernelCNames` (`cFloat64`, `cFloat32`, in
  `Data/Scalars/Float{64,32}/Kernel.lean`).
- One rule theorem per constructor except `lit` and `param`: `compile_var`, `compile_add … compile_max` in
  `Compile.lean`, tagged `@[compile_kernel]`. `apply_rulesets` unfolds `IsKernel₁`/`IsKernel₂` by itself, so the
  macro needs no `unfold`. The tactic works with the tree given (checks it) or left as a default argument (infers it);
  the parameter vector is likewise given or inferred. Rule 3 inserts the parameters at the root goal, where `params`
  is still a metavariable; if `nparam` is fixed to another number it fails with an error saying so.
- `compileParam` decodes the given `params` with Mathlib's `Matrix.matchVecConsPrefix` (requires the tail to be
  `Matrix.vecEmpty`); no NumLean decoder exists. The vector is built by hand from `Matrix.vecCons`/`vecEmpty`:
  `PiFin.mkLiteralQ` produced kernel type mismatches here, so do not switch to it without a reason.
- Tests (`Tests/KernelExpr.lean`, helpers `compiledClosed₁/₂`, `compiled₁/₂`) cover every item of the list above, the
  parameter cases (shared parameter, `2 * c`, `ROps.exp m`, nested bound scalars, `![]`), `#guard_msgs` pins of both
  errors, and `#print axioms` pins (`[propext, Classical.choice, Quot.sound]`) of tactic-produced proofs and trees.
  `Tests/KernelCompileImport.lean` checks that importing only `NumLean.Interfaces.Kernel` plus the scalar instance
  modules suffices at `ℝ` and `Float64`. A test module that runs a `#guard` needs a `public meta import` of every
  module whose definitions it evaluates (for example the scalar's `RealModel`/`Algebra`, `Kernel.Expr`,
  `Kernel.CExpr`, `Float{64,32}/Kernel`).
- For Phase 2: the tactic's goals arrive as `IsKernel₁`'s unfolded form, so the error message shows the input as
  `vars 0`, not `v`. A method's default argument is `by compile_kernel`; the callers' module must import
  `NumLean.Interfaces.Kernel` (see the first item).

## Phase 2: `TensorKernelOps` in `RealModelOps`, the user API [done]

- [x] The class per rule 6 with `tensorMap` (one input), `tensorZip` (two inputs), `tensorMapMax`, `tensorMapSum`;
  layouts as in `TensorRingOps`; `LawfulTensorKernelOps` stating each against `f` (rules 5, 7).
- [x] Generic host instance: a loop that calls `f` directly (no `getElem` through the index type, no tree), built on
  `Buffer.map`/`mapInPlace` where the layout is contiguous; its lawful instance proved.
- [x] `RealModelOps` and `LawfulRealModelOps` extend the new classes; `Float64`, `Float32`, `ℝ` instances updated
  (expected: nothing to write beyond the generic instance; check coherence of the `low` priority).
- [x] User API on `Tensor K I`: `Tensor.map f (x)`, `Tensor.zipWith f x y`, `Tensor.mapMax f x` (on `Fin (n + 1)`),
  `Tensor.mapSum f x`, each with the kernel and proof as
  implicit/default arguments filled by `compile_kernel`. `@[simp] getElem_map`, `getElem_zipWith`, and the
  `mapMax`/`mapSum` laws in `x[i]` form. Check first whether `Tensor.map` already exists under another name;
  reuse it (it did not exist).

**Exit criterion (met):** builds with no new warnings; tests of the four operations at `Float64` and `Float32`
against `Tensor.ofFn` (bit-equal); IR check (`NumLean/Meta/CodegenCheck.lean`) that the host `Tensor.map` of the
Phase 1 example compiles to a loop calling the specialized `f`, with no `KernelExpr` value built per call
inside the loop and no closure call per element.

**Settled in Phase 2 (record):**
- The name is kept: `TensorKernelOps`, `LawfulTensorKernelOps` (same pattern as `TensorRingOps`/`LawfulTensorRingOps`),
  in `NumLean/Interfaces/TensorKernel.lean` (imports only `Data.Tensor.Basic`, `Interfaces.Kernel.Expr` and the
  Vector TensorAlgebra lemmas, not `Interfaces.Kernel`). The class has no laws; it is
  `@[hierarchy_graph algebra_ops]`, the lawful class `algebra_lawful`.
- Specifications: `Vector.tensorMap`, `Vector.tensorZip` in `Data/Vector/TensorAlgebra/Core.lean`, with
  `getElem_tensorMap`, `getElem_tensorZip` and their `_eval` forms in `Lemmas.lean`.
- The four methods, each with `(f) (k : KernelExpr K nvar nparam) (params : Fin nparam → K) (hk : IsKernel₁/₂ k params f)`:
  - `tensorMap f k params hk xs xmap hxmap : Tensor K (Fin n)`, `xmap : Layout shape h(n)` injective;
  - `tensorZip f k params hk xs xmap hxmap ys ymap : Tensor K (Fin n)`, `ymap : Layout shape h(m)`;
  - `tensorMapMax f k params hk xs xmap : K`, `xmap : Layout h(m + 1) h(n)`;
  - `tensorMapSum f k params hk xs xmap : K`, `xmap : Layout shape h(n)`.
- Zip writes into the first operand (`xs`, through the injective `xmap`), as `Buffer.zipWithInPlace`; the entries
  outside `xmap` are unchanged.
- Max is on a rank-1 layout of `m + 1` entries (nonempty without a hypothesis, ordered for the fold); law
  `tensorMapMax_eq_foldl`: `Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
  (f (xs.atLayout xmap (FinHTuple.ofFin 0)))`, as `Tensor.maxEntry`.
- Sum law `tensorMapSum_eq_vector_tensorSum`: `Vector.tensorSum (xs.toVector.map f) xmap`, no new float law.
- The laws mention `f` only, never `eval`; a device instance is not lawful (its `exp`/`sin` differ from the host's).
- Two instances. The generic `instTensorKernelOpsOfArrayType` (`Data/ArrayType/TensorKernel.lean`, `priority := low`)
  runs the strided walk loops of `Data/ArrayType/StridedTensorKernel.lean`; `instLawfulTensorKernelOpsOfArrayType`
  holds on every storage, floats included (the loops compute `f` in the order of the specification). The `Buffer`
  instance `instTensorKernelOpsBuffer` (`Data/Buffer/TensorKernel.lean`, default priority, not in the `Data/Buffer.lean`
  umbrella: import cycle with the scalar `HasFlatRepr` modules) has the same logical definitions (`Buffer.tensorMap`
  `:= ArrayType.tensorMap`, by `rfl`) and differs at run time only: when `layoutCount r shape == n.toUSize`,
  `layoutContiguous r shape xmap.stride` and `xmap.offsetUSize == 0` (zip: both layouts, `m = n`), map is
  `Buffer.mapInPlace f xs.data` and zip `Buffer.zipWithInPlace f xs.data ys.data`, which update an exclusive input in
  place and write a shared one into fresh uninitialised memory instead of copying it first; every other layout runs the
  generic walk loops. `tensorMapMax`/`tensorMapSum` are the generic ones (reductions write nothing).
  `instLawfulTensorKernelOpsBuffer` reuses the generic proofs.
- `RealModelOps` extends `TensorKernelOps Rs R` (after `TensorRingOps`), `LawfulRealModelOps` extends
  `LawfulTensorKernelOps Rs R`. The `Float64`/`Float32`/`ℝ` instances write no kernel field: the import of
  `Data/Buffer/TensorKernel` (resp. `Data/ArrayType/TensorKernel`) is enough. Coherence of the `low` priority
  (`Tests/TensorKernelCoherence.lean`): `RealModelOps.toTensorKernelOps` is `instTensorKernelOpsBuffer` at
  `Buffer Float64`/`Buffer Float32` and `instTensorKernelOpsOfArrayType` at `Array ℝ`, all by `rfl`; the lawful
  classes resolve by `inferInstance`. No other test regressed.
- IR check (`Tests/TensorKernelIR.lean`, `NumLean/Meta/CodegenCheck.lean`): `x.map fun v => 2 * ROps.sin v + ROps.exp v`
  at `Float64^[1024]`, owned and borrowed argument, passed with no change to the kernel modules. The family has no
  `KernelExpr`, no `app`/`pap`, no float box/unbox; `f` is specialized into three loops (`mapStrided` fallback,
  `Buffer.mapUIdx.loop` in place, `Buffer.ofUFn.loop` for a shared input), each calling `Float.sin`/`Float.exp`
  directly. The dispatch (`layoutCount`, `layoutContiguous`, offset) is a few `USize` comparisons on the closed
  `Layout.id` object, once per call. Allowed by `assertHotPath`: `Nat.shiftRight` and `Nat.mul` only, one each per call in
  the function body (byte size to element count and back, sizing the fresh buffer of the shared case), never in a loop
  (the test counts them). `Tensor.mapSum` of `fun v => ROps.exp (v - m)` needs no allowance. The borrowed variant uses
  the swapped lambda `exp v + 2 * sin v`: the family of a declaration is found by name, and the compiler shares a
  specialization between functions with the same lambda, so an identical lambda would put the loops in the other family.
- User API in `NumLean/Data/Tensor/Map.lean` (imports `Interfaces.TensorKernel`, `Interfaces.Kernel` (public),
  `Data.Tensor.Basic`, `Data.Tensor.Reshape`, not `MaxEntry`; in `NumLean.lean`). `Tensor.map f x`, `Tensor.zipWith f x y`
  and `Tensor.mapSum f x` on `Tensor K I` with `I` finite use `x.reindex (J := Fin nI) rfl`, the class method at
  `Layout.id h(nI)` and `reindex` back; `Tensor.mapMax f x` is on `Fin (n + 1)` only (class method at `Layout.id h(n + 1)`;
  no nonempty-`I` form yet). The kernel `k`, `params` and `hk` are default arguments filled by `compile_kernel`; callers
  import `NumLean.Interfaces.Kernel` or `NumLean`. No `Tensor.map` existed before. `zipWith` writes into `x`'s storage
  (see the zip item above). `mapMax` is NaN-propagating like `ROps.max` and folds in the order of `Tensor.maxEntry`.
- Laws of the user API, all under `[LawfulTensorKernelOps Ks K]`: `@[simp] getElem_map : (x.map f hk)[i] = f x[i]`,
  `@[simp] getElem_zipWith : (x.zipWith f y hk)[i] = f x[i] y[i]`, `map_eq_ofFn`, `zipWith_eq_ofFn`,
  `mapMax_eq_foldl`, `mapSum_eq_foldl` (over `fromFin` indices) and `mapSum_eq_foldl_fin` (`Fin n`), all in `x[i]` form.
  Class-level helpers in namespace `TensorKernelOps`: `get_tensorMap`, `get_tensorZip` (`@[simp]`), `get_tensorMap_id`,
  `get_tensorZip_id` (`@[simp mid+1]`). New project lemmas: `Tensor.atLayout_id_ofFin` (`Data/Tensor/Basic.lean`),
  `Vector.tensorSum_id_eq_foldl` (`Data/Vector/TensorAlgebra/Foldl.lean`; use `Fold.fold_nat_eq_fin_foldl.{0, 0}` with
  explicit universes).
- Tests: `Tests/TensorMap.lean` (elaboration with the kernel inferred at `Float64`, `Float32`, `ℝ`, matrix type, one
  captured parameter; simp/law examples; bit-equality `#guard`s), `Tests/TensorKernel.lean` (n = 100, special values
  `0, -0, ±inf, NaN`, all four operations, shared input unchanged, 2-D case), `Tests/TensorKernelLayouts.lean` (generic
  instance against an offset-list reference), `Tests/TensorKernelBuffer.lean` (fast path and fallbacks),
  `Tests/TensorKernelCoherence.lean`, `Tests/TensorMapImport.lean` (importing only `Data.Tensor.Map` plus the `Float64`/`ℝ`
  `RealModel` modules suffices), `Tests/TensorKernelIR.lean`. All imported by `Tests.lean`.
- `NumLean/Interfaces/README.md` records the trust assumption: the `implemented_by` bodies of the kernel loops (two new
  `lcProof` files, seventeen in total) are the trusted refinement of the lawful instances, which hold for compiled code
  only if the loops compute `f` entry by entry and reduce in the order of the specifications; `LawfulTensorKernelOps` is
  the one lawful class that holds on every storage, floats included. Phase 3 must keep that section true if it touches the
  loops.

## Phase 3: `maxEntry`, `logSumExp`, `softmax` on the new API, numbers, docs [done]

- [x] Rewrite `Tensor.maxEntry`, `sumExpSub`, `logSumExp`, `softmax` on `mapMax`/`mapSum`/`map` (`mapMax` is on `Fin (n + 1)`;
  `Data/Tensor/Map.lean` does not import `MaxEntry`, so `maxEntry` may import `Map`, not the reverse); their existing
  theorems keep their statements (proofs adapt via the Phase 2 laws). `softmax` computes `exp` once per element
  if a two-pass form is possible without changing its value; otherwise record why not.
- [x] Benchmark (`Benchmarks/`), idle machine, gated as `scripts/c_baseline.sh` does: host `Tensor.map` of the Phase 1
  example vs a hand-written `Buffer.mapInPlace` loop, budget ≤ 1.1×; `logSumExp`/`softmax` at n = 10³, 10⁶, budget
  ≤ 1.05× of the current master versions (should be faster). Numbers recorded in this note, flagged if ungated.
- [x] Docs: a short section in the manual/README_AI on writing element-wise code (`map`, not `ofFn fun i => f x[i]`),
  what `compile_kernel` accepts, and the error on unsupported terms. Downstream notes for NumLeanOpenCL (the
  device instance prints `toCExpr` and caches per tree, where "per tree" means keyed on the printed `toCExpr` string, not on a
  `KernelExpr` value (no `BEq`/`Hashable`, see Phase 1); leaves mean the device's `exp`/`sin`, which are not
  correctly rounded, so its lawful instance is out of scope there), LeanAD (G15, G29), Sympert (S4, real case).

**Exit criterion:** builds, tests green, budgets met or the miss explained and accepted by the owner; docs and
downstream notes written.

**Settled in Phase 3 (record):**
- `compile_kernel` under binders (s1). Cause: a default-argument tactic runs at the end of the declaration's
  elaboration, after `fun`, `do`-loop, `have` and `let` binders of the body have been closed by
  `mkLambdaFVars`/`mkLetFVars`. Closing a binder `c` replaces the natural metavariables `?k`, `?params`, `?nparam` of
  the `Tensor.map` application (whose context had `c`) by applied ones `?k' c` (`MetavarContext.elimMVarDeps`), while
  the tactic's goal keeps its context with `c`. The rules then failed on `?k' c =?= KernelExpr.var ?i`: `?i` is created
  in the goal's context, which has `c`, so it cannot appear in the assignment of `?k'`. Fix: `compile_kernel` is now an
  elaborator (`NumLean.evalCompileKernel`, `Interfaces/Kernel/Compile.lean`), no longer a macro: on a goal
  `IsKernel`/`IsKernel₁`/`IsKernel₂` it replaces each of `nparam`, `k`, `params` that is a metavariable or an applied
  one by a fresh metavariable of the goal's local context, runs `apply_rulesets (maxDepth := 1000) (assumption := false)
  [compile_kernel]` on that goal, then unifies the original ones with the closed results (`?k' c =?= div (var 0)
  (param 0)` is a pattern). The rules, priorities and error messages are unchanged; given trees and given parameters
  are kept as they are.
- `let`-bound captures (s1). Cause: same; with `let s := t + t`, `?params'` is created outside the `let` (natural
  metavariables are not applied to let variables, `MetavarContext.mkMVarApp`), so assigning it `![s]` substituted the
  value (`![t + t]`), while the body still said `s`; `compileParam` did not find `s`, `compile_add` unfolded it and `t`
  was unsupported. With the fresh metavariables the search sees `![s]`: `s` is one parameter, tree
  `div (var 0) (param 0)`. **Form of the parameter in the elaborated term:** a `have`-bound or `fun`-bound scalar stays
  the variable (`![s]`, `![c]`); a `let`-bound one becomes its value (`![t + t]`, `![x.maxEntry]`). Keeping `![s]` for
  `let` is impossible without an API change: `params` is an implicit argument (natural metavariable) of the
  application, which lives outside the `let` by the time any tactic runs (`elabLetDeclAux` does not synthesize the
  body's pending tactic blocks before `mkLetFVars`). Host instances ignore `params` (the compiler drops it); a device
  instance would evaluate the value again, so code meant for a device should bind captured reductions with `have`
  (`softmax`: `have m := x.mapMax …`).
- The proof's type (s1). `apply_rulesets` telescopes the goal and assigned the proof of the unfolded type
  `∀ vars, k.eval vars params = …`; after `unfold d`, `rw [Tensor.mapMax_eq_foldl]` failed (not type correct at
  reducible transparency). `apply_rulesets` (`Tactic/ApplyRuleSets/Elab.lean`) and `compile_kernel` now assign the goal
  with `mkExpectedTypeHint proof goalType`, so the proof has type `IsKernel₁ k params f`.
- Tests: `Tests/TensorMap.lean` (a `fun` body, a `do` loop, `have` bodies, an applied `fun`, `let`-bound `t + t` and
  `x.maxEntry` with `nparam := 1`, the generic `softmax` shape, all bit-equal at `Float64` to `Tensor.ofFn` formulas;
  `rw`/`simp only` with the laws after `unfold`), `Tests/KernelExpr.lean` (`lamTree`, `letTree`, `haveTree`: C string
  `(v0 / p0)`, the `fun` form `![c]` and the `let` form `![t + t]` pinned by `rfl`; a direct `IsKernel₁` goal under a
  binder; `#print` pins of the dependencies).
- `maxEntry` on `mapMax` (s2). `Tensor.maxEntry x := x.mapMax fun v => v` now needs `[TensorKernelOps Rs R]`, and its
  three theorems (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`) and the new
  `maxEntry_eq_foldl` need `[TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R]`; the propositions are unchanged.
  Consequently `logSumExp`/`softmax` take `[TensorKernelOps Rs R]` and the max-shifted bound theorems of
  `Algorithms/LogSumExp.lean` also `[LawfulTensorKernelOps Rs R]`; `sumExp`, `logSumExpNaive`, `softmaxNaive` and
  their theorems keep their signatures (`sumExpSub` gets `[TensorKernelOps Rs R]` in s3). `Tests/TensorKernel.lean` compares `mapMax` with the explicit
  `Fin.foldl` of the mapped tensor (no longer with `maxEntry`); `Tests/LogSumExp.lean` pins `maxEntry` bit-equal to the
  `Fin.foldl` formula at `Float64` and `Float32`.
- `sumExpSub` and `softmax` on the new API (s3). `sumExpSub x m := x.mapSum fun v => exp (v - m)` (needs
  `[TensorKernelOps Rs R]`; the theorems about it keep their statements); `softmax` is
  `have m := x.maxEntry; have e := x.map fun v => exp (v - m); have s := e.mapSum fun v => v; e.map fun v => v / s`
  (`have`, not `let`, so that the captured `m`, `s` stay kernel parameters, see the `let` note above). The exp-once
  form was possible with an unchanged value: `e[i] = exp (x[i] - m)` is the same float as the old per-entry
  `exp (x[i] - m)` (`getElem_map`), and `e.mapSum id` folds the terms `0 + e[0] + …` in the order and from the start of
  `sumExpSub x m` (`mapSum_eq_foldl_fin`), so `s` is the same float, and `e[i] / s` is the old quotient. Proved as
  `sumExpSub_eq_foldl` and `getElem_softmax`; the theorems of `LogSumExp.lean` keep their statements and adapt by
  rewriting with them (`omit [LawfulTensorKernelOps Rs R]` dropped where a proof now needs it). `sumExp`,
  `logSumExpNaive` and `softmaxNaive` are not in the phase's list and stay loops/`ofFn` as they were. `logSumExp` keeps
  its body. `Tests/LogSumExp.lean` pins `logSumExp` and all entries of `softmax` bit-equal (`NaN` by `isNaN`) to the old
  inline formulas at `Float64` and `Float32`, on a finite input and on ones with `0, -0, ±∞, NaN` (`max = -∞` too).
- Docs (s6). The manual is SciLeanDocs, another repository, and there is no README_AI here, so the in-repo manual is
  `NumLean/Interfaces/README.md`: the section `## Element-wise code: `Tensor.map``, linked from the 'Element-wise kernels'
  bullet of the run-time fast paths and from the `logSumExp`/`softmax` bullet. Its quoted `compile_kernel` error is the
  `#guard_msgs` pin of `Tests/KernelExpr.lean` (the `if` case); the point-free forms are pinned in `Tests/TensorMap.lean`. The
  trust section ('`unsafe` views and trusted run-time code') stays true: Phase 3 changes no loop.
- Benchmark (s4, s5). `Benchmarks/KernelMapBenchmark.lean` (`lean_exe kernelMapBenchmark`, `--lines new|ref`), budget
  file `Benchmarks/CBaseline/kernel_map.budget` (`map_owned` 1.1, `map_shared` 1.1, `logsumexp` 1.05, `softmax` 1.05),
  run by `scripts/c_baseline.sh --bench kernel_map`. Inputs are built per call by a noinline builder with a run-time
  salt outside the timed region; the `guard` checksums go to stderr. Numbers below.

**Phase 3 numbers** (`perf/kernels/kernel_map.jsonl`, last record). Run of 2026-11-11 23:23 UTC (`scripts/c_baseline.sh --bench kernel_map`,
`kernelMapBenchmark --lines new` against `--lines ref`, 8 rounds, pinned to cpu 11), commit `c9023b47a046`, `dirty` false,
**`gated: true`** (`rounds_gated` 8 of 8, `load_max` 2.81), so the numbers are not flagged ungated. ns per entry,
median over the rounds; ratio is the median of the per-round ratios new/ref. All budgets are met.

| kernel | n | new ns | ref ns | ratio | budget | ok |
|---|---|---|---|---|---|---|
| `map_owned` | 1000 | 10.018 | 10.014 | 1.014 | 1.1 | yes |
| `map_shared` | 1000 | 10.045 | 10.458 | 0.970 | 1.1 | yes |
| `logsumexp` | 1000 | 5.297 | 6.319 | 0.838 | 1.05 | yes |
| `softmax` | 1000 | 7.100 | 9.938 | 0.707 | 1.05 | yes |
| `map_owned` | 10⁶ | 10.713 | 10.827 | 0.991 | 1.1 | yes |
| `map_shared` | 10⁶ | 11.105 | 11.301 | 0.978 | 1.1 | yes |
| `logsumexp` | 10⁶ | 5.669 | 6.277 | 0.905 | 1.05 | yes |
| `softmax` | 10⁶ | 7.365 | 10.151 | 0.727 | 1.05 | yes |

`ref` is a hand-written `Buffer.mapInPlace` (`map_owned`), `Buffer.map` (`map_shared`) and the verbatim `94ed94b` master
definitions (`logsumexp`, `softmax`; `Master` in `Benchmarks/KernelMapBenchmark.lean`). The guards (checksums of every entry
of the result) are equal between the sides. `logSumExp` is faster than master, probably because the host `mapSum`/`mapMax` loops are
the strided `USize` loops of Phase 2 and not `Fin.foldl` with an index computation per entry; `softmax` is faster because
`exp` is computed once per entry (in the first map, the sum only adds) against twice in master (`sumExpSub` and the `ofFn`).

## Downstream notes

- **NumLeanOpenCL (O9).** The device instance prints `KernelExpr.toCExpr` with its own `KernelCNames` and caches
  compiled kernels keyed on the printed string, never on a `KernelExpr` value (no `BEq`/`Hashable`: `Float` `==`
  identifies `-0` and `0`, and `NaN` is unequal to itself). Its leaves mean the device's `exp`/`sin`, which are not
  correctly rounded, so a `LawfulTensorKernelOps` instance for it is out of scope there. `softmax` is now one max, two
  maps and one sum (4 launches, instead of 6999 at n = 1000). The parameters (`![m, s]`) are kernel arguments; bind captured
  reductions with `have`, not `let` (see 'Settled in Phase 3').
- **LeanAD.** G15: `Tensor.exp` is `x.map ROps.exp`. G29: `softmax` computed `exp` twice per entry; it computes it once
  now. Fusion across separate calls stays out of scope.
- **Sympert S4, real case.** `x.mapMax ROps.abs` with `mapMax_eq_foldl` gives the max-abs on `Fin (n + 1)`; the complex
  and the nonempty-`I` forms come later.
- **For the NumLean chapter of the SciLeanDocs manual** (paste): *Element-wise code. Write `x.map f`, `x.zipWith f y`,
  `x.mapMax f` (on `Fin (n + 1)`) and `x.mapSum f` instead of `Tensor.ofFn fun i => f x[i]`: the function runs as one loop
  over the storage (one kernel on a device storage), and the result reuses the storage of `x` when `x` is not shared. The
  kernel is found by the tactic `compile_kernel` from the body of `f`: input variables, numeric literals, captured scalars
  (they become parameters), `+ - * /`, unary `-`, and `ROps.abs/sqrt/exp/log/sin/cos/min/max`, matched structurally, with
  no reassociation; any other term is an error that names the unsupported subterm. The laws (`getElem_map`, `map_eq_ofFn`,
  `mapMax_eq_foldl`, `mapSum_eq_foldl`) mention `f` only. See the section 'Element-wise code: `Tensor.map`' of
  `NumLean/Interfaces/README.md`.*

## Out of scope

Element index and array reads (gathers, stencils), `ifLt`, casts, complex scalars, fusion across separate calls,
the OpenCL instance itself (NumLeanOpenCL plan after this one), GEMM gaps S1–S5 and the gather gap S7.
