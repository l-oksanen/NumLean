# Primitives with preconditions and proof-carrying launches: `floorIn` (bare float → int in kernels)

Plan, 2026-11-26, branch `plan/prim-preconditions` from `kernel-port` a27c8924. Motivation: SciLeanAMR
`NUMLEAN_GAPS.md` item 20 (no real → int conversion), with items 21 (caller-supplied in-bounds proofs), 23, 28,
32 for context. Line numbers refer to a27c8924.

## Goal

A kernel computes the cell of a point in block coordinates, `cell = ⌊ξ⌋`, `frac = ξ − cell`, `ξ ∈ [0, B)`, with
**one bare conversion** in the generated code (`(int)x`: `cvttsd2si`/`vcvttpd2dq` on the host,
`convert_int_rtz` semantics of a C cast in OpenCL), no clamp and no bisection. The integer range of `cell`
(needed by `Kernel.bound` for machine integers and by `Kernel.boundsWhen` for unchecked loads) comes from a
**precondition of the primitive**, and the precondition is discharged by **a proof the caller gives at the
launch**, expressed over the inputs ("every point of `xs` is binned to a block that contains it").

Performance first: the C text must be the conversion and nothing else; correctness rests on the proof.

### Rejected alternatives

* **Clamped LibOp `floorIntClamp lo hi`** (the wish in gap 20): sound for every input, but costs a `min`/`max`
  per axis (four ops per point at `d = 2`, NaN handling on top) for a fact the caller has proved, and it hides
  bugs: a point outside its block snaps to the boundary cell and gives a wrong stencil instead of a failed proof.
* **Bisection floor from existing ops** (`select` on `ξ ≥ 8`, `≥ 4`, …): `log2 B` compare/selects per axis
  (4 at `B = 16`), still needs `toReal` and a subtraction for `frac`; slower than one conversion and ugly.
* **Host cell-index pass + `int` buffer** (today's workaround): 150–520 ns/point, 5–10× the G2P kernel
  (`SciLeanAMR/ai/notes/m0_spike_g2p.md`), `d + 1` extra `Int32` of traffic per point, a range pass
  (`AnyBuf.ofInt32Ranged`), and the kernel must recompute `ξ` with *exactly* the host's float expression by
  convention. Does not cover the semi-Lagrangian backtrace (E2), whose points are made inside the kernel.
* **A run-time check of the precondition per launch**: one pass over the inputs, which is what we avoid. It stays
  available as a `Decidable` helper for tests.

## Design

### 1. `Prim` gains a precondition (`IR/Basic.lean:403`)

```lean
/-- The type of a precondition of a call: a predicate on the argument values, in every model. -/
abbrev PrimPre (args : List Ty) : Type 1 :=
  {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → Env R args → Prop

structure Prim (args : List Ty) (ret : Ty) : Type 2 where
  name : String
  spec : …                                            -- unchanged: total, defined for every argument
  /-- The precondition of a call; `none` (the default) is `True`. An `Option`, so that "the kernel calls a
  primitive with a precondition" is decided syntactically (`Kernel.hasPre`). -/
  pre? : Option (PrimPre args) := none
  range : … := fun _ => none                          -- unchanged
  /-- The range rule is sound **under the precondition**. -/
  range_sound : ∀ {R} [ROps R] {Rt} [SmallTensorOps R Rt] (v : (i : Fin args.length) → (args.get i).denote R)
    (rs : (i : Fin args.length) → Option Range.Itv),
    (∀ i, Range.InR (args.get i) (rs i) (v i)) → Prim.PreOf pre? (Env.ofFn args v) →
      Range.InR ret (range rs) (spec (Env.ofFn args v)) := by intros; exact Range.Lemmas.InR.none _ _
  lib : Option (LibOp args ret) := none
  lib_spec : … := by …                                -- unchanged
  /-- The precondition implies the library operation's (`LibOp.Pre`), under which its text is trusted. -/
  lib_pre : ∀ op, lib = some op → ∀ {R} [ROps R] {Rt} [SmallTensorOps R Rt] (xs : Env R args),
      Prim.PreOf pre? xs → op.Pre xs := by intro op h; cases h <;> intros <;> trivial

def Prim.PreOf (p : Option (PrimPre args)) (xs : Env R args) : Prop := match p with | none => True | some q => q xs
def Prim.Pre (f : Prim args ret) (xs : Env R args) : Prop := Prim.PreOf f.pre? xs
```

**The semantics stays total** (`IR/Eval.lean:247`, `Machine/Int.lean:123` unchanged): a call whose precondition
fails still has the value `f.spec xs` in the reference, the interpreter and every proof about kernels. Only the
*compiled* code is promised to agree, and only under the precondition. Nothing about `Expr.eval` changes, so
`WP`/`vcgen`, `OfFn`, the `Lib/` proofs are untouched.

`LibOp` (closed, `IR/Basic.lean:297`) gains `LibOp.Pre : LibOp args ret → Env R args → Prop`, `True` for every
existing operation. It is the condition under which the **trusted text** computes `LibOp.spec`; `Prim.lib_pre`
makes it impossible to build a `Prim` with `lib := some .truncI32` and a weaker precondition (no text a user
writes reaches compiled code today, `IR/Basic.lean:176-185`; after this change no *unjustified call* of a
library text does either).

### 2. The launch obligation: `Kernel.CallsPre`

New file `Machine/CallsPre.lean` (next to `GuardedLoads.lean`, same shape):

```lean
/-- Every call that the evaluation of `e` performs satisfies its precondition. Every call of the tree counts,
both sides of a `select`, `&&`, `||` (eager, as `Expr.Loads`). -/
def Expr.CallsPre (c : Ctx R S) (ρ : Env R Γ) : {τ : Ty} → Expr S Γ τ → Prop
  | _, .call f xs => (∀ j, (xs j).CallsPre c ρ) ∧ f.Pre (Env.ofFn _ fun i => (xs i).eval c ρ)
  | …                                                 -- structural, as `Expr.GLoads false`
/-- Along the run: the taken branch of an `if`, every iteration of a loop (as `Stmt.GLoads`). -/
def Stmt.CallsPre (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → Prop
def Prog.CallsPre (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g : Nat) … : Prop                                -- every work item of every step of group `g`
/-- **The launch obligation of a kernel**: every call of every work item of every group of the launch satisfies
its precondition. -/
def Kernel.CallsPre (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat) : Prop :=
  ∀ g < axesSize gdims, k.body.CallsPre k.lsize gdims params bufs g () k.initState
```

Signature deliberately parallel to `Prog.GuardedLoadsInBounds` (`Machine/InBounds.lean:814`) and to the
`runAtIn` wished in gap 21. Syntactic side: `Expr/Stmt/Body/Prog.prePrims : List String` (as `userPrims`,
`IR/Basic.lean:609-640`), `Kernel.hasPre k := !k.body.prePrims.isEmpty`, and

```lean
theorem Kernel.Lemmas.callsPre_of_hasPre (k : Kernel) (h : k.hasPre = false) : k.CallsPre params bufs gdims
theorem ElemKernel.Lemmas.callsPre_toKernel (k : ElemKernel out)
    (h : ∀ i < n, k.body.CallsPre (ctx params bufs i) ()) : k.toKernel.CallsPre params bufs [n]
```

**Eager, not lazy** (decision 3): the bound analysis bounds both sides of a `select` and the machine semantics
evaluates both, so the soundness proofs need the precondition at every call of an evaluated expression. A call
the caller cannot justify for every input goes under a statement `if` (whose untaken branch does not count),
not a `select`. AMR's "point outside the grid" (`pb = -1`) is exactly that: `if pb ≥ 0 then …`.

### 3. The bounds analyses under preconditions

* `Kernel.bound`/`boundAt` (`Machine/Bound.lean:245` `callBound`, `:294`, `:341`): **no change in the
  analysis**. Soundness changes: `Bound.Lemmas.callBound_sound` (`Machine/Internal/BoundExpr.lean:103`) takes
  `f.Pre …` of the argument values, and the induction up to `Kernel.Lemmas.evalGroupW_eq_evalGroup`,
  `storesW_eq_stores`, `…_of_bound`, `…_of_boundIn`, `…_of_boundAt`, `…_of_widthAt`
  (`Machine/BoundLemmas.lean:56-130`) gains the hypothesis `(hp : k.CallsPre params bufs gdims)` (per group:
  `k.body.CallsPre … g …`). On the machine the argument values are the exact ones (induction hypothesis), so the
  precondition transfers from `eval` to `evalW`.
* `Kernel.boundsWhen` (`Machine/InBounds.lean:613`): today the result of an integer primitive has no bounds. New:
  a call whose rule gives a range without knowing the arguments, `f.range (fun _ => none) = some ⟨lo, hi⟩`, has
  the constant bounds `[lo, hi]` (`SV` with `lo := [.const lo]`, `hi := [.const hi]`). That is what puts
  `tile[base + cell * s + …]` on the unchecked path. Soundness (`Kernel.Lemmas.guardedLoadsInBounds_of_boundsWhen`,
  `storesInBounds_of_boundsWhen`, `Machine/InBoundsLemmas.lean`) gains `hp`. This also covers today's arg-free
  ranges (`izero`, `int(u)`), a small win independent of preconditions.

For a kernel without preconditioned calls the callers get `hp` from the plan (`Plan.pre = false`, §5) through
`callsPre_of_hasPre`, never by reducing a kernel term during elaboration.

### 4. The new library operations and the primitive `floorIn`

Two `LibOp`s (`IR/Basic.lean:297`), **one meaning**: the exact floor `ROps.floorInt` (`Scalar/ROps.lean:51`,
already in every model, `0` for NaN/±∞, `LawfulRoundingROps.floorInt_eq`, `Rounding/Scalar.lean:145`).

| op | `spec` | `Pre` (trusted text condition) | tag (both dialects) |
|---|---|---|---|
| `truncI32 : LibOp [.real] .int` | `ROps.floorInt x` | `IsFinite x ∧ 0 ≤ floorInt x ∧ floorInt x < 2^31` | `((I)(int)({0}))` |
| `floorI32 : LibOp [.real] .int` | `ROps.floorInt x` | `IsFinite x ∧ -2^31 ≤ floorInt x ∧ floorInt x < 2^31` | `((I)(int)({0}) - (I)(({0}) < (T)(int)({0})))` |

* **Why the text is right under `Pre`, at `Float32`/`Float64`** (the trust statement, added to the "Trusted base"
  paragraph of `Codegen/Lower.lean:74-80` next to `fma`/`tanh`): `x` is finite; `0 ≤ ⌊x⌋` gives `x ≥ 0` or
  `x = -0`, where truncation toward zero is the floor; `⌊x⌋ < 2^31` gives `x < 2^31`, so the C conversion
  `double/float → int` is defined (C11 6.3.1.4: UB only when the truncated value is not representable; in
  OpenCL C a cast is round-toward-zero, out-of-range implementation-defined). `floorI32`: `t = trunc x` is in
  `[-2^31, 2^31)`, `(T)t` is exact, and `x < t` iff `x` is negative and not an integer, where `⌊x⌋ = t − 1`.
  NaN, ±∞ and out-of-range values are UB/implementation-defined in C, which is why `Pre` excludes them and why
  the launch needs the proof.
* **`(int)` then widen, not `(I)` directly**: the host runs every launch with 64-bit integers
  (`Verdict.to64`, `Host/Compiled.lean:22-27`). `(int64_t)x` on doubles has no packed form below AVX-512DQ;
  `(int32_t)x` is `vcvttpd2dq`/`vcvttps2dq` (AVX), then a sign extension. The `Pre` bound `2^31` is what allows
  the 32-bit conversion at every width.
* The template mentions `{0}` up to three times (as `isNaN`, `IR/Basic.lean:371`); `Codegen.primC`
  (`Codegen/Lower.lean:238`) substitutes the argument expression; `Codegen/Share.lean` binds a non-atomic argument
  to a temporary first. Phase 2 checks the text of a call on a non-atomic argument.
* **No Lean trusted site** is added (`scripts/check_trusted.py` counts `unsafe`/`implemented_by`/`extern`/
  `lcProof`; a `LibOp` text is trusted through `Codegen/Lower.lean`'s list), so `scripts/trusted_allowlist.txt`
  is unchanged. The trust statement goes into the `Lower.lean` paragraph and the `LibOp.Pre` docstring.

The primitive (`Lib/Floor.lean`, new, pattern of `Lib/Prim.lean`):

```lean
/-- `floorIn lo hi x`: the floor `⌊x⌋` of a real whose floor the caller proves to be in `[lo, hi)`. The
compiled code is one truncating conversion (`lo ≥ 0`) or a conversion and a correction (`lo < 0`). Outside
`-2^31 ≤ lo`, `hi ≤ 2^31` no backend prints it (the kernel runs the semantics). -/
def Lib.floorIn (lo hi : Int) : Prim [.real] .int where
  name := "floorIn"
  spec xs := ROps.floorInt xs.1
  pre? := some fun xs => ROps.IsFinite xs.1 ∧ lo ≤ ROps.floorInt xs.1 ∧ ROps.floorInt xs.1 < hi
  range _ := some ⟨lo, hi - 1⟩                         -- a literal interval: usable by both analyses
  range_sound := …                                     -- from the precondition, `omega`
  lib := if -2^31 ≤ lo ∧ hi ≤ 2^31 then some (if 0 ≤ lo then .truncI32 else .floorI32) else none
  lib_pre := …                                         -- `omega` per branch
```

The user's request "`truncToInt` with `0 ≤ x < 2^k`" is `floorIn 0 (2^k)`: its meaning is the floor, and its text
is the truncation, because the two agree under the precondition. The precondition is stated in `ROps`
vocabulary (`IsFinite`, `floorInt`), so it means something at every model; the bridges to `toReal` are lemmas:

```lean
theorem Lib.Lemmas.floorIn_pre_of_mem [ToReal R] [LawfulRoundingROps R] {x : R} (hx : ROps.IsFinite x)
    (h0 : (lo : ℝ) ≤ toReal x) (h1 : toReal x < hi) : (Lib.floorIn lo hi).Pre (x, ())
theorem Lib.Lemmas.floorIn_pre_real {x : ℝ} : (Lib.floorIn lo hi).Pre (x, ()) ↔ (lo : ℝ) ≤ x ∧ x < hi
```

So the user proves facts about `toReal` of the float values the kernel computes (generic `R` with
`LawfulRoundingROps`, which covers `Float32`/`Float64`), or about exact reals at `ℝ`.

`frac = ξ − toReal(cell)` needs nothing new (`Expr.toReal`); it is exact on floats for `ξ ∈ [0, 2^31)` (Sterbenz
for `ξ ≥ 1`, `cell = 0` below), a lemma for the AMR weights (`Lib.Lemmas.sub_floorIn_exact`, phase 2, optional).

At the call site (`kernel%`): prims are looked up by name, including Lean terms in scope
(`Notation/Internal/Expand.lean:340-368`), so `let cellOf := Lib.floorIn 0 B` in Lean and `cellOf(ξ)` in the
body works today; phase 2 adds the sugar `floorIn[lo, hi](ξ)` with Lean terms in brackets (as `real[d]`).

### 5. Launches: who supplies `Kernel.CallsPre`

**The plan records it** (`Host/Test.lean:93`): `Plan.pre : Bool := k.hasPre`. `Plan.test` (`:274`) gains
`(proved : Bool := false)`: a kernel with `pre = true` launched without a proof gets `.semantics`, and
`Plan.whySemantics` (`:300`) names the reason ("the kernel calls primitives with preconditions (`floorIn`);
launch it with `runAtPre`/`runPre` and a proof of `Kernel.CallsPre`"). `Host.Lemmas.test_sound`
(`Host/TestLemmas.lean:74`) gains the conclusion `proved = false → k.CallsPre …` from `pre = false`.

**The trusted declaration takes the proof in its type** (decision 5): `Host.Compiled.store`
(`Host/Compiled.lean:335`) gains `(_hp : c.k.CallsPre params (Ins.views _ ins) gdims)` (erased), and its
assumption gains item (6): "every call of a primitive with a precondition satisfies it". `storeCall`, `runAt`,
`runInPlace`, `runBy` (`:358-405`) produce it from the verdict (`match h : … with`) by `test_sound`.

**New entries** (no-proof entries unchanged; existing call sites and `@[kernel_extern]` output unchanged):

```lean
-- Host/Compiled.lean, Host/Family.lean (Code.*), Family.*: the same test with `proved := true`
def Code.runAtPre (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o : Nat) {m : Nat} (init : Tensor R (Fin m)) (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    Tensor R (Fin m)
def Code.runPre (c : Code k R) … (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Tensor R (Fin m)
def Code.runInPlacePre …                              -- `runInPlace` + `hp`
-- gap 21: the caller's in-bounds proofs replace the test's `all_in` decision
def Code.runAtIn (c : Code k R) (params) (ins) (gdims) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims)
    (hl : ∀ g < axesSize gdims, k.body.GuardedLoadsInBounds k.lsize gdims params (Ins.views _ ins) g () k.initState)
    (hs : ∀ g < axesSize gdims, k.body.StoresInBounds k.ssize (Host.osizes o m) k.lsize gdims params
      (Ins.views _ ins) g () k.initState) : Tensor R (Fin m)
```

Each is logically `Kernel.evalTensorAt`/`Kernel.run` (lemmas `runAtPre_eq` etc. in `Host/FamilyLemmas.lean`).
For a pre-free kernel `runAtIn` takes `hp := Kernel.Lemmas.callsPre_of_hasPre k h` with `h` from
`@[kernel_extern]` (it emits `X.hasPre_eq : X.hasPre = false` by `decide` once, like `test0_eq`).

**Gap 21 fits the same mechanism** for its launch entry: `runAtIn` is "the caller supplies the proof the
analysis could not find", and items 21a–f are all cases where `Prog.GuardedLoadsInBounds` holds but
`boundsWhen` does not see it. The *analysis* improvements of gap 21 (monotone CSR pointers, facts across
assignments, negated `select` conditions) and gap 28 (`iset` ranges) stay separate items: they reduce how often a
proof is needed. Gap 23 (`Independent`) is already a caller proof. Gap 32 is orthogonal.

**Device** (`KernelOps`, `Run/Tensor.lean:407`): new methods `launchPre`, `launchNewPre` with `hp`, defaulting to
`launch`/`launchNew` (which, for a kernel with `hasPre`, must not run compiled code: the interpreter instance is
fine as is; NumLeanOpenCL's instance checks `k.hasPre` once per cached kernel and falls back to the semantics
with a message). NumLeanOpenCL then overrides `launchPre` to run its compiled text: a follow-up there, listed
under risks; NumLean's part is the methods, the defaults and the pinned OpenCL text.

### 6. From a proof about points to the launch obligation

Two routes, both ending in `hp : k.CallsPre …`:

* **The argument is a load** ("every value of the real buffer `xs` lies in `[0, B)`"): `Kernel.preLoads k :
  Option (List PreLoad)` (each preconditioned call's argument is `load b _` of a real input; `PreLoad` = buffer
  number and the predicate), and

  ```lean
  theorem Kernel.Lemmas.callsPre_of_preLoads (h : k.preLoads = some ls)
      (hb : ∀ l ∈ ls, ∀ j : Int, l.pre ((bufs.get l.b).read j)) : k.CallsPre params bufs gdims
  ```
  `@[kernel_extern]` emits `X.callsPre_of_loads` with `h` proved once and the conditions spelled out per buffer.
  A read outside the buffer is `0`, so the condition includes `pre 0` (true for `floorIn lo hi` with
  `lo ≤ 0 < hi`). For `xs : R^[m, d]` as `AnyBuf.ofTensor xs`, `(AnyBuf.ofTensor xs).view.read (i * d + a) =
  xs[i, a]` turns "`∀ i a, 0 ≤ toReal xs[i, a] < B`" into `hb` (one lemma, phase 3).
* **The argument is computed in the kernel** (AMR: `ξ = (x − org) · h0inv · 2^ℓ − blockOrigin` from loads
  of `xs`, the block tables and parameters): a per-kernel lemma, written once by the kernel's author, by
  `ElemKernel.Lemmas.callsPre_toKernel` and unfolding the body (`simp [Expr.CallsPre, Expr.eval]`) or `vcgen`:

  ```lean
  theorem g2pTile1.callsPre (h : ∀ p < n, ∀ a < d, 0 ≤ ⌊toReal (xiOf xs tabs p a)⌋ ∧ ⌊toReal (xiOf …)⌋ < B) :
      (g2pTile1 d).toKernel.CallsPre params bufs [n]
  ```
  where `xiOf` is the Lean function with the kernel's float expression. SciLeanAMR's binning then states its
  result as exactly this fact (the block of `p` is the one whose `ξ` lies in `[0, B)`, computed by `xiOf`): the
  spike's convention "recompute with exactly the host's float expression" becomes a theorem. Phase 4's bench
  kernel is the worked example and measures the proof effort.

## Soundness: what is proved and what is trusted

Proved (no new axiom, no new trusted Lean site):

* the bound analyses are sound under preconditions: `evalGroupW_eq_evalGroup*`, `storesW_eq_stores*` with `hp`;
  the in-bounds analysis with call ranges, with `hp`;
* every launch is logically the reference (`runAtPre_eq`, `runPre_eq`, `runAtIn_eq`, …; unchanged for the old
  entries), and `store` is reached only with a proof of `Kernel.CallsPre` (from the plan or from the caller);
* `Lib.floorIn`'s `range_sound`, `lib_pre`, `lib_spec`; the `toReal` bridges.

Trusted, as for `fma`/`tanh`: the text of `truncI32` and `floorI32` computes `ROps.floorInt x` at `Float32`/
`Float64` whenever `LibOp.Pre` holds; `Host.Compiled.store`'s assumption with item (6). The C compiler under
the existing flags (`-ffp-contract=off`, `Dialect.hostGuards`); the conversion is unaffected by rounding mode
(truncation is not the current rounding mode) and by FTZ (a subnormal truncates to `0` either way).

## Phases

The rule for this plan's numeric code: kernels, no flat loops; every benchmark has a budget, and the
re-baseline rule of NumLean plans applies to all of them from the start (rerun once; compare with the previous
phase head and the IR; not caused by the phase → limit = measured ratio rounded up to one decimal, listed under
"Budgets re-baselined"; caused by the phase → ordinary fix step). No decision stops for budgets.

**Phase 1 — IR and obligation.** `PrimPre`, `Prim.pre?`, `range_sound` under `pre`, `lib_pre`, `LibOp.Pre`
(`True` everywhere); the 8 explicit `range_sound` proofs (`Lib/UInt.lean:90,99`, `Lib/IVec.lean` ×5,
`IR/Basic.lean:514` `izero`) gain one `intro`. `Machine/CallsPre.lean`: `Expr/Stmt/Prog/Kernel.CallsPre`,
`prePrims`, `hasPre`, `callsPre_of_hasPre`, `ElemKernel.Lemmas.callsPre_toKernel`. Thread `hp` through
`Machine/Internal/Bound*.lean`, `InBounds*` and their callers (`Host/TestLemmas.lean`).
*Exit*: `lake build`, `lake test` green; pinned texts (`Tests/Kernel/Codegen/Text.lean`) byte-identical; a test
that `(Plan.of k).pre = false` for every compiled kernel of the library (`Kernel/Host/Lib/`); no new
`sorry`/axiom (`Tests/Kernel/Host/Axioms.lean`); `scripts/check_trusted.py` passes unchanged.

*Findings (Phase 1, 2026-11-26).* Done as planned (`PrimPre`, `Prim.pre?`, `Prim.PreOf`/`Pre`, `range_sound`
under the precondition, `LibOp.Pre := True`, `Prim.lib_pre` with its default proof, the 8 + 2 test `range_sound`
proofs with one more `intro`; `Machine/CallsPre.lean` with `Expr/Stmt/Body/Prog/Kernel.CallsPre`, `prePrims`,
`Kernel.hasPre`; `Machine/CallsPreLemmas.lean`, inductions in `Machine/Internal/CallsPre.lean`). What changed
against the text above, and what phase 2 must know:

* **`Plan.pre` and its refusal moved up from phase 3.** `Host.Plan` has the field `pre := k.hasPre`, and
  `Plan.test` gives `.semantics` when it is set (first test, before the grid); `Plan.whySemantics` names the
  primitives ("the kernel calls primitives with preconditions (…), whose calls the test of a launch does not
  check"). Without it a kernel with a preconditioned call and `lib := some op` would get a width from a range
  that holds only under the precondition and run the C unproved: the commit would be unsound. `Host.Lemmas.test_sound`
  (and `Compiled.Lemmas.test_sound`, `test_sound'`) gain the first conjunct `k.CallsPre params (Ins.views _ ins)
  gdims`, by `callsPre_of_hasPre`; `Host.Compiled.store`'s assumption gains item (6) in prose. Phase 3 adds
  `(proved : Bool := false)` to `Plan.test` (the conjunct becomes `proved = false → …`) and `_hp` to `store`. The
  straight-line test (`Host/TestText.lean`) is unchanged: the literal has `pre := false`, so `test0_eq` still holds
  by reflexivity; the pinned texts and the IR of `test64` do not move.
* **Names.** The new hypothesis is `hpre`, not `hp` (`hp : k.bound = some p` already exists in these theorems).
  Kernel-level theorems take `hpre : k.CallsPre params bufs gdims`; `evalGroupW_eq_evalGroup_of_boundIn`, which has
  no group bound `hg`, takes the per-group form `k.body.CallsPre k.lsize gdims params bufs g () k.initState`.
  `Prim.hasPre` (`pre?.isSome`) and `Subst.PosCallsPre` are new helpers.
* **`ElemKernel.Lemmas.callsPre_toKernel` is stated for any grid** `gdims` (the plan's `[n]` is the case
  `axesSize [n] = n`, by reduction), through `Body.Lemmas.callsPre_toStore` and the substitution lemmas
  (`Expr.Lemmas.callsPre_substWith`, `callsPre_rename`, `callsPre_subst`, `Stmt.Lemmas.callsPre_subst`).
* **Loop states.** `Stmt.CallsPre` of a loop quantifies over the locals after `j` iterations,
  `forLoop lo j (fun i ρ' => (body.eval c (i, ρ')).2) ρ` (no stores in the state, unlike `Stmt.GLoads`). The
  soundness proofs carry "the state is the one after `k` iterations" as one more conjunct of their loop invariants
  (`BoundStmt`, `BoundProg`); `InBoundsStmt` turns its pair state into it with `Stmt.Lemmas.writes_loop_fst`.
* **`if`.** `Bound.Lemmas.stmt_all` used the induction hypotheses of both branches of a statement `if` (also for
  `drift`); it now cases on the condition first and uses only the taken branch, as the obligation requires.
* **Threading size.** About 400 changed lines (+450/−360) in `Machine/Internal/Bound{Expr,Stmt,Prog}.lean`,
  `InBounds{Expr,Stmt,Prog}.lean` and the two public lemma files, all mechanical (one more hypothesis in each
  case, passed to the subterms; the folds over arguments take `∀ j, (xs j).CallsPre`), in line with the estimate.
  Nothing was found where an analysis evaluates a call that `CallsPre` does not count (vector loads, `gaxis`,
  loop bounds of the group are all covered by the eager definition).
* **For phase 2.** In the in-bounds walk the hypothesis is threaded but unused: the call case of
  `InBounds.Lemmas.expr_sound` has `hp : (∀ j, …) ∧ f.Pre …` in scope and returns no bounds; the argument-free
  ranges go there (`f.range_sound … (fun _ => none) (fun _ => InR.none …) hp.2`). `LibOp.Pre` is a plain `True`
  for now; when it becomes a `match`, the default `lib_pre` (`cases h <;> intros <;> trivial`) still closes for
  every literal `lib := some op` whose `Pre` reduces to `True`, but `Prim.ofLib` (unused, explicit `lib_pre`) has
  a variable `op` and needs a precondition argument or a restriction to operations whose `Pre` is `True`.

**Phase 2 — `floorIn`.** `LibOp.truncI32`, `floorI32` (spec, tag, `Pre`, trust paragraph in `Lower.lean`),
`Lib/Floor.lean` with `Lib.floorIn`, the `toReal` bridges, the optional `sub_floorIn_exact`; `kernel%` sugar
`floorIn[lo, hi](x)`; `Kernel.boundsWhen` uses argument-free call ranges.
*Exit*: text tests (host C and OpenCL) for `floorIn 0 16` and `floorIn (-1024) 1024` on an atomic and on a
non-atomic argument: exactly one conversion per call, no `rmin`/`rmax`/`imin`/`imax`/`?:` around it; a kernel
`out[gid] := tile[floorIn 0 B (xs[gid] * s)]` has `Kernel.bound ≠ none`, `boundsWhen true` without a condition
on `tile`'s size beyond `B ≤ size`, and its launch verdict (before `to64`) is `.i32In`.

*Findings (Phase 2, 2026-11-26).* Done: `LibOp.truncI32`/`floorI32` (spec `ROps.floorInt`, `LibOp.Pre` now a
`match`, the trust argument in its docstring and in `Codegen/Lower.lean`'s "Trusted base"), `Lib/Floor.lean`
(`Lib.floorIn`, its library operation `Lib.floorInOp lo hi`), `Lib/FloorLemmas.lean` (`floorIn_pre_iff`,
`floorIn_pre_of_mem`, `floorIn_pre_real`, `floorIn_spec_of_isFinite`), the sugar, the argument-free call ranges in
`Kernel.boundsWhen` (`InBounds.callSV`; the call case of `InBounds.Lemmas.expr_sound` uses `f.range_sound` with the
precondition from `CallsPre`). Tests: `Tests/Kernel/Codegen/Floor.lean`. Against the text above:

* **`floorI32`'s text is not a plain template.** The table's `((I)(int)({0}) - (I)(({0}) < (T)(int)({0})))` prints
  the conversion twice (and the argument three times): two conversions per call, against the exit criterion. Its
  tag is `#floor32`, a form of `Codegen.primC` like `#set:K`/`#setd`: `t - (I)(x < (T)t)` with `t = (I)(int)(x)`
  one `C.Expr.tmpl` node that occurs twice, which `C.share` computes once (`const I t1 = ((I)(int)(t0));`), as a
  non-atomic argument. `(T)t` is exact (at `float`, `t` is `x` itself when `|x| ≥ 2^23`). The temporary has the
  type `I` (64 bits on the host): phase 4 checks the vector code (risk "vectorisation").
* **Sugar.** `&"floorIn"` (a non-reserved keyword) is never tried at the start of a `kexpr` (the category's leading
  identifiers are only identifiers), and `behavior := both` breaks other quotations. The syntax is
  `atomic(ident noWs "[" term ", " term "]" noWs "(") kexpr ")"`, named `kexprFloorIn`, with the head checked to be
  `floorIn` (another name is an error); the `atomic` prefix keeps `x[i]`, `x[i, j]` on the index parser. The
  expansion names `NumLean.KernelLang.Lib.floorIn` by `mkCIdent` (the notation is built before `Lib/`).
* **`Prim.ofLib`** takes `hpre : ∀ xs, op.Pre xs` with the default proof `by intros; trivial` (closes for every
  operation whose `Pre` reduces to `True`).
* **Launch verdict.** `Plan.test` of a `floorIn` kernel is `.semantics` (phase 1's gate), so the exit check is
  `{ Plan.of k with pre := false }.test … = .i32In` for `tileK 16` (the test a proof-taking launch of phase 3 will
  run), next to `(Plan.of k).test … = .semantics`. `boundsWhen true` of `tileK 16` has the conditions
  `groups ≤ size xs`, `16 ≤ size tile`, `groups ≤ size out` and nothing else.
* **`@[kernel_extern]` on a kernel with a precondition** failed before this phase: `Host.testText`/`testTextP` (the
  straight-line test) had no branch for `p.pre`, so the `rfl` check against `Plan.test` failed. Both now emit
  `Verdict.semantics` when `p.pre`; `Tests/Kernel/Codegen/Floor.lean` compiles `tileK16`. Phase 3 adds the
  `proved` branch there too.
* **Sharing and guards.** `C.share` works per statement, so a call under a statement `if` or in a loop body is
  computed there (pinned: the OpenCL text of `guarded`, a call under `if` and one in a loop over `[0, n)`). Inside
  one statement a call that is not `partial` may be computed ahead of a `?:` side or a right operand of `&&`/`||`,
  which the eager obligation covers.
* **`sub_floorIn_exact` not done** (optional): `LawfulRoundingROps` has no law that the model's `Int` cast is exact
  for small integers (`toReal ((n : Int) : R) = n` for `|n| ≤ 2^p`); with it the lemma is Sterbenz
  (`IEEE/Exact.lean`). Left for phase 4 if the AMR weights need it.

**Phase 3 — launches.** `Plan.pre`, `Plan.test (proved)`, `whySemantics` message, `store` with `_hp`,
`Code/Compiled/Family.runAtPre`, `runPre`, `runInPlacePre`, `runAtIn` with their `_eq` lemmas; `KernelOps.
launchPre`/`launchNewPre` with defaults; `@[kernel_extern]` emits `X.hasPre_eq` and, when `preLoads` succeeds,
`X.callsPre_of_loads`; `Kernel.preLoads`, `callsPre_of_preLoads`, the `AnyBuf.ofTensor` read lemma.
*Exit* (`Tests/Kernel/Host/Floor.lean`): semantics = compiled **bit for bit** at `Float32` and `Float64` under
the precondition, inputs including `0`, `-0`, exact integers, `B − ulp`, subnormals, `2^31 − ulp` (`floorIn 0
(2^31)`), and for `floorI32` `−0.5`, `−1`, `−1 + ulp`, `−2^31`; a launch of a preconditioned kernel through
`runAt` stops with the new message (`SemanticsStop` pattern) and runs the interpreter under
`NUMLEAN_ALLOW_SEMANTICS=1`; `runAtIn` on one of gap 21's repros (`csrBad`) runs `i64In`.

*Findings (Phase 3, 2026-11-26).* Done: `Plan.test … (proved := false)` (first test `p.pre && !proved`),
`Plan.whySemantics` with the same flag and a message that names `runAtPre`, `runPre`, `runInPlacePre`, `runAtIn`;
`Host.Lemmas.test_sound` takes `proved` and concludes `proved = false → k.CallsPre …`; `Host.Compiled.store` (and
`storeImpl`) take `_hp : c.k.CallsPre params (Ins.views _ ins) gdims` in their type, introduced in the same commit
as `proved`; `storeCall` takes `hp`; `runAt`, `runInPlace`, `runBy` get it from the verdict
(`Compiled.Lemmas.callsPre_of_test`). New launches `Compiled/Code.runAtPre`, `runPre`, `runInPlacePre`,
`runAtIn`, `Family.runPre`, `runInPlacePre`, with `_eq` lemmas (`CompiledLemmas`, `FamilyLemmas`, plus
`Code.Lemmas.runPre_eq_run`); `Verdict.withIn`; `KernelOps.launchPre`/`launchNewPre`; `Kernel.preLoads`,
`PreLoad`, `Kernel.Lemmas.callsPre_of_preLoads`; `AnyBuf.Lemmas.read_ofTensor_pair`, `forall_read_ofTensor`;
`@[kernel_extern]` emits `B.hasPre_eq` and `B.callsPre_of_loads`. Tests: `Tests/Kernel/Host/Floor.lean`, case
`pre` of `SemanticsStop`. Against the text above:

* **`if h : v = .semantics`, not `match`.** A `match … | .semantics => … | v => …` gives the second branch no
  proof that `v` is not `semantics`, which `store`'s `_hp` needs; the launches compute `v := (test …).to64` and
  branch with `if h :` (a tag comparison; the IR checks of `Tests/Kernel/Host/IR.lean` still pass).
* **`Compiled.Lemmas.test_eq` moved into `Host/Compiled.lean`** (with `callsPre_of_test`): the launches need it
  before `CompiledLemmas.lean`; `Compiled.lean` imports `Host/TestLemmas.lean`. `test_eq`, `test_sound`,
  `test_sound'`, `test_plain` take `proved` explicitly (no default: a default would make `rw` miss).
* **`test0` and `testP<p>` take `proved` as their last argument** (`Bool`); `Host.testText`/`testTextP` print
  `if !proved then semantics else …` when `p.pre`, nothing otherwise (`false && !proved` reduces to `false`), so
  `test<p>_eq`/`testP<p>_eq` stay `rfl` for both branches. The launches on the operands (`launch<p>`) pass
  `false`.
* **Item (3) of `store`'s assumption is now the propositions** (`Prog.GuardedLoadsInBounds`,
  `Prog.StoresInBounds` of every group, outputs `osizes o ⌊m / wd⌋`), which `launchInBounds` implies; `runAtIn`
  takes them from its caller and runs `v.withIn`. Only `CallsPre` is in `store`'s type, as decided.
* **`KernelOps.launchPre`/`launchNewPre` return a subtype** `{o // o = k.evalAll …}` with the default
  `⟨launch …, launch_eq …⟩`: a separate law field cannot have a default proof (an auto-param tactic does not see
  the other fields by name), and an instance that overrides the method would otherwise have to restate the law.
  Erased at run time. NumLean's only instance is the interpreter (keeps the defaults). **Follow-up for
  NumLeanOpenCL**: its `launch`/`launchNew` must check `k.hasPre` once per cached kernel and run the semantics
  with a message; its `launchPre`/`launchNewPre` override runs the compiled text (`proved := true` analogue).
* **`Kernel.preLoads` is per call, on direct loads of the kernel's own real buffers** (`Expr.loadOf?`); a load of
  a shared array or a computed argument gives `none`. `B.callsPre_of_loads` is emitted only then; its statement is
  spelled out by reducing the entries (one hypothesis `hᵢ : ∀ j : Int, P ((Bufs.get b bufs).read j)` per distinct
  entry, pinned in the test). `tileK` (argument `xs[gid] * s`) has no such lemma: its obligation is a 3-line
  lemma by `ElemKernel.Lemmas.callsPre_toKernel` (`tileK_callsPre` in the test), a first data point for phase 4.
* **`hasPre_eq` by reflexivity on every compiled kernel** of the library: no measurable cost in the build.
* **`Machine/InBoundsDecidable.lean` (new, not planned)**: `Decidable` instances of `Expr/Stmt.GLoads`,
  `Prog.GLoadsInBounds`, `Prog.StoresInBounds`, `Ctx.InBuf`, by running the launch. Needed to give `runAtIn` its
  proofs for `csrBad` in a test; useful to gap-21 callers that check a launch once. No theorems.
* **`Family.runAtPre`/`runAtIn` not added**: `Family` has no `runAt` either (one output per member launch is
  `Code.runAt`); add with a caller.
* **Results** (`lake test`, group `KernelLang.Host.Floor.run`): compiled = semantics bit for bit at `Float32` and
  `Float64` for `floorIn[0, 16]`, `floorIn[0, 2^31]`, `floorIn[-2^31, 2^31]` on the listed inputs, verdicts with
  `proved`: `.i32In` for `floorIn[0, 16]`, `.i64In` for the two ranges up to `2^31` (as `Tests/Kernel/Host/Floor.lean`
  pins: the integer bound of these launches is not below `2^31`); `tileK 16` by `runPre`: `.i32In`; `csrBad`: `runAt` `.i64`, `runAtIn` `.i64In`, both the
  semantics; `SemanticsStop` case `pre`: stops with the new message, runs the semantics with the opt-in.

**Phase 4 — G2P micro-bench** (`Benchmarks/Kernel/Host/CellIndexBenchmark.lean`, `lake exe cellIndexBenchmark`,
one thread, `taskset`, best of 5, `Float64`, `d = 2, 3`, `B = 8, 16`, 2^20 points uniformly in one padded tile
grid, linear weights, `2^d` tile reads per point). Variants, same kernel body otherwise:
(a) `floorIn 0 B` on `ξ` computed in the kernel, launched with `runPre` and the worked-example proof (§6);
(b) clamped: `floorIn 0 B (rmax(0, rmin(ξ, B − ½)))` (provable for finite inputs; the cost of a clamp);
(c) today's path: a host cell-index pass into `Int32` (`AnyBuf.ofInt32Ranged`) + the kernel reading cells;
(d) the kernel of (c) alone (lower bound).
*Budgets*: (a) ≤ 1.15 × (d); (a) ≤ 0.25 × (c) total; (a) ≤ 1.02 × (b) (a clamp must not win; the gain is
reported, not gated: `min`/`max` may vanish in vector code). *Exit*: the numbers in this note, the C text of (a)
checked (one `(int)` per axis, no clamp), the worked-example `CallsPre` proof under 100 lines (else a follow-up
item for an analysis of computed arguments is filed in `ai/notes/open_gaps.md`).

*Findings (Phase 4, 2026-11-26).* `Benchmarks/Kernel/Host/CellIndexBenchmark.lean`, `lake build cellIndexBenchmark &&
taskset -c 4 .lake/build/bin/cellIndexBenchmark` (i7-1280P, one P-core, best of 5 loops of 3 launches, `Float64`,
2^20 points uniformly in `[0, B)^d`, the tile `(B + 1)^d`, `ξ = (x − org) · hinv`, `x` a `Float64^[n, d]`). The four
kernels are `g2pA d B` (a), `g2pB d B` (b), `g2pC d B` (c, d), the same body but the cell; every launch runs the C
without bounds tests (verdict `.i32In`, run as `.i64In`), and (a), (b), (c) agree bit for bit. ns per point
(second run; the first within 5 %):

| d | B | (a) `floorIn` | (b) clamped | (c) host pass + kernel | (c) pass alone | (d) kernel of (c) | a/d (≤ 1.15) | a/c (≤ 0.25) | a/b (≤ 1.02) |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 8 | 5.04 | 5.59 | 40.5 | 16.5 | 3.55 | **1.42** | 0.12 | 0.90 |
| 2 | 16 | 5.28 | 5.80 | 41.5 | 16.5 | 3.97 | **1.33** | 0.13 | 0.91 |
| 3 | 8 | 9.60 | 10.88 | 62.1 | 23.8 | 6.75 | **1.42** | 0.15 | 0.88 |
| 3 | 16 | 9.19 | 10.66 | 61.8 | 23.8 | 6.66 | **1.38** | 0.15 | 0.86 |

(c) is the cell pass (`cellPass`, a `Tensor.ofFn` into `Int32^[n, d]`) plus `AnyBuf.ofInt32Ranged` (its range pass,
the rest of the difference to (d), 20–30 ns per point) plus the launch. **(a) is 7–8 times faster than today's
path** and the clamp costs 10–15 % ((b) never wins).

* **The C text of (a)** (the copy without bounds tests, `Float64`, 64-bit `I`), per axis:
  `T v2 = (b0[((P)gid * (P)2) + (P)0] - q1[0]) * q0; I v3 = ((I)(int)(v2)); T v4 = v2 - (T)v3;
  v0 = ((P)v0 * (P)9) + (P)v3;` — one `(int)` per axis, no `min`/`max`/`?:` (checked by `#guard` in the
  benchmark for all four configurations, and that (b) has its clamp).
* **Vectorisation**: none of the variants is vectorised, (c)/(d) included (no `ymm` register in the four kernels'
  `c64i64` code, `objdump`): the loop over work items has data-dependent tile loads (no gathers emitted), so the
  64-bit `I` is not what blocks it. `(I)(int)x` compiles to `vcvttsd2si %xmm, %r32` + `movslq` (the 32-bit
  conversion, as intended), and clang computes `(T)v3` as `vcvttpd2dq` + `vcvtdq2pd` (the truncation round trip)
  instead of reusing the integer: per axis 3 conversions (6 uops on ports 0/5) against (d)'s load, `movslq` and one
  `vcvtsi2sd`. That, and the conversion on the path from the load of `x` to the tile index, is the 1.3–1.4 × over
  (d); (d) reads a precomputed cell and is a lower bound, not an alternative (it needs the host pass).
* **Budgets re-baselined** (rule above; rerun once, same ratios; not caused by a defect of the phase: the text is
  the one conversion that was planned, and the cost is the conversion itself): **a/d ≤ 1.5** (was 1.15, measured
  1.33–1.46 in two runs). a/c ≤ 0.25 and a/b ≤ 1.02 hold. A possible gain later (not a step of this plan): print
  the fractional part from the integer (`(T)t` reusing `t`) or as `x − trunc(x)`; it saves one conversion per axis.
* **The worked example** (§6): `g2pA_callsPre` (16 lines with the statement; the hypothesis is "every point's
  `xiOf … g a` has its floor in `[0, B)`") by `ElemKernel.Lemmas.callsPre_toKernel`, the new
  `Stmt.Lemmas.callsPre_seqOf` (`Machine/CallsPreLemmas.lean`, the staged loops `for%`) with `List.mem_ofFn`, and
  `callsPre_of_prePrims … rfl` for the statements without a preconditioned call. The precondition itself is matched
  by definitional unfolding (`xiOf` is written as the kernel computes, `vcomp` for `org[a]`). Well under 100 lines:
  no follow-up item for an analysis of computed arguments. (b)'s lemma is the same proof (`clampXi`).
* **Deciding the hypothesis at run time** (what the benchmark does to get `hA`, `hB`) costs 6 s (`d = 2`) to 9 s
  (`d = 3`) for 2^20 points: the `Decidable` instance reads the buffers through `BufView.read` per element. Fine for
  tests; SciLeanAMR gets the fact from its binning theorem, not from a decision.

**Phase 5 — notes.** `NumLean/README.md` kernel section (preconditions, `runAtPre`, `runAtIn`), `AGENTS.md`
trusted-code paragraph (item 6), `kernel_port_plan.md` "what is open", reply in SciLeanAMR's gaps 20/21
(read-only from here: a note for Tomáš, not an edit).

*Findings (Phase 5, 2026-11-26).* `NumLean/README.md` ("Kernels and backends": the paragraph "Primitives with
preconditions; proof-carrying launches"), `AGENTS.md` (generated: the paragraph of the compiled kernels in
`scripts/lint-layout.sh`, "Trusted run-time code", now names `CallsPre`, item (6), `runAtIn`'s item (3) and the
public `store`), `kernel_port_plan.md` ("Open": done item and what stays open), the reply below.

### For SciLeanAMR: gaps 20 and 21

A note for Tomáš to carry into `SciLeanAMR/NUMLEAN_GAPS.md` (not edited from here), against NumLean
`plan/prim-preconditions` (Phases 1–5, 2026-11-26).

* **Gap 20 (real → integer): answered differently from the wish.** Not `floorIntClamp lo hi`, but
  `Lib.floorIn lo hi : Prim [.real] .int` (`Kernel/Lib/Floor.lean`, `floorIn[lo, hi](ξ)` in `kernel%`): the floor
  (`ROps.floorInt`, the wished spec) of a real whose floor **the caller proves** to be in `[lo, hi)`; the C is one
  `(int)` (or a conversion and a correction for `lo < 0`, E2's backtrace and ghost cells), no clamp, and the result
  has the range `[lo, hi − 1]` for both analyses, so `tile[base + cell …]` runs unchecked. A clamp would cost 10–15 %
  and turn a binning bug into a wrong stencil (Phase 4 (b)). The proof is the launch obligation
  `Kernel.CallsPre`; launch with `Host.Code.runPre`/`runAtPre`/`runInPlacePre` (or `runAtIn`, below); the plain
  launches run the semantics for such a kernel. **What AMR writes**: a Lean function with the kernel's float
  expression of `ξ` (like `xiOf` in `Benchmarks/Kernel/Host/CellIndexBenchmark.lean`, written as the kernel computes
  it), the kernel's lemma `g2pTile1.callsPre (h : ∀ p < n, ∀ a, PreIn 0 B (xiOf … p a))` (16 lines for the bench's
  G2P, by `ElemKernel.Lemmas.callsPre_toKernel`, `Stmt.Lemmas.callsPre_seqOf` for `for%`,
  `callsPre_of_prePrims … rfl`), and the binning theorem that gives `h` ("the block of `p` is the one whose `ξ`
  lies in `[0, B)`"): the spike's convention "recompute with exactly the host's expression" becomes that theorem.
  Points outside the grid (`pb = -1`): put the call under a statement `if pb ≥ 0` (the obligation is eager:
  both sides of a `select` count). Numbers (2^20 points, one tile grid, `Float64`): 5.0–5.3 ns/point at `d = 2`,
  9.2–9.6 at `d = 3`, against 40–62 for the host pass + kernel: **7–8× on the point path**; the host pass and
  its `Int32` buffer, the range pass, and the `pc` input go away. Binning as a kernel (A2a, D1) and E2 are now
  possible. Before a device run: NumLeanOpenCL's `launchPre` override (and its `hasPre` refusal) is open.
* **Gap 21 (bounds of table-driven kernels): the launch part is done, the analysis part is not.**
  `Host.Code.runAtIn c params ins gdims o init hp hl hs` is the wished entry (with `hp : k.CallsPre …`; for a kernel
  without preconditions `Kernel.Lemmas.callsPre_of_hasPre _ X.hasPre_eq`): the caller's
  `Prog.GuardedLoadsInBounds`/`Prog.StoresInBounds` replace the bounds tests (`csrBad` runs `.i64In`). The
  propositions are decidable (`Machine/InBoundsDecidable.lean`: run the launch once) for tests or a one-time
  check, or proved per kernel. Items 21a–f (monotone CSR pointers `AnyBuf.ofRowPtr`, facts across assignments,
  sentinels, `select` sides, `%` by a loaded value, relational facts) stay open as analysis items: they reduce how
  often a proof is needed. Gap 28 (`iset` ranges) likewise.

**What changes for existing kernels**: nothing observable. `pre?` defaults to `none`, `lib_pre` has a default
proof, `Plan.pre = false`, texts are identical, the no-proof launches keep their signatures. Churn: one `intro`
in 8 proofs, one hypothesis on the bound/in-bounds soundness theorems and their callers, one erased argument of
`store`.

## Decisions (all eight recommendations accepted by Tomáš, 2026-11-26)

1. **One meaning (`floorInt`) with two texts, vs a separate `truncToInt` meaning.** Recommend `floorIn lo hi`
   with the floor as spec: no new scalar function, gap 20's wished spec, and `trunc` is an implementation detail
   valid under the precondition.
   *Decided (Tomáš, 2026-11-26): `floorIn lo hi` with the floor as spec, `trunc` as the text valid under the precondition.*
2. **Bounds as Lean literals in the primitive vs run-time `int` arguments.** Recommend literals now: both
   analyses consume literal intervals (`callBound`, `Machine/Bound.lean:245`), and AMR's `B` is the static
   largest resolution. A run-time `hi` (`Prim [.real, .int] .int`, range from the argument's interval) only
   helps `boundAt`; later if a kernel needs it.
   *Decided (Tomáš, 2026-11-26): bounds as Lean literals in the primitive now; a run-time `hi` later if a kernel needs it.*
3. **Eager obligation (every call of an evaluated expression) vs lazy (selected side only).** Recommend eager:
   the bound proofs need it, and a statement `if` covers guarded calls. Lazy needs a refactor of
   `BoundExpr`'s induction for little gain.
   *Decided (Tomáš, 2026-11-26): eager obligation (every call of an evaluated expression); a statement `if` covers guarded calls.*
4. **Separate proof-taking entries vs an auto-param argument on the existing ones.** Recommend separate entries;
   the no-proof entries run the semantics (with a message) for a kernel with preconditions. An auto-param
   would make every launch reduce `hasPre` of its kernel during elaboration, and fails for families
   (`fam : Nat → Kernel`) with a variable member.
   *Decided (Tomáš, 2026-11-26): separate proof-taking entries; the no-proof entries run the semantics (with a message) for a kernel with preconditions.*
5. **`store` takes `CallsPre` in its type vs a prose item (6) only.** Recommend the type: the failure mode of a
   future entry that forgets the check is UB in compiled code, and the argument is erased.
   *Decided (Tomáš, 2026-11-26): `store` takes `CallsPre` in its type (erased argument).*
6. **`floorI32` (negative `lo`) in v1.** Recommend yes: one compare and one subtraction, needed by the
   backtrace (E2) and ghost cells; same trust argument.
   *Decided (Tomáš, 2026-11-26): `floorI32` (negative `lo`) in v1.*
7. **`CallsPre` as its own definition vs generalising `Expr.GLoads` to an event predicate (loads and calls).**
   Recommend its own (~80 lines, same shape); a merged form would reopen the in-bounds proofs for no gain.
   *Decided (Tomáš, 2026-11-26): `CallsPre` as its own definition, not a generalisation of `Expr.GLoads`.*
8. **Device**: `KernelOps.launchPre`/`launchNewPre` with defaults now, NumLeanOpenCL's compiled override as a
   follow-up there. Recommend yes.
   *Decided (Tomáš, 2026-11-26): `KernelOps.launchPre`/`launchNewPre` with defaults now, NumLeanOpenCL's compiled override as a follow-up there.*

## Risks

* **Proof threading.** The new hypothesis runs through `Machine/Internal/Bound*.lean` and `InBounds*`; the risk is
  places where the induction evaluates a call without the call being "performed" in `CallsPre`'s sense
  (vector loads, `gaxis`, loop bounds). Mitigation: phase 1 is only this; eager semantics keeps the two aligned.
* **Default tactic of `lib_pre`** must close for every existing `Prim` literal (`cases h <;> trivial` needs
  `LibOp.Pre` to reduce); if not, `Prim.ofLib` and the `Lib/` definitions get explicit proofs.
* **Vectorisation**: clang/GCC must vectorise `(int64_t)(int32_t)x` in the element loop at `-mfma`; checked in the
  IR/asm of phase 4. If the 64-bit index type defeats it, print the conversion into an `int` temporary first.
* **`Codegen/Share.lean` must not hoist a preconditioned call out of a statement `if` or out of a loop body**
  (it keeps loads under guards today, `Lower.lean:57`); a test in phase 2.
* **AMR proof effort** for computed arguments is unknown until the worked example (phase 4 exit, 100 lines).
* **NumLeanOpenCL**: until its `launch` checks `hasPre`, a preconditioned kernel must not reach its compiled path;
  the NumLean side refuses nothing on the device by itself. Coordinate before SciLeanAMR uses it on a device.

## Size

About 1300 lines of Lean (phase 1 ~450 with proofs, phase 2 ~250, phase 3 ~350, phase 4 ~250 incl. the bench)
and a few in `Host/Attr.lean`. Four to six agent days; phase 1 carries most of the proof risk.
