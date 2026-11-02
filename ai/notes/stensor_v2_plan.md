# Small static tensors `STensor`, second design (2026-10-24)

Owner review of the first attempt (PR #11, `ai/notes/stensor_plan.md` on the forge branch
`plan/stensor-plan`), 2026-10-24 (Tomáš): the basic definition needs a different design. **This plan
starts from master, from scratch.** PR #11 is a **reference only**: read its code and its plan note
with `git show forge/plan/stensor-plan:<path>` (its Phase 1 probe results, the compiler facts, the
benchmarks and the generator `NumLean/Data/STensor/Generate.lean` are useful), but do not merge,
cherry-pick or copy its files wholesale; take ideas and snippets where they fit this design. Never
`lake update`, never `lake clean`, never build Mathlib.

Gap batch G1 (PR #12, `ai/notes/gaps_g1_plan.md`) is in review and changes `HasFlatRepr` lengths
(N25) and the tensor kernels; if it merges while this plan runs, follow master.

## What was wrong in the first attempt (do not repeat)

1. `abbrev STensor R s := Rs s`: reducible, so instance search on `STensor R s` unfolds to `Rs s`, which
   is stuck at a symbolic shape; generic code over a variable shape cannot find `+`, `x[i]`,
   `HasFlatRepr`.
2. A `sum : (Fin n → R) → R` field in the class, and a `foldRangeK` range-fold combinator plus
   `foldTensor`: special primitives and control flow in the type's interface.
3. A named reducible `RealRep` family for `ℝ`.
4. Dimension-specific public API (`det2`, `det3`, `inv2`, `inv3`).

## Measured facts that justify the design (owner review, 2026-10-24, PR #11 code, `Float`)

At covered shapes, generic operations written once from `get`/`ofFn` compile to optimal straight-line
code: `matVecMul` 3×3 is 9 `fmul`/6 `fadd` with no calls, closures or `Nat` operations, identical
whether the reduction goes through a class field or a plain function; `matMul` 3×3 is 27 `fmul`/18
`fadd`; `x + a • y` and `dot` likewise; `set` at a literal index rebuilds the fields, at a run-time
index adds one comparison per component; a plain tail-recursive loop with an `STensor` accumulator
compiles to a loop that updates the accumulator in place (allocation only on the shared path). The
compiler facts of the first plan (no unboxed multi-field structures, `@[unbox]` is a no-op,
non-overlapping complete patterns for the family, `inline (f ix)` on component applications against
lambda lifting, `⟨i, by decide⟩` literals) still hold.

## Design (fixed)

1. **`def STensor (R : Type) {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank}
   (s : Shape r) : Type := Rs s`**, not reducible. Every user-facing instance is declared on
   `STensor R s`, derived from `STensorOps`: `Zero`, `Add`, `Sub`, `Neg`, `SMul R`, `GetElem` (by
   `FinHTuple s`, and `Fin n` / `Fin m × Fin n` / bounded `Nat` indices at ranks 1 and 2),
   `HasFlatRepr`/`HasDefaultFlatRepr`, `Inner`/`RNorm` at rank 1 (`Inner`/`RNorm` need `dot` and `norm`,
   so they are in Phase 2, done there: `Inner R (STensor R h(n))` and `RNorm (STensor R h(n)) R`).
2. **`STensorOps` is minimal:** `get`, `ofFn`, `const`, `get_ofFn`, `ofFn_get`, `get_const`, nothing else.
   *Amendment (owner decision, 2026-10-24, phase-1/s5):* the class has a third field `const : R → Rs s`
   with `get_const : get (const c) i = c`. Why: the generated `T….ofFn` applies the component function
   under an `inline` marker (needed so the IR has one `ctor_` and no `_lam_`), and the compiler rejects
   that marker once the function is a constant or a parameter, so `ofFn fun _ => c` (hence `0`) does not
   compile at a covered shape. The generator emits `const c` as `T.mk c … c`, with no component function
   and no marker. `Zero` and every broadcast or fill in the library go through `const`; `ofFn fun _ => c`
   written by hand at a covered shape is unsupported (use `const`), documented in `Ops.lean`. The ℝ
   instance has `const c := fun _ => c`, the law by `rfl`.
3. **All operations are generic `@[inline]` functions or instances, written once from `get`/`ofFn`,
   dimension-independent** (owner rule: generic constructions only; dimension-specific code only as
   specializations proved equal to the generic one): `0` (as `const 0`), `+`, `-`, `neg`, `•`, `set` (functional
   update of one component), `dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace`,
   `ddot`, `det`, `inv` (for every `STensor R h(n, n)`). Reductions go through an unrolled sum over
   `Fin n` (an ordinary scalar-generic function, unrolled up to the longest covered vector, then a
   loop). No `uget`/`uset`.
   - `det`/`inv`: computable for every `n` (e.g. cofactor expansion along the first row through the
     unrolled sum; the planner chooses). At `n = 2` and `n = 3` their C must be as good as a
     hand-written closed form (compare operation counts in a probe). If the generic recursion does
     not unroll, closed forms may appear only as branches of a dispatch on a literal `n` inside the
     generic definition, each with a theorem that it equals the generic formula.
4. **Laws as theorems, no extra class:** componentwise laws (`(x + y)[i] = x[i] + y[i]`, `set`,
   `transpose`, …) follow from `get_ofFn` and hold for floats too; they are stated in the `x[i]` form, with
   `Nat` indices at ranks 1 and 2 and `FinHTuple s` indices at a general shape (review round 1); contraction laws
   (`dot x y = ∑ i, x[i] * y[i]`, `(A.matVecMul v)[i] = ∑ j, A[i, j] * v[j]`, `matMul`, `outer`,
   `det`, `inv`) are theorems with a commutative-ring (resp. field) hypothesis on `R`, so they cannot be
   applied at `Float`.
5. **Representation families.**
   - A **generator** command, `generate_stensor_family NumLean.STensor.Float64 (scalar := Float)
     (storage := Buffer)` (the owner likes this interface; PR #11's generator is the reference), emits
     the per-shape structures of the covered set, the family `Rep` (non-overlapping complete patterns),
     the dispatched `get`/`ofFn`/`const` with their laws, and the `STensorOps` instance. Nothing else
     (no fold loops, no sum). The straight-line flat writer for `HasFlatRepr` is generated once, generic in
     the scalar (`generate_stensor_flat_writer`; see Phase 1 results). Instances for `Float` and
     `Float32`.
   - **Covered set:** rank 1 with `n ≤ 16`, rank 2 with `m, n ≤ 4` (32 structures; decided
     2026-10-23). Other shapes use a packed fixed-size fallback that exists only so the family is
     total; large shapes are not a goal (owner, 2026-10-24), so it gets no special kernels.
   - **`ℝ`:** its own instance `STensorOps ℝ (fun s => FinHTuple s → ℝ)` with the family inline, laws
     by `rfl`. No named family, and no generic instance for every scalar (it would compete with the
     generated instances, since `Rs` is an `outParam` of `R`).
6. **Builder notation:** `⊞ k => …` in a position whose expected type is `STensor R s` (also
   `acc + ⊞ k => f k`) builds an `STensor`; PR #11's notation fell back to the `Tensor` builder there.
7. **Interop:** zero-copy conversion between `(R^[…])^[n]` and `(STensor R s)^[n]` (same packed buffer,
   checked by `ptrAddrUnsafe` of `.data`), and `toTensor`/`ofTensor` for a single value.

## Phase 1: Core type, generator, families [done]

- Items 1, 2, 5, 6, 7 and the componentwise instances of item 1 (`Inner`/`RNorm` moved to Phase 2).
- **Exit test:** shape-generic code elaborates with only `{Rs} [STensorOps R Rs]` and the scalar
  operations it uses: `x + a • y` and `x[i]` at a variable `s : Shape r`; `HasFlatRepr (STensor R s) …`
  found at a variable `s`. At `Float`, `h(2)`, `h(3)`, `h(2, 2)`, `h(3, 3)`: `get` at a literal index is
  one field read and `ofFn` one constructor (IR checks).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no unproved declarations; exit test and
IR checks pass; elaboration time of the generated families recorded.

## Phase 1 results [done]

Status: **done** (2026-10-24). Exit test: `Tests/STensorExit.lean`.

### Modules

| module (`NumLean/Data/STensor/…`) | names |
|---|---|
| `Basic` | `STensorOps` (`get`, `ofFn`, `const`, `get_ofFn`, `ofFn_get`, `get_const`), `STensor`, `STensor.get/ofFn/const`, `FinHTuple.ix1/ix2` (`ext` is in `GetElem`, stated with `x[i]`; the wrappers `get_ofFn`, `get_const` are gone) |
| `Real` | the ℝ instance (`fun s => FinHTuple s → ℝ`, `const c := fun _ => c`) |
| `Packed` | `STensor.Packed` (fallback), `get/uget/read/ofFn`, row-major laws |
| `Generate` | `generate_stensor_family`, `generate_stensor_flat_writer`, `Generate.coveredShapes` |
| `Float64`, `Float32` | the generated families `T…`, `Rep`, `get`, `ofFn`, `const`, laws, `instSTensorOps` |
| `GetElem` | `x[i]` for `FinHTuple s`, `Fin`, `Nat`, `Fin × Fin`, `Nat × Nat`; the normal form `get_eq_getElem`, `getElem_ix1/ix2`, `get_ix1/ix2`, `getElem_fin`, `getElem_fin₂`; `getElem_ofFn`/`_nat`/`_nat₂`, `getElem_const`/`_nat`/`_nat₂`, `ofFn_getElem`, `ext` |
| `Ops` | `Zero` (as `const 0`), `Add`, `Sub`, `Neg`, `SMul R` and their laws `getElem_zero/add/sub/neg/smul` with `_nat`, `_nat₂` forms |
| `HasFlatRepr` | `flatIndex`, `unflatten`, `STensor.readFlat/writeFlat`, `instHasFlatRepr`, `instHasDefaultFlatRepr` |
| `Convert` | `toTensor/ofTensor`, `ofTensors/toTensors`, `getElem_ofTensors/toTensors`, `getElem_ofTensor` (+ `_nat`, `_nat₂`) |
| `Notation` | `⊞` at an expected `STensor`, `ofFn1/ofFn2`, `getElem_ofFn1/2`, delaborators |
| `NumLean/Interfaces/HasFlatRepr/OfFlatFn` | `HasFlatRepr.ofFlatFn`, `ofFlatFnWithSet`, `ofFlatFnWithGetSet`, `writeFlat`, `readFlat`, `pushFlatFrom` |

### IR results (`Float`, `Tests/STensorExit.lean`, `Tests/STensorFamily.lean`, `Tests/STensorOps.lean`)

- `x[k]`, `x[i, j]` at numerals and `x.get` at a literal index, at `h(2)`, `h(3)`, `h(2, 2)`, `h(3, 3)`:
  exactly one `sproj` at offset 8, 16, 24, 40; no `case`, `_closed`, `Nat.`, `HTuple`, `box`, `app `, `pap `.
- `STensor.ofFn fun i => a * x[i]` and `⊞ …` at the same shapes: exactly one `ctor_`, no `_lam_`.
- `0` and `const c`: one `ctor_`, no `_lam_` (`0` sits in a `_closed` constant). `Float32` agrees.
- A `Tensor` of small tensors reads with `ureadFloat` per component and writes with `uwriteFloat` per
  component, no loop or closure (`Tests/STensorFlatRepr.lean`).

### Decisions taken

- `const` is a third class field (owner, s5); `ofFn fun _ => c` by hand at a covered shape is unsupported.
- The flat writer is generated once and generic in the scalar; the reader is the instance's own
  (`ofFlatFnWithGetSet`); the flat length is `s.numel` folded by a `@[csimp]` (details under s7 below).
- Interop (`Convert.lean`), generic in `[STensorOps R Rs]` (floats included): `toTensor`/`ofTensor`
  element-wise through `Tensor.ofFn`/`STensor.ofFn`; `ofTensors`/`toTensors` are `⟨t.data, _⟩`
  (same buffer, `data_ofTensors`/`data_toTensors`/round trips by `rfl`). The element law
  `getElem_ofTensors : (ofTensors t)[i] = ofTensor t[i]` (and `getElem_toTensors`) holds for every scalar
  under the new Prop mixin `TensorIndexType.RowMajor J nJ r s` (`toFin_eq_rowMajorIndex`; instances for
  `Unit`, `Fin n`, `FinHTuple shape` and products), via `getComp_eq_get` and the class law
  `getComp_get_eq_array_get`. Added `TensorIndexType (FinHTuple shape) shape.numel r shape`, so
  `J = FinHTuple s` works. Existing code only gained additions (the `numel` `@[csimp]`, this instance,
  `RowMajor`); no existing statement, binder or instance changed.
- Builder notation (`Notation.lean`): `⊞` at an expected `STensor R s` builds through `ofFn1` (rank 1,
  `Fin n` binder), `ofFn2` (`h(m, n)`, two `Fin` binders) or `ofFn`, each applying the body under
  `inline`; `FinHTuple`-annotated binders fall back to `ofFn`. A body independent of the binders
  (`⊞ _ => c`) becomes `STensor.const c`, by the `const` rule above.
- Notation postponement: `⊞` at an unknown expected type calls `tryPostpone` (so `acc + ⊞ k => f k`
  sees the type of `acc`), and falls back to the `Tensor` builder if none arrives.

Elaboration time of the generated families, re-measured after s5 added `const` (2026-10-24,
`taskset -c 11`, load average 4–8; `Elab.async false`, `trace.profiler` with threshold 30 ms, parts summed
from the top-level commands of the generator; so each part includes its proofs, kernel check and code
generation; `Float` twice, `Float32` once, which agree within noise). CPU seconds:

| part                                                                      | before `const` (s4) | now       |
|---------------------------------------------------------------------------|---------------------|-----------|
| structures with `get`, `ofFn` and now also `const` (32 shapes)            | 2.8–3.6             | 2.3–2.5   |
| per-shape lemmas `T….get_ofFn` and now also `T….get_const` (32 shapes)    | 1.9–2.4             | 3.3–3.5   |
| `Rep`                                                                     | 0.2–0.3             | 0.2–0.3   |
| dispatched `get`                                                          | 2.7–3.0             | 2.9–3.1   |
| dispatched `ofFn`                                                         | 1.1                 | 1.1–1.2   |
| dispatched `const`                                                        | –                   | 0.6–0.7   |
| dispatched laws `get_ofFn`, `ofFn_get` (5.3–5.5 s each) and `get_const` (4.2 s) | 9.6–11.4      | 14.9–16.3 |
| instance                                                                  | < 0.1               | < 0.1     |
| **family total (profiler on)**                                            | 18.5–21.7           | 27.0–28.6 |

(The profiler adds overhead: without it `Float64.lean` alone interprets the generator in 20.5 s.
Parts below 30 ms are not counted, so the per-shape rows are slightly low.) The structures row is
lower than in s4 although it now includes `const`, which is a measurement difference (profiler
threshold); the family grew by about 8 s, nearly all of it the third dispatched law `get_const` (4.2 s)
and the per-shape `get_const` lemmas (1.1 s).

Module totals per family, now: `lake env lean --profile` of `Float64.lean` pinned, 30–31 s wall (2.0–2.6 s
imports, 20–21 s interpretation of the generator including the elaboration it drives, 1.7 s type checking);
`Float64.lean` and `Float32.lean` compiled together unpinned (load 4): 20.5–21.5 s wall each, 37–38 s CPU
each (the laws run in parallel). Before `const` (s4): 24.5 s pinned, 19 s wall unpinned. **PR #11: 16–19 s
per family**, with more content (fold loops, `unrolledSum`, flat representation), so the families are
now a little slower than PR #11's. Two thirds of the time is the three dispatched laws: each match costs
about 0.3 s per alternative, because the `rfl` or lemma step unfolds the dispatched `get`, `ofFn` and
`const` (matches over all 33 alternatives). If the time matters, the laws are the place to cut (e.g.
stating them per shape only and dispatching in one `match` on a smaller family of alternatives).

**Found in s5, resolved by the `const` field:** the generated `T….ofFn` applies `inline` to every component
application, and the compiler (`Simp/InlineCandidate.lean`) rejects the marker when the component function is
small enough to be inlined first and reduces to a constant or a parameter. So `STensor.ofFn fun _ => c` and
`0` as `ofFn fun _ => 0` failed to compile at covered shapes ("`inline` applied to parameters / to
non-local declaration"), while `fun i => a * x.get i` and the packed shapes were fine. `macro_inline` or
`specialize` instead of the marker do not fold the dispatched `ofFn` (lambda lifted). Resolution: the
amendment to design item 2. `0` and `const c` at `h(2)`, `h(3)`, `h(2, 2)`, `h(3, 3)` for `Float` and
`Float32` are checked to compile to one `ctor_` with no `_lam_` (`Tests/STensorOps.lean`). The generated
family grew by `T….const`, `T….get_const`, `ns.const` and `ns.get_const`.

**Flat representation (s7), `NumLean/Data/STensor/HasFlatRepr.lean`.** One instance
`STensor.instHasFlatRepr : HasFlatRepr (STensor R s) Ks s.numel` for every `[STensorOps R Rs]
[ArrayType Ks R]`, and `HasDefaultFlatRepr (STensor R s) Ks` from `HasDefaultFlatRepr R Ks`; components
row-major (`flatIndex`, with non-recursive rank-1/rank-2 fast paths, and `unflatten`). Decisions:

- *The writer is generated once, generic in the scalar, not per family.* The instance is declared once
  on `STensor R s` from `STensorOps` (item 1), `STensorOps` has no writer field (item 2), and the covered
  set is one list (`Generate.coveredShapes`), so one dispatch over the alternatives of `Rep` serves every
  family: `generate_stensor_flat_writer` (run once, in `HasFlatRepr.lean`) emits
  `STensor.writeFlatImpl`, one `ArrayType.uset (base + k) (x.get <literal multi-index>)` per component at
  a covered shape and the loop `HasFlatRepr.writeFlatImpl` of `getFlat x` elsewhere. `STensor.writeFlat`
  is `@[implemented_by]` it, logically `HasFlatRepr.writeFlat (getFlat x) ks off s.numel`, so `set_eq` is
  `rfl`. `t.set i x` at `h(3)` / `h(3, 3)` compiles to 3 / 9 `uwriteFloat`s, no loop, closure or `HTuple`
  call (`Tests/STensorFlatRepr.lean`).
- *The reader is the instance's own, through `HasFlatRepr.ofFlatFnWithGetSet`* (new in
  `OfFlatFn.lean`, the variant of `ofFlatFnWithSet` that also takes `get` with
  `get_eq : get ks off h = readFlat ofFlat ks off h`; `ofFlatFnWithSet` is now defined through it). With
  the generic `HasFlatRepr.readFlat`, `ofFlat loader` is `ofFn fun i => loader (flatIndex i)`: the
  generated `ofFn` inlines the component function, but the loader is a separate local function applied
  once per component and the compiler lambda-lifts it (`_lam_0`, one call per component, the offset
  conversion per call). An `inline` marker on `f (flatIndex i)` in `ofFlat` does not work: in
  `fromVector v := ofFlat (v[·])` the application beta-reduces to a constant of another module and the
  compiler rejects the marker ("`inline` applied to non-local declaration"). `STensor.readFlat`
  (`implemented_by STensor.readFlatImpl`, logically `HasFlatRepr.readFlat ofFlat`, `get_eq` by `rfl`) is
  `ofFn fun i => uget ks (o + (flatIndex i).toUSize)`, the load being the component function: the read of
  `t[i][0] + t[i][1] + t[i][2]` at `h(3)` is three `ureadFloat`s, no constructor, box, closure or call.
- *Flat length: `s.numel`, folded by a `@[csimp]` on `HTuple.numel`* (in `NumLean/Data/HTuple/Basic.lean`:
  `numel_eq_numelImpl`, with `numelImpl` non-recursive at ranks 1 and 2 and the recursive copy `numelRec`
  elsewhere), not a separate length function. The recursive `numel` is never inlined, so a literal shape
  left `HTuple.numel._redArg` of a `_closed` constant in every element offset `i * numel s`; with the
  `csimp` it is the literal (`Nat.mul i 3`, `9`). The statements keep `s.numel` (no second length and no
  `numel_eq` rewrites), and `numel` of every literal rank-1 or rank-2 shape in the library folds too. `numelImpl` is
  `@[inline_if_reduce]`, not `@[inline]`: inlined at a symbolic shape, its case tree ended up at the top of
  the instance's code (the `nX` argument of `HasFlatRepr.mk`), and the compiler then no longer inlined the
  instance's projections (`inlineProjInst?` only walks `let`/`fun`/`return`), so every read and write went
  through a dictionary. PR #12 (N25) is merged: its convention concerns the length of `HasFlatRepr` at
  tensors (`Tensor.flatLength nI nX`, so `Tensor (STensor R s) I` has `flatLength nI s.numel`); the small
  tensor's own length `s.numel` is the literal by `rfl` at a literal shape
  (`HasFlatRepr (STensor Float h(3, 3)) (Buffer Float) 9` by `inferInstance`).

## Phase 2: Operations written once, laws, ℝ specs [done]

- Items 3 and 4 (all done, see `## Phase 2 results`), and `Inner`/`RNorm` at rank 1 (from item 1; they need `dot` and `norm`). **Superseded by review round 1** (`x[i]` is the normal form): State the laws
  with simp's normal form in mind: `getElem_eq_get` is `@[simp]`, so simp rewrites `x[i]` to `x.get i` and
  the `getElem_*` simp lemmas whose left side indexes an `STensor` (in `Ops.lean`, `Notation.lean`, and
  `getElem_ofTensor` in `Convert.lean`) are redundant under `simp`; give the `get` form first. The
  `Tensor`-indexed interop laws (`getElem_toTensor`, `getElem_ofTensors`, `getElem_toTensors`) are not
  affected and stay. ℝ specs against Mathlib at the `ℝ` instance: `dot` against `⬝ᵥ`, `matVecMul` against
  `Matrix.mulVec`, `matMul` against matrix multiplication, `trace`, `det` against `Matrix.det`, `inv`
  against `A⁻¹` for invertible `A`, stated readably.
- **Exit test:** `def axpyMv {m n} (a : R) (A : STensor R h(m, n)) (x y : STensor R h(n)) := A.matVecMul (x + a • y)`
  elaborates generically; at `Float` every operation compiles to straight-line code with no allocation
  except the result, at **both** dimension 2 and dimension 3 (IR checks per operation, `det` and
  `inv` included, with the operation counts recorded).

**Exit criterion:** `lake build NumLeanAll Tests` passes; no unproved declarations; guards on the foundations used by the
main theorems; IR checks and operation counts recorded.

## Phase 2 decisions [done]

- **Superseded by review round 1** (`x[i]` is the normal form, the `get_*` laws are gone): The `getElem_*` lemmas whose left side indexes an `STensor` (`getElem_zero/add/sub/neg/smul`, `getElem_ofFn`, `_fin`, `_nat`, `_fin₂`, `_nat₂`, `getElem_ofFn1/2`, `getElem_ofTensor`) lost `@[simp]`: simp rewrites `x[i]` to `x.get i` by `getElem_eq_get`, so the `get_*` lemmas are the simp normal form and the `getElem_*` ones stay as plain theorems for `rw`.
- `det` (s6) uses the dispatch variant, not `@[inline_if_reduce]`: LCNF inlines a recursive declaration only if it is `@[inline_if_reduce]` and the argument it cases on is a let-bound constructor application, and a `Nat` literal is not one, so `detFn 2 a` stays a call (probed). `det A = detUnrolled n fun i j => A[i, j]`; `detUnrolled` matches `0 | 1 | 2 | 3 | 4 | n + 5`, its branches for `n ≤ 4` are iterates of the one `@[inline]` Laplace step `detStep` (written with `fun b => detStep … b`), and `n + 5` calls the plain recursion `detFn` (`detFn_eq_det`, `det_eq_det` under `CommRing`; `detStep_detFn`, `detUnrolled_two/_three/_four`, `detUnrolled_eq_detFn` tie the branches to it). For the code to fold: the reads and the inner call in `detStep` are under `inline` (otherwise the component function and the minors stay lambda-lifted closures), the indices are `⟨0, _⟩`, `⟨i + 1, _⟩` and `succAboveNat` (`Nat` comparison; the compiler has no `Nat.mod` folder, so `(0 : Fin n)` does not fold, and `Fin.succAbove` is not inlined), `detFn` has no `inline` markers (they stay in its saved code and fail when it is specialized in another module), and the last pattern is `n + 5`, not `n` (a `Nat.decEq` chain is folded only after specialization, which left an unused `detFn` specialization in every module using `det`). Measured at `Float` (`Tests/STensorDet.lean`), straight-line with no `ctor_`: `h(2, 2)` 2 `Float.mul`, 1 `Float.sub` (PR #11's `det2`: the same); `h(3, 3)` 9 `Float.mul`, 4 `Float.sub` + 1 `Float.add` (PR #11's `det3`: the same, 9 and 5); `h(1, 1)` and `h(4, 4)` also straight-line (`h(4, 4)`: 28 `Float.mul`, 17 `Float.add`/`Float.sub`, the 2×2 minors shared by the compiler's CSE). `h(5, 5)` and larger run the recursion.
- `inv` (s7) is one generic `@[inline]` definition in `Det.lean`, a match on `0 | 1 | n + 2`: `0` at `n = 0`, `const (1 / det A)` at `n = 1` (`1 / A₀₀`, no `* 1`), and at `n + 2` `let r := 1 / det A; let nr := -r; ⊞ i j => detUnrolled (n + 1) (minor of A without row j and column i) * if (i + j) &&& 1 = 0 then r else nr`. Sign choice: `r` and `-r` are computed once (one `Float.neg` in all) and the parity at the literal index picks one; the parity test is `&&& 1` because the compiler folds `Nat.land` but has no `Nat.mod` folder. The minors are read from `A` directly (`fun k l => A[succAboveNat j k, succAboveNat i l]`): a minor of the component function `fun i j => A[i, j]` with `inline` markers fails to compile generically (“`inline` applied to parameters”). Laws under `[Field R]`: `toMatrix_inv : A.inv.toMatrix = A.toMatrix⁻¹` with no hypothesis (`Matrix.inv_def`, `Ring.inverse_eq_inv'`, `Matrix.adjugate_fin_succ_eq_det_submatrix`), and `toMatrix_matMul_inv`, `toMatrix_inv_matMul` for `A.det ≠ 0`. Measured at `Float` (`Tests/STensorDet.lean`), straight-line, one `ctor_`, one `Float.div`; totals are `mul + add + sub + neg + div`: `h(2, 2)` 6 `mul`, 1 `sub`, 1 `neg`, 1 `div` = 9 (PR #11's `inv2`: 10, with 2 `neg`); `h(3, 3)` 30 `mul`, 11 `add`/`sub`, 1 `neg`, 1 `div` = 43 (PR #11's `inv3`: 43). At `h(3, 3)` the compiler's CSE shares the three first-row minors of `det A` with the first column of the adjugate (entries `(0, 0)`, `(1, 0)`, `(2, 0)`: 6 `mul` and 3 `sub` saved); it shares the same in PR #11's `inv3` (`c00`, `c20` whole, and the two products of `c10`), so both are 43. `h(1, 1)` is one `Float.div` with no constructor (the 1×1 type is unboxed); `h(4, 4)` is straight-line too (104 `mul`, 53 `add`/`sub`, 1 `neg`, 1 `div`, one `ctor_`); `h(5, 5)` uses the `detFn` recursion for `det A`.

## Phase 2 results [done]

Status: **done**, exit test passes (2026-10-24). Exit test: `Tests/STensorLinAlgExit.lean`; guards on the
dependencies of the laws: `Tests/STensorAxioms.lean`.

### Modules

| module (`NumLean/Data/STensor/…`) | names |
|---|---|
| `Generate` | `generate_unrolled_sums`, `Generate.maxVectorLength` |
| `Sum` | `unrolledSum`, `unrolledAltSum` (scalar-generic, `Add`/`Sub`/`Zero` only; unrolled for `n ≤ 16`, `Fin.foldl` above), `unrolledSum_eq_sum` (`AddCommMonoid`), `unrolledAltSum_eq_sum` (`CommRing`, the sign convention of `Matrix.det_succ_row_zero`) |
| `Ops` | `set`, `getElem_set`, `getElem_set_self`, `getElem_set_of_ne`, `getElem_set_ix1/ix2`, `flatIndex_eq_iff` (besides `0`, `+`, `-`, `-x`, `a • x` of Phase 1) |
| `LinAlg` | `dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace`, `ddot`; `Inner R (STensor R h(n))` (`inner_eq_dot`), `RNorm (STensor R h(n)) R` (`rnorm_eq_norm`); `getElem_outer`, `getElem_transpose`, `getElem_matVecMul`, `getElem_matMul` (simp, `x[i]` form with `Nat` indices, true for floats) |
| `Matrix` | `toVec`, `toMatrix`, `toVec_apply`, `toMatrix_apply`, injectivity, the elementwise laws `toVec_add/sub/neg/smul/zero`, `toMatrix_add/sub/neg/smul/zero/transpose/outer` (floats included); under `CommRing`: `dot_eq_sum`, `dot_eq_dotProduct`, `getElem_matVecMul_eq_sum`, `toVec_matVecMul`, `getElem_matMul_eq_sum`, `toMatrix_matMul`, `trace_eq_trace`, `ddot_eq_sum`, `ddot_eq_trace` |
| `Det` | `det`, `inv`, `detFn`, `detStep`, `detUnrolled`, `succAboveNat`; `detFn_eq_det`, `det_eq_det` (`CommRing`), `toMatrix_inv`, `toMatrix_matMul_inv`, `toMatrix_inv_matMul` (`Field`) |
| `RealSpec` | `toEuclidean`, `dot_real`, `toVec_matVecMul_real`, `toMatrix_matMul_real`, `trace_real`, `det_real`, `toMatrix_inv_real`, `toMatrix_matMul_inv_real`, `toMatrix_inv_matMul_real`, `isUnit_toMatrix_real`, `inner_real`, `norm_real`, `rnorm_real` |

### IR results (`Float`, `Tests/STensorLinAlgExit.lean`)

Wrappers `@[noinline]` with borrowed tensors (`@&`), IR family without `_boxed`. Every row has no
`_lam_`, `app `, `pap `, `case`, `Nat.`, `HTuple`, `Fin.foldl`, and no `_closed` (except `0`, whose
components sit in a constant, and `inv`, which loads the literal `1` of `1 / det A` from one
`_closed_0`). `ctor_` is the number of constructors: one for a tensor result, none for a scalar.
`h(n)`/`h(n, n)` columns are `n = 2 | 3`.

| operation | ctor_ | `Float.mul` | `Float.add` | `Float.sub` | `Float.neg` | `Float.div` | `Float.sqrt` |
|---|---|---|---|---|---|---|---|
| `0`, `set` (vector / matrix, 2 and 3) | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x + y`, vector 2 / 3, matrix 2×2 / 3×3 | 1 | 0 | 2 / 3 / 4 / 9 | 0 | 0 | 0 | 0 |
| `x - y`, same shapes | 1 | 0 | 0 | 2 / 3 / 4 / 9 | 0 | 0 | 0 |
| `-x`, same shapes | 1 | 0 | 0 | 0 | 2 / 3 / 4 / 9 | 0 | 0 |
| `a • x`, same shapes | 1 | 2 / 3 / 4 / 9 | 0 | 0 | 0 | 0 | 0 |
| `dot` 2 / 3 | 0 | 2 / 3 | 1 / 2 | 0 | 0 | 0 | 0 |
| `norm` 2 / 3 | 0 | 2 / 3 | 1 / 2 | 0 | 0 | 0 | 1 |
| `outer` 2 / 3 | 1 | 4 / 9 | 0 | 0 | 0 | 0 | 0 |
| `matVecMul` 2 / 3 | 1 | 4 / 9 | 2 / 6 | 0 | 0 | 0 | 0 |
| `matMul` 2 / 3 | 1 | 8 / 27 | 4 / 18 | 0 | 0 | 0 | 0 |
| `transpose` 2 / 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `trace` 2 / 3 | 0 | 0 | 1 / 2 | 0 | 0 | 0 | 0 |
| `ddot` 2 / 3 | 0 | 4 / 9 | 3 / 8 | 0 | 0 | 0 | 0 |
| `det` 2×2 | 0 | 2 | 0 | 1 | 0 | 0 | 0 |
| `det` 3×3 | 0 | 9 | 1 | 4 | 0 | 0 | 0 |
| `inv` 2×2 | 1 | 6 | 0 | 1 | 1 | 1 | 0 |
| `inv` 3×3 | 1 | 30 | 1 | 10 | 1 | 1 | 0 |
| `axpyMv` 2 (`A.matVecMul (x + a • y)`) | 1 | 6 | 4 | 0 | 0 | 0 | 0 |
| `axpyMv` 3 | 1 | 12 | 9 | 0 | 0 | 0 | 0 |

PR #11's hand-written closed forms, for comparison (`Tests/STensorDet.lean`, asserted there):

| operation | PR #11 | here |
|---|---|---|
| `det2` | 2 `mul`, 1 `sub` | the same |
| `det3` | 9 `mul`, 4 `sub`, 1 `add` (5 add/sub) | the same |
| `inv2` | 10 operations: 6 `mul`, 1 `sub`, 2 `neg`, 1 `div` | 9: one `neg` less (`r` and `-r` computed once) |
| `inv3` | 43 operations, 1 `div` | 43 (30 `mul`, 11 add/sub, 1 `neg`, 1 `div`) |

The counts of `dot`, `matVecMul`, `matMul`, `outer`, `ddot` are those of the textbook formulas
(`n - 1` additions per sum of `n` products), `axpyMv` is `a • y` and `x + …` then `matVecMul`, with no
fusion. `set` at a literal index and a parameter value is one constructor and no float operation.
`axpyMv` carries `@[inline]` (the exit test still defines it as `A.matVecMul (x + a • y)`): without
it the compiler specializes it to `Float` but keeps `m` and `n` as parameters, so the dimension-generic
sum (18 alternatives) is compiled instead of the straight-line code.

### Elaboration time of `Sum.lean`

`lake env lean --profile NumLean/Data/STensor/Sum.lean` (2026-10-24, machine load average about 20, so
the figures are inflated): the first version of the two laws closed each of the 15 unrolled
alternatives (`n = 2..16`) by a full `simp [Fin.sum_univ_succ, …]` (with `ring` for the alternating
sum), which normalises towers of `Fin.succ` indices and reassociates up to 16 terms: 155 s of `simp`,
20 s of typeclass inference, about 90 s for the module. Now each alternative for `n + 1` is the
alternative for `n` applied to `fun i => f i.castSucc` plus one term, which holds by `rfl`
(`unrolledSum_castSucc`, `unrolledAltSum_castSucc`, `interval_cases n <;> rfl`, 15 cases each, with the
parity test `n % 2 = 0` in the alternating one); the laws for `n ≤ 16` follow by induction from
`Fin.sum_univ_castSucc` (`unrolledSum_eq_sum_of_le`, `unrolledAltSum_eq_sum_of_le`), and `n ≥ 17` is
the loop lemma as before. Now: `simp` 0.8 s, tactic execution 1.9 s, typeclass inference 2.2 s,
interpretation of the generator 1.9 s, about 8 s for the module without its imports (14 s wall under
that load, 6 s of it imports). Statements, generator and generated definitions are unchanged.

### Dependency guards

`Tests/STensorAxioms.lean`: `#guard_axioms` (the check of `Tests/ExactnessAxioms.lean`) on `unrolledSum_eq_sum`, `unrolledAltSum_eq_sum`, the
`getElem_set*` (`x[i]` form) and `getElem_outer/transpose/matVecMul/matMul` laws, every `Matrix.lean` law, `detFn_eq_det`,
`det_eq_det`, `toMatrix_inv`, `toMatrix_matMul_inv`, `toMatrix_inv_matMul` and every ℝ spec: only
`propext`, `Classical.choice`, `Quot.sound`.

### Decisions taken

- **Simp normal form (s1), superseded by review round 1 (`x[i]` is the normal form).** The `getElem_*` lemmas whose left side indexes an `STensor` lost
  `@[simp]`: simp rewrites `x[i]` to `x.get i` (`getElem_eq_get`), so the `get_*` lemmas are the
  normal form and the `getElem_*` ones stay as plain theorems for `rw`.
- **Sums (s2).** One scalar-generic `unrolledSum` / `unrolledAltSum`, generated once, left-associated,
  unrolled up to the longest covered vector (16) with no leading `0 +`, a `Fin.foldl` loop above. The
  alternating sum has no sign multiplications or negations, so `det` costs as many operations as a
  closed form.
- **`set` (s3).** The index test compares row-major offsets `flatIndex j = flatIndex i` on
  `Fin s.numel` (non-recursive at ranks 1 and 2, so it folds at literal indices); the derived
  `DecidableEq` of `HTuple` is recursive. `get_set` takes `[DecidableEq (FinHTuple s)]` (there is no
  global instance, and `set` needs none). At a literal index and a parameter value `set` is one
  constructor (the `inline` marker of the generated `ofFn` is accepted); at a run-time index it is a
  `Nat.decEq` tree, one comparison per component. With an owned argument the compiler reuses it when
  unshared (an `isShared` `case`, still one `ctor_`).
- **Contractions (s4).** Written on `x[i]`, `A[i, j]`, `⊞` and `unrolledSum` with only the scalar
  classes used; `norm` is `ROps.sqrt (dot x x)`. `ddot` goes through a vector of row sums (`⊞ i =>
  unrolledSum …` then `unrolledSum`) instead of a nested `unrolledSum`: the nested form inlines the
  18-alternative inner sum into each of the 136 unrolled outer terms and the generic definition took
  190 s to compile (and exceeded the default heartbeat limit); the compiled code at a literal shape is
  the same.
- **`det` and `inv` (s6, s7).** See the two items under `## Phase 2 decisions` above: the dispatch
  `detUnrolled` over `0 | 1 | 2 | 3 | 4 | n + 5` (the compiler does not unroll a recursion at a `Nat`
  literal), the first-row expansion by `unrolledAltSum` (no sign multiplications), `inv` as the adjugate
  times `1 / det A` with `r` and `-r` computed once and the sign chosen by the parity `&&& 1` of the
  literal index (one `Float.neg` in all).
- **Laws and specs (s5, s8).** The elementwise image laws need only the scalar operation (floats
  included); the exact contraction laws are under `CommRing`/`Field`, through `unrolledSum_eq_sum`. The
  ℝ specs are the generic laws at `R = ℝ`, plus `inner_real`/`norm_real` through `EuclideanSpace`
  (`toEuclidean x := WithLp.toLp 2 x.toVec`); `isUnit_toMatrix_real` gives `IsUnit` from `A.det ≠ 0`.
- **Conventions for later code and tests.**
  - In generic definitions annotate the sum binders (`fun (j : Fin n) => …`, and likewise in test
    wrappers, `fun (i : Fin 2) => x[i] * y[i]`): otherwise `n` is undetermined and `x[i]` does not
    elaborate.
  - Write `STensor.dot` in `simp` lists and wherever `NumLean.Tensor` is open: unqualified `dot` is
    ambiguous with `Tensor.dot` when the arguments are not typed. `norm` inside the namespace does not
    clash with Mathlib's.
  - IR checks use `@[noinline]` wrappers with borrowed tensors (`@&`). With an owned tensor the compiler
    reuses it when unshared and adds an `isShared` `case`, so such wrappers are checked only for one
    `ctor_` and the absence of closures, `Nat.`, `HTuple`.
  - A test that needs an `STensorOps` family for another scalar (ℚ) declares it as a module-local
    instance (`local instance : STensorOps ℚ (fun s => FinHTuple s → ℚ)`), so importers of `Tests` get no
    new global instance.
  - Use `const`, not `ofFn fun _ => c`, for fills; a constant summand in `unrolledSum` at `n ≥ 2` is
    unsupported, as with `ofFn` (documented in `Sum.lean`).
  - Do not raise the heartbeat limit: if a generic definition needs it, restructure it (as `ddot`).

## Phase 3: Benchmarks and documentation [done]

- Rebuild PR #11's FEM quadrature-point and FMM P2P benchmarks on this API (today's `R^[3]`/`R^[3,3]`
  against `STensor` in packed buffers) and record the table; no regression against PR #11's version 3
  numbers beyond noise.
- README section (the design, the instances, the laws split, the generator), and a "For SciLeanFMM A6"
  section mapping `VecOf`/`Float3`/`ofCoords`/`toCoords` to the new API.

**Exit criterion:** benchmarks and docs recorded; build passes.

## Phase 3 results [done]

Status: **done** (2026-10-25). Benchmarks `Benchmarks/STensor/{Common,FemQuad,P2P}.lean` (executables
`stensorFemBenchmark`, `stensorP2PBenchmark`) with the combined table and the verdict below (version 4
at 0.60–0.66 of version 3 for FEM and 0.90–0.92 for P2P: no regression); the section `## Small static
tensors (\`STensor\`)` of `NumLean/Interfaces/README.md`; the section `## For SciLeanFMM A6` at the end
of this note, with its test `Tests/STensorFmmMigration.lean`.

### Benchmark: FEM quadrature

Module `Benchmarks/STensor/FemQuad.lean` (namespace `Benchmarks.STensor.FemQuad`), executable
`stensorFemBenchmark`; the helpers (`F3`, `F9`, their `HasFlatRepr`, `timeRotating`, `loadavg`,
`padRight`, `fmt`) are in `Benchmarks/STensor/Common.lean`. Rebuilt from PR #11
(`git show forge/plan/stensor-plan:Benchmarks/STensor/FemQuad.lean`): the module docstring, `Q = 4`,
`jacobian`, `axpy`, `lcg`, `unit`, `mkNodes`, `mkTable`, `checksum` and versions 1–3 are PR #11's,
with the arithmetic unchanged; version 4 is new.

**Kernel.** `n` linear tetrahedra, packed, 12 scalars each (node `a` at `12 e + 3 a`), and `Q = 4`
quadrature points with the reference gradients `∇̂Nₐ(ξ_q)` (`12 q + 3 a`) and the weights (at
`48 + q`). Per element and point: `J = Σₐ xₐ ⊗ ∇̂Nₐ`, `det J` (first-row expansion),
`J⁻¹ = adj J * (1 / det J)`, `gₐ = J⁻ᵀ ∇̂Nₐ`, `accₐ += (w_q det J) • gₐ`; after the last point the
four `accₐ` are written to the packed output. The figure is ns per (element, point) pair.

**Versions.**
1. Today's `Float^[3]`/`Float^[3,3]` (`⊞`, `J[i, j]`, `Tensor.matVecMul`, tensor `+` and `•`).
2. `F3`/`F9` returned by value from `@[noinline]` per-point kernels.
3. `F3`/`F9` read from the packed buffers with `HasFlatRepr.get`, everything `@[inline]`, the 12
   accumulator components as the point loop's state (a continuation), nodes re-read at every point.
4. `V4.femQuad` on the `STensor` API, no hand-written offsets and no closed forms:
   `X D out : Tensor (STensor Float h(4, 3)) (Fin _)`, `w : Float^[Q]`. Element loop `Fin.foldl n`
   with `let Xe := X[e]` read once per element; point loop **`Fin.foldl Q`** with an
   `STensor Float h(4, 3)` accumulator starting at `0`; per point `let Dq := D[q]`,
   `let J := Xe.transpose.matMul Dq`, `acc + (w[q] * J.det) • Dq.matMul J.inv` (the generic `det`
   and `inv` of `Det.lean`); then `out.set e acc`. `V4.run` wraps the output buffer as `⟨out, h⟩` and
   returns `.data`; in `main`, `X` is `⟨xs, _⟩` over the node buffer of versions 2 and 3 (no copy),
   and `D`, `w` are split from the table outside the timed region.

Differences from PR #11's version 4: there is no `foldRangeK` (a plain `Fin.foldl` instead), no
`det3`/`inv3`/`matmul` (the dimension-generic `det`, `inv`, `matMul`), and the accumulator is an
`STensor` object updated in place (PR #11's fold carried it as scalar state).

**Checksums.** Equal bit for bit (`checksums equal: true`): the products of `Dq.matMul J.inv` are
version 3's `J⁻ᵀ i j * dₐ j` with the factors swapped; `inv` forms `minor * (-r)` where version 3
forms `cofactor * r` with `minor = -cofactor` (exact in IEEE); `det` and `matMul` are
left-associated like version 3.

**C findings** (`.lake/build/ir/Benchmarks/STensor/FemQuad.c`).
- Point loop: `Fin.foldl.loop` specialized to `…V4_femQuad_spec__0`, a `goto _start` loop. The
  element's 12 node coordinates are passed to it as 12 `double` arguments (the compiler unboxed
  `Xe`: no constructor for it, and the element loop reads the nodes as 12 loads). `Dq` is 12 loads
  from `D`, no constructor; `J`, `J.inv` and `Dq.matMul J.inv` are straight-line code in registers
  (no constructor). The accumulator is read with 12 `lean_ctor_get_float` and rebuilt with 12
  `lean_ctor_set_float` into the same object when it is exclusive (`lean_is_exclusive`); the only
  `lean_alloc_ctor` is in the shared branch, taken at the first point of each element, since the
  initial `0` is a persistent constant (`lean_obj_once`). So: one allocation per element, none per
  point.
- Element loop: `…V4_femQuad_spec__1___redArg`, a `goto _start` loop; 12 loads of `X`, the call of
  the point loop, 12 in-place byte-array writes (`lean_is_exclusive` check each, as in version 3's
  write), then `lean_dec_ref` of the accumulator.
- Neither loop has `lean_alloc_closure`, `lean_apply_` or `lean_box_float`.

Per point (version 3: the `q < Q` path of `V3.run.qloop`, without the final write; version 4: the
body of `spec__0`):

| per point | version 3 | version 4 |
|---|---|---|
| `lean_float_mul` | 115 | 115 |
| `lean_float_add` | 64 | 64 |
| `lean_float_sub` | 11 | 10 |
| `lean_float_negate` | 0 | 1 |
| `lean_float_div` | 1 | 1 |
| `lean_float_once` (the literal `1`) | 1 | 1 |
| buffer reads (`lean_sarray_cptr`) | 25 (12 nodes, 12 gradients, 1 weight) | 13 (12 gradients, 1 weight) |
| `lean_nat_add` | 25 | 1 |
| `lean_nat_mul` | 1 | 1 |
| `lean_nat_dec_lt` / `lean_nat_dec_le` | 2 / 1 | 1 / 0 |
| `lean_nat_shiftr`, `lean_byte_array_size` | 1, 1 | 0, 0 |
| `lean_unbox` / `lean_usize_of_nat` (offsets) | 25 / 0 | 1 / 1 |
| accumulator `lean_ctor_get_float` / `lean_ctor_set_float` | 0 / 0 (12 `double` arguments) | 12 / 12 |
| `lean_alloc_ctor` | 0 | 0 (1 per element, shared path) |
| `lean_dec` | 34 | 4 |

The float operations agree except that the generic `inv` forms `-r` once (one `lean_float_negate`)
and reuses `det`'s first-row minor `J₁₀ J₂₂ - J₁₂ J₂₀` as it is (times `-r`), where version 3
subtracts once more for its negation `J₁₂ J₂₀ - J₁₀ J₂₂` (one `lean_float_sub` fewer); version 3 recomputes
the offsets of all 25 reads in `Nat` and checks the table bounds at every point, version 4 computes
one `USize` offset per point and has the bounds in the types. Version 4 keeps the accumulator in
memory (12 loads and 12 stores per point) where version 3 keeps it in registers.

**Commands.**
```
lake build stensorFemBenchmark
LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/stensorFemBenchmark [trials [n [reps]]]
```
(defaults: 11 trials, `n = 4096`, 20 repetitions). Timings: `### Combined benchmark table` below.

### Benchmark: FMM P2P

Module `Benchmarks/STensor/P2P.lean` (namespace `Benchmarks.STensor.P2P`), executable
`stensorP2PBenchmark`; helpers from `Benchmarks/STensor/Common.lean`. Rebuilt from PR #11
(`git show forge/plan/stensor-plan:Benchmarks/STensor/P2P.lean`): the module docstring (updated),
`leaf`, `NNear`, `PotGrad`, `nearLeaf`, `leafEnd`, `write4`, `lcg`, `unit`, `mkInputs`, `checksum`
and versions 1–3 are PR #11's, with the arithmetic unchanged; version 4 is new.

**Kernel.** `n` points in leaves of `leaf = 32`; the near list of leaf `L` is the `NNear = 6` leaves
`(L + o) mod nLeaf`. For every target `z` and source `x` of its near leaves with charge `qₖ`:
`d = z - x`, `r2 = (dx² + dy²) + dz²`, skipped if `r2 = 0` (the coincident point); otherwise
`r = √r2`, `tt = qₖ * (1 / r)`, `t3 = tt / r2`, `pot += tt`, `g -= t3 • d`. The four results
`pot gx gy gz` are written at `4 t` of a packed output. The figure is ns per (target, source) pair,
`n * leaf * NNear` pairs per repetition (the skipped point counts).

**Versions.**
1. `(Float^[3])^[n]` points, `Float^[n]` charges, a `Float^[3]` gradient updated with tensor `-`
   and `•`.
2. `Tensor F3 (Fin n)`; a `@[noinline]` per-target kernel returns a `PotGrad` by value.
3. `Tensor F3 (Fin n)` read as `.x .y .z`; one tail-recursive function on the scalars
   `o k e pot gx gy gz`, the four results written at its end.
4. `V4.near`/`V4.go` on `P : Tensor (STensor Float h(3)) (Fin n)`, `q : Float^[n]`: version 1's
   structure with `STensor Float h(3)` in place of `Float^[3]` and no `foldRangeK` (it does not exist
   here): a tail-recursive `partial def` over the near leaves (`o`) and their sources (`k`). Per
   source `let d := z - P[k]`, `let r2 := d.dot d`, skip if `r2 == 0`, else `r`, `inv := 1 / r`,
   `tt := q[k] * inv`, `t3 := tt / r2`, `near … (pot + tt) (g - t3 • d)`.
   **State: `pot : Float` and `g : STensor Float h(3)`** (two parts, not one `STensor Float h(4)`:
   `pot` is then an unboxed `double` argument and only the three gradient components live in the
   accumulator object); `g` starts at `0`. The four results are written with `write4` at the end of
   the loop, as in version 3. The points are `STensor.ofTensors` of version 1's
   `(Float^[3])^[n]`; the driver asserts that `.data` is the same buffer (`ptrAddrUnsafe`,
   `sameBuffer`) and stops otherwise.

**Form of the kernel (allocations).** With `z : STensor Float h(3)` as an argument of `near`, the C
had one `lean_alloc_ctor` per target in `V4.go` (the box of `z`, since `near` is a non-inlined
recursive function) besides the one of the accumulator. So the target is passed as three
coordinates `z0 z1 z2 : Float` (read in `go` as `z[0] z[1] z[2]` of `P[t]`), and `near` rebuilds
`z : STensor Float h(3) := ⊞ i => match i.val with | 0 => z0 | 1 => z1 | _ => z2` in its body; the
compiler fuses the rebuilt constructor with the subtraction (no object, the subtraction takes the
doubles directly). No library code was changed.

**Checksums.** Equal bit for bit (`checksums equal: true`): `d.dot d` is `(d₀d₀ + d₁d₁) + d₂d₂` like
version 3's `dx*dx + dy*dy + dz*dz`, `t3 • d` is `t3 * dᵢ`, the order of `inv`, `tt`, `t3` is
version 3's.

**C findings** (`.lake/build/ir/Benchmarks/STensor/P2P.c`).
- `V4.near` is one `goto _start` loop (the near-leaf step and the source step are both jumps back
  to `_start`); `V4.go` is a `goto _start` loop calling `V4.near` once per target.
- No `lean_alloc_closure`, `lean_apply_`, `lean_box_float` in either.
- The only `lean_alloc_ctor` is in `V4.near`'s shared branch of the accumulator update
  (`lean_is_exclusive(g)` fails for the persistent initial `0`, a `lean_obj_once` constant, so the
  first source of each target allocates a fresh `g`; after that the update is in place). That is one
  allocation per target, none per pair and none per near leaf. `V4.go` has none. (PR #11's nested
  `foldRangeK` allocated once per leaf.)
- Per pair, the accumulator is `3` `lean_ctor_get_float` and `3` `lean_ctor_set_float` into the same
  object; `pot` is in a register.

Per pair (the non-skipped path; version 3: the `k < n` branch of `V3.near`, version 4: the same
branch of `V4.near`):

| per pair | version 3 | version 4 |
|---|---|---|
| `lean_float_mul` | 7 | 7 |
| `lean_float_add` | 3 | 3 |
| `lean_float_sub` | 6 | 6 |
| `lean_float_div` | 2 | 2 |
| `sqrt` | 1 | 1 |
| `lean_float_beq`, `lean_float_once` (the literals `0`, `1`) | 1, 2 | 1, 2 |
| buffer reads (`lean_sarray_cptr`) | 4 (3 coordinates, 1 charge) | 4 |
| `lean_nat_add` (offsets, `k + 1`) | 3 | 1 |
| `lean_nat_mul` | 1 | 1 |
| offset conversions `lean_unbox` / `lean_usize_of_nat` | 4 / 0 | 1 / 1 |
| `lean_dec` | 4 | 2 |
| accumulator `lean_ctor_get_float` / `lean_ctor_set_float` | 0 / 0 (4 `double` arguments) | 3 / 3 |
| `lean_alloc_ctor` | 0 | 0 (1 per target, shared path) |

The FP operations are identical. Version 4 does one offset computation (`3 k` once, then `+1`,
`+2` in `USize`) where version 3 does `lean_nat_add` and `lean_unbox` per coordinate; version 4
keeps three gradient components in memory (3 loads and 3 stores per pair) where version 3 keeps all
four in registers. The loop is bound by the `sqrt` and the two divisions.

**Commands.**
```
lake build stensorP2PBenchmark
LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/stensorP2PBenchmark [trials [n [reps]]]
```
(defaults: 11 trials, `n = 4096`, 3 repetitions). Timings: `### Combined benchmark table` below; a
short run under load (`3 1024 1`, load about 5–8) had version 4 at 0.93× version 3's time, which is
not a recorded result.

### Combined benchmark table

These runs were made in the session of the reverted attempt `96c92c5` (phase-3/s4), after about 2 h
of waiting for the gate; that session then hit the program's 2 h agent limit, and the binaries of
this commit have the same sha256 (checked again on 2026-10-25).

Measured 2026-10-25, 03:12–03:19 CET, on the owner's i7-1280P, power profile `power-saver`.

**Build.** Binaries from `lake build stensorFemBenchmark stensorP2PBenchmark` at commit `6e44292`
(phase-3/s3); the hashes were the same before and after the runs:
- `stensorFemBenchmark`: sha256 `121cacf0612d31cad9d9e7844c7cf2e534eeecb025ebc9491076f7f97a476de5`.
- `stensorP2PBenchmark`: sha256 `f93ba8fe5b5e1a238f78a306bc6e807137dc0489fb283dc9e07aab961a0e926b`.

**Run command.** At the defaults (11 trials, `n = 4096`, 20 repetitions for FEM, 3 for P2P),
each run under `/usr/bin/time`:
```
LD_LIBRARY_PATH=.lake/build/lib /usr/bin/time taskset -c 11 .lake/build/bin/<exe>
```

**Gate.** Before every run: 1-minute load below 6, and `/proc/stat` over 3 s with CPU 11 below 5%
busy and CPU 10 (its sibling thread) below 15% busy.
- This is a deviation from the planned protocol, which asked for CPU 10 to be idle. In every
  quiet window of that night (load 1.5–4) CPU 10 stayed 7–13% busy; a browser process, which was
  not touched, had a thread on it. CPU 11 stayed at 0–0.3%.
- The criterion is a same-run ratio of versions timed alternately (`timeRotating`), so a load on
  the sibling thread falls on every version alike.
- The gate failed for about 2 h (load 10–25 from other agentcall builds) before the first run.

**Runs.** FEM and P2P alternated, 4 runs each. All 8 were accepted and none was discarded: every
run printed `checksums equal: true`, and wall time is within 0.3 s of user + sys, so there was no
suspend (`journalctl` shows no suspend in that window either). "CPU 10 / 11" is the busy
percentage of the gate check just before the run.

FEM, ns per (element, quadrature point), with the ratio to version 3:

| run | start | load start → end | CPU 10 / 11 | wall / user / sys (s) | v1 | v2 | v3 | v4 | v4 / v3 |
|---|---|---|---|---|---|---|---|---|---|
| F1 | 03:12:48 | 3.87 → 3.58 | 7.4 / 0.3 | 8.28 / 8.00 / 0.08 | 1541.80 (21.14) | 187.19 (2.57) | 72.93 | 47.79 | **0.66** |
| F2 | 03:15:01 | 3.23 → 3.20 | 10.4 / 1.7 | 8.83 / 8.80 / 0.02 | 1962.82 (20.97) | 232.71 (2.49) | 93.60 | 58.53 | **0.63** |
| F3 | 03:16:53 | 3.04 → 3.34 | 12.9 / 0.0 | 8.60 / 8.58 / 0.02 | 1831.34 (20.73) | 219.15 (2.48) | 88.33 | 56.57 | **0.64** |
| F4 | 03:18:43 | 2.43 → 2.59 | 12.3 / 0.7 | 8.78 / 8.75 / 0.02 | 1847.16 (20.20) | 226.21 (2.47) | 91.43 | 54.60 | **0.60** |

P2P, ns per (target, source) pair, with the ratio to version 3:

| run | start | load start → end | CPU 10 / 11 | wall / user / sys (s) | v1 | v2 | v3 | v4 | v4 / v3 |
|---|---|---|---|---|---|---|---|---|---|
| P1 | 03:12:59 | 3.37 → 3.37 | 11.3 / 0.0 | 3.97 / 3.66 / 0.10 | 75.70 (6.28) | 13.06 (1.08) | 12.06 | 10.88 | **0.90** |
| P2 | 03:15:13 | 3.20 → 3.26 | 11.1 / 0.0 | 3.88 / 3.85 / 0.02 | 89.28 (6.01) | 15.77 (1.06) | 14.84 | 13.56 | **0.91** |
| P3 | 03:17:50 | 2.55 → 2.55 | 8.8 / 0.0 | 3.77 / 3.74 / 0.02 | 88.81 (6.25) | 15.59 (1.10) | 14.20 | 13.13 | **0.92** |
| P4 | 03:19:18 | 2.52 → 2.48 | 11.5 / 0.0 | 3.60 / 3.58 / 0.01 | 86.88 (6.28) | 15.12 (1.09) | 13.84 | 12.78 | **0.92** |

(The loads are the benchmark's own `load at start` / `load at end` lines.)

PR #11's recorded figures, for reference:

| | version 3 | version 4 | v4 / v3 |
|---|---|---|---|
| FEM (ns per point) | 77.34–93.8 | 61.88–72.62 | 0.75–0.93 |
| P2P (ns per pair) | 11.10–16.0 | 10.79–12.23 | 0.90–1.03 |

### Verdict

**Criterion.** "No regression against PR #11's version 3 beyond noise" is judged on the same-run
ratio of version 4 to version 3, not on absolute times. Version 3 is the same code as PR #11's
version 3, and absolute times move about ±15% between sessions (the P-core clock follows the
package power shared with the builds). The criterion holds for a kernel when that ratio is at
most 1.05 in the median of the runs and at most 1.10 in every run. The same-run noise of the
alternating ratio on this machine is 1–5%.

**It holds for both kernels.**

**FEM.**
- Ratio 0.60–0.66, median 0.635: version 4 is about 35% faster than version 3, far outside the
  noise band.
- Absolute figures: version 3 ran at 72.93–93.60 ns; runs F2–F4 are inside PR #11's range
  (77.34–93.8), and F1 is 6% below it (the session's clock, as for P2P). Version 4
  ran at 47.79–58.53 ns, below PR #11's version 4 (61.88–72.62); its ratio is also lower than
  PR #11's (0.75–0.93).
- This matches the per-point C counts of the FEM section: the float operations are the same
  (115 mul, 64 add, one `sub` traded for one `neg`). But version 3 re-reads the 12 node
  coordinates at every point, with a `lean_nat_add` and a `lean_unbox` per read and the table
  bounds tested at every point (25 buffer reads, 25 `lean_nat_add`). Version 4 reads the nodes
  once per element and has one `USize` offset per point (13 reads, 1 `lean_nat_add`). Its 12
  accumulator loads and stores per point cost less than that.

**P2P.**
- Ratio 0.90–0.92, median 0.915: version 4 is about 8% faster than version 3.
- Absolute figures: version 3 ran at 12.06–14.84 ns, inside PR #11's range (11.10–16.0).
  Version 4 ran at 10.88–13.56 ns. Only run P1 is inside PR #11's version 4 range
  (10.79–12.23); runs P2–P4 are above it, but version 3 was slow in the same runs (13.84–14.84 ns),
  so this is the session's clock, not the code. The ratio is at the low end of PR #11's
  (0.90–1.03).
- The P2P section's counts show identical float operations per pair, with fewer `Nat` offset
  operations in version 4 (1 `lean_nat_add` and 1 `lean_unbox` against 3 and 4) and 3 accumulator
  loads and stores. The loop is bound by the `sqrt` and the two divisions.

**Other versions.** Version 1 (today's `Float^[3]`/`Float^[3,3]`) is 20–21× version 3 for FEM and
6.0–6.3× for P2P. Version 2 (structures by value) is 2.5× and 1.06–1.10×. Against version 4,
version 1 is 32–34× (FEM) and 6.6–7.0× (P2P) slower (the README's `### Using it in hot code` quotes
both, always naming the version they are relative to).

No kernel or library change was needed.

## For SciLeanFMM A6

How SciLeanFMM's local vector types (`SciLeanFMM/Impl/VecOf.lean`, `Impl/Real.lean`; row A6 of
`NUMLEAN_GAPS.md`; the rows on `Float3` and on scalar-state kernels of `PERFORMANCE.md`) map to this
branch's `STensor` API, so that FMM can switch in its own plan. FMM is not edited. **Every NumLean-side
form below is elaborated in `Tests/STensorFmmMigration.lean`** (imported by `Tests.lean`), with `#guard`s for
the values and `rfl` for the zero-copy conversions; the forms at `ℝ` are `noncomputable`.

| FMM | NumLean | notes |
|---|---|---|
| `class VecOf R dim V` (`V` an `outParam`) | no class per dimension: `{Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]` and the type `STensor R h(dim)` | Code generic in `dim` elaborates (test: `comp`, `ofComps`, `dist`, `normSq`, `childCenter`, `dotBy` at a variable `dim`). Annotate the sum binders, `STensor.unrolledSum fun (i : Fin dim) => a[i] * b[i]`: otherwise `dim` is undetermined. The scalar classes are no longer fields of `VecOf`: `STensor.norm` needs `[ROps R]`, `dot` and `normSq` only `[Add R] [Mul R] [Zero R]`, `+`/`-`/`•` the one operation each. A kernel generic in `dim` must be `@[inline]` to be compiled at the literal `dim` of its caller (`axpyMv` in `Tests/STensorLinAlgExit.lean`) |
| `Float3` (`@[unbox]`, fields `x y z`) | `STensor Float h(3)`, which is `NumLean.STensor.Float64.T3` (`rfl`) | `p.x` becomes `p[0]` (a numeral; it folds to one field read, `Tests/STensorExit.lean`). `@[unbox]` has no effect on a three-field structure (`## Measured facts`): `Float3` was already a heap object with unboxed fields, as `T3` is. FMM's `Float3.comp` with a `Nat` match is the slow form `PERFORMANCE.md` measured (8.8–9.4 against 5.9–6.8 ns per element for `.x .y .z`); `p[i]` at a run-time `i` is a dispatch of the same kind, so hot code reads numerals. `STensor` is not reducible: `p.x0` does not elaborate, write `p[0]` |
| `Float32x3` (named in the A6 row, not defined in FMM's code) | `STensor Float32 h(3)` = `NumLean.STensor.Float32.T3` (`rfl`) | the same code at `Float32` (test: `sumXYZ32`, `dist`) |
| `VecOf ℝ 3 (EuclideanSpace ℝ (Fin 3))` (`instVecOfReal3`, `euclidean3Equiv`) | `STensor ℝ h(3)` = `FinHTuple h(3) → ℝ` (`rfl`) | The Euclidean view is `STensor.toEuclidean`, with `norm_real : x.norm = ‖x.toEuclidean‖`, `rnorm_real`, and `inner_real : inner ℝ x y = inner ℝ x.toEuclidean y.toEuclidean` (`STensor.dot x y` is that through `STensor.inner_eq_dot`). Caveat: `STensor ℝ s` has no `Norm` of its own, and `‖x‖` on the unfolded function model `FinHTuple s → ℝ` would be the sup norm of `Pi`, not FMM's Euclidean norm; state norms through `toEuclidean`. `Inhabited (STensor ℝ h(3))` is not found either (`STensor` is not reducible, so Mathlib's `Pi` instance does not apply; see the `Inhabited` row) |
| `comp p i` (`Fin dim → R`) | `p[i]` | simp rewrites `p.get (ix1 i)` to `p[↑i]`; `p[i]` at `i : Fin 3` elaborates for `Float`, `Float32` and `ℝ`; a `Nat` index needs `i < 3` (`p[i]` with `h : i < 3` in the context); `p.get (FinHTuple.ix1 i)` is the unabbreviated form (`rfl`) |
| `ofComps f` | `⊞ i => f i` (expected type `STensor R h(dim)`) or `STensor.ofFn1 f` | The two are `rfl`-equal (test: `ofComps`, `ofComps'`). A fill `⊞ _ => c` is `STensor.const c`, which is also what `0` is: never `STensor.ofFn1 fun _ => c`, which does not compile at a covered shape (`Ops.lean`) |
| `+`, `-` | `+`, `-` | `[Add R]`, `[Sub R]`; the instances are on `STensor R s` |
| `smul s a` | `s • a` | `SMul R (STensor R s)`, `[Mul R]` |
| `dot a b`, `normSq v`, `norm v` | `STensor.dot a b`, `STensor.dot v v`, `STensor.norm v` | `norm` needs `[ROps R]` (`ROps.sqrt`). The sum is left-associated, so `a.x * b.x + a.y * b.y + a.z * b.z` is reproduced bit for bit (test: `toBits` guard). Write `STensor.dot`, `STensor.norm` qualified where `NumLean.Tensor` is open (`Tensor.dot` is ambiguous) |
| `Inhabited`, `Zero` (`instance : Inhabited Float3 := ⟨⟨0, 0, 0⟩⟩`) | `0` (`STensor.instZero`, `[Zero R]`) | **Gap:** NumLean has no `Inhabited (STensor R s)`, at `Float` and at `ℝ` alike (`inferInstance` fails; `Tests/STensorFmmMigration.lean` asserts it with `synthInstance?`, so adding the instance breaks that test and this row). FMM declares `instance : Inhabited (STensor Float h(3)) := ⟨0⟩` locally (test: `local instance`), or asks NumLean for a generic `[Zero R] : Inhabited (STensor R s)`; adding it is not part of Phase 3 |
| `instHasDefaultFlatReprFloat3`, `instHasFlatReprFloat3` (hand-written) | the library instances `HasDefaultFlatRepr (STensor Float h(3)) (Buffer Float)` and `HasFlatRepr (STensor Float h(3)) Ks 3` for any `ArrayType Ks Float` | Both found by `inferInstance`, also at `Float32` and `ℝ` (test: `HasDefaultFlatRepr (STensor ℝ h(3)) (Array ℝ)`, `HasFlatRepr (STensor ℝ h(3)) Ks 3`). FMM deletes its own instances, `Float3.comp`, `Float3.block` and the proofs; the reads are straight-line loads and the writes one store per component (`Tests/STensorFlatRepr.lean`) |
| `instHasFlatReprEuclidean3`, `instHasDefaultFlatReprEuclidean3`, `euclidean3Equiv` | the same instances at `ℝ`, default storage `Array ℝ` | noncomputable, which is fine at `ℝ`; `euclidean3Equiv` is no longer needed for storage |
| `VecOf.ofCoords x`, `VecOf.toCoords v` | `STensor.ofTensors x`, `STensor.toTensors v` | `(STensor.ofTensors x).data = x.data` and `(STensor.toTensors v).data = v.data` by `rfl`, at `Float`, `Float32` and `ℝ`; they are mutually inverse by `rfl`. The sharing at run time is checked with `ptrAddrUnsafe` (test: `checkSame`; also `Tests/STensorConvert.lean`, and the P2P benchmark asserts it). `toTensors` needs its target type, since `J` is implicit: `(STensor.toTensors v : (Float^[3])^[n])`. The element law `(ofTensors t)[i] = ofTensor t[i]` is `getElem_ofTensors`, for every scalar |
| `CellPoint.ofVecOf`, `vecChildCenter`, `instCellPointFloat3`, `instCellPointReal3` | FMM-side: rewrite on the `STensor` operations | `comp := fun p k => p[k]`, `dist a b := STensor.norm (a - b)`, `childCenter` with `c + ⊞ k => …` (test: `dist`, `childCenter`, at a variable `dim`); `CellPoint` itself is FMM's class and is not elaborated here |
| hand-written scalar-state kernels (`nearGo`, `nearGoK`, `p2pK`) | a plain tail-recursive loop (or `Fin.foldl`) with an `STensor` accumulator | Test: `nearGo` (state `pot : Float` and `g : STensor Float h(3)`, `g - t3 • d`) and `centroid` (`Fin.foldl n (fun acc k => acc + P[k]) 0`). The full kernel is `V4.near` in `Benchmarks/STensor/P2P.lean`: the accumulator is updated in place (one allocation per target, on the shared path), and it ran at **0.90–0.92** of the time of the hand-written scalar-state version 3 (`### Combined benchmark table`). Pass the target as three `Float`s, not as an `STensor` argument of the recursive function (that boxes it once per target). There is no continuation-passing `foldRangeK` in this API; the `kont` of `p2pK` is the code after the loop |

**Checklist for FMM's plan.**

1. Bump NumLean to the revision that has `STensor` (the revision of this branch).
2. Replace the types and instances: `Float3` by `STensor Float h(3)` (`p.x .y .z` by `p[0] p[1] p[2]`),
   `VecOf` by `[STensorOps R Rs]` with `STensor R h(dim)`, the `Inhabited` instance by a local one,
   the `ℝ` instances by `STensor ℝ h(3)`; delete `instHasFlatReprFloat3`,
   `instHasDefaultFlatReprFloat3`, `instHasFlatReprEuclidean3` and `euclidean3Equiv`.
3. Replace `VecOf.ofCoords`/`toCoords` by `STensor.ofTensors`/`toTensors` (annotate the target type
   of `toTensors`).
4. Port the kernels to plain loops with an `STensor` accumulator; annotate the binders of sums, use
   `0`/`STensor.const` for fills, mark generic kernels `@[inline]`, and qualify `STensor.dot` and
   `STensor.norm`.
5. State norms at `ℝ` through `toEuclidean` (`norm_real`, `inner_real`), not through `‖x‖`.
6. Rerun FMM's IR checks (no `lean_alloc_ctor`, `lean_box_float`, `lean_alloc_closure`, `lean_apply`
   in the specialized loops, at most one allocation per target) and benchmarks (`fmmtest 3d points`,
   `3d styles`).
7. Close the A6 row in `NUMLEAN_GAPS.md` (as for A5: "FIXED upstream in NumLean …" with the revision).

## Review round 1 (PR #16, owner 2026-10-25): x[i] is the simp normal form

Decision (the four points of the review). In Lean core `x[i]` with `i : Nat` is the simp normal
form (`Array.get_eq_getElem`, `Fin.getElem_fin`); the first design did the opposite.

1. **Direction reversed.** `getElem_eq_get`, `getElem_fin_eq_get`, `getElem_nat_eq_get`,
   `getElem_fin₂_eq_get`, `getElem_nat₂_eq_get` lost `@[simp]` (plain `rfl` theorems for `rw`). New
   simp lemmas: `get_eq_getElem` (`x.get i = x[i]`, general `FinHTuple s`), `get_ix1`/`get_ix2` and
   `getElem_ix1`/`getElem_ix2` (to `Nat` indices).
2. **`Fin` indices simp to `Nat` indices**: `getElem_fin` (rank 1), `getElem_fin₂` (rank 2).
3. **Componentwise laws in `x[i]` form**, `Nat` form at ranks 1 and 2 and `FinHTuple` form at a general
   shape; the `get`-form laws are removed. `STensorOps.get_ofFn`/`ofFn_get`/`get_const` stay as the
   class's laws. At rank 2 the bounds `i < m`, `j < n` are separate side conditions: simp proves them
   for `↑i` of a `Fin` and for literals, `simp [hi, hj]` otherwise.
4. **Tests** for the normal form.

New lemma names per module:

| module | names |
|---|---|
| `GetElem` | `get_eq_getElem`, `getElem_ix1/ix2`, `get_ix1/ix2`, `getElem_fin`, `getElem_fin₂`, `getElem_ofFn`/`_nat`/`_nat₂`, `getElem_const`/`_nat`/`_nat₂`, `ofFn_getElem`, `ext` (moved from `Basic`) |
| `Basic` | `get_ofFn`, `get_const` wrappers and old `ext` removed |
| `Ops` | `getElem_zero/add/sub/neg/smul` with `_nat`, `_nat₂`; `getElem_set`, `getElem_set_self`, `getElem_set_of_ne`, `getElem_set_ix1/ix2` |
| `Notation` | `getElem_ofFn1`, `getElem_ofFn2` |
| `Convert` | `getElem_ofTensor` (simp), `getElem_ofTensor_nat/_nat₂`; `get_ofTensor` removed |
| `HasFlatRepr` | `getComp_eq_getElem` (was `getComp_eq_get`) |
| `LinAlg` | `getElem_outer/transpose/matVecMul/matMul` (`Nat` indices) |
| `Matrix` | `getElem_matVecMul_eq_sum`, `getElem_matMul_eq_sum` (were `get_…_eq_sum`); `toVec_apply`, `toMatrix_apply`, `dot_eq_sum`, `ddot_eq_sum` in `x[i]` form |

New test module `Tests/STensorSimpNF.lean` (imported by `Tests.lean`): `by simp` examples for
`(x + a • y)[i] = x[i] + a * y[i]`, `Fin` indices ending in the `Nat` form, `(ofFn f)[i, j]`, `set`,
`outer`, `transpose`, `matVecMul`, `matMul`, and `simp?` guards that the `Nat` laws are used, never
`get`. The other STensor tests state their laws with `x[i]`.

The code, the IR and the benchmarks are unchanged: only theorems, attributes and docstrings changed
(the `sproj`/`ctor_` checks pass as before).

## Merge with master (2026-11-02)

Merged master at `482f424` (C3, C4). Adapted to C4's rules: `card_eq_numel`; `Float64` in
`NumLean/Data/STensor/` and the README section (decision 5; tests and benchmarks keep `Float`, as on
master); the generic `Fin.foldl` sums moved to `NumLean/Mathlib/Data/Fin/Foldl.lean` (rule 7) as
`Fin.foldl_add_eq_sum`, `Fin.foldl_alt_eq_sum`; `getComp_getElem_eq_array_get` deleted for
`Tensor.getComp_getElem_eq_get`. Benchmarks rerun on the merged tree, version 4 against version 3:
0.65 (FEM), 0.91 (P2P), within the table above; machine loaded (load average about 10).

Same day, owner: the maps match `Tensor` (C3). `Matrix.lean` is now `Equiv.lean`: `equivFun` (no
algebra), and under `CommRing`, with the new `instAddCommGroup`/`instModule`, `linearEquivFun`,
`vecEquiv`, `matrixEquiv`. Old → new: `toVec`, `toMatrix` → `vecEquiv`, `matrixEquiv`;
`toVec_matVecMul` → `matrixEquiv_mulVec`; `toMatrix_matMul` → `matrixEquiv_mul`; `toMatrix_inv*` and
`toMatrix_matMul_inv` → `matrixEquiv_*`; the `*_real` forms likewise. Deleted: `toVec_injective`,
`toMatrix_injective` (`.injective`) and the image laws `toVec_add`, `toMatrix_smul`, … (`map_add`,
`map_smul` over a ring; `getElem_add`, `getElem_smul`, … at floats). `toMatrix_transpose`,
`toMatrix_outer` → `matrixEquiv_transpose`, `matrixEquiv_outer`, now under `CommRing`
(`getElem_transpose`, `getElem_outer` at floats). No `euclideanEquiv`: `STensor` has no Mathlib norm.
`Tests/STensorA6.lean` is now `Tests/STensorFmmMigration.lean`. Version 4 against version 3 after this
change: 0.63 (FEM); 0.95, 0.94, 0.92, 0.90, 0.92 (P2P, load average 7 to 11).
