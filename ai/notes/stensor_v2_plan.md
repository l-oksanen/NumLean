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
   `HasFlatRepr`/`HasDefaultFlatRepr`, `Inner`/`RNorm` at rank 1.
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
   specializations proved equal to the generic one): `0`, `+`, `-`, `neg`, `•`, `set` (functional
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
   `transpose`, …) follow from `get_ofFn` and hold for floats too; contraction laws
   (`dot x y = ∑ i, x[i] * y[i]`, `(A.matVecMul v)[i] = ∑ j, A[i, j] * v[j]`, `matMul`, `outer`,
   `det`, `inv`) are theorems with a commutative-ring (resp. field) hypothesis on `R`, so they cannot be
   applied at `Float`.
5. **Representation families.**
   - A **generator** command, `generate_stensor_family NumLean.STensor.Float64 (scalar := Float)
     (storage := Buffer)` (the owner likes this interface; PR #11's generator is the reference), emits
     the per-shape structures of the covered set, the family `Rep` (non-overlapping complete patterns),
     the dispatched `get`/`ofFn` with their laws, the straight-line flat writer for `HasFlatRepr`, and
     the `STensorOps` instance. Nothing else (no fold loops, no sum). Instances for `Float` and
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

## Phase 1: Core type, generator, families

- Items 1, 2, 5, 6, 7 and the componentwise instances of item 1.
- **Exit test:** shape-generic code elaborates with only `{Rs} [STensorOps R Rs]` and the scalar
  operations it uses: `x + a • y` and `x[i]` at a variable `s : Shape r`; `HasFlatRepr (STensor R s) …`
  found at a variable `s`. At `Float`, `h(2)`, `h(3)`, `h(2, 2)`, `h(3, 3)`: `get` at a literal index is
  one field read and `ofFn` one constructor (IR checks).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; exit test and
IR checks pass; elaboration time of the generated families recorded.

## Phase 1 results

Elaboration time of the generated families (2026-10-24, `taskset -c 11`, load average 5–12 from other
builds on the machine). Per part, in CPU seconds with `Elab.async false` (each part includes its proofs,
kernel check and code generation); `Float` and `Float32` agree within noise, two runs each:

| part                                                  | seconds   |
|-------------------------------------------------------|-----------|
| structures with `get` and `ofFn` (32 shapes)          | 2.8–3.6   |
| per-shape lemmas `T….get_ofFn` (32 shapes)            | 1.9–2.4   |
| `Rep`                                                 | 0.2–0.3   |
| dispatched `get`                                      | 2.7–3.0   |
| dispatched `ofFn`                                     | 1.1       |
| dispatched laws `get_ofFn`, `ofFn_get`                | 9.6–11.4  |
| instance                                              | < 0.1     |
| **family total**                                      | 18.5–21.7 |

Module totals per family: `lake env lean --profile` of `Float64.lean` pinned, 24.5 s wall (2.1 s imports,
5.4–6.4 s interpretation of the generator, the two dispatched laws in parallel 10.5–12 s); `lake build` of
`Float64` and `Float32` together unpinned: 19 s wall each, in parallel (60 s CPU for both); pinned to one
core: 54 s for the two. **PR #11: 16–19 s per family**, with more content (fold loops, `unrolledSum`, flat
representation), so this is on par; nothing is saved by the fresh design here. Half of the time is the two
dispatched laws: each match costs about 0.3 s per alternative, because the `rfl` or lemma step unfolds the
dispatched `get` and `ofFn` (matches over all 33 alternatives). If the time matters, the laws are the place
to cut (e.g. stating them per shape only and dispatching in one `match` on a smaller family of alternatives).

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

## Phase 2: Operations written once, laws, ℝ specs

- Items 3 and 4. ℝ specs against Mathlib at the `ℝ` instance: `dot` against `⬝ᵥ`, `matVecMul` against
  `Matrix.mulVec`, `matMul` against matrix multiplication, `trace`, `det` against `Matrix.det`, `inv`
  against `A⁻¹` for invertible `A`, stated readably.
- **Exit test:** `def axpyMv {m n} (a : R) (A : STensor R h(m, n)) (x y : STensor R h(n)) := A.matVecMul (x + a • y)`
  elaborates generically; at `Float` every operation compiles to straight-line code with no allocation
  except the result, at **both** dimension 2 and dimension 3 (IR checks per operation, `det` and
  `inv` included, with the operation counts recorded).

**Exit criterion:** `lake build NumLeanAll Tests` passes; no `sorry`; `#print axioms` guards for the
main theorems; IR checks and operation counts recorded.

## Phase 3: Benchmarks and documentation

- Rebuild PR #11's FEM quadrature-point and FMM P2P benchmarks on this API (today's `R^[3]`/`R^[3,3]`
  against `STensor` in packed buffers) and record the table; no regression against PR #11's version 3
  numbers beyond noise.
- README section (the design, the instances, the laws split, the generator), and a "For SciLeanFMM A6"
  section mapping `VecOf`/`Float3`/`ofCoords`/`toCoords` to the new API.

**Exit criterion:** benchmarks and docs recorded; build passes.
