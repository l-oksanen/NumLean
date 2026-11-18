# Kernels as definitions: no `implemented_by`, no `lcProof` (2026-11-14)

Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record

Second plan of NumLeanSparse, after `sparse_first_pass_plan.md`. The first pass attached 26 run-time kernels with
`@[implemented_by]` to readable reference definitions, and passes `lcProof` for facts the kernels need (about 45
uses). Lean checks neither. The theorems are about the references, the program runs the kernels, and only the
random kernel-against-reference tests connect the two. Those kernels (in-place scatters, `USize` arithmetic, a
width dispatch, radix passes) are exactly the code where subtle bugs hide.

This plan makes the kernel the definition and proves the specification about it. **After the plan, every
theorem of the package is about the code that runs.**

Base: master at `d28b635` (the first pass merged, PR #1). NumLean pin unchanged
(`612b185`). Never `lake update`, never `lake clean`, never build Mathlib. Read `AGENTS.md` first: it binds you.

## Owner decisions (2026-11-14, fixed)

1. **The definition is the implementation.** A public operation is a one-line call to its kernel under
   `Internal/`. Its meaning is a theorem in the same tier-1 file, right below it. There is no reference
   definition that runs nowhere and no `@[csimp]`.
2. **An experiment against NumLean's C5d rule 3.** C5d rule 3 (`NumLean/ai/notes/cleanup_c5_layout_plan.md`)
   says the opposite: the logical definition is tier 1 and the `implemented_by` body is in `Internal/`.
   NumLeanSparse tries the inverted rule; NumLean keeps rule 3 for now. The last phase compares the two and
   gives the owner what is needed to choose one rule for both before the merge. Do not edit NumLean.
3. **The three tiers stay** (`AGENTS.md`, C5d). The template below says what goes in which tier.
4. **No public statement changes**, except that a reference definition whose only role was to be the meaning
   disappears and its theorem takes over. Every theorem of tier 1 and tier 2 keeps its statement. A statement
   that cannot be kept is an owner decision: stop and report.
5. **Run time does not regress.** The IR tests pass unchanged (no boxing, no per-element dispatch, no closures in
   the loops) and the Phase 5 and Phase 6 benchmarks stay within their budget. A proof obligation is discharged by
   a proof, never by a run-time check that the old kernel did not do. If a fact is not available without a new
   check, stop and report it with the cost of the check. The one exception is decision 6.
6. **The size rule (A) (2026-11-14, fixed).** The logic has no `size < USize.size` for `Array` or `Buffer`
   (`NUMLEAN_GAPS.md`), so the width dispatch compares `n` with the closed constant `USize.size` once per call,
   outside every loop, and runs a cold `@[noinline]` formula over `x[i]` where it fails (see the template). This is
   the only run-time check a proof obligation may be discharged by, in every phase; it is one `Nat.decLt` per
   call, and the IR checks allow exactly it. When NumLean gets the lemma, the branch goes.

## The template

```lean
-- Tier 1, `NumLeanSparse/CsrMatrix.lean`
/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of row `i`, in stored order,
from `0`. One pass over the row pointers: gather, multiply, sum. -/
@[inline] def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Internal.matVecMulKernel A x

/-- Entry `i` of `A *ᵥ x` is the fold over row `i`. Exact for every `R`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Internal.getElem_matVecMul A x i

attribute [irreducible] matVecMul
```

The `attribute [irreducible]` comes after the characterizing theorems: a `@[irreducible] def` would block
their `:= Internal.<name>` proofs, which need the one-line unfolding (settled in Phase 1, `foldl`).

- **Tier 1:** the docstring says what the operation means and how it runs (cost, order of additions); the
  definition is one line; the characterizing theorems follow it, proofs `:= Internal.<name>` per C5d rule 2.
  For a `Bool` decision the characterizing theorem is the existing `_eq_true_iff` (`isSorted_eq_true_iff`), and
  the reference `Bool` body goes away. Where the meaning needs a name of its own (for example the result of
  `compress`), that name is a tier-1 `def` used only in statements; say so in its docstring.
- **Tier 2:** unchanged statements. Every proof goes through the tier-1 theorems; no proof unfolds the
  definition. `attribute [irreducible]`, placed after the characterizing theorems, enforces it for
  definitional unfolding; `unfold`, `delta` and `simp [op]` of a
  tier-1 operation appear only in the `Internal/` proof of its characterizing theorems.
- **Tier 3, `Internal/<Topic>/`:** the kernel and the proof of its characterizing theorems, next to each other or
  in `…Spec.lean` beside the kernel file, whichever reads better.
- **Width dispatch without `unsafeStorage`** (done in Phase 1, `Internal/IndexArray/Dispatch.lean`; the size rule
  below is its form): `withStorage` becomes `Quot.lift` of a `match` on `Storage`, with
  the well-definedness obligation "equivalent storages give the same result". That obligation follows from the
  kernel's characterizing theorem on each storage (both sides equal the meaning), so it is not extra work.
  `IndexArray.extract` already lifts this way. The compiled code of a `Quot.lift` is the function on the
  representative, so the IR is the one of today; check it.
- **The size rule (owner decision 6, option (A), 2026-11-14):** `IndexArray.Internal.withStorage x (fun _ => formula)
  (fun s h hn hx => kernel s …) spec` (`Internal/IndexArray/Dispatch.lean`) compares `n` with `USize.size`
  once per call, outside every loop. When `n < USize.size` it runs the kernel, with that fact as the
  hypothesis `hn` and the link `hx : Quot.mk _ (wrap s h) = x` of the store to `x`; otherwise it runs the
  formula over `x[i]`, a named `@[noinline]` cold definition. `withStorage_eq` makes the result the formula,
  so `spec` (the kernel is the formula on every storage) is the whole proof. The IR checks allow exactly
  this one cold branch: one `Nat.decLt` against the closed constant `USize.size`, and one call of the
  formula where it fails (`checkDispatch`, `NumLeanSparseTests/IndexArrayIR.lean`).
- **Invariants instead of `lcProof`:** inside the `Quot.lift` the kernel has the structure's invariants as
  real hypotheses (`pattern.bounded`, `OffsetsValid`, sizes). A kernel that needs a fact the structure does not
  carry gets it from a lemma, or the fact becomes a field; never a fresh run-time check (decision 5).
- **Floats:** characterizing theorems stay at the generality they have today (`[Zero R] [Add R] [Mul R]`, no
  laws). That forces the proof to show the kernel performs the same additions in the same order as the formula,
  which is the exact fact the first pass only claimed in docstrings.
- **Tests:** keep the kernel-against-formula run-time tests (cheap, and they catch a wrong statement); drop the
  mutation checks that existed only because the link was unchecked, when they become redundant.
- **Settled in Phase 2 (operations with an output array or an unchecked-size kernel):**
  * *The fallback wrapper.* A kernel that returns `Option` gets a named `@[specialize]` wrapper
    `<op>Array`: `match kernel … with | some r => … | none => <op>Formula …`. Its theorem is the kernel theorem
    in the `some` case and `rfl` in the `none` case. The function passed to `withStorage` is one call of it. The
    wrapper is generic in the output type or entry type (no wrapper per type, unlike `mapKernel32`); the
    specialiser makes one copy per instance at each call.
  * *Two input arrays.* Nested `withStorage`: the inner dispatch is a named `@[specialize]` definition
    (`positionsInner`) taking the first store and its link, so each outer function is one call. Check it with
    `checkNestedDispatch` (`DispatchCheck.lean`), which has negative tests.
  * *Output type from the size.* Chosen outside the dispatch as `IndexArray.ofFn` chooses: `UInt32` if the bound
    is at most `2 ^ 31` (tested first, so it needs no `USize.size` comparison), `UInt64` if at most `2 ^ 63`,
    `Nat` otherwise. The exactness of `ofNatUSize` is `hμ`, discharged by `IndexInteger.toNat_ofNatUSize_uint32`,
    `toNat_ofNatUSize_uint64_of_le` and `toNat_ofNatUSize_nat`. The `UInt64` discharge needs `bound ≤ USize.size`
    (not `2 ^ 63`, which is false on 32-bit, where `toUSize` truncates). Where the size rule's `hn` gives it
    (`countPointers`, `n + 1 ≤ USize.size`) no test is needed; where it does not (`positions`), an inner test
    runs the formula for a `UInt64` output with a bound above `USize.size`, and the `Nat` output with a bound
    above `USize.size` uses the `Nat`-arithmetic kernel pair (`positionsKernelNat`, else `USize` arithmetic).
  * *`USize` arithmetic.* A product of truncated factors is exact when the product is below `USize.size`
    (`toNat_toUSize_mul_toUSize`, `toNat_affine_toUSize`); the factors need not fit.
  * *Tests.* A test-local `unsafe` helper that runs the kernel through `unsafeWithStorage` and checks `isSome`
    is allowed (tests may keep `unsafe`). A literal size folds the size test into a closed constant;
    `checkDispatchShape` accepts that as the one test. Generic formulas and kernels are specialised at the
    caller, so `checkDispatch` recognises them through their specialised copies.

## Rules

1. After the plan, `NumLeanSparse/` contains no `implemented_by`, no `lcProof`, no `unsafeCast`, and `unsafe`
   only in the foreign views of `Internal/IndexArray/Raw.lean` (the `Buffer` view of a 32/64-bit storage for
   foreign code), which define no logical value. Tests may keep their `unsafe` helpers. A new script
   `scripts/check_trusted.py` lists every remaining `unsafe`, `implemented_by`, `extern` and `lcProof` with its
   file and fails on anything outside an allow-list at the top of the script. Each phase shrinks the list.
2. Laws the proofs need of `IndexInteger` (reading a `UInt32`/`UInt64`/`Nat` store gives the `Nat` entry,
   `USize` conversions below the store size are exact) are stated once in `Internal/IndexArray/IndexInteger.lean`
   as a lawful class or lemmas on the three instances, not re-proved per kernel.
3. Reuse NumLean's proved buffer API (`Buffer.get_set_eq`, `get_set_ne`, `toArray_set`, `get_ofFnInPlace`,
   `get_ofFnBlocksInPlace`) and its fold lemmas. A missing general lemma (a loop that writes in place, a
   scatter) is proved once under `Internal/` and recorded in `NUMLEAN_GAPS.md` with the NumLean file it belongs
   in.
4. Each phase ends with: the build with no warnings, `lake exe` tests, the IR tests unchanged, `check_trusted.py`
   showing the phase's sites gone, and the tier-1 files of the phase readable on their own.
5. Each phase records in this note: the sites removed, proof lines per kernel (kernel lines vs. proof lines), and
   anything that was awkward because the definition is the kernel (for the comparison of Phase 6).

## Phase 1: `IndexArray` (pilot) [done]

- `foldl`, `map`, `isBounded`, `isSorted`, `findSorted`, `isOffsetsValid` (`IndexArray.lean`) to the template.
- `withStorage` safe (`Internal/IndexArray/Dispatch.lean`), and its module docstring rewritten to the new
  template; `unsafeStorage` stays only for `Raw.lean` and tests.
- The `IndexInteger` laws (rule 2) and `check_trusted.py` (rule 1).
- This phase fixes the template for the others. If the template is wrong in practice (a proof that needs the
  reference as a definition, an IR change), stop and report before Phase 2.

**Exit criterion:** rule 4; the six operations have no reference body; the template docstring in `Dispatch.lean`
matches what was done.

**Done.** The six operations are one-line calls of `IndexArray.Internal.…` operations on the safe `withStorage`
with the size rule (decision 6); their theorems keep their statements and `attribute [irreducible]` follows
them; `IndexArray.lean` and `Dispatch.lean` have no trusted site (`unsafeStorage` and `unsafeWithStorage` are in
`Raw.lean`); the `IndexInteger` laws are `Prop` fields of the class; `check_trusted.py` exists. The IR of each
of the six operations is checked automatically (`IndexArrayIR.lean`, `checkDispatch`, with a negative test).
Settled names: `IndexArray.Internal.withStorage`, `withStorage_eq`, `unsafeWithStorage`, `<op>Kernel`,
`<op>Formula` (cold), `<op>Kernel_eq`, `Internal.<op>`, `Internal.<op>_eq…`. Record below.

## Phase 1 record [done]

Output of `python3 -I scripts/check_trusted.py` at `d28b635` (the trusted code Phase 6 compares against):

```
NumLeanSparse/BlockMatrixProduct.lean:130 implemented_by blockMatVecMul
NumLeanSparse/BlockMatrixProduct.lean:147 implemented_by blockVecMatMul
NumLeanSparse/CooTensor.lean:124 unsafe Internal.toDenseImpl
NumLeanSparse/CooTensor.lean:125 lcProof Internal.toDenseImpl
NumLeanSparse/CooTensor.lean:137 implemented_by toDense
NumLeanSparse/CooTensor.lean:209 unsafe Internal.compressImpl
NumLeanSparse/CooTensor.lean:211 lcProof Internal.compressImpl
NumLeanSparse/CooTensor.lean:223 implemented_by compress
NumLeanSparse/CscMatrix.lean:129 unsafe Internal.toDenseImpl
NumLeanSparse/CscMatrix.lean:131 lcProof Internal.toDenseImpl
NumLeanSparse/CscMatrix.lean:138 implemented_by toDense
NumLeanSparse/CsrMatrix.lean:146 implemented_by toDense
NumLeanSparse/Gather.lean:33 unsafe Internal.gatherAtImpl
NumLeanSparse/Gather.lean:42 lcProof Internal.gatherAtImpl
NumLeanSparse/Gather.lean:48 implemented_by gatherAt
NumLeanSparse/IndexArray.lean:121 unsafeCast unsafeStorage
NumLeanSparse/IndexArray.lean:121 unsafe unsafeStorage
NumLeanSparse/IndexArray.lean:131 unsafe Internal.foldlImpl
NumLeanSparse/IndexArray.lean:137 implemented_by foldl
NumLeanSparse/IndexArray.lean:143 unsafe Internal.mapImpl
NumLeanSparse/IndexArray.lean:149 implemented_by map
NumLeanSparse/IndexArray.lean:164 unsafe Internal.isBoundedImpl
NumLeanSparse/IndexArray.lean:168 implemented_by isBounded
NumLeanSparse/IndexArray.lean:183 unsafe Internal.isSortedImpl
NumLeanSparse/IndexArray.lean:188 implemented_by isSorted
NumLeanSparse/IndexArray.lean:204 unsafe Internal.findSortedImpl
NumLeanSparse/IndexArray.lean:209 implemented_by findSorted
NumLeanSparse/IndexArray.lean:231 unsafe Internal.isOffsetsValidImpl
NumLeanSparse/IndexArray.lean:235 implemented_by isOffsetsValid
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:182 unsafe blockWrites
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:184 lcProof blockWrites
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:188 unsafe blockRead
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:189 lcProof blockRead
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:197 unsafe blockStep
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:216 unsafe blockProductLeft
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:219 lcProof blockProductLeft
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:226 unsafe blockProductStorage
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:255 unsafe blockMatVecMulImpl
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:148 unsafe blockScatterStep
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:165 unsafe blockScatterLeft
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:169 lcProof blockScatterLeft
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:177 unsafe blockScatterStorage
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:211 unsafe blockVecMatMulImpl
NumLeanSparse/Internal/Compressed/CompressByInner.lean:88 unsafe Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:102 lcProof Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:102 lcProof Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:109 unsafe Internal.compressByInnerImpl
NumLeanSparse/Internal/Compressed/CompressByInner.lean:120 implemented_by compressByInner
NumLeanSparse/Internal/Compressed/Kernels.lean:140 unsafe positionsKernelLeft
NumLeanSparse/Internal/Compressed/Kernels.lean:147 unsafe positionsKernelNatLeft
NumLeanSparse/Internal/Compressed/Kernels.lean:154 unsafe positionsAt
NumLeanSparse/Internal/Compressed/Kernels.lean:160 unsafe positionsNatAt
NumLeanSparse/Internal/Compressed/Kernels.lean:169 unsafe positionsStorage
NumLeanSparse/Internal/Compressed/Kernels.lean:261 unsafe countPointersAt
NumLeanSparse/Internal/Compressed/Kernels.lean:269 unsafe countPointersStorage
NumLeanSparse/Internal/Compressed/Linear.lean:45 unsafe Internal.positionsImpl
NumLeanSparse/Internal/Compressed/Linear.lean:56 implemented_by positions
NumLeanSparse/Internal/Compressed/Pointers.lean:41 unsafe Internal.countPointersImpl
NumLeanSparse/Internal/Compressed/Pointers.lean:52 implemented_by countPointers
NumLeanSparse/Internal/CooTensor/Kernels.lean:193 unsafe compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:201 lcProof compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:208 unsafe compressAt
NumLeanSparse/Internal/CooTensor/Kernels.lean:216 unsafe compressStorage
NumLeanSparse/Internal/IndexArray/Dispatch.lean:52 unsafe withStorage
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:157 unsafe segmentProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:160 lcProof segmentProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:166 unsafe segmentProductStorage
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:187 unsafe matVecMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:205 unsafe vecMatMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:273 unsafe rowMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:277 lcProof rowMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:284 unsafe rowMatrixStorage
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:320 unsafe scatterMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:324 lcProof scatterMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:330 unsafe scatterMatrixStorage
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:353 unsafe matMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:372 unsafe matMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:141 unsafe scatterProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:144 lcProof scatterProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:151 unsafe scatterProductStorage
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:173 unsafe matVecMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:191 unsafe vecMatMulImpl
NumLeanSparse/Internal/SparseVector/Merge.lean:166 unsafe mergeKernelLeft
NumLeanSparse/Internal/SparseVector/Merge.lean:173 unsafe mergeStorageAt
NumLeanSparse/Internal/SparseVector/Merge.lean:183 unsafe mergeStorage
NumLeanSparse/SparseMatrixProduct.lean:78 implemented_by matVecMul
NumLeanSparse/SparseMatrixProduct.lean:85 implemented_by vecMatMul
NumLeanSparse/SparseMatrixProduct.lean:92 implemented_by matMul
NumLeanSparse/SparseMatrixProduct.lean:155 implemented_by matVecMul
NumLeanSparse/SparseMatrixProduct.lean:162 implemented_by vecMatMul
NumLeanSparse/SparseMatrixProduct.lean:169 implemented_by matMul
NumLeanSparse/SparseVector.lean:107 unsafe Internal.toDenseImpl
NumLeanSparse/SparseVector.lean:108 lcProof Internal.toDenseImpl
NumLeanSparse/SparseVector.lean:114 implemented_by toDense
NumLeanSparse/SparseVector.lean:139 unsafe Internal.ofDenseImpl
NumLeanSparse/SparseVector.lean:141 lcProof Internal.ofDenseImpl
NumLeanSparse/SparseVector.lean:141 lcProof Internal.ofDenseImpl
NumLeanSparse/SparseVector.lean:150 implemented_by ofDense
NumLeanSparse/SparseVector.lean:168 unsafe Internal.addImpl
NumLeanSparse/SparseVector.lean:172 lcProof Internal.addImpl
NumLeanSparse/SparseVector.lean:172 lcProof Internal.addImpl
NumLeanSparse/SparseVector.lean:182 implemented_by add
NumLeanSparse/SparseVector.lean:203 unsafe Internal.axpyImpl
NumLeanSparse/SparseVector.lean:206 lcProof Internal.axpyImpl
NumLeanSparse/SparseVector.lean:215 implemented_by axpy

NumLeanSparse/BlockMatrixProduct.lean: implemented_by=2
NumLeanSparse/CooTensor.lean: implemented_by=2, lcProof=2, unsafe=2
NumLeanSparse/CscMatrix.lean: implemented_by=1, lcProof=1, unsafe=1
NumLeanSparse/CsrMatrix.lean: implemented_by=1
NumLeanSparse/Gather.lean: implemented_by=1, lcProof=1, unsafe=1
NumLeanSparse/IndexArray.lean: implemented_by=6, unsafe=7, unsafeCast=1
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean: lcProof=3, unsafe=6
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean: lcProof=1, unsafe=4
NumLeanSparse/Internal/Compressed/CompressByInner.lean: implemented_by=1, lcProof=2, unsafe=2
NumLeanSparse/Internal/Compressed/Kernels.lean: unsafe=7
NumLeanSparse/Internal/Compressed/Linear.lean: implemented_by=1, unsafe=1
NumLeanSparse/Internal/Compressed/Pointers.lean: implemented_by=1, unsafe=1
NumLeanSparse/Internal/CooTensor/Kernels.lean: lcProof=1, unsafe=3
NumLeanSparse/Internal/IndexArray/Dispatch.lean: unsafe=1
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean: lcProof=1, unsafe=4
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean: lcProof=2, unsafe=6
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean: lcProof=1, unsafe=4
NumLeanSparse/Internal/SparseVector/Merge.lean: unsafe=3
NumLeanSparse/SparseMatrixProduct.lean: implemented_by=6
NumLeanSparse/SparseVector.lean: implemented_by=4, lcProof=6, unsafe=4
```

### `foldl` (s6): the template in practice

Sites removed from `check_trusted.py`: `IndexArray.lean` loses 1 `implemented_by` (6 → 5) and 1 `unsafe`
(7 → 6, `Internal.foldlImpl`); `foldlStorage`, `foldlImpl` and the `implemented_by` are gone. `unsafeStorage`
(and its `unsafeCast`) stays for the other five operations.

Kernel lines vs proof lines (rule 5), in `Internal/IndexArray/Kernels.lean`:

| part | lines |
| --- | --- |
| kernel `foldlKernel` (with its docstring) | 4 |
| formula `foldlFormula` | 4 |
| operation `Internal.foldl` | 3 |
| proofs: `foldlKernel_eq` (9), `foldl_eq` (2) | 11 |
| tier 1: `foldl` (1 line of body), `foldl_eq_finFoldl` (1), `attribute` (1) | 3 |

The proofs sit in the loop lemmas of s4 (`foldRange_full_eq_foldl`, 12 lines) and the laws of s3, so the
spec of this kernel is a 9-line rewrite. The IR of `x.foldl (· + ·) 0` at a concrete caller (`trace.compiler.ir.result`)
is one `Nat.decLt` against the closed `2 ^ numBits`, a call of `foldlFormula` where it fails, and one match on
the storage with three specialised loops (`ureadUInt32`, `ureadUInt64` and `Array.ugetBorrowed`, a `USize`
counter, no `box`); the same as the old dispatch plus the one cold test.

The statement kept in tier 1 is the former body (`foldl_eq_finFoldl`, `Fin.foldl`), and
`foldl_eq_foldl_toList` stays in tier 2 with its statement unchanged, proved through it: the former body is
the direct meaning and the theorem of `Internal`, whereas moving `foldl_eq_foldl_toList` to tier 1 needs
`toList` and `foldl_ofFn` above `foldl` and reorders the file for a corollary.

Awkward: nothing needed the reference as a definition. Three small points: the `Internal` kernel file cannot
mention `IndexArray`, so its statements are on `Quot (Storage.Equiv)` and `entry x i` (`IndexArray.get` is
`Internal.entry`, so tier 1 gets them by unfolding); a `Fin.foldl` goal needs `Batteries.Data.Fin.Fold`
imported; the bound `n < USize.size` of the size rule is a hypothesis of the kernel's theorem, so the proof
needs no check of its own.

Template rules settled by this step:

1. **`attribute [irreducible] op` after the characterizing theorems.** The tier-1 operation is
   `@[inline] def op … := Internal.op …` (inline, so that callers specialise their function arguments), the
   theorems follow with proofs `:= Internal.<name>` (they need the unfolding), and only then
   `attribute [irreducible] op`, so that every later proof goes through the theorems.
2. **Kernels and their `Internal` theorems are written on the representation, or its components, of a tier-1
   type** (`Quot (Storage.Equiv)` with `entry`, the buffers and sizes of a layout), never on the tier-1 type
   of the same file, which is defined after them. The tier-1 theorem is then the `Internal` theorem by
   definitional unfolding of the one-line definition.

### `map` (s7)

Sites removed: `IndexArray.lean` loses 1 `implemented_by` (5 → 4) and 1 `unsafe` (6 → 5, `Internal.mapImpl`);
`mapStorage`, `mapInto` and `mapImpl` are gone. Tier 1: `map` is one line, `getElem_map` moved there
(statement unchanged, `Internal.entry_map`), then `attribute [irreducible] map`; `toList_map` stays in
tier 2, through `getElem_map`.

Kernel lines vs proof lines (`Internal/IndexArray/Kernels.lean`): kernel `mapKernel` 4 (unchanged) and the
three per-output wrappers `mapKernel32`/`64`/`Nat` 9; formula `mapFormula` 4; operation `map` 14 (three
`withStorage` calls, one per output type, the test of the bound outside); proofs 55: `mapKernel_get` (7, the
entry law of `ofUFn`/`IndexInteger.map`, `toNat_ofNat`, the read of the input), `mapKernel_eq` (6),
`mapKernel32_eq`/`64_eq`/`Nat_eq` (15, the per-type bound), `entry_map` (12), `get_wrap_eq_toNat_uget`
(8, in `Dispatch.lean`, a link lemma every later kernel with a stored output uses).

Awkward, and one rule for the others: **the function passed to `withStorage` must be exactly one call.**
The first version applied `mapKernel κ s h f` wrapped in `Quot.mk _ (…)`, and then `mapByBound`; the IR showed
one shared `mapKernel…spec_0` taking the input instance as an object (boxed loops), because the compiler makes
a two-instruction function a join point instead of copying it into the three branches. The fix is a kernel
that returns the `Quot` itself (`mapKernel32` is `Quot.mk _ (mapKernel UInt32 s h f)`), so that the function is
one call, like `foldl`'s; with that the IR of a concrete caller has three specialised loops, no `box` in the
loops, one size test and the cold formula call. The test of the bound stays outside, so each of the three output
types has its own `withStorage` (three copies of the size test and of the cold call, one executed).

Also: `map`'s obligation needs `n < USize.size` (the position of an entry is `i.toUSize`), which the size
rule supplies, and a link lemma between `Storage.get` of a wrapped *output* store (no `x` for it) and the
`uget` read law, `get_wrap_eq_toNat_uget`.

### `isBounded` and `isSorted` (s8)

Sites removed: `IndexArray.lean` loses 2 `implemented_by` (4 → 2) and 2 `unsafe` (5 → 3, `isBoundedImpl` and
`isSortedImpl`); `isBoundedStorage` and `isSortedStorage` are gone. Tier 1: two one-line definitions, not
`@[inline]` (the old bodies were plain `unsafe def`s compiled once, so the kernels are specialised once per
width inside `isBounded`/`isSorted`, and a caller makes one call); the characterizing theorems are the existing
`isBounded_eq_true_iff` and `isSorted_eq_true_iff`, each `:= Internal.…`, then `attribute [irreducible]`;
`decideBounded`, `decideSorted` and the instances are unchanged.

Kernel lines vs proof lines (`Internal/IndexArray/Kernels.lean`): kernels `boundedKernel` 4 and `sortedKernel`
9 (unchanged); formulas 3 + 3 (`boundedFormula`, `sortedFormula`); operations 3 + 3 (`Internal.isBounded`,
`Internal.isSorted`); proofs 54: `boundedKernel_eq` (26, three cases: the order law, `ofNat` exact, `ofNat`
beyond the entry type), `sortedKernel_eq` (33, with the exact `USize` conversions of `start` and
`min stop n`), the two `_eq_true_iff` (6); plus the link lemma `entry_eq_toNat_uget` (5, in `Dispatch.lean`),
which both proofs and every later kernel use.

Nothing awkward: both are `Bool` decisions, proved by `Bool.eq_iff_iff` from `allRange_eq_true_iff` and
`allAdjacent_eq_true_iff`; the formula of `isSorted` is the existing `adjacentIncreasing`, so
`isSorted_eq_true_iff` is `adjacentIncreasing_eq_true_iff` after `withStorage_eq`. A `Fin` coercion `↑⟨j, _⟩`
hides from `omega`; `show` the `Nat` goal first. The IR of a caller of the compiled definitions: one size test,
the cold formula call, one match, and three specialised kernels (`isBounded.spec_0/1/2`).

### `isOffsetsValid` (s9)

Sites removed: `IndexArray.lean` loses 1 `implemented_by` (2 → 1) and 1 `unsafe` (3 → 2,
`isOffsetsValidImpl`); `isOffsetsValidStorage` is gone. Tier 1: a one-line, non-inline definition;
`isOffsetsValid_eq_true_iff` keeps its statement and goes through `Internal.isOffsetsValid_eq_true_iff`, which
states the `∃` form on `entry` (`offsetsValidCheck_eq_true_iff`); the short conversion of that `∃` form to the
structure `OffsetsValid` stays in tier 1, where the structure is defined (`isOffsetsValid_eq_true_iff` keeps
its former proof tail). Then `attribute [irreducible]`; `decideOffsetsValid` and the instance are unchanged.

Kernel lines vs proof lines (`Internal/IndexArray/Kernels.lean`): kernel `offsetsValidKernel` 12 (unchanged);
formula `offsetsFormula` 3; operation `Internal.isOffsetsValid` 3; proofs 65: `offsetsValidKernel_eq` (58:
empty store, first entry `0` by the read law, the fused pair loop in the two cases of `ofNat nValues`), and
`isOffsetsValid_eq_true_iff` (7); plus `allAdjacent_full_eq_true_iff` (12, in `IndexIntegerLemmas.lean`: the
whole-store form of the pair loop, which any later kernel over a whole store uses).

Awkward: simp with the test `0 < size s` also rewrites the `∃ h : 0 < size s` of the formula side to
`∃ _ : True`, so the proof supplies `trivial` there; and `le_iff_toNat_le` needs `(ι := ι)`, or `rw` instantiates
it at `Nat` after the first `decide_eq_true_eq`. The IR of a caller: one size test, the cold formula call, one
match and three specialised kernels (`isOffsetsValid.spec_0/1/2`).

### `findSorted` (s10)

Sites removed: `IndexArray.lean` loses its last `implemented_by` (1 → 0) and 1 `unsafe` (2 → 1,
`findSortedImpl`); `findSortedStorage` is gone. What is left in `IndexArray.lean` is `unsafeStorage` (1
`unsafe`, 1 `unsafeCast`), the view for `Raw.lean` and tests. Tier 1: a one-line, non-inline definition;
`findSorted_eq_some_iff` and `findSorted_eq_none_iff` keep their statements, and `findSorted_eq_some_spec` (no
sortedness, used by tier 2 and `SparseVector`) moved from `IndexArrayLemmas.lean` to tier 1 with its statement
unchanged, all three `:= Internal.…`. Then `attribute [irreducible]`. No caller (`SparseVector*`,
`Internal/SparseVector/Union.lean`, `Internal/Compressed/Segment.lean`, `Internal/CooTensor/Compress.lean`)
needed a change.

Kernel lines vs proof lines: kernels `lowerBoundLoop` 19 and `findSortedKernel` 15 (unchanged); formula
`findSortedFormula` 3; operation `Internal.findSorted` 4; proofs 112: `toNat_lowerBoundLoop` (30: the `USize`
bisection is `lowerBound` on the values, by well-founded recursion on `hi - lo` with `toNat_midpoint` and the
order law, for any test `below e = decide (toNat e < w)`), `findSortedKernel_eq` (61: exact conversions of
`start` and `min stop n`, the final read by `toNat_inj`, a value beyond the entry type, and the empty range),
`findSorted_eq` and the three theorems on the representation (16), and in `Search.lean`
`lowerBound_eq_of_forall_lt` and `lowerBound_of_le` (17: the bisection ends at `hi` when every entry is below
`v`, without monotonicity, which the case `toNat (ofNat v) ≠ v` needs).

Awkward: `generalize` of the loop result fails because the proofs of the final read and of the `Fin` depend on
it, so the proof splits the `if`s of the kernel instead; `dif_pos`/`if_pos` and their `cond_eq` forms are
deprecated at this toolchain (`dite_eq_left_of_eq_true`, `ite_eq_left_of_eq_true`). The kernel needed no change:
the test `toNat (ofNat v) = v` it already had is what makes the case of a large `v` provable. The IR of
`IndexArray.findSorted`: one size test against the closed `USize.size`, the cold `findSortedFormula` call, one
match and three specialised kernels (`findSorted.spec_0/1/2`); `search32`/`search64` unchanged.

### Phase 1 summary (s11)

**Sites removed.** `python3 -I scripts/check_trusted.py` lists 105 sites at `d28b635` (26 `implemented_by`,
21 `lcProof`, 57 `unsafe`, 1 `unsafeCast`; the listing above) and 93 now (20 `implemented_by`, 21 `lcProof`,
51 `unsafe`, 1 `unsafeCast`). Removed: the 6 `implemented_by` and the 6 `unsafe` `…Impl` functions of the six
operations of `IndexArray.lean`, with the six `…Storage` dispatchers. Moved, not removed:
`unsafeStorage` (and its `unsafeCast`) to `Internal/IndexArray/Raw.lean`, where it stays (the reinterpreting
view for foreign code and tests; it defines no logical value), and `unsafeWithStorage` from `Dispatch.lean`
to `Raw.lean`, where it stays until Phase 5. After Phase 1, `IndexArray.lean` and `Dispatch.lean` have no
site; the `IndexArray` entries of the script are `Raw.lean: unsafe=2, unsafeCast=1`:

```
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafeCast unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafe unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:204 unsafe unsafeWithStorage
```

**Kernel lines vs proof lines** per operation (rule 5; `Internal/IndexArray/Kernels.lean` unless noted;
docstrings not counted; the kernels did not change, the proof lines are new):

| operation | kernel | formula | operation (`Internal.…`) | proofs | tier 1 body |
| --- | --- | --- | --- | --- | --- |
| `foldl` | 4 | 4 | 3 | 11 | 1 |
| `map` | 13 | 4 | 14 | 55 | 1 |
| `isBounded` and `isSorted` (together) | 4 + 9 | 3 + 3 | 3 + 3 | 54 | 1 + 1 |
| `isOffsetsValid` | 12 | 3 | 3 | 65 | 1 |
| `findSorted` | 34 | 3 | 4 | 112 | 1 |

The proofs share a base that is written once: the laws of `IndexInteger` (the `Prop` fields and their three
instance proofs, `IndexInteger.lean`), the loop lemmas (`IndexIntegerLemmas.lean`, 325 lines including
`foldRange_full_eq_foldl`, `allRange_eq_true_iff`, `allAdjacent_eq_true_iff`, `allAdjacent_full_eq_true_iff`
and the enumeration of a `USize` range), `withStorage` with its link lemmas (`Dispatch.lean`, 178 lines with its
docstring). The per-operation proofs are the part that Phases 2 to 5 repeat; they are about three to ten times the
kernel for the readable operations, and `findSorted` is the largest.

**IR.** The loops are unchanged: the IR tests `bounded32/64`, `sorted32/64`, `search32/64`, `offsets32/64`
and the loop checks of `IndexArrayIR.lean` pass unchanged. The dispatch adds, for each operation, one
comparison `Nat.decLt` of `n` with the closed constant `USize.size` (no `Nat.pow` per call) and one call of
the cold formula in the branch where it fails; `checkDispatch` asserts exactly this, with one specialised
kernel per width, no closure and no instance object. Checked by `IndexArrayIR.lean` for each of the six operations through a `@[noinline]` caller
(`checkDispatch`: `foldl` and `map` directly, the four others through their `Internal` operation, since an
importing module sees only the signature of the compiled tier-1 definitions): three specialised kernels, no
`box` in a loop, and a negative test (a kernel shared by the three storages is rejected).

**Awkward points, for the comparison of Phase 6.**

1. *Import order.* The `Internal` declarations cannot mention `IndexArray`, because `IndexArray.lean` imports
   them. So kernels and their theorems are stated on `Quot (Storage.Equiv)` and `entry x i` (or the stores),
   and tier 1 restates them by unfolding `IndexArray n := Quot …`. Under NumLean's rule 3 (logical
   definition in tier 1, `implemented_by` body in `Internal/`) the `Internal` body can mention the type.
2. *`attribute [irreducible]` after the characterizing theorems.* A `@[irreducible] def` blocks the
   `:= Internal.…` proof of its own theorem, so the attribute comes after them; the discipline "tier 2 goes
   through the theorems" is then enforced for definitional unfolding only, and `unfold`/`simp [op]` in tier 2
   is excluded by review (`grep`), not by the compiler.
3. *The fallback formula is a second body.* The size rule keeps a cold branch with the meaning of the
   operation over `entry x i`, called where `n ≥ USize.size`. It is a second definition of the operation that
   the compiled code contains (never run in practice) and that the proofs need (`withStorage_eq`), so the
   statement that the template has "no reference body" means that the formula is not what the operation is
   defined as by name, not that no second body exists. The logic has no `size < USize.size` for `Array` or
   `Buffer` (see `NUMLEAN_GAPS.md`), which is why the test is a run-time one; with such a lemma the
   branch and the hypothesis `hn` would vanish.
4. *The function passed to `withStorage` must be exactly one call.* A second instruction (`Quot.mk`) makes
   it a join point shared by the three branches, with boxed loops. Found by the IR, not by the types; each
   new operation needs the IR check of its caller. A kernel that returns an array is wrapped to return the
   `Quot`.
5. *Output through `map`.* With the output type chosen by a bound there is one `withStorage` per output type
   (three size tests, one executed). Proofs about the output store need `get_wrap_eq_toNat_uget`, because the
   output has no linked `x`.
6. *Tooling.* `Fin` coercions `↑⟨j, _⟩` are opaque to `omega`; `rw [le_iff_toNat_le]` instantiates at `Nat`
   unless the type is given; `if_pos`, `dif_pos` and the `cond_eq` forms are deprecated at this toolchain.

**Verdict on the template: fixed for Phase 2.** Nothing in the six operations needed the formula as a
definition of the operation, no proof was blocked by the one-line definition (the `attribute` after the
theorems solves the one issue), and the IR is unchanged apart from the dispatch's size test and cold call. Two
things Phase 2 should expect, neither a reason to stop: (a) operations with more than one `IndexArray` input
or with an `IndexArray` result (`gatherAt`, `positions`, `countPointers`, the merges) need either nested
`withStorage` calls (the product of widths, nine kernels) or a kernel on `Storage` pairs; the first
operation with two inputs should be done and its IR checked before the others are started; (b) the `none`
fallback of `positions` is part of the definition (`match kernel … with`), which the formula has to include.

## Phase 2: compressed layout and gather [done]

- `countPointers` (`Internal/Compressed/Pointers.lean`), `positions` with its `none`/`Nat` fallback
  (`Internal/Compressed/Linear.lean`, `Kernels.lean`), `gatherAt` (`Gather.lean`). The fallback branch is part
  of the definition and of the proof: `match kernel … with | some r => r | none => formula`.
- The `lcProof`s of these files.
- Use the Phase 1 template as fixed (`Dispatch.lean`, the Phase 1 summary): `withStorage` with the size rule,
  a named cold formula, the function passed to `withStorage` exactly one call, `attribute [irreducible]` after the
  theorems, an IR check of a `@[noinline]` caller per operation (it reads the `Internal` operation; an importer
  sees only the signature of tier-1 IR). `gatherAt`, `positions` and `countPointers` have an `IndexArray` input
  or output: do the first with two arrays and check its IR before the others are started.

**Done.** `positions`, `countPointers` and `gatherAt` follow the Phase 1 template. Settled names:
`CompressedPattern.Internal.positions` (`positionsFormula`, `positionsArray`, `positionsInner` and the `Nat`
pair, kernels `positionsKernel` and `positionsKernelNat`, spec `PositionsSpec.lean`),
`CompressedPattern.Internal.countPointers` (`countPointersFormula`, `countPointersArray`, kernel
`countPointersKernel`, spec `CountPointersSpec.lean`), `Tensor.Internal.gatherAt` (`gatherAtFormula`,
`gatherAtArray`, kernel `gatherKernel`, spec `Gather/Spec.lean`). The tier-1 operations are one-line calls, with
`attribute [irreducible]` after their theorems; the IR checks are in `CompressedIR.lean` and `GatherIR.lean`,
through `DispatchCheck.lean`. The class `IndexInteger` has two more laws, `uget_push` and `toNat_ofNatUSize`.
The 14 trusted sites of the three operations are gone (`check_trusted.py`: 93 to 79), the `lcProof` of `gatherAt`
included. Later phases follow the "Settled in Phase 2" bullets of the template.

### positions

Sites removed from `check_trusted.py` (s5): `Internal/Compressed/Kernels.lean` loses 5 `unsafe` (7 → 2; what
is left are `countPointersAt` and `countPointersStorage`), and `Internal/Compressed/Linear.lean` loses its
`implemented_by` and its `unsafe` (`positionsImpl`). Together 7 of the 9 sites of the two files; the `unsafe`
dispatch (`positionsStorage`, `positionsAt`, `positionsNatAt`, `positionsKernelLeft`, `positionsKernelNatLeft`)
and the `implemented_by` are gone, and `positions` is a one-line call of `Internal.positions` with no
reference body.

Kernel lines vs proof lines (non-blank lines, docstrings included):

| part | lines |
| --- | --- |
| loops `positionsSegment`, `positionsLoop` (`Kernels.lean`) | 42 |
| `PositionsFit`, `positionsRun` | 23 |
| kernels `positionsKernel`, `positionsKernelNat` | 23 |
| formula `positionsFormula` | 7 |
| wrappers `positionsArray`, `positionsArrayNat`, `positionsInner`, `positionsInnerNat` (definitions) | 42 |
| dispatch `Internal.positions` (output type from `bound`, four `withStorage`) | 31 |
| proofs of the wrappers, `positions_eq`, `getElem_positions` | 54 |
| proofs of s3: the loop lemmas (`PositionsSpec.lean`: segment 80, loop 117, `positionsRun_get` 75) | 272 |
| proofs of s4: `positionsKernel_eq`, `positionsKernelNat_eq`, the `hμ` facts, `USize` arithmetic | 62 |

The proofs are about two and a third times the code (272 + 62 + 54 = 388 lines against 42 + 23 + 23 + 7 + 42 +
31 = 168 lines of kernel, formula, wrappers and dispatch). The loop lemmas dominate: the loop is the expansion of a segmented reduction
and its spec is the position of each pushed entry (`size_positionsLoop`, `uget_positionsLoop_of_le`), which is
where the `uget_push` and `toNat_ofNatUSize` laws of the class (s2) were needed.

The IR (`NumLeanSparseTests/CompressedIR.lean`, a `@[noinline]` caller with the literal bound `2 ^ 20` and
`nOuter`, `nInner` variable): two size tests per call, one per input array (`Nat.add` then `Nat.decLt` against
the closed `USize.size` for the pointers, `Nat.decLt` for the indices inside each inner dispatch), the formula
once in each cold branch, three inner dispatches and nine kernel copies, one per pair of storages, none shared;
no closure, no instance object. The loops are unchanged: the 32-bit and 64-bit ones read `ureadUInt32` and
`ureadUInt64`, a `USize` counter, no `box`. `checkNestedDispatch` asserts all of it, and the check rejects
a nested dispatch whose inner function, or outer function, is two instructions (a shared join point) in the
same module. The one thing the loops do that is not in the preset is `Nat.shiftRight` and `Nat.mul` in
`Buffer.push` (the byte size to the offset of the new entry), allowed in the check and recorded in
`NUMLEAN_GAPS.md` ("`Buffer.push` without `Nat` arithmetic"); it was there before the change.

Awkward, and what the later operations (`countPointers`, `gatherAt`) should expect:

* **The nested dispatch.** The inner dispatch is a named `@[specialize]` definition (`positionsInner`) that
  takes the store and the link of the first array, so that the outer function is one call; the hypotheses that
  do not depend on a storage (`bound ≤ USize.size`, the exactness `hμ` of the output type) are parameters of
  it. With the output type chosen from `bound` outside the dispatch there are four `withStorage` calls in the
  source (`UInt32`, `UInt64`, `Nat` output, and `Nat` arithmetic), of which a caller with a literal bound
  keeps one. A caller with a variable size has the `Nat.add` of `nOuter + 1` before the size test.
* **The fallback inside the wrapper.** The kernel gives `none` for sizes that do not fit and for pointers that
  are not those of a pattern; the wrapper `positionsArray` is `match kernel … with | some r => … | none =>
  positionsFormula …`, so its theorem is the kernel theorem (s4) in the `some` case and `rfl` in the other.
  The kernel theorem needs `bound ≤ USize.size` and `hμ`, so the `UInt64` output with a bound above
  `USize.size` (a 32-bit platform) has to run the formula in the dispatch.
* **Definitional uses of the old body.** None: the old definition was the unsafe dispatch, so nothing used
  it by unfolding. `unfold positions` occurs only in `Internal.positions_eq`; the users (`bounded_positions`,
  `toLinear`, `CscMatrix.toCoo`) go through `getElem_positions`. The size of the output is the index `p.nnz`
  of the `IndexArray`, so there is no size obligation on the result.
* **The kernels are generic in the output type** (one `positionsArray μ`, not a wrapper per output kind as
  `mapKernel32`): its result is already the array, so the one-call rule holds without a wrapper.

### countPointers

Sites removed from `check_trusted.py` (s9): `Internal/Compressed/Kernels.lean` loses its last 2 `unsafe`
(`countPointersAt`, `countPointersStorage`), and `Internal/Compressed/Pointers.lean` loses its
`implemented_by` and its `unsafe` (`countPointersImpl`); the allow-list has no entry for either file. Together
4 sites; with `positions` all 9 sites of the compressed layout's kernels and pointers are gone, and
`countPointers` is a one-line call of `Internal.countPointers` with no reference body (`countPointersRef` is
`Internal.countPointersFormula`, the cold branch and the fallback).

Kernel lines vs proof lines (non-blank lines, docstrings included):

| part | lines |
| --- | --- |
| loops, fit test and kernel (`countLoop`, `prefixLoop`, `CountFit`, `countPointersKernel`; `Kernels.lean`) | 77 |
| formula `countPointersFormula` | 5 |
| wrapper `countPointersArray` | 10 |
| dispatch `Internal.countPointers` (output type from `n + 1`, three `withStorage`) | 19 |
| proofs of the wrapper, `countPointers_eq`, `getElem_countPointers` | 28 |
| proofs of s7: `countLoop` counts the keys (`CountPointersSpec.lean`) | 150 |
| proofs of s8: `prefixLoop` and `countPointersKernel_eq` | 203 |

The proofs are about three and a half times the code (381 + 28 = 409 lines against 77 + 5 + 10 + 19 = 111 lines
of kernel, formula, wrapper and dispatch). The counting loop has the in-place counter buffer
(`Buffer.uset_eq_set`, `get_set_eq`, `get_set_ne`) and a no-overflow bound for the `UInt64` counters; the
prefix loop has the sum of the counts and the output read through `uget_push`.

The IR (`NumLeanSparseTests/CompressedIR.lean`, a `@[noinline]` caller with the literal `n = 40`, so the output
type is chosen at compile time and one dispatch is left): one size test, the formula once in the cold branch,
three branches each one call of a specialised kernel (`countPointersArray`), no closure and no instance object.
The loops are unchanged: the 32-bit and 64-bit keys are read as packed words (`ureadUInt32`, `ureadUInt64`),
the counters are updated in place on a `UInt64` buffer, the prefix loop adds `USize`s, no `box`. `checkDispatch`
asserts this. The one thing the loops do that is not in the preset is `Nat.shiftRight` and `Nat.mul` in the
`Buffer.push` of the prefix loop (the same as in `positions`, `NUMLEAN_GAPS.md`, "`Buffer.push` without `Nat`
arithmetic"); it was there before the change. The old assertion that the family has no `Nat` comparison is now
only on the loops, since the dispatch has the size rule's `Nat.decLt`.

Awkward:

* **A literal size folds the size test.** With `n` literal the compiler computes `Nat.decLt 40 USize.size` once at
  initialization (a closed `u8` constant), so there is no call to see. `checkDispatchShape` accepts that as the
  one test (a closed constant whose IR is the `Nat.decLt` of the literal), besides the call against the closed
  `USize.size`.
* **The output type is chosen outside the loops, the keys inside.** As in `map`, there are three `withStorage`
  calls in the source, of which a caller with a literal `n` keeps one. The `hμ` fact of each output type is the
  discharge shared with `positions`, stated once in `IndexInteger.lean` (rule 2:
  `IndexInteger.toNat_ofNatUSize_uint32`, `toNat_ofNatUSize_uint64_of_le`, `toNat_ofNatUSize_nat`), and the `UInt64` one gets `n + 1 ≤ USize.size` from the size rule, so the dispatch
  tests only `n + 1 ≤ 2 ^ 31` and `n + 1 ≤ 2 ^ 63`.
* **The fallback inside the wrapper**, as for `positions`: the kernel theorem (s8) in the `some` case, `rfl` in
  the `none` case.
* **Definitional uses of the old body.** None: `getElem_countPointers` was proved by `getElem_ofFn` on the
  reference body and is now `Internal.getElem_countPointers`; its four corollaries and every user of
  `countPointers` go through it, and `attribute [irreducible] countPointers` broke nothing.
* **The kernel is generic in the output type**, as in `positions` (no wrapper per output kind: the wrapper
  `countPointersArray` already returns the array).

### gatherAt

Sites removed from `check_trusted.py` (s11): `NumLeanSparse/Gather.lean` loses its `implemented_by`, its `lcProof`
and its `unsafe` (`Internal.gatherAtImpl`); the allow-list has no entry for it. The `unsafe` dispatch and the
`lcProof` of the bound are gone: the bound of the entries that the kernel needs comes from `h` through the link
of the store (`toNat_uget_eq_entry`), a proof. `Gather.Internal.lookupMap` and `gatherStorage` are removed
(nothing else used them), and `gatherAt` is `@[inline]` with a one-line body, `Internal.gatherAt`.

Kernel lines vs proof lines (non-blank lines, docstrings included):

| part | lines |
| --- | --- |
| kernel `gatherKernel` (`Gather/Kernels.lean`, unchanged) | 35 |
| formula `gatherAtFormula` | 5 |
| wrapper `gatherAtArray` | 6 |
| dispatch `Internal.gatherAt` | 8 |
| proofs of the wrapper, `gatherAt_eq`, `getElem_gatherAt`, `toNat_uget_lt_of_entry_lt` | 32 |
| proof of s10: `getElem_gatherKernel`, `fit_of_gatherKernel_eq_some` | 45 |

The proofs are about one and a half times the code (77 lines against 54). The spec is NumLean's `getElem_gather` proof with
the `USize` positions of the block base and of the component exact by the kernel's `hfit` test.

The IR (`NumLeanSparseTests/GatherIR.lean`): a `@[noinline]` caller of `Tensor.Internal.gatherAt` at `Float64` has
one size test (folded into a closed constant by the literal size), the formula once in the cold branch, three
specialised kernels (`UInt32`, `UInt64`, `Array Nat`), `ureadFloat` for the entries, no closure, no instance
object, and the loops of the packed indices pass the hot-path preset with no `box`; `checkDispatch` asserts it.
A `@[noinline]` caller of the tier-1 `Tensor.gatherAt` has the same family (its kernels are the cached copies),
which shows that an importer specialises the generic operation: the `@[inline]` body is exposed, and no
closure or instance object is left.

Awkward:

* **All three storages run the generic kernel.** The template's `withStorage` passes a kernel that is generic
  over the entry type, so the 64-bit storage no longer goes to NumLean's `Tensor.gather` (which needs a
  `LookupMap` and whose body is an `implemented_by` with a `lcProof`); the kernel reads the words in place, the
  same cost without the copy. Recorded in `NUMLEAN_GAPS.md`.
* **The formula is generic in the entry type too**, so it is specialised at the caller, and its copy (the cold
  branch, with a `Buffer.ofUFn` loop of its own) is in the family. `checkDispatch` knows it by name and reads
  neither it nor its loop as a kernel; this is a change to `DispatchCheck.lean` (the formula is recognised
  through its specialised copies), and the loops of a kernel that the specialisation cache shares are found
  from the kernel's name without its `_redArg`.
* **The size set-up of the kernel** (`hfit`: `nX`, `n * nX`, `m`, `n` against `USize.size`) is a few `Nat`
  comparisons before the loop, in the kernel and not in a loop; the loops pass the preset with nothing
  exempted.
* **Definitional uses of the old body.** None: `getElem_gatherAt` was `Tensor.getElem_ofFn` on the reference
  body; it is `Internal.getElem_gatherAt`, and `SparseVector.dot_eq_dot_toDense` and the other users go
  through it.

### Phase 2 summary (s12)

**Sites removed.** `python3 -I scripts/check_trusted.py` lists 93 sites at the end of Phase 1 (20
`implemented_by`, 21 `lcProof`, 51 `unsafe`, 1 `unsafeCast`) and 79 now (17 `implemented_by`, 20 `lcProof`, 41
`unsafe`, 1 `unsafeCast`); it exits 0. The 14 sites removed: `positions` 7 (`Linear.lean`, `Kernels.lean`),
`countPointers` 4 (`Pointers.lean`, `Kernels.lean`), `gatherAt` 3 (`Gather.lean`). No site is left in
`Gather.lean`, `Compressed/Linear.lean`, `Pointers.lean` or `Compressed/Kernels.lean`.

| operation | kernel | formula | wrapper and dispatch | proof | tier 1 |
| --- | --- | --- | --- | --- | --- |
| `positions` | 168 (kernel, formula, wrappers and dispatch together) | included | included | 388 | one line |
| `countPointers` | 111 (together) | included | included | 409 | one line |
| `gatherAt` | 35 | 5 | 14 | 77 | one line |

(non-blank lines, docstrings included; the `positions` and `countPointers` kernels, formulas, wrappers and
dispatches are counted together, as in their sections above.)

**The IR.** Each operation adds the size test of `withStorage` (`Nat.decLt` against the closed `USize.size`) and
one call of its cold formula, in the branch where the test fails. `positions` has two size tests, one per input
(pointers and indices), three inner dispatches and nine kernel copies; `countPointers` and `gatherAt` have one
size test and three kernels. The loops are unchanged: the packed reads, no `box`, the hot-path preset (with the
`Buffer.push` cost recorded in `NUMLEAN_GAPS.md` for the two compressed operations).

**Awkward points for Phase 6.**

* The nested dispatch of `positions` (two `withStorage` calls) and its negative tests.
* The fallback wrapper: `match kernel … with | some r => … | none => formula` inside the function passed to
  `withStorage`; the `none` case is `rfl` in the proofs.
* The 64-bit storage of `gatherAt` now runs the local kernel and no longer NumLean's `Tensor.gather`.
* Definitional uses of the old bodies: none for the three operations; `bounded_toLinear` and `CscMatrix.toCoo`
  went through `bounded_positions` after the `implemented_by` was removed.
* Two `IndexInteger` laws were added: `uget_push` and `toNat_ofNatUSize`.
* The general `IndexInteger`/`USize` facts the output dispatches need are in the `IndexArray` base (rule 2), not in
  the topic spec files: `IndexInteger.toNat_ofNatUSize_uint32` and `toNat_ofNatUSize_uint64_of_le` (the `hμ`
  discharges, next to `toNat_ofNatUSize_uint64` and `toNat_ofNatUSize_nat`) in `IndexInteger.lean`,
  `IndexArray.Internal.pow31_le_usizeSize` in `USize.lean`, and `IndexInteger.toNat_toUSize_lt_size_of_lt` in
  `IndexIntegerLemmas.lean`. A later dispatch that writes an output store imports these and not the
  `positions` spec.

## Phase 3: dense conversions and `SparseVector` [done]

- `toDense` of `SparseVector`, `CooTensor`, `CsrMatrix`, `CscMatrix` (scatters), `SparseVector.ofDense`, `add`
  and `axpy` (merges, `Internal/SparseVector/*`).
- The scatter lemma of rule 3, once, used by all four `toDense`.

## Phase 3 record [done]

### SparseVector.toDense

Sites removed from `check_trusted.py` (s3): `NumLeanSparse/SparseVector.lean` goes from 4 to 3 `implemented_by`,
from 6 to 5 `lcProof` and from 4 to 3 `unsafe` (`Internal.toDenseImpl`, whose `lcProof` stood for
`x.pattern.bounded`). The bound of the stored positions that the kernel needs comes from `p.bounded` through the
link of the store (`toNat_uget_eq_entry`), a proof. `toDense` is `@[inline]`, generic in `X`, and one line, a call
of `Internal.toDense`.

Kernel lines vs proof lines (non-blank lines, docstrings included):

| part | lines |
| --- | --- |
| kernel `scatterLoop` and `scatterKernel` (`Kernels.lean`) | 45 (the loop test changed, see below) |
| formula `toDenseFormula` | 3 |
| wrapper `toDenseArray` | 6 |
| dispatch `Internal.toDense` | 5 |
| proofs of the wrapper (`toDenseArray_eq`, `uget_injective`), `toNat_uget_lt_of_entry_lt`, `toDense_eq`, `getElem_toDense` | 50 |
| proof of s1/s2 (`ScatterSpec.lean`): the scatter lemma, the component laws of `copyBlock`/`axpyBlock`, `get_scatterLoop`, `getElem_scatterKernel`, `getElem_scatterKernel_eq_zero`, `fit_of_scatterKernel_eq_some` | about 450 |

The proof of the wrapper is short because the scatter lemma is stated once (`scatter_obs_eq_foldl`) and
`getElem_scatterKernel` is the read of the kernel on distinct positions; the dispatch adds only that the stored
positions are distinct (`findSorted_eq_some_iff` twice, `uget_injective`) and that a found position is the one the
kernel writes. The spec of the kernel (s1, s2) is the part that costs: about nine times the kernel.

Awkward:

* **The loop test of `scatterLoop` was a `Nat` comparison** (`k.toNat < nnz`), which `checkDispatch`'s hot-path
  preset rejects (`Nat.decLt` in the 32-bit and 64-bit loops; the old IR check did not read the loops). The test
  is now `k < nnz.toUSize` (exact by `hn`); `get_scatterLoop` reads it back through `toNat_toUSize_of_lt`. This is
  the only change to a kernel in the step.
* **`getElem_toDense` through `x[i]`.** The statement is `x[i]`, which is `entry x.values (findSorted …)` by
  unfolding, so `getElem_toDense` is `Internal.getElem_toDense` without a conversion; nothing downstream
  unfolded `toDense`, so the `attribute [irreducible]` broke no proof.
* **`entry` against `IndexArray.Internal.entry`.** `SparseVector.Internal.entry` (the entry found in the values)
  and `IndexArray.Internal.entry` (entry `i` of an array) have the same name in namespaces that the file opens;
  the second is written in full.

The bound of the reads of a store through its link, `IndexArray.Internal.toNat_uget_lt_of_entry_lt` (`Dispatch.lean`, next to
`toNat_uget_eq_entry`), is stated once for every operation that has a bounded input array (it replaced one copy each in
`gatherAt`, `SparseVector`, `CscMatrix` and `CooTensor`); the Phase 4 kernels use it too.

### CsrMatrix.toDense

Site removed from `check_trusted.py` (s4): the `CsrMatrix.lean` entry (one `implemented_by`, `Internal.toDenseImpl`,
which was already the safe composition). `toDense` is now `@[inline]`, one line, `SparseVector.toDense
A.toSparseVector`, so CSR uses the scatter lemma through `SparseVector.toDense`. `getElem_toDense` is proved from
`SparseVector.getElem_toDense` and `getElem_toSparseVector` (one `rw`); `toDense_toSparseVector` is `rfl`;
`attribute [irreducible] toDense` follows `getElem_toDense_of_forall_ne`. No proof elsewhere relied on the old
`Tensor.ofFn` body. Kernel lines: 0 new; proof lines: 3.

### CscMatrix.toDense

Sites removed from `check_trusted.py` (s5): the three `CscMatrix.lean` entries (`implemented_by`, `lcProof`,
`unsafe`: `Internal.toDenseImpl`, whose `lcProof` stood for `columnMajor_lt`). `SparseVector.Internal.scatterStorage`
(the `unsafe`-view dispatch it served) has no user left and is removed from `Kernels.lean`. `toDense` is `@[inline]`,
one line, `Internal.toDense A.layout`; `getElem_toDense` is `:= Internal.getElem_toDense …`; `attribute [irreducible]
toDense` follows `getElem_toDense_of_forall_ne`. `CscMatrixLemmas` and `CsrCscConversion` needed no change.

The kernel is `SparseVector.Internal.scatterKernel` at the target `I × J`, unchanged; the new code is the dispatch on
the array `positions 1 nJ (nI * nJ) columnMajor_lt`. The bound of the entries comes from `getElem_positions` and
`columnMajor_lt` through the link (`toNat_uget_eq`, `toNat_uget_lt_of_entry_lt`), a proof. The positions are not sorted, and the
kernel does not need them sorted: `getElem_scatterKernel` asks that they be distinct (`eq_of_columnMajor_eq`: the
row-major position `c + b * nJ` determines the column `c < nJ` and the row `b` by div/mod, and the stored entries of
one column have distinct rows because the column is sorted, `find_eq_some_iff`).

Kernel lines vs proof lines (non-blank lines, docstrings and the module docstring excluded):

| part | lines |
| --- | --- |
| kernel (`scatterKernel`, unchanged) | 0 new |
| formula `toDenseFormula` | 2 |
| wrapper `toDenseArray` | 6 |
| dispatch `Internal.toDense` | 5 |
| proofs: `eq_of_add_mul_eq`, `eq_of_columnMajor_eq`, `toNat_uget_lt_of_entry_lt`, `toNat_uget_eq`, `toFin_pair`, `toDenseArray_eq`, `toDense_eq`, `getElem_toDense` | 80 |

Awkward:

* **The dispatch is on a computed array.** `withStorage` is applied to `positions …`, the tier-1 compiled operation,
  so the probe has one call of `CompressedPattern.positions` (a separate, compiled definition) followed by the size
  test of `nnz` and the match on the storage of its result. `checkDispatchShape` is given that call as `sizeCalls`
  (the call that computes the array before the size test), and asserts the rest as for the other operations: one
  `Nat.decLt` against the closed `USize.size`, the formula once in the cold branch, one specialised call per
  storage, no closure and no instance object. The `positions` kernel itself is checked by its own probe
  (`CompressedIR.lean`).
* **The loops are shared through the specialisation cache.** The scatter loop of the CSC probe is the copy that
  `toDenseProbe` made (same `scatterLoop`, the target type is not part of it), so it is not in the family of the
  CSC probe by name, and an `assertIRHas` on the family finds no packed read. `DispatchCheck.checkDispatchLoops` now
  follows the calls of specialised declarations from the kernels (`reachableSpecs`, moved before it), so that the
  loops of a shared copy are read and held to the hot-path preset; the CSC probe asserts the loops this way and
  `assertIRLacks` closures and instance objects on the family.
* **Row-major against column-major.** The matrix is `CompressedLayout X nJ nI`, so the position of `(i, j)` is
  `toFin j * 1 + toFin i * nJ` in the form of `positions 1 nJ` while NumLean's `toFin (i, j)` is
  `toFin j + nJ * toFin i` (`toFin_pair`, one `omega` with the commutation of the product).

### CooTensor.toDense

Sites removed from `check_trusted.py` (s6): `NumLeanSparse/CooTensor.lean` goes from 2 to 1 `implemented_by`, `lcProof`
and `unsafe` (`Internal.toDenseImpl`; what is left is `compress`, Phase 5). `CooTensor.Internal.scatterAddStorage`
(its dispatch through the `unsafe` view) had no user left and is removed. The bound of the positions comes from
`x.bounded` through the link of the store (`toNat_uget_lt_of_entry_lt`), a proof. `toDense` is `@[inline]`, generic in `X`, and one
line, `Internal.toDense x.indices x.bounded x.values`; `getElem_toDense` keeps its statement with the proof
`:= Internal.getElem_toDense …`; `attribute [irreducible] toDense` follows the theorems of the `ToDense` section
(`getElem_toDense_push`, `getElem_toDense_ofFn`, `getElem_toDense_of_forall_ne`, `toDense_empty`, `toDense_append` are
unchanged and `compress` and its theorems build as before).

The law of the kernel is the scatter lemma at the level of whole `X`s: `getElem_scatterAddKernel`, from
`scatter_obs_eq_foldl` with the observation `HasFlatRepr.get out (p * nX)`, the step `HasFlatRepr.set` and the start
`get_replicate_eq`. The step on the position it writes is `get_set_eq`, on every other position `get_set_ne` on
disjoint blocks (`Nat.mul_add_le_or_mul_add_le_of_ne`); no distinctness and no law of `X`, so the law is the sequential
fold with the accumulator on the left, exact for every `X`.

Kernel lines vs proof lines (non-blank lines, docstrings and the module docstring excluded):

| part | lines |
| --- | --- |
| kernel `scatterAddLoop`, `scatterAddKernel` (`Kernels.lean`) | 40 (the loop test changed, see below) |
| formula `toDenseFormula` | 2 |
| wrapper `toDenseArray` | 6 |
| dispatch `Internal.toDense` | 5 |
| proofs: `toNat_uget_lt_of_entry_lt`, `toDenseArray_eq`, `toDense_eq`, `getElem_toDense` | 22 |
| proof of the kernel law: `fit_of_scatterAddKernel_eq_some`, `getElem_scatterAddKernel` | 70 |

The kernel law is about the size of the s2 law of the scatter of blocks (it has no block-operation law to prove, but the
step carries the `get`/`set` proofs), and the dispatch proof is shorter than s3's because no distinctness or search is
involved: the formula is the same fold, and the stored position read through the store is `entry_eq_toNat_uget`.

Awkward:

* **The loop test of `scatterAddLoop` was a `Nat` comparison** (`k.toNat < nnz`), as in `scatterLoop` (s3): it is now
  `k < nnz.toUSize`, exact by `hn`, and the hypothesis of the scatter lemma is read back by a case split. The only change
  to a kernel in the step.
* **`Nat.mul` stays in the loop.** `HasFlatRepr.get`/`set` take `Nat` offsets, so the loop computes `k * nX` and
  `indices[k] * nX` on small tagged `Nat`s (the entry "Reads and writes of a small tensor at a `USize` offset" of
  `NUMLEAN_GAPS.md`, now also naming this loop). `checkDispatch` on the probe exempts exactly `Nat.mul` (and the
  cold `Nat.shiftRight`), as the `positions` probe does; everything else of the hot-path preset holds for the 32-bit and
  64-bit loops.
* **`toDense` inside `compressImpl`.** The body of `Internal.compressImpl` has the namespace `CooTensor.Internal` open,
  so `toDense x` named `Internal.toDense`; it is written `CooTensor.toDense x`.

### SparseVector.axpy

Sites removed from `check_trusted.py` (s7): `NumLeanSparse/SparseVector.lean` goes from 3 to 2 `implemented_by`, from 5
to 4 `lcProof` and from 3 to 2 `unsafe` (`Internal.axpyImpl`, whose `lcProof` stood for `x.pattern.bounded`; what is left
is `ofDense` and `add`). `SparseVector.Internal.scatterAddStorage` and the file `Internal/SparseVector/Axpy.lean`
(`axpyEntry`, `axpyEntry_eq`) had no user left and are removed. The bound of the positions comes from `p.bounded` through
the link of the store (`toNat_uget_lt_of_entry_lt`), the distinctness from the sortedness of the pattern (`uget_injective`): proofs.
`axpy` is `@[inline]`, generic in `X`, and one line, `Internal.axpy a x.pattern x.values y`; `axpy_eq` keeps its
statement, with a proof through `Internal.axpy_eq` (one `congrArg` at the entry `i`, no unfolding of `axpy`);
`attribute [irreducible] axpy` follows it. The kernel is unchanged.

**The meaning changed, for Phase 6.** Before, `axpy` was `Tensor.ofFn` of the `X`-level entry
`a • v[k] + y[i]` (with `X`'s `•` and `+`), and the kernel agreed with it only under the componentwise laws of `X`. The
definition is now the componentwise scatter-add, `axpyFormula`: the flat component `q` of the result is
`a * v.data[k * nX + q % nX] + y.data[q]` if `q / nX` is the stored position `k` and `y.data[q]` otherwise, with the `*`
and `+` of `K`, exactly what `axpyBlock` computes for every `X` (the stored value on the left of the product, the
accumulator on the right of the sum, no `a * 0` added). The laws of `X` (`LawfulAdd`, `LawfulSMul`, `LawfulZero`,
`smul_zero_of_flat`, `zero_add_of_flat` through the `K` laws) enter only in `axpy_eq`, which says it is the dense
`a • toDense x + y`. So `axpy` no longer takes `[Add X] [SMul K X]` (they were used only by the old reference body);
`axpy_eq` keeps them as hypotheses of the law. A `Float64` bit-for-bit statement about the kernel is now a theorem
(`axpyArray_eq`), not a fact about the reference.

The component law of the kernel is `get_scatterAddKernel` (`ScatterSpec.lean`): `get_scatterLoop` with `axpyBlock`
and the update `a * vals[k * nX + c] + acc`. Two general corollaries of the scatter lemma were added there,
`foldl_update_of_eq` and `foldl_update_of_forall_ne` (the writes of s1 are their case `g k _ = w k`).

Kernel lines vs proof lines (non-blank lines, docstrings and the module docstring excluded):

| part | lines |
| --- | --- |
| kernel `scatterAddKernel` (`Kernels.lean`, unchanged) | 8 |
| formula `axpyFormula` | 9 |
| wrapper `axpyArray` | 4 |
| dispatch `Internal.axpy` | 5 |
| proofs: `block_comp_lt`, `axpyArray_eq`, `axpy_eq_formula`, `Internal.axpy_eq` | 85 |
| proof of the kernel law: `get_scatterAddKernel`, `foldl_update_of_*` | 55 |

Awkward:

* **The formula is a tensor of flat components.** It is built with `ArrayType.ofFn (nI * nX)` directly. `Tensor.flatEquiv.symm`
  gives the same tensor, but the specialiser does not inline its `Equiv` structure, so the cold copy of the formula
  carries `pap`/`app` closures into the family and fails the `assertIRLacks` on the whole family. The component proofs need
  `q = q / nX * nX + q % nX` (`Nat.div_add_mod'`) and `ArrayType.get_congr`.
* **`Fits` is tested once, in `axpyArray`.** The kernel takes `hfit` as an argument (it has no test of its own), so the
  wrapper is `if hfit : Fits … then kernel else formula`; `y` is used once on each path, so the update is in place when `y`
  is exclusive (the run-time tests with a shared and an exclusive `y` pass unchanged).
* **`withStorage`'s formula is called once** in the cold branch of the size test (`checkDispatch`), and the loops of the
  three storages run the one `scatterLoop` with `axpyBlock`: `uwriteFloat` and `Float.add` in the loop, no closure.

### SparseVector.ofDense

Sites removed from `check_trusted.py` (s9): `NumLeanSparse/SparseVector.lean` goes from 2 to 1 `implemented_by`, from 4
to 2 `lcProof` and from 2 to 1 `unsafe` (`Internal.ofDenseImpl`, whose two `lcProof`s stood for the sortedness and the
boundedness of the indices; what is left is `add`). Both are now proofs, from the spec of the compaction kernel (s8,
`compactStorage_spec`): the stored entries are the kept positions, which are strictly increasing
(`pairwise_keptPositions`) and below `nI` (`sorted_bounded_of_entries`). `ofDense` is `@[inline]`, generic in `X`, and one
line, `⟨(Internal.ofDense x).1, (Internal.ofDense x).2⟩`; `ofDense_eq` states the kept-positions form (the former body)
with the proof `congrArg … (Internal.ofDense_eq x)`; `toDense_ofDense` keeps its statement and goes through it (`rw
[ofDense_eq]`, then `eq_of_kept_indices` on the explicit vector), `nnz_ofDense` likewise; `attribute [irreducible]
ofDense` follows them. `CsrMatrix.ofDense`/`CscMatrix.ofDense` and their lemmas build unchanged.

**A size test the goal did not expect.** `Internal.ofDense` is `if hI : nI < USize.size then <kernel> else
ofDenseFormula x`. The spec of the kernel needs `nI < USize.size` (s8): `IndexInteger` reads a store only at `USize`
positions and the logic has no bound on the size of a store, so a position of the result cannot be tied to a read
otherwise. A real physical tensor always passes the test (as for the other templates, where the `withStorage` size rule
is the same comparison), and the formula is the cold branch: the former body, `@[noinline, nospecialize]`. There is no
`withStorage` (no input index array) and no check of the result. An `IndexInteger` law relating `wrap (push s x)` to
`push` for positions beyond `USize.size` would remove the test; it is not worth a change to the class.

Kernel lines vs proof lines (non-blank lines, docstrings and the module docstring excluded):

| part | lines |
| --- | --- |
| kernel `compactLoop`, `compactKernel`, `compactStorage` (`Kernels.lean`, unchanged) | 35 |
| formula `ofDenseFormula` | 5 |
| definition `Internal.ofDense` (one size test, the kernel, the proofs of the two invariants) | 14 |
| proofs: `sorted_bounded_of_entries`, `sigma_eq_of_entries`, `ofDense_eq` | 35 |
| proof of the kernel spec (s8): `compactLoop_inv`, `compactsTo_of_inv`, `compactKernel_spec`, `compactStorage_spec` and helpers | about 140 |

Awkward:

* **The size test (above).** It is one `Nat.decLt` against the closed `USize.size`, folded into a constant for a literal
  `nI`; the IR shows the formula once, in the branch where it fails.
* **The sigma type.** `(p : Pattern nI) × Tensor X (Fin p.nnz)` has a dependent second component; `ofDense_eq` is
  `sigma_eq_of_entries`: equal `nnz`, `IndexArray.ext` on the entries, `Tensor.ext` on the values (no `HEq`, by `subst`
  of the equal sizes).
* **A private lemma cannot be used by an `@[inline]` body.** `sorted_bounded_of_entries` is public for that reason.
* **The IR check leaves out the closed constants.** The cold call of the `nospecialize` formula is passed the instance
  objects of `Float64`, built once as closed constants that are partial applications (`pap`); the existing
  `assertIRLacks` on the family reads them. The probe walks the family without its closed constants and asserts no
  `app`, `pap` or `IndexInteger.mk` in the rest (the probe, the specialised kernel and its loop).

### SparseVector.add

Sites removed from `check_trusted.py` (s12): the last three of `NumLeanSparse/SparseVector.lean` (`implemented_by` 1,
`lcProof` 2, `unsafe` 1: `Internal.addImpl`, whose two `lcProof`s stood for the sortedness and the bound of the merged
indices) and the three `unsafe` of `NumLeanSparse/Internal/SparseVector/Merge.lean` (`mergeKernelLeft`,
`mergeStorageAt`, `mergeStorage`, the unchecked nested dispatch). Neither file has an entry any more. `add` is
`@[inline]`, generic in `X`, one line (`let r := Internal.add …; ⟨r.1, r.2⟩`); `add_eq` states the former body
(`⟨x.pattern.union y.pattern, mergeValues …⟩`) with the proof `congrArg … (Internal.add_eq …)`; `toDense_add` keeps its
statement and goes through `add_def` (`x + y = x.add y`, the instance) and `add_eq`; `attribute [irreducible] add`
follows it. `pattern_add` and `addSamePattern_eq_add` (`SparseVectorLemmas.lean`) keep their statements, `pattern_add`
by `rw [add_def, add_eq]`.

The dispatch (`Internal/SparseVector/MergeDispatch.lean`) is the two-input form of `Dispatch.lean`, as `positions`: the
output entry type from `nI` (`UInt32` if `nI ≤ 2 ^ 31`; `UInt64` if `nI ≤ 2 ^ 63` and `nI ≤ USize.size`, else the
formula; `Nat` otherwise), an outer `withStorage` on `px.indices` whose function is one call of `addInner` (the outer
store, its link and the exactness `hκ` of the output type as arguments), an inner `withStorage` on `py.indices` whose
function is one call of `addArray` (the kernel, with the fallback `addFormula` on `none`). The `some` branch builds the
pattern with real proofs from `mergeKernel_spec` and `sorted_bounded_of_mergesTo` (s11), and the same spec gives
`addArray_eq` through `sigma_eq_of_entries` (s9's lemma, now public).

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel `pushBlock`, `mergeLoop`, `mergeKernel` (`Merge.lean`) | about 110 |
| dispatch and its proofs (`MergeDispatch.lean`: `addFormula`, `addArray`, `addArray_eq`, `addInner`, `add`, `add_eq`) | about 85 |
| proof of the kernel spec (s10, s11, `MergeSpec.lean`) | about 660 |

Awkward:

* **The size of the output.** The spec reads the pushed store back through `IndexInteger`, only at `USize` positions,
  so it needs `p + q < USize.size` (s10, s11). The kernel's own size test now includes it
  (`MergeFits nX p q ∧ p + q < USize.size`), so its `none` covers it and `mergeKernel_spec` no longer takes it as a
  hypothesis: one more `Nat.add` and comparison in the cold set-up of the kernel, before the loop.
* **The IR check of the merge loops.** `checkNestedDispatch` passes with `allow := ["Nat.shiftRight", "Nat.mul",
  "ctor_0[Prod.mk]"]`: the byte-size arithmetic of `Buffer.push`/`HasFlatRepr.push` on the two output buffers and the
  `Nat` offsets of `HasFlatRepr.get` at a two-sided position (both in `NUMLEAN_GAPS.md`, whose entries now name the
  merge loop), and the result pair that the loop returns once, at its exit.
* **A formula generic in `X`.** The kernel copies call `addFormula` through its specialised copy (`addFormula._at_…`),
  which `checkKernelCopy` did not count as the fall back; it now accepts it, as `checkDispatchShape` already did, and
  does not walk the formula's copy as a part of the kernel. The negative tests of `CompressedIR.lean` are unchanged and
  pass.
* **The run-time test** checks that the kernel ran with a test-local `unsafe` helper through `unsafeWithStorage`
  (`kernelRuns`, at the output type that `Internal.add` chooses) and compares `x + y` with the model.

### Phase 3 summary (s13)

**Done.** `toDense` of the four types, `SparseVector.ofDense`, `add` and `axpy` follow the template: one-line
tier-1 calls of `Internal` operations, `attribute [irreducible]` after their theorems, no `unsafe`, `lcProof` or
`implemented_by` in `SparseVector.lean`, `CsrMatrix.lean`, `CscMatrix.lean` and (for `toDense`) `CooTensor.lean`.
Settled names: `SparseVector.Internal.toDense` (`toDenseFormula`, `toDenseArray`, kernel `scatterKernel`),
`SparseVector.Internal.ofDense` (`ofDenseFormula`, kernel `compactKernel`, spec `compactKernel_spec`),
`SparseVector.Internal.add` (`addFormula`, `addArray`, `addInner`, kernel `mergeKernel`, spec `mergeKernel_spec`),
`SparseVector.Internal.axpy` (`axpyFormula`, `axpyArray`), `CooTensor.Internal.toDense`
(`getElem_scatterAddKernel`), `CscMatrix.Internal.toDense`; `CsrMatrix.toDense` is `SparseVector.toDense` of
`toSparseVector`. The scatter lemma is `SparseVector.Internal.scatter_obs_eq_foldl` (`ScatterSpec.lean`): SparseVector
and CSC reach it through `getElem_scatterKernel`, COO through `getElem_scatterAddKernel`, CSR through
`SparseVector.toDense`. The dead `scatterStorage`, `scatterAddStorage` (both) and `axpyEntry` are gone.

Rule 4: the build has no warnings, `lake exe numleansparsetests` passes, the IR tests pass, and `check_trusted.py`
exits 0 at 55 sites (79 to 55: `SparseVector.lean` 14, `Merge.lean` 3, `CooTensor.lean` 3, `CscMatrix.lean` 3,
`CsrMatrix.lean` 1). Its listing:

```
NumLeanSparse/BlockMatrixProduct.lean:130 implemented_by blockMatVecMul
NumLeanSparse/BlockMatrixProduct.lean:147 implemented_by blockVecMatMul
NumLeanSparse/CooTensor.lean:198 unsafe Internal.compressImpl
NumLeanSparse/CooTensor.lean:200 lcProof Internal.compressImpl
NumLeanSparse/CooTensor.lean:212 implemented_by compress
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:182 unsafe blockWrites
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:184 lcProof blockWrites
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:188 unsafe blockRead
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:189 lcProof blockRead
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:197 unsafe blockStep
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:216 unsafe blockProductLeft
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:219 lcProof blockProductLeft
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:226 unsafe blockProductStorage
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean:255 unsafe blockMatVecMulImpl
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:148 unsafe blockScatterStep
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:165 unsafe blockScatterLeft
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:169 lcProof blockScatterLeft
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:177 unsafe blockScatterStorage
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean:211 unsafe blockVecMatMulImpl
NumLeanSparse/Internal/Compressed/CompressByInner.lean:89 unsafe Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:103 lcProof Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:103 lcProof Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:110 unsafe Internal.compressByInnerImpl
NumLeanSparse/Internal/Compressed/CompressByInner.lean:121 implemented_by compressByInner
NumLeanSparse/Internal/CooTensor/Kernels.lean:178 unsafe compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:186 lcProof compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:193 unsafe compressAt
NumLeanSparse/Internal/CooTensor/Kernels.lean:201 unsafe compressStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafeCast unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafe unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:204 unsafe unsafeWithStorage
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:157 unsafe segmentProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:160 lcProof segmentProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:166 unsafe segmentProductStorage
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:187 unsafe matVecMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean:205 unsafe vecMatMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:273 unsafe rowMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:277 lcProof rowMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:284 unsafe rowMatrixStorage
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:320 unsafe scatterMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:324 lcProof scatterMatrixLeft
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:330 unsafe scatterMatrixStorage
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:353 unsafe matMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean:372 unsafe matMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:141 unsafe scatterProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:144 lcProof scatterProductLeft
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:151 unsafe scatterProductStorage
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:173 unsafe matVecMulImpl
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean:191 unsafe vecMatMulImpl
NumLeanSparse/SparseMatrixProduct.lean:78 implemented_by matVecMul
NumLeanSparse/SparseMatrixProduct.lean:85 implemented_by vecMatMul
NumLeanSparse/SparseMatrixProduct.lean:92 implemented_by matMul
NumLeanSparse/SparseMatrixProduct.lean:155 implemented_by matVecMul
NumLeanSparse/SparseMatrixProduct.lean:162 implemented_by vecMatMul
NumLeanSparse/SparseMatrixProduct.lean:169 implemented_by matMul

NumLeanSparse/BlockMatrixProduct.lean: implemented_by=2
NumLeanSparse/CooTensor.lean: implemented_by=1, lcProof=1, unsafe=1
NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean: lcProof=3, unsafe=6
NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean: lcProof=1, unsafe=4
NumLeanSparse/Internal/Compressed/CompressByInner.lean: implemented_by=1, lcProof=2, unsafe=2
NumLeanSparse/Internal/CooTensor/Kernels.lean: lcProof=1, unsafe=3
NumLeanSparse/Internal/IndexArray/Raw.lean: unsafe=2, unsafeCast=1
NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean: lcProof=1, unsafe=4
NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean: lcProof=2, unsafe=6
NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean: lcProof=1, unsafe=4
NumLeanSparse/SparseMatrixProduct.lean: implemented_by=6
```

Kernel lines against proof lines: see the per-operation sections above (`toDense` 45 kernel / about 450 proof for the
scatter spec shared by three operations; the merge spec `MergeSpec.lean` costs several times `mergeKernel`).
IR: the loops pass the hot-path preset with no `box`; the exemptions are `Nat.mul` and `Nat.shiftRight` for
`HasFlatRepr.get`/`set` and `Buffer.push` offsets (existing `NUMLEAN_GAPS.md` entries) and `Prod.mk` at the
merge's exit.

Awkward points for Phase 6:

* **`axpy` is componentwise.** `axpy a x y` means `a * x + y` at each component with `K`'s `*` and `+`, for every
  `X`; the laws of `X` appear only in `axpy_eq`. The signature lost `[Add X] [SMul K X]`.
* **The `Sigma` result.** Operations that build a `SparseVector` (`ofDense`, `add`) return `Σ nnz, …` from
  `Internal`, re-packed in tier 1, and their equality goes through `sigma_eq_of_entries` (equal `nnz`, `IndexArray.ext`,
  `Tensor.ext`, no `HEq`).
* **The form of the scatter lemma.** `scatter_obs_eq_foldl` takes the loop by its unfolding equation and observes one
  slot; the kernel laws (`get_scatterLoop`) and the spec of the sequential scatter-add are instances. It belongs in
  NumLean next to `ArrayType.scatterBlocks` (`NUMLEAN_GAPS.md`).
* **Size bounds.** `IndexInteger` reads a store only at `USize` positions, so `ofDense` and `add` test
  `nI < USize.size` and `p + q < USize.size` (the latter inside `mergeKernel`).

Carried into Phase 4 (what Phase 3 settled and the products reuse):

* **Shared lemmas, not copies.** The bound of a store read through its link is
  `IndexArray.Internal.toNat_uget_lt_of_entry_lt` (hypothesis `Quot.mk _ (wrap s h) = x` and `∀ i, entry x i < bound`;
  `idx.Bounded n` is definitionally the latter); the link lemmas `get_wrap_push_lt`/`get_wrap_push_size` and
  `uget_injective`, `sigma_eq_of_entries`, `sorted_bounded_of_entries` are public. Search them before proving a
  bound or a distinctness fact again; a second copy is a defect (the gate of Phase 3 found four copies, in `gatherAt`,
  `SparseVector`, `CscMatrix` and `CooTensor`, and replaced them by the one shared lemma).
* **Loop tests are `USize` comparisons.** A loop test `k.toNat < n` compiles to `Nat.decLt` and fails `checkDispatch`'s
  hot-path preset; write `k < n.toUSize` and read it back with `toNat_toUSize_of_lt` (as `scatterLoop`,
  `scatterAddLoop`). The IR probe reads the loops of the specialised copies through `reachableSpecs`, also when the
  specialisation cache shares them with another probe.
* **Where a `USize.size` bound goes (owner decisions 5 and 6).** The only run-time check that may stand in for a proof
  is a comparison with the closed `USize.size`, once per call and outside every loop (decision 6). Any other fact a
  kernel spec needs comes from a proof, the invariants of the structure or a lemma; if it cannot, the phase stops and
  reports it with the cost of the check (decision 5). Phase 3 placed the one comparison in three ways: `ofDense` tests
  `nI < USize.size` in its dispatch and its spec takes `hI`; `axpy` tests `Fits` in the wrapper and the kernel takes
  `hfit`; `add` has an `Option` kernel under nested `withStorage`, so it put `p + q < USize.size` into the kernel's own
  size test (`MergeFits nX p q ∧ p + q < USize.size`), and the `none` of the kernel covers it and the wrapper keeps the
  one fallback that `checkKernelCopy` requires. Rule: when an `Option` kernel runs under `withStorage` and its spec
  needs a `USize.size` bound, that bound goes into the kernel's size test. This licenses no other check.
* **Generic formulas.** A formula generic in `X` is built from `ArrayType.ofFn` directly (no `Equiv` structure, which
  leaves closures in the cold copy); the probe exempts only the recorded `Nat.mul`/`Nat.shiftRight` (and `Prod.mk` at
  an exit), each tied to a `NUMLEAN_GAPS.md` entry.

## Phase 4: products [done]

- `matVecMul`, `vecMatMul`, `matMul` of `CsrMatrix` and `CscMatrix` (`SparseMatrixProduct.lean`) and
  `blockMatVecMul`, `blockVecMatMul` (`BlockMatrixProduct.lean`), with the `lcProof`s of their kernel files.
- `vecMatMul` is a scatter whose additions per output entry must be shown to happen in increasing stored
  position, as `getElem_vecMatMul` states.
- Follow the template as Phase 3 settled it (see "Carried into Phase 4" above): reuse the shared bound and
  distinctness lemmas, `USize` loop tests; size bounds against `USize.size` go into the kernel's size test (decision
  6); any other bound is a proof or a stop-and-report (decision 5).
- Rerun the Phase 5 and Phase 6 benchmarks of the first pass (idle machine, gated); record the numbers next to the
  old ones.

**Done.** The six scalar products of `CsrMatrix`/`CscMatrix` (`matVecMul`, `vecMatMul`, `matMul` of each) and the two
block products of `CsrMatrix` (`blockMatVecMul`, `blockVecMatMul`) are one-line calls of `Internal` dispatches (nested `withStorage`, kernel with a
formula fallback), each with its `getElem_` theorem proved from the kernel's specification. No `implemented_by`,
`…Impl`, `…Ref`, `unsafeWithStorage` or `lcProof` remains in the product files; trusted sites 55 to 15. The gated
benchmarks of the first pass are rerun and within budget. Summary below.

## Phase 4 record [done]

### matVecMul (row kernel)

Sites removed from `check_trusted.py` (s3): the entries of `NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean`
(`lcProof` 1, `unsafe` 4: `segmentProductLeft`, `segmentProductStorage`, `CsrMatrix.Internal.matVecMulImpl`,
`CscMatrix.Internal.vecMatMulImpl`), and two `implemented_by` of `SparseMatrixProduct.lean` (`CsrMatrix.matVecMul`,
`CscMatrix.vecMatMul`; the entry is now 4). The two reference bodies `matVecMulRef` and `vecMatMulRef` of the row
kernel are gone: the reference is the cold formula `CompressedLayout.Internal.segmentProductFormula`, which is part of
the dispatch.

`CsrMatrix.matVecMul` and `CscMatrix.vecMatMul` are `@[inline]` one-liners (`Internal.matVecMul A x`,
`Internal.vecMatMul x A`); `getElem_matVecMul` and `getElem_vecMatMul` keep their statements, proved
`:= Internal.getElem_…`, and `attribute [irreducible]` follows them. The dispatch is
`Internal/SparseMatrixProduct/RowDispatch.lean`, the two-input form of `Dispatch.lean`: the outer `withStorage` on
`L.pattern.pointers` calls `segmentProductInner` (the pointer store and its link `hlp`), whose `withStorage` on
`L.pattern.indices` calls `segmentProductArray`, which is `match segmentProductKernel … with | some y => y | none =>
segmentProductFormula L x`; the bound of the stored indices comes from `L.pattern.bounded` through
`toNat_uget_lt_of_entry_lt`. `segmentProductArray_eq` is `getElem_segmentProductKernel` (s2) in the `some` case and
`rfl` in the other. The IR (`SparseMatrixProductIR.lean`): `checkNestedDispatch` passes for a `@[noinline]` caller of
`segmentProduct` at `Float64` and for a caller of the tier-1 `CsrMatrix.matVecMul`; the loop assertions are unchanged
(`segmentDotLoop`, `segmentProductLoop`: hot-path preset, no `box`, no `Nat.`). The run test (`kernelRuns`, a
test-local `unsafe` helper through `unsafeWithStorage`) checks that the kernel gives `some` on every test input and
the products are compared bit for bit with the model and with `segmentProductFormula`.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel `segmentDotLoop`, `segmentProductLoop`, `segmentProductKernel` (`Kernels.lean`, with `SegmentProductFit`) | 80 |
| old unsafe dispatch and bodies in `Kernels.lean` (`segmentProductLeft`, `segmentProductStorage`, the `…Impl` and `…Ref`) | 32 |
| dispatch and its proofs (`RowDispatch.lean`: formula, `segmentProductArray`, `_eq`, `Inner`, `segmentProduct`, `getElem_segmentProduct`) | about 55 |
| the products on the matrices (`Internal.matVecMul`, `vecMatMul`, their `getElem_…`, two reindex lemmas) | about 38 |
| proof of the kernel spec (s2, `KernelsSpec.lean`) | 120 |
| shared segment-loop lemmas (s1, `SegmentLoop.lean`, used by every segment kernel of the phase) | 215 |

Awkward:

* **Reading the kernel from its spec.** The proof is a `Fin.foldl` over the segments of the loop's body
  (`segmentLoop_eq_foldl`), one slot observation (`obs_foldl_eq_foldl`) and the inner loop as `foldSegment`: the
  kernel is 80 lines and its spec 120 plus the 215 shared; the shared part is where the effort went, not the loop.
* **A formula that calls a fold with a lambda.** `segmentProductFormula` has the closure of the lambda `acc + v * x[j]`
  in its cold copy at `Float64` unless `CompressedLayout.foldSegment` is `@[specialize]` (a definition that passes its
  function argument to the `Fin.foldl` loop is not specialised by default). Marking it fixed the family (`NUMLEAN_GAPS.md`);
  the formula is built from `ArrayType.ofFn` directly, as the rule for generic formulas says.
* **Reindex lemmas.** NumLean's `Tensor.getElem_reindex_of_fin`/`getElem_reindex_to_fin` are stated for `I : Type`,
  and `CsrMatrix` has `I : Type v`; two primed copies for any universe live in `RowDispatch.lean` (`NUMLEAN_GAPS.md`).
* **Imports.** `ScatterKernels.lean` had its imports of `CsrMatrix`, `CscMatrix` and `IndexArray.Raw` through
  `Kernels.lean`; they are now its own.
* **The tier-1 probe shares copies.** The specialisation cache gives the caller of `CsrMatrix.matVecMul` the copies of
  `segmentProductProbe`, so the loops are read from the kernels reached through `storageCallees` (as `gatherTier1Probe`),
  not by family name.

### vecMatMul (scatter kernel)

Sites removed from `check_trusted.py` (s5): the entries of `NumLeanSparse/Internal/SparseMatrixProduct/ScatterKernels.lean`
(`lcProof` 1, `unsafe` 4: `scatterProductLeft`, `scatterProductStorage`, `CscMatrix.Internal.matVecMulImpl`,
`CsrMatrix.Internal.vecMatMulImpl`), and two `implemented_by` of `SparseMatrixProduct.lean` (`CscMatrix.matVecMul`,
`CsrMatrix.vecMatMul`; the entry is now 2, the two `matMul`). The reference bodies `CscMatrix.Internal.matVecMulRef` and
`CsrMatrix.Internal.vecMatMulRef` are gone: the reference is the cold formula `scatterProductFormula`.

`CscMatrix.matVecMul` and `CsrMatrix.vecMatMul` are `@[inline]` one-liners of `Internal.matVecMul` /
`Internal.vecMatMul`, which call `CompressedLayout.Internal.scatterProduct`; `getElem_matVecMul` and `getElem_vecMatMul`
keep their `foldInner` statements, proved `:= Internal.getElem_…`, and `attribute [irreducible]` follows them. The dispatch
(`ScatterDispatch.lean`) is s3's, line for line: outer `withStorage` on the pointers calling `scatterProductInner`, inner
`withStorage` on the indices calling `scatterProductArray` (`match scatterProductKernel … with | some y => y | none =>
scatterProductFormula L x`), the bound of the indices from `L.pattern.bounded` through `toNat_uget_lt_of_entry_lt`;
`scatterProductArray_eq` is `getElem_scatterProductKernel` (s4) in the `some` case and `rfl` in the other. The IR:
`checkNestedDispatch` passes for a `@[noinline]` caller of `scatterProduct` at `Float64` and for a caller of the tier-1
`CscMatrix.matVecMul`; the loop assertions on `scatterSegmentLoop` and `scatterProductLoop` (`ureadFloat`, `uwriteFloat`,
hot-path preset, no `box`, no `Nat.`) are unchanged. The run test (`scatterKernelRuns`, a test-local `unsafe` helper) checks
that the kernel gives `some` on every input, and compares the products with the model and with `scatterProductFormula`.

How the order was shown (s4): the spec states `y[n] = L.foldInner n 0 fun acc o v => acc + v * x[o]` for any `R` with
`Zero`, `Add`, `Mul` and no laws, with no distinctness of the stored indices. The outer loop is the `Fin.foldl` over the
segments (`segmentLoop_eq_foldl`) and the entry `n` is observed through it with one slot (`obs_foldl_eq_foldl`); in a segment
`get_scatterSegmentLoop` takes `rangeLoop_eq_foldl` and observes the slot `n` of the stored index, giving `foldSegment` with
`if n' = n`, which is the body of `foldInner`. So the increasing stored position is the order of the two nested folds, not a
separate argument.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel `scatterSegmentLoop`, `scatterProductLoop`, `scatterProductKernel` (`ScatterKernels.lean`) | 79 |
| old unsafe dispatch and bodies in `ScatterKernels.lean` (`scatterProductLeft`, `scatterProductStorage`, the `…Impl` and `…Ref`) | 32 |
| dispatch and its proofs (`ScatterDispatch.lean`: formula, `scatterProductArray`, `_eq`, `Inner`, `scatterProduct`, `getElem_scatterProduct`) | about 48 |
| the products on the matrices (`Internal.matVecMul`, `vecMatMul`, their `getElem_…`) | about 35 |
| proof of the kernel spec (s4, `ScatterKernelsSpec.lean`) | 146 |
| shared segment-loop lemmas (s1, `SegmentLoop.lean`) | 215, shared with the row kernel |

Awkward:

* **The dispatch is a copy of s3's.** Only the names, the formula and the kernel change; the two files could share a
  generic dispatch only by passing the kernel as an argument, which the specialiser would not turn into a loop per storage
  (the function passed to `withStorage` must be one call of a named `@[specialize]` definition).
* **`foldInner` needs `@[specialize]` too**, as `foldSegment` did (s3): it passes its function to a `Fin.foldl` loop, so the
  lambda of `scatterProductFormula` stayed a closure in its cold copy at `Float64` without it (`NUMLEAN_GAPS.md`).
* **Imports.** `MatrixKernels.lean` had its imports of `CsrMatrix`, `CscMatrix` and `IndexArray.Raw` through
  `ScatterKernels.lean`; they are now its own.
* **The scatter spec is longer than the row spec** (146 against 120 lines): the segment body has a write at a position read
  from the indices, and the observation of one slot needs the case of the other slots.

### matMul

Sites removed from `check_trusted.py` (s8): the entries of `NumLeanSparse/Internal/SparseMatrixProduct/MatrixKernels.lean`
(`lcProof` 2, `unsafe` 6: `rowMatrixLeft`, `rowMatrixStorage`, `scatterMatrixLeft`, `scatterMatrixStorage`, and the two
`matMulImpl`) and the last two `implemented_by` of `SparseMatrixProduct.lean`, whose entry is gone. No file of
`NumLeanSparse/Internal/SparseMatrixProduct/` and no tier-1 file of the six products has a site; the two `matMulRef` are
gone, the reference being the cold formulas `rowMatrixFormula` and `scatterMatrixFormula`.

`CsrMatrix.matMul` and `CscMatrix.matMul` are `@[inline]` one-liners of `Internal.matMul`; `getElem_matMul` keeps its
statement, proved `:= Internal.getElem_matMul`, and `attribute [irreducible]` follows. The dispatch
(`MatrixDispatch.lean`) is s3's and s5's, once for `rowMatrix` and once for `scatterMatrix`: `…Formula`, `…Array`
(kernel with fallback), `…Inner`, `@[inline]` `rowMatrix`/`scatterMatrix`, each with its `_eq`, and `getElem_rowMatrix`,
`getElem_scatterMatrix` at the flat position `o * nL + l`. `…Array_eq` is `getElem_rowMatrixKernel` /
`getElem_scatterMatrixKernel` (s6, s7) in the `some` case and `rfl` in the other. The formulas are `ArrayType.ofFn` over
the flat position `q` with `Fin.divNat` and `Fin.modNat` (no `Equiv`, so no closure in the cold copy); every position is
`o * nL + l` (`exists_mul_add_of_fin`). `B` is read as `Tensor R (Fin (nJ * nL))` and the result is reindexed to `I × L`;
the position of `(i, l)` is `toFin i * nL + toFin l` (`Tensor.toFin_pair`, from `IndexType.toFin_prod` and
`finProdFinEquiv_apply_val`, as in `CscMatrix.Internal.toDense`), and the entry of `B` at the position of
`(fromFin j, l)` is `B[(fromFin j, l)]` by `fromFin_toFin`. IR: the probes call `rowMatrix` and `scatterMatrix` at
`Float64` with `nL = 3`, `checkMatrixKernel` now begins with `checkNestedDispatch`, and `checkMatrixKernel` and
`checkBlockLoop` are otherwise unchanged (hot-path preset, no `box`, no `Nat.` in the loops). The run tests show with
`rowMatrixKernelRuns` and `scatterMatrixKernelRuns` (test-local `unsafe` helpers) that the kernels give `some` on every
input, and compare the products with the models and the formulas.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernels `addScaledBlock`, `rowAxpyLoop`, `scatterAxpyLoop`, `rowMatrixLoop`, `scatterMatrixLoop`, `rowMatrixKernel`, `scatterMatrixKernel` (`MatrixKernels.lean`) | 198 |
| old unsafe dispatch and bodies in `MatrixKernels.lean` (the `…Left`, `…Storage`, `…Impl`, `…Ref`) | 44 |
| dispatch of the two kernels and its proofs (`MatrixDispatch.lean`: formulas, entry lemmas, `…Array`, `…Inner`, `rowMatrix`, `scatterMatrix`, `_eq`, `getElem_…`) | about 175 |
| the products on the matrices (`Internal.matMul`, `getElem_matMul`, `Tensor.toFin_pair`) | about 55 |
| proof of the kernel specs (s6, s7, `MatrixKernelsSpec.lean`, with the block law) | 361 |
| shared segment-loop lemmas (s1, `SegmentLoop.lean`) | 215, shared with the other two kernels |

Awkward:

* **The flat position.** The kernels live on `Fin (nOuter * nL)`, so the formula and its entry lemma need `divNat` and `modNat`
  and the equations `(o * nL + l) / nL = o`, `(o * nL + l) % nL = l`, which hold only for `nL > 0` (given by `l : Fin nL`); a
  rewrite under the proof of `Nat.mul_add_lt_mul_of_lt_of_lt_right` is not type correct, so the proofs state the position as a
  `show` of its value first.
* **The reindexing to `I × L`.** `Tensor.getElem_reindex_of_fin'` (s3) gives `toFin (i, l)`; the second index of the entry of `B`
  is `l : L` itself, so the fold of the kernel at `toFin l` has to be matched with `(fromFin j, l)` through `toFin_pair` and
  `fromFin_toFin`, not by a computation.
* **`MatrixKernels.lean` keeps no import of the matrices.** It needs none; `MatrixDispatch.lean` imports the matrices through
  `RowDispatch.lean`.
* **The dispatch is a third copy.** `segmentProduct`, `scatterProduct` and `rowMatrix`/`scatterMatrix` differ in names, the
  formula and the kernel only (the same limit as in the s5 record).

### blockMatVecMul

Sites removed from `check_trusted.py` (s9, s12): the entries of `NumLeanSparse/Internal/BlockMatrixProduct/Kernels.lean`
are gone. s9 made the block step safe (`blockRead`, `blockWrites`, `blockStep` with proofs of their bounds, `unsafe` 6 to
3, `lcProof` 3 to 1); s12 deleted `blockProductLeft`, `blockProductStorage`, `blockMatVecMulImpl` and
`blockMatVecMulRef` (`unsafe` 3, `lcProof` 1). `BlockMatrixProduct.lean` kept one `implemented_by`, that of
`blockVecMatMul`, which s13 removed.

`CsrMatrix.blockMatVecMul` is an `@[inline]` one-liner of `Internal.blockMatVecMul`, which calls
`CompressedLayout.Internal.blockProduct` on the layout (`Internal/BlockMatrixProduct/RowDispatch.lean`); `getElem_blockMatVecMul`
keeps its statement, proved `:= Internal.getElem_blockMatVecMul`, and `attribute [irreducible] blockMatVecMul` follows. The
`expandBlocks` theorems are unchanged. The dispatch is s3's with one difference: `blockProduct` builds the block step
(`blockStep m n L.values.data x.data`) and passes it through `blockProductInner` to `blockProductArray`, with an erased proof
`hstep` that it is that step, so that at a call with a literal shape the step is built with the literal and the inner dispatch
and the kernel are specialised on it. `blockProductArray_eq` is `getElem_blockProductKernel` (s10) in the `some` case and
`rfl` in the other. The formula `blockProductFormula` is `@[nospecialize]`, as `blockMatVecMulRef` was.

IR: the probe calls `blockProduct` at `Float64`, `h(3, 3)` and literal sizes; `checkNestedDispatch` passes against
`blockProductFormula`, and the straight-line counts of the inner loop (1 `case`, 15 `ureadFloat`, 9 `Float.mul`, 9
`Float.add`, 3 `uwriteFloat`), the packed reads, the hot path and the absence of `box` are unchanged. The run tests show with
`blockKernelRuns` (a test-local `@[inline] unsafe` helper, given at each literal shape) that the kernel gives `some` on every
input, and compare `A *ᵥ x` with the formula and the model.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel: loops, `blockProductKernel`, `BlockProductFit`, the safe step `blockRead`/`blockWrites`/`blockStep` (`Kernels.lean`) | 132 |
| old `Kernels.lean` (the same with `lcProof`, plus the unsafe dispatch and the bodies) | 162 |
| dispatch and its proofs (`RowDispatch.lean`: formula, `blockProductArray`, `…Inner`, `blockProduct`, `_eq`, `getElem_…`, `Internal.blockMatVecMul`) | 97 |
| step laws (s9, `StepSpec.lean`, shared with the scatter kernel) | 131 |
| kernel spec (s10, `KernelsSpec.lean`, its block lemmas shared with the scatter spec of s11) | 200 |
| shared segment-loop lemmas (s1, `SegmentLoop.lean`) | 215, shared with the other kernels |

Awkward:

* **The cold formula takes instance objects.** At a concrete scalar the formula cannot be specialised: `STensor.matVecMul` at a
  symbolic shape does not compile (`NUMLEAN_GAPS.md`, "Code generation of `STensor.matVecMul` at a concrete scalar"; I tried
  `@[noinline, specialize m n]`, and the specialiser still timed out). So it is `@[nospecialize]`, and the cold branches pass it
  the instance objects of `Float64`: closed constants built once, and `pap`s inside them. The IR checks accept these in the
  cold branch only: `checkDispatchShape`, `checkNestedShape` and `checkNestedDispatch` (`NumLeanSparseTests/DispatchCheck.lean`)
  have a flag `coldInstances` that skips the closed constants in the closure check and admits calls of instance constants. The
  test's own family check (`assertNoInstancesOutsideFallback`) lets an `STensorOps` instance appear only in a declaration that
  calls the formula. The kernels and their loops have none.
* **The step crosses two dispatch levels as an argument.** The specialiser does not specialise on the `Nat` shape, so the step
  is built in the inlined `blockProduct` and passed down with `hstep`; the kernel's step type carries the size test as its first
  argument (s9), since the step is built before the test runs.
* **Reindexing tensors of small tensors.** s3's `Tensor.getElem_reindex_of_fin'` and `getElem_reindex_to_fin'` were stated for
  scalar entries; they are now stated for any entry type with a flat representation, which covers the small tensors, rather
  than copied.

### blockVecMatMul

Sites removed from `check_trusted.py` (s13): the entries of `NumLeanSparse/Internal/BlockMatrixProduct/ScatterKernels.lean`
(`unsafe` 3, `lcProof` 1: `blockScatterLeft`, `blockScatterStorage`, `blockVecMatMulImpl`) and the last `implemented_by` of
`BlockMatrixProduct.lean`, whose entry is gone; `blockVecMatMulRef` is deleted, the reference being the cold formula
`blockScatterFormula`. No `BlockMatrixProduct` file has a site, and with s8 no `SparseMatrixProduct` file has one: Phase 4's
sites are gone.

`CsrMatrix.blockVecMatMul` is an `@[inline]` one-liner of `Internal.blockVecMatMul`, which calls
`CompressedLayout.Internal.blockScatter` on the layout (`Internal/BlockMatrixProduct/ScatterDispatch.lean`);
`getElem_blockVecMatMul` keeps its statement, proved `:= Internal.getElem_blockVecMatMul`, and `attribute [irreducible]
blockVecMatMul` follows. The dispatch is s12's, for the scatter kernel: `blockScatter` builds the load `blockScatterLoad` of
`x[o]` and the step `blockScatterStep`, and passes both through `blockScatterInner` to `blockScatterArray` with erased proofs
`hload` and `hstep` that they are those, so at a literal shape both are built with the literal and the inner dispatch and the
kernel are specialised on them. `blockScatterArray_eq` is `getElem_blockScatterKernel` (s11) in the `some` case and `rfl` in
the other; the formula `blockScatterFormula` is `@[nospecialize]`. The additions to a block happen in increasing stored
position: `getElem_blockScatter` states the `foldInner`, which is the order of the kernel (s11).

IR: the probe is a safe `@[noinline]` call of `blockScatter` at `Float64`, `h(3, 3)` and literal sizes; `checkNestedDispatch`
(with `coldInstances`, and the one allowed constructor `STensor.Float64.T3.mk` of the loop over the rows) passes against
`blockScatterFormula`, and the existing assertions are unchanged: the inner loop is straight-line with 1 `case`, 12
`ureadFloat`, 3 `sproj`, 9 `Float.mul`, 9 `Float.add` and 3 `uwriteFloat`; the loop over the rows has one constructor. The run
tests show with `blockScatterKernelRuns` (a test-local `@[inline] unsafe` helper) that the kernel gives `some` on every input,
and compare `y *ᵥ A` with the formula and the model.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel: loops, `blockScatterKernel`, the safe step `blockScatterStep` and the load (`ScatterKernels.lean`) | 105 |
| old `ScatterKernels.lean` (the same, plus the unsafe dispatch and the bodies) | 138 |
| dispatch and its proofs (`ScatterDispatch.lean`: formula, `blockScatterArray`, `…Inner`, `blockScatter`, `_eq`, `getElem_…`, `Internal.blockVecMatMul`) | 113 |
| step laws (s9, `StepSpec.lean`, shared with the row kernel) | 131 |
| kernel spec (s11, `ScatterKernelsSpec.lean`, with the block lemmas of s10) | 171 |
| shared segment-loop lemmas (s1, `SegmentLoop.lean`) | 215, shared with the other kernels |

Awkward:

* **Two erased proofs cross the dispatch.** The load and the step are both arguments of the two inner levels, each with its
  proof that it is the one built from `x` and the values (`hload`, `hstep`); the row kernel had one. Nothing else differs
  from s12.
* **The constructor of the row loop.** The loop over the rows builds the small tensor `x[o]` once per row (`STensor.Float64.T3.mk`),
  which the hot-path preset does not allow; `checkNestedDispatch` takes it as its `allow` list for all nine kernel copies, which
  the inner loops, having no constructor, do not use. The inner loops are asserted with nothing allowed, by the unchanged test.
* **The dispatch is a fourth copy** of the template (see the s8 record): the block scatter differs from `blockProduct` by the
  load, the formula and the kernel.

### Benchmarks

Rerun at commit `e721d06` (`dirty: false`), one after the other, `scripts/bench_spmv.sh --rounds 4` and
`scripts/bench_bsrmv.sh --rounds 4`, default gate. Lines in `perf/kernels/spmv.jsonl` and `perf/kernels/bsrmv.jsonl`.
Ratio is lean/C, budget 1.5.

spmv: first pass at `3c45859` (gated, 4 of 4 rounds, load_max 2.53) and now at `e721d06` (gated, 4 of 4 rounds,
load_max 8.92: the gate watches the pinned core, the machine load was high during the run, so these timings are
less quiet than the first pass; the C side moved by up to 40%).

| kernel | first pass | now |
|---|---|---|
| csr_matvec_laplace5_i32 | 1.049 | 0.852 |
| csr_matvec_laplace5_i64 | 1.114 | 0.901 |
| csr_vecmat_laplace5_i32 | 1.173 | 0.889 |
| csr_vecmat_laplace5_i64 | 1.220 | 0.940 |
| csr_matvec_random10_i32 | 1.012 | 1.022 |
| csr_matvec_random10_i64 | 1.023 | 1.144 |
| csr_vecmat_random10_i32 | 1.075 | 1.015 |
| csr_vecmat_random10_i64 | 1.162 | 1.144 |

bsrmv: first pass at `f47c994` (UNGATED, 1 of 4 rounds gated, load_max 4.34) and now at `e721d06` (gated, 4 of 4
rounds, load_max 2.88).

| kernel | first pass (ungated) | now (gated) |
|---|---|---|
| bsr3_matvec_laplace5_i32 | 1.302 | 1.399 |
| bsr3_matvec_laplace5_i64 | 2.343 | 1.448 |
| bsr3_vecmat_laplace5_i32 | 2.530 | 1.285 |
| bsr3_vecmat_laplace5_i64 | 2.171 | 1.423 |

Findings: no gated ratio is over its 1.5 budget; the open gated run of the block products is closed, all four are
within budget (closest: 1.448). The first-pass bsrmv numbers were ungated and settled nothing; the new ones replace
them. Budgets unchanged, no code changed. The spmv run had load_max 8.92 on the machine, so a quieter rerun would
tighten the numbers, but all ratios are well under budget.

### Phase 4 summary

**Sites removed: 55 to 15** (`python3 -I scripts/check_trusted.py` exits 0; the `ALLOW` block of Phase 4 is gone):

```
NumLeanSparse/CooTensor.lean:198 unsafe Internal.compressImpl
NumLeanSparse/CooTensor.lean:200 lcProof Internal.compressImpl
NumLeanSparse/CooTensor.lean:212 implemented_by compress
NumLeanSparse/Internal/Compressed/CompressByInner.lean:89 unsafe Internal.compressByInnerKernel
NumLeanSparse/Internal/Compressed/CompressByInner.lean:103 lcProof Internal.compressByInnerKernel (twice)
NumLeanSparse/Internal/Compressed/CompressByInner.lean:110 unsafe Internal.compressByInnerImpl
NumLeanSparse/Internal/Compressed/CompressByInner.lean:121 implemented_by compressByInner
NumLeanSparse/Internal/CooTensor/Kernels.lean:178 unsafe compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:186 lcProof compressKernel
NumLeanSparse/Internal/CooTensor/Kernels.lean:193 unsafe compressAt
NumLeanSparse/Internal/CooTensor/Kernels.lean:201 unsafe compressStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafeCast unsafeStorage (permanent view)
NumLeanSparse/Internal/IndexArray/Raw.lean:28 unsafe unsafeStorage (permanent view)
NumLeanSparse/Internal/IndexArray/Raw.lean:204 unsafe unsafeWithStorage (goes with Phase 5)
```

CooTensor 3, CompressByInner 5, CooTensor/Kernels 4, Raw 3. The tier-1 files `SparseMatrixProduct.lean` (239 lines)
and `BlockMatrixProduct.lean` (236) have no trusted site, their docstrings describe the definitions as the code that
runs and the `getElem_` theorems as their meaning, and no proof outside `Internal/` unfolds a product (grep).

**Kernel lines against proof lines** (non-blank, no comments or docstrings; from the sections above):

| operation | kernel | dispatch and products | kernel spec | old unsafe code removed |
|---|---|---|---|---|
| row product (`matVecMul` Csr, `vecMatMul` Csc) | 80 | about 93 | 120 | 32 |
| scatter product (`matVecMul` Csc, `vecMatMul` Csr) | 79 | about 83 | 146 | 32 |
| `matMul` (both kernels) | 198 | about 230 | 361 | 44 |
| `blockMatVecMul` | 132 | 97 | 200 (+131 step laws) | 30 |
| `blockVecMatMul` | 105 | 113 | 171 (shares the step laws) | 33 |

Shared by all: `SegmentLoop.lean` 215 lines (s1) and the block step laws `StepSpec.lean` 131 lines (s9).

**IR.** The loops are unchanged (the hot-path preset, exact counts, no `box`, no `Nat.`; one `case`, the same
`ureadFloat`/`uwriteFloat`/`Float.mul`/`Float.add` counts in the block loops). Each dispatch has its size tests once per
call outside the loops, and the cold branch calls the formula; `checkNestedDispatch` passes for a `@[noinline]` caller of
each dispatch at `Float64` (and for the tier-1 probes of `matVecMul` and `CscMatrix.matVecMul`). The block formulas are
`@[nospecialize]`, so their cold calls pass `Float64` instance objects; the `coldInstances` option of the dispatch check
admits those in closed constants and in the callers of the formula only.

**Benchmarks** (s14, gated, 4 of 4 rounds, `e721d06`): spmv ratios 0.85 to 1.14 (first pass 1.01 to 1.22, `load_max` 8.92
on the machine, so quieter timings would tighten them); bsrmv 1.29 to 1.45 (first pass ungated, 1.30 to 2.53). No gated
ratio is over 1.5.

**Awkward points for Phase 6:**

* The dispatch is copied six times (one per kernel: row, scatter, `rowMatrix`, `scatterMatrix`, `blockProduct`,
  `blockScatter`); a generic one would hide the kernel from the specialiser.
* `foldSegment` and `foldInner` need `@[specialize]` or the formula's cold copy keeps a closure.
* The block formulas cannot be specialised (`STensor.matVecMul` at a symbolic shape does not compile), hence the
  `coldInstances` exemption and the instance objects in cold branches.
* The block products must be called at a literal shape so that the shape reaches the loops.
* Local universe-polymorphic reindex lemmas (`Tensor.getElem_reindex_of_fin'`, `…to_fin'`) and `Tensor.toFin_pair` belong
  in NumLean (`NUMLEAN_GAPS.md`).
* The spmv benchmark ran at a machine load of 8.92; a rerun on a quiet machine is worth doing before the merge.
* `Tensor.toFin_pair` (`MatrixDispatch.lean`, public) states the same fact as the private `toFin_pair` of
  `Internal/CscMatrix/ToDense.lean`; replace the private one by the public lemma.
* Several `Internal` docstrings still say "the bits of the reference" (`SparseMatrixProduct/Kernels.lean`,
  `ScatterKernels.lean`, `MatrixKernels.lean`, `BlockMatrixProduct/Kernels.lean`, `Compressed/Fold.lean`,
  `SparseMatrixProduct/Spec.lean`). There is no reference any more: it means the formula or the fold. Reword them in the
  documentation pass of Phase 6.

**Carried into Phase 5** (shared lemmas to reuse, not copy):

* s1, `Internal/Compressed/SegmentLoop.lean`: `rangeLoop_eq_foldl` (a `USize` range loop given by its unfolding equation
  is a `Fin.foldl`), `segmentLoop_eq_foldl` (the outer segment loop), `obs_foldl_eq_foldl` (observing one slot of a
  `Fin.foldl` of writes), and the pointer facts `toNat_toUSize_uget_pointers`, `toUSize_uget_pointers_zero`,
  `toNat_toUSize_uget_pointers_succ`, `toNat_min_toUSize_uget_pointers`.
* s2: `getElem_eq_get_data` (scalar read of a tensor's store).
* s6: `SparseVector.Internal.get_blockLoop`, `mem_block_iff`; `IndexArray.Internal.toNat_add_lt_of_lt`.
* s9: `blockRead`/`blockWrites`/`blockStep` laws (`StepSpec.lean`), `STensor.unrolledSum_eq_foldl`, and
  `toNat_mul_block`, `toNat_mul_toUSize_block` in `Internal/IndexArray/USize.lean`.
* The dispatch template of `RowDispatch.lean` (formula, `…Array` with fallback, `…Inner`, `@[inline]` outer, `_eq`).

## Phase 5: sorting [done]

- `CooTensor.compress` and `compressByInner` (radix pass, run numbering, scatter-add). The hardest proofs of the
  plan. If one of them would take more than the rest of the plan together, stop and report with what is proved
  and what is left; do not keep an `implemented_by` silently.

**Done.** `CooTensor.compress` and `CompressedLayout.compressByInner` are one-line `@[inline]` calls of `Internal`
dispatches (one `withStorage`, a safe kernel, a formula fallback), each with its characterizing theorem proved from the
kernel's specification. No `implemented_by`, `lcProof`, `unsafe` or `unsafeWithStorage` is left in the library;
trusted sites 15 to 2 (the permanent `unsafeStorage` view). Settled names: `StableSortOf`, `stableSortOf_bucketPass`,
`StableSortOf.comp`, `StableSortOf.eq_sort`, `sortPermutation_spec` (`SortSpec.lean`); `RunsOf`, `runNumbers_slot_lt`,
`runNumbers_spec` (`RunsSpec.lean`); `compressKernel`, `compressKernel_spec` (`CompressKernel.lean`);
`compressFormula`, `compressArray`, `Internal.compress`, `compress_eq` (`CompressDispatch.lean`);
`CompressedLayout.Internal.gatherIndices`, `getElem_gatherIndices` (`GatherIndices.lean`); `compressByInnerFormula`,
`compressByInnerKernel`, `compressByInnerKernel_eq`, `Internal.compressByInner`, `compressByInner_eq`;
`NumLean.Tests.unsafeWithStorage` (test only, `NumLeanSparseTests/UnsafeStorage.lean`). Summary below.

## Phase 5 record [done]

### compress

Sites removed from `check_trusted.py` (s4, s5): the entries of `NumLeanSparse/CooTensor.lean` (`implemented_by` 1,
`lcProof` 1, `unsafe` 1: `Internal.compressImpl`, the `implemented_by` of `compress`, and the `lcProof` of the
bound of the new positions) and of `NumLeanSparse/Internal/CooTensor/Kernels.lean` (`lcProof` 1, `unsafe` 3:
`compressKernel`, `compressAt`, `compressStorage`). `compressKernel` is a safe `@[specialize] def` in
`Internal/CooTensor/CompressKernel.lean` with no size test of its own (`hn : n < USize.size` is an argument); the
bound that `scatterAddKernel` needs, "every run number is below the number of runs", is `runNumbers_slot_lt`, a
theorem about the loop and not a stand-in for it. `compressAt` and `compressStorage` are gone, and so is the
reference body of `compress`: the reference is the cold formula `Internal.compressFormula` (`keptIndices` of
`hasEntry`, the values `condFold`), part of the dispatch.

`CooTensor.compress` is an `@[inline]` one-liner (`Internal.compress x.indices x.bounded x.values`, repackaged as a
`CooTensor`); `sorted_compress`, `getElem_values_compress` and `exists_indices_compress_iff` keep their statements,
proved from `Internal.getElem_compress` and `Internal.exists_indices_compress_iff` (the first through
`getElem_toDense`), and `attribute [irreducible] compress` follows them. `toDense_compress` is proved again through
the three theorems and `condFold_of_unique`, `condFold_of_forall_ne`, `zero_add_of_flat`, with no unfolding.
The dispatch is `Internal/CooTensor/CompressDispatch.lean`: the output entry type from `nI` outside (`UInt32` up to
`2 ^ 31`, `UInt64` up to `2 ^ 63` with the formula where `nI > USize.size`, `Nat` above), one `withStorage` per
output type whose function is one call of `compressArray`, which is `match compressKernel … with | some c => … |
none => compressFormula …`; the sortedness and bound of `c.indices` come from `compressKernel_spec`
(`sorted_bounded_of_entries`), and `compressArray_eq` is `sigma_eq_of_entries` with the kernel's entries equal to
`indices[k]` through `toNat_uget_eq_entry`.

The proofs, by step: s1 `StableSortOf` and the law of one `bucket?` pass (`SortSpec.lean`); s2 `sortPermutation_spec`
(the digit law, the plan arithmetic, the loop invariant; `SortSpec.lean`); s3 the run numbering (`RunsSpec.lean`: the
bound for every order, the law under a stable sort); s4 `compressKernel_spec` (`CompressKernel.lean`); s5 the
dispatch and tier 1. No kernel body changed in any step: the kernel of the first pass of the phase was already the
specified one.

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel: the sort (`Sort.lean`), `sourceAt`, `runLoop`, `runNumbers` (`Kernels.lean`), `compressKernel` | about 160 |
| dispatch and tier 1 (`CompressDispatch.lean`: formula, `compressArray`, `_eq`, `compress`, `compress_eq`, two facts) | 117 |
| the three tier-1 theorems and `toDense_compress` (`CooTensor.lean`, the part that changed) | about 30 |
| proofs of the sort (s1, s2: `SortSpec.lean`) | 317 |
| proofs of the run numbering (s3: `RunsSpec.lean`) | 389 |
| proof of the kernel spec (s4: `CompressKernel.lean`, `CompressesTo` and two theorems) | 116 |
| removed: `compressImpl`, `compressAt`, `compressStorage`, the reference body | about 45 |

The IR (`CooTensorIR.lean`): `checkDispatch` passes for a `@[noinline]` caller of `CooTensor.Internal.compress` at
`Float64` with `nI = 1000` against `compressFormula`. `sortProbe` and `toDenseProbe` are unchanged. The family
without its closed constants has no closure, no instance object and no `app`/`pap` (the formula is `nospecialize`,
called once, with its instance objects as closed constants, as `ofDenseFormula`), and still has the packed reads, the
sort and `scatterAddLoop`. The run test checks that the kernel applies (`kernelApplies`, a test-local `unsafe`
helper through `unsafeWithStorage`, at the three input storages and the three output entry types) and the results
are compared bit for bit with the model and with the formula.

Awkward points:

* `checkDispatch` needed a `coldInstances` argument (the shape check had it) for a `nospecialize` formula. The hot-path
  exemptions beyond `coldSize` and `Nat.mul` (the whole-`X` reads and writes of `HasFlatRepr.get`/`set`) are the work
  that is once per call, not per entry: `Nat.decLt` (the `0 < n` test of `runNumbers`), `ByteArray.emptyWithCapacity`
  (the one allocation of the run store), `ctor_0[Prod.mk]` (the state a loop returns at its exit), and two `Nat`
  operations of copies that are not the hot path of a 64-bit machine: `Nat.beq` (the run loop on an input store of
  `Nat`s) and `Nat.land` (the digits of a pass on `Nat`s, taken only where `nI > USize.size`). The specialiser puts
  the run loop of a `Nat` input store with a 32-bit output store in the 32-bit family, which is why `Nat.beq` shows.
* The rewrite of the sort plan inside the kernel's `match` ran out of heartbeats (s2); the lemmas over free `bits` and
  `passes` (`sortPasses_spec`, `passDigits_sortPlan`) fix that, and the kernel stayed as it was.
* NumLean has no composition of two `LookupMap`s and no lemma between a tensor entry and `getNat!`; `lookupComp` and
  `getNat!_data_eq` are local (`NUMLEAN_GAPS.md`).
* The proofs are about 940 lines for about 160 lines of kernel: the run numbering and the digit arithmetic of the
  sort are most of it.

### compressByInner

Sites removed from `check_trusted.py` (s8): the three entries of `NumLeanSparse/Internal/Compressed/CompressByInner.lean`
(`implemented_by` 1, `lcProof` 2, `unsafe` 2: `Internal.compressByInnerKernel`, `Internal.compressByInnerImpl`, the
`implemented_by` of `compressByInner`, and the two `lcProof`s of the gathered indices, bounded and sorted per
segment). `gatherStorage` (`ConversionKernels.lean`) is gone with its last user. Only the `Raw.lean` entries are
left (`unsafeStorage`, permanent); `unsafeWithStorage` left the library in s9 (it is `NumLean.Tests.unsafeWithStorage`,
used by the tests' "kernel applies" checks). No `implemented_by`, `lcProof` or `unsafe` is left in `Internal/Compressed/`.

`compressByInner` is a one-line `@[inline]` call of `Internal.compressByInner`, one `withStorage` on the inner
indices whose function is one call of `compressByInnerArray` (`match compressByInnerKernel … with | some r => r |
none => compressByInnerFormula L`). `get_compressByInner` keeps its statement (through `compressByInner_eq` and
`get_compressByInnerFormula`), and `attribute [irreducible] compressByInner` follows it; `CsrCscConversion.lean` and
`CscMatrixLemmas.lean` build unchanged. The kernel is a safe `@[specialize] def` on the store of the inner indices:
`match h : sortPermutation s hs b`, then the gather of the values (`Gather.Internal.gatherKernel` through the table
of the permutation); the pointers are `countPointers`, the new indices `gatherIndices` (s6) of `positions 1 0 a`, and
the two facts that were `lcProof` are `bounded_gatherIndices` and `sorted_gatherIndices_of_sort` (s7 facts 1 and 2
with `sortPermutation_spec`, the key `L.pattern.indices[k]` through `toNat_uget_eq_entry`). `compressByInnerKernel_eq`
(a result is the formula) is `eq_of_entries`: the length corollary, the pointers by "the same positions are below
both" (`lt_countPointers_iff_of_sort` against `lt_countPointers_iff` on the linear pattern), the indices and values
by `linear_eq_keptPositions_of_sort` read at each position.

The proofs, by step: s6 the gather of an index array (`GatherIndices.lean`); s7 the split of the formula
(`CompressByInnerFormula.lean`) and the facts under a stable sort (`CompressByInnerSpec.lean`); s8 the safe kernel, its
law and the dispatch (`CompressByInner.lean`). The arrays and operations of the kernel are the old ones; the
gather of the outer indices now goes through the `withStorage` of `gatherIndices`, which compares `nnz` with
`USize.size` once more per call (the old kernel matched `gatherStorage` on `unsafeStorage`).

Kernel lines vs proof lines (non-blank lines, comments and docstrings excluded):

| part | lines |
| --- | --- |
| kernel: `gatherLoop`, `gatherKernel` (`ConversionKernels.lean`), `compressByInnerKernel` | about 45 |
| dispatch: `gatherIndicesFormula`, `gatherIndicesArray`, `gatherIndices` and their `_eq`; `compressByInnerArray`, `Internal.compressByInner`, `compressByInner` and their `_eq` | about 60 |
| the formula and its law (`CompressByInnerFormula.lean`, moved from the old file) | 51 |
| proofs of the gather (s6: `gatherLoop_inv`, `getElem_gatherKernel`, the facts) | about 75 |
| proofs under the sort (s7: `CompressByInnerSpec.lean`) | 144 |
| proofs of the kernel (s8: the sort and sortedness lemmas, `compressByInnerKernel_eq` and helpers) | about 105 |
| removed: the unsafe kernel, `compressByInnerImpl`, `gatherStorage` | about 35 |

The IR (`CompressedIR.lean`): `compressByInnerProbe`, a safe `@[noinline]` caller of `Internal.compressByInner` at
`Float64` (`7 × 9`), passes `checkDispatch` against `compressByInnerFormula` with `coldInstances`. The family without
its closed constants has no closure, no instance object and no `app`/`pap`, and has the packed reads, the sort, the
gather of the indices, `Gather.Internal.gatherKernel`, `positions` and `countPointers`. The run test compares the
conversion with the formula and the models bit for bit, checks the round trips, and checks that the kernel applies
(`kernelApplies` in `CompressedConversionRun.lean`, through `unsafeWithStorage`, with `lcProof` for the link of the
store, as the other kernel tests).

Awkward points:

* The formula had to become `@[noinline, nospecialize]`, as `compressFormula`: its specialised copy built the
  closure of `storedByInner` (a `pap`) in the family. The hot-path exemptions beyond `coldSize` are `Nat.mul` (the
  recorded cost of `Buffer.push`, in the gather of the outer indices) and `Nat.land` (the digit pass of the sort on
  `Nat`s, taken only where `b > USize.size`, compiled in every copy because the test of the bound runs at run time;
  the same exemption as `compressProbe`).
* A `variable (hσ : StableSortOf (fun k => L.pattern.indices[k]) σ)` of the s7 file made Lean cache the side proof
  of `L.pattern.indices[k]` as a private auxiliary, and every public statement of the file referred to it; an
  importing module then failed with "unknown constant `_private…_proof_11`". The hypothesis is now a binder of each
  theorem (statements unchanged), and the abbreviation `innerMajor` is public.
* The kernel's equality with the formula is a dependent equality of layouts (the pointers, indices and values are
  indexed by `nnz`); `eq_of_entries` reduces it to entries, and each part is stated with `refine Eq.trans ?_ …` on
  the formula's projections, because `show` and `rw` on the unreduced projections fail on proof terms that mention
  the built structure.

### Phase 5 summary

**Sites removed: 15 to 2** (`python3 -I scripts/check_trusted.py` exits 0; the `ALLOW` block keeps only the permanent
entries):

```
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafeCast unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafe unsafeStorage
```

`unsafeWithStorage` moved to `NumLeanSparseTests/UnsafeStorage.lean` (`NumLean.Tests.unsafeWithStorage`, s9); the tests
that call a kernel on a store directly import it. `CooTensor.lean` has 280 lines and reads on its own: types, the
definition of `compress` as one line, and the headline theorems.

**Kernel lines against proof lines** (non-blank, no comments or docstrings):

| part | kernel | dispatch | proof |
|---|---|---|---|
| sort spec (`sortPermutation`, `Sort.lean`) | about 100 | (in `compress`) | 317 (`SortSpec.lean`) |
| runs (`runLoop`, `runNumbers`, `sourceAt`) | about 45 | (in `compress`) | 389 (`RunsSpec.lean`) |
| `compress` (`compressKernel`, `compressArray`, `compress`) | about 15 | 117 | 116 (`CompressKernel.lean`) |
| `gatherIndices` | about 25 | about 25 | about 75 |
| `compressByInner` | about 20 | about 35 | about 250 (s7 144, s8 about 105) |

Proof lines of the phase: about 1150, for about 205 lines of kernel and about 180 of dispatch. Together with the
files of the earlier phases that are specifications (`*Spec*`, `SegmentLoop.lean`, about 6100 lines of `Internal/` in
all, 15 700 lines of `Internal/` altogether), Phase 5 is the largest single block of proofs but well below "more than the
rest of the plan together".

**IR.** `checkDispatch` passes for `compressProbe` (`CooTensorIR.lean`, `Float64`, `nI = 1000`, against
`compressFormula`), `gatherIndicesProbe` (against `gatherIndicesFormula`) and `compressByInnerProbe`
(`CompressedIR.lean`, against `compressByInnerFormula`), with `coldInstances`; `sortProbe` and `toDenseProbe` are
unchanged. The families have no closure, no instance object and no `app`/`pap`, and have the packed reads, the sort,
the gather and `scatterAddLoop`/`countPointers`. Exemptions beyond `coldSize`: `Nat.mul` (the recorded cost of
`Buffer.push`) in all three; in `compressProbe` also `ctor_0[Prod.mk]`, `Nat.decLt`, `ByteArray.emptyWithCapacity`
(once per call), `Nat.beq` and `Nat.land` (copies that take `Nat` input or digits, not the hot path of a 64-bit
machine); in `compressByInnerProbe` also `Nat.land`. `gatherIndicesProbe` needs none.

**Awkward points for Phase 6:**

* The sort relies on two things of NumLean that no theorem of NumLean states: `Tensor.gather` takes its body from
  `ArrayType.copyGather` (`implemented_by copyGatherImpl`, an `lcProof` inside NumLean), and `Tensor.bucket?`'s
  acceptance of keys in range is not a theorem. The proofs use the law of the gather and the certificate of
  `bucket?`; the `none` branch of `sortPermutation` is covered by the formula fallback. NumLean should state
  `bucket?_eq_some_of_keysInRange` (`NUMLEAN_GAPS.md`).
* The dependent `match` in the definitions (`match h : sortPermutation …`, `match compressKernel … with`) and
  equality of layouts indexed by `nnz`: the laws go through `sigma_eq_of_entries` and `eq_of_entries`, stated on
  entries, since `show` and `rw` on unreduced projections of built structures fail.
* `compressByInnerFormula` is split out of `CompressByInner.lean` (`CompressByInnerFormula.lean`) so that the kernel's
  file does not depend on the formula's proofs; both formulas are `@[noinline, nospecialize]` or a specialised copy
  puts a `pap` in the family.
* `gatherIndices` is `@[inline]`, not compiled once: an importing probe cannot read the IR of a non-inline
  definition. An `@[inline]` dispatch under a `@[noinline]` wrapper would compile it once.
* A `variable (hσ : …)` that mentions `L.pattern.indices[k]` made Lean cache a private proof auxiliary that
  public statements referred to ("unknown constant `_private…_proof_11`" in importing modules); use theorem binders.
* The conversion compares `nnz` with `USize.size` once more per call (the `withStorage` of `gatherIndices`).
* The rewrite of the sort plan inside the kernel's `match` ran out of heartbeats; lemmas over free `bits` and
  `passes` fix it.

**Verdict of the stop-and-report clause:** not triggered. The sort spec, the runs and the conversion were proved in
full, no `implemented_by` was kept, and the Phase 5 proofs (about 1150 lines) are far below the rest of the plan
together.

## Phase 6: comparison with C5d rule 3, and close [done]

Write `## Comparison` in this note, for the owner to choose the rule for NumLean:

- what a reader of tier 1 sees under each rule (one operation side by side, as it was and as it is);
- the trusted code before and after (`check_trusted.py` at `d28b635` and now);
- proof cost: total kernel lines and proof lines, the hardest proof and why;
- run time: IR unchanged or not, benchmark ratios before and after;
- what was awkward (rule 5 records), and what NumLean would need (lemmas, a lawful loop API) to adopt the rule;
- a recommendation, one paragraph.

Then the usual close: the two leftovers of Phase 4 (the duplicate `toFin_pair`, the "reference" wording in `Internal`
docstrings, see the awkward points of the Phase 4 summary), and the leftovers of Phase 5 (from its gate):
`runNumbers_slot_lt` puts a `∀ k hk` after the colon, which should be named binders before the colon where the
statement allows it (the loop invariants keep theirs); `CooTensor.Internal.condFold_compress_ite`
(`Internal/CooTensor/Compress.lean`) has no user left and goes; the `Internal` docstrings that still say "reference"
(for example `compressKernel`) say formula or kernel; `NUMLEAN_GAPS.md` reviewed, `README.md` and `AGENTS.md` updated (the layout section names
the new template), the merge section of `sparse_first_pass_plan.md` updated where the template changes it.

**Done.** `## Comparison` (below) gives the owner the facts and the recommendation for choosing one rule for NumLean:
the tier 1 of `CsrMatrix.matVecMul` under each rule, the trusted code (105 sites to 2), the proof cost, the run
time, what was awkward, what NumLean would need, and a recommendation that is one paragraph and does not settle
the choice. The leftovers of Phases 4 and 5 are closed, `NUMLEAN_GAPS.md` is reviewed, `AGENTS.md` and `README.md`
name the template, and the merge section of `sparse_first_pass_plan.md` is updated. Settled names:
`Tensor.toFin_pair` and `Tensor.val_toFin_pair` (`Internal/Compressed/Linear.lean`). The rules added to `AGENTS.md`
bind later work: no `implemented_by`, `lcProof`, `unsafeCast` or `extern` in `NumLeanSparse/` and `unsafe` only in
`unsafeStorage`; one `USize.size` comparison per call outside the loops; an IR check through `DispatchCheck.lean`
for every new dispatch.

## Phase 6 record [done]

No trusted site was removed in this phase: the two permanent sites of `Internal/IndexArray/Raw.lean` (the view
`unsafeStorage` and its `unsafeCast`) stay, and no Lean declaration other than the ones below changed.

The leftovers closed:

- The duplicate `toFin_pair` (s1): `Tensor.toFin_pair` and `Tensor.val_toFin_pair` are stated once, in
  `Internal/Compressed/Linear.lean`, for index types in any universe; the private `toFin_pair` of
  `Internal/CscMatrix/ToDense.lean`, the private `val_toFin` of `CompressByInnerSpec.lean` and the copy in
  `MatrixDispatch.lean` are gone.
- `runNumbers_slot_lt` (s2) takes `k` and `hk` as named binders before the colon; `condFold_compress_ite` and the
  two helpers that only it used (`condFold_compress`, `condFold_compress_of_forall_ne`) are removed.
- The "reference" wording (s3): no docstring of `NumLeanSparse/` says "reference" (`grep -rniw reference
  NumLeanSparse` is empty); the remaining hits are the `reference` parameter and labels of three tests.
- `NUMLEAN_GAPS.md` (s4, s6): reviewed against the code and the pin; the history wording is gone; `getNat!_data_eq`,
  `getElem_eq_get_data` and the no-overflow `USize` arithmetic are recorded; the entry that was not a gap is
  deleted.
- `## Comparison` (s5, s6) is written. `AGENTS.md` (the layout section and the three rules of the template) and
  `README.md` are updated (s7), and the merge section of `sparse_first_pass_plan.md` (s8) lists what the template
  changes: the contents of `Internal/` after the merge, the dependence of "go away at the merge" on the choice of
  rule, the files this plan created, and a table of NumLean target files that agrees with `NUMLEAN_GAPS.md`.

Fixes after the gate review (fix-1-1, fix-1-2), all in Markdown:

- The recommendation of `## Comparison` no longer says that no rule of `AGENTS.md` changed: the choice of rule for
  NumLean is the owner's and is not settled, NumLean's rules are untouched, and this package's `AGENTS.md` records the
  template it follows. Its citations point at the items of group (b) that list the facts (loop lemmas, scatter law,
  no-overflow `USize` facts: point 2; `bucket?` lemma: point 4; `copyGather` migration: point 3), and the lemma table
  has a column "listed in".
- Every proposed `Ragged` signature of `NUMLEAN_GAPS.md` is written against the structure
  `Ragged X nValues segmentCount` (`offsets : IndexArray (segmentCount + 1)`); the `Data/Tensor/Ragged.lean` row of
  the merge table in `sparse_first_pass_plan.md` agrees. The proposed signatures are not compiled.

Left open: `NUMLEAN_GAPS.md` names no target file for the `TensorScatterAddOps` instance of the scatter entry; the
merge table puts it with the `Buffer` instances in `Data/Buffer/`, and the entry should say so.

Rule 4 checks, run at the end of s8:

- `lake build NumLeanSparse NumLeanSparseTests numleansparsetests numleansparsebench` completes (7646 jobs) with no
  warning. The IR tests are `run_meta` checks in the `NumLeanSparseTests/*IR.lean` modules, so they ran in that
  build and passed unchanged: s1 to s8 changed no kernel, dispatch or IR test (the changes of Lean files are the
  lemma move of s1, the binders and the removals of s2, and docstrings and comments). The Lean files did not
  change after s4, so the build at the end of s8 is the cached build of s4, which printed no warning.
- `lake exe numleansparsetests` ends with `numleansparsetests: all passed`.
- `python3 -I scripts/check_trusted.py` exits 0 and lists the two `Raw.lean` sites:

```
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafeCast unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafe unsafeStorage
```

## Comparison

For the owner, to choose the rule for NumLean. This part collects facts, each with its source (commit, file,
command): the tier 1 side by side, the trusted code, the proof cost and the run time. What was awkward, what
NumLean would need to adopt the rule, and the recommendation are in part 2.

C5d rule 3 (`/home/tskrivan/scilean/NumLean/ai/notes/cleanup_c5_layout_plan.md`, `## Rules`): "Definitions with
run-time bodies. The logical definition (what it means) is tier 1; an `@[implemented_by]`/`@[extern]`/unsafe
body is under `Internal/`. Generated code is unchanged: IR tests and `scripts/codegen_check.py` pass
unchanged." The package at `d28b635` had exactly that form. In what follows, **then** is `d28b635` and **now**
is `09d845c` (the end of Phase 6 s4; the Lean files are those of the Phase 5 gate, plus the Phase 6 steps that
moved a lemma, removed `condFold_compress_ite` and changed docstrings). Now the template of this note holds: a
public operation is a one-line call of its `Internal/` operation, its meaning is a theorem in tier 1, and the
`Internal/` operation is a safe dispatch on a safe kernel.

### Tier 1 under each rule

The operation is `CsrMatrix.matVecMul` (`A *ᵥ x`, the sum over the stored entries of each row).

**Then** (`git show d28b635:NumLeanSparse/SparseMatrixProduct.lean`, lines 75-80 and 101-104):

```lean
/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in stored
order, from `0`. At run time the row kernel (`Internal.matVecMulImpl`): one pass over the pointers that
gathers, multiplies and sums, with the same additions. -/
@[implemented_by Internal.matVecMulImpl]
def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]
```

```lean
/-- Entry `i` of `A *ᵥ x`: the fold over the row `i`. Exact for every `R`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Tensor.getElem_ofFn _ _
```

**Now** (`NumLeanSparse/SparseMatrixProduct.lean`, lines 81-86, 108-111 and 113):

```lean
/-- The product `A *ᵥ x`: entry `i` adds `v * x[j]` over the stored entries of the row `i`, in stored
order, from `0` (`getElem_matVecMul`). It runs the row kernel (`Internal.matVecMul`): the size rules of the
pointers and of the indices and a match on each storage, then one pass over the pointers that gathers `x`,
multiplies and sums in a loop per segment, with the additions of the fold; `x` is not copied. -/
@[inline] def matVecMul (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  Internal.matVecMul A x
```

```lean
/-- Entry `i` of `A *ᵥ x`: the fold over the row `i`. Exact for every `R`. -/
theorem getElem_matVecMul (A : CsrMatrix R I J) (x : Tensor R J) (i : I) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)] :=
  Internal.getElem_matVecMul A x i

attribute [irreducible] matVecMul
```

What a reader of tier 1 finds, and what Lean checks:

* *Then.* The meaning is the body: `Tensor.ofFn fun i => A.layout.foldSegment …`. The theorem
  `getElem_matVecMul` restates it for one entry, and its proof `Tensor.getElem_ofFn _ _` is checked against the
  body. The docstring says how it runs ("at run time the row kernel (`Internal.matVecMulImpl`) … with the same
  additions"). Lean checks that `matVecMulImpl` has the type of `matVecMul`, and nothing else about it: nothing
  in the files says that the code that runs computes the body. The evidence for that is the run-time tests
  (`NumLeanSparseTests/SparseMatrixProductRun.lean`, `SparseMatrixProductKernelsRun.lean`) and the IR tests.
  A change to the body does not change what runs, and a change to the kernel does not change a theorem.
* *Now.* The body is a call, `Internal.matVecMul A x`, and the meaning is the statement of the theorem
  `getElem_matVecMul` below it (the fold over the row `i`), whose proof `Internal.getElem_matVecMul A x i` is
  a theorem about the code that runs: it is `segmentProduct_eq` (the dispatch is its formula on every storage,
  `withStorage_eq`) and `getElem_segmentProductKernel` (a `some` result of the kernel is the fold, entry by
  entry). The docstring still says how it runs ("It runs the row kernel (`Internal.matVecMul`): the size rules …
  then one pass over the pointers") and points to `getElem_matVecMul` for the additions. Lean checks that the
  kernel that runs is the fold for every `R` with `Zero`, `Add` and `Mul` and no laws, floats included. The
  reader of tier 1 sees a definition with no meaning in its body, so the theorem below it is where to read it.
  `attribute [irreducible] matVecMul` comes after the theorem, so that a later proof can use only the
  theorems; that is enforced for definitional unfolding, and `unfold`/`simp [matVecMul]` in tier 2 is excluded
  by review (Phase 1 summary, awkward point 2).

The `Internal` side of each form:

* *Then* (`git show d28b635:NumLeanSparse/Internal/SparseMatrixProduct/Kernels.lean`, 213 lines, 112 without
  comments; no specification file for this kernel). The kernel `segmentProductKernel` (with `segmentDotLoop` and
  `segmentProductLoop`) is a safe `def`. It takes the bound of the indices (`hb`) as an argument, and the unsafe
  dispatch supplies it with `lcProof`, since the logic does not see through `unsafeStorage`:

```lean
@[specialize] unsafe def segmentProductLeft {nOuter nInner nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (idx : IndexArray nnz) (_hb : idx.Bounded nInner)
    (vals : Tensor R (Fin nnz)) (x : Tensor R (Fin nInner)) : Option (Tensor R (Fin nOuter)) :=
  withStorage idx fun sx hx => segmentProductKernel sp hp sx hx lcProof vals x
```

  The body that runs is an `unsafe def` that applies the unsafe nested dispatch `segmentProductStorage` (lines
  166-169, with `segmentProductLeft` above two nested `withStorage` of `Dispatch.lean`, which was an `unsafe def`
  on the view `unsafeStorage`) and falls back to the body of tier 1, `matVecMulRef` (lines 182-183), where a size
  does not fit a `USize`:

```lean
unsafe def matVecMulImpl (A : CsrMatrix R I J) (x : Tensor R J) : Tensor R I :=
  match CompressedLayout.Internal.segmentProductStorage A.pointers A.indices A.pattern.bounded
      A.values (x.reindex (J := Fin nJ) rfl) with
  | some y => y.reindex rfl
  | none => matVecMulRef A x

```

  The old unsafe code of this one operation is 32 non-blank lines (Phase 4 record, table of `matVecMul`).
* *Now* (`NumLeanSparse/Internal/SparseMatrixProduct/`): `Kernels.lean` 142 lines, 80 without comments (the same
  loops and kernel, safe, `hb` an ordinary argument); `KernelsSpec.lean` 174 lines, 120 (the law
  `getElem_segmentProductKernel`, `KernelsSpec.lean:114`); `RowDispatch.lean` 181 lines, 95 (the formula
  `segmentProductFormula`, the nested `withStorage` through `segmentProductInner` and `segmentProductArray`, the
  `_eq` theorems, `Internal.matVecMul` at line 155 and `Internal.getElem_matVecMul` at line 159); and
  `Internal/Compressed/SegmentLoop.lean` (319 lines, 215), shared by every segment kernel of Phase 4. The
  dispatch compares each array size with `USize.size` and calls the formula where the test fails; where the
  kernel gives `none` (a size that does not fit a `USize`) `segmentProductArray` also calls the formula. No
  `unsafe`, `lcProof`, `implemented_by` or `extern` is in the files of this operation.
* Tier 1: `SparseMatrixProduct.lean` has 223 lines then (103 without comments) and 240 now (101).

### Trusted code

The trusted sites are `unsafe`, `unsafeCast`, `implemented_by`, `extern` and `lcProof` in `NumLeanSparse/`,
listed by `python3 -I scripts/check_trusted.py` (comments and strings removed; exit 1 when a site is not
allowed or an allow-list entry is stale).

* At `d28b635`: **105 sites**: 26 `implemented_by`, 21 `lcProof`, 57 `unsafe`, 1 `unsafeCast` (the script is
  not in that commit; the listing is in `## Phase 1 record`, "Output of `python3 -I scripts/check_trusted.py`
  at `d28b635`", and its lines count to these totals).
* Now: **2 sites**, both the permanent view `IndexArray.unsafeStorage` (an `unsafe def` and its `unsafeCast`),
  which defines no logical value:

```
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafeCast unsafeStorage
NumLeanSparse/Internal/IndexArray/Raw.lean:29 unsafe unsafeStorage
```

  The script exits 0. With `--all` (tests and benchmarks, for information only) it lists 76 sites: the 2 above
  and 74 in 15 files of `NumLeanSparseTests/` (60 `unsafe`, 8 `lcProof`, 4 `implemented_by`, 2 `extern`;
  `python3 -I scripts/check_trusted.py --all`), which are test helpers that run a kernel on a store directly,
  among them `NumLean.Tests.unsafeWithStorage` (`NumLeanSparseTests/UnsafeStorage.lean:20`, the unsafe width
  dispatch that left the library in Phase 5), the helpers that run a kernel on a store directly, probes of the
  width and address of a storage (`IndexArrayRun.lean`, the 4 `implemented_by`), two `extern c inline`
  functions that run a CSparse-style product in C on the raw arrays (`CompressedRawRun.lean`), and the `main` of
  the run-time tests.
* The progression, from the summaries of the phases:

| after | sites | `implemented_by` | `lcProof` | `unsafe` | `unsafeCast` | removed in the phase |
| --- | --- | --- | --- | --- | --- | --- |
| `d28b635` | 105 | 26 | 21 | 57 | 1 | |
| Phase 1 (`IndexArray`) | 93 | 20 | 21 | 51 | 1 | 12 |
| Phase 2 (compressed layout, gather) | 79 | 17 | 20 | 41 | 1 | 14 |
| Phase 3 (dense conversions, `SparseVector`) | 55 | 10 | 12 | 32 | 1 | 24 |
| Phase 4 (products) | 15 | 2 | 4 | 8 | 1 | 40 |
| Phase 5 (sorting) | 2 | 0 | 0 | 1 | 1 | 13 |

  (The breakdowns of 55 and 15 are counted from the listings in the Phase 3 summary and the Phase 4 summary.)

What stays trusted outside the script: the NumLean declarations at the pin that have an `@[implemented_by]` or
`@[extern]` body, and that the kernels reach. The method: a Lean `#eval` over the environment of
`import NumLeanSparse` (run with `lake env lean`), which follows the bodies of the definitions of `NumLeanSparse`
(582 root definitions, tests excluded) through every non-theorem definition, and lists the constants of the pin
that carry `implemented_by` or `extern`. It is an upper bound: a constant reached only by a path that no kernel
runs is listed too.

```lean
import NumLeanSparse
open Lean Elab Command Meta

#eval show CommandElabM Unit from do
  let env ← getEnv
  -- constants of NumLeanSparse (not tests)
  let isSparse (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "NumLeanSparse"
    | none => false
  let isPinned (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]!).toString.startsWith "NumLean."
    | none => false
  let isTrusted (n : Name) : Bool :=
    (Compiler.getImplementedBy? env n).isSome || isExtern env n
  let mut roots : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if isSparse n && !n.isInternal then
      match ci with
      | .defnInfo _ | .opaqueInfo _ => roots := roots.push n
      | _ => pure ()
  IO.println s!"roots {roots.size}"
  -- closure through NumLean/Sparse definitions, stopping at trusted ones
  let mut seen : NameSet := {}
  let mut found : NameMap (Array Name) := {}   -- trusted constant -> first sparse root reaching it
  let mut stack : Array (Name × Name) := roots.map fun r => (r, r)
  while h : stack.size > 0 do
    let (n, root) := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let val? : Option Expr := match ci with
      | .defnInfo d => some d.value
      | .opaqueInfo o => some o.value
      | _ => none
    match val? with
    | some val =>
      for c in val.getUsedConstants do
        if isTrusted c && isPinned c then
          unless found.contains c do found := found.insert c #[root]
        else if (isPinned c || isSparse c) && !seen.contains c then
          match env.find? c with
          | some (.defnInfo _) | some (.opaqueInfo _) => stack := stack.push (c, root)
          | _ => pure ()
    | _ => pure ()
  for (c, rs) in found.toList do
    let m := (env.header.moduleNames[(env.getModuleIdxFor? c).get!.toNat]!)
    let kind := if isExtern env c then "extern" else "implemented_by"
    IO.println s!"{c}\t{kind}\t{m}\t{rs[0]!}"
```

It lists 32 constants (the full output is reproduced by running the script):

* `extern`, in `Data/ByteRepr/Native.lean`: the packed reads and writes `Bytes.readUInt32`, `readUInt64`,
  `ureadUInt32`, `ureadUInt64`, `writeUInt32`, `writeUInt64`, `uwriteUInt32`, `uwriteUInt64` (the loops of every
  kernel on the 32-bit and 64-bit stores), and the buffer primitives `Bytes.pushZeros`, `shrink`, `zeros`,
  `reserve`, `copyRangeBlocks` (`Buffer.push`, `replicate` and the copies);
* `implemented_by`, in `Data/Buffer/`: `Buffer.getNat!`, `get!`, `set!` (`Basic.lean`, `Ops.lean`; the sort
  reads and writes its tables and counters with them), `Buffer.uninit`, `ofFnInPlaceGen`, `ofFnBlocksInPlace`
  (`InPlace.lean`: the in-place builders under `ArrayType.ofFn`, `ofFnBlocks` and `Buffer.ofUFn`);
* `implemented_by`, in the interfaces: `ByteRepr.readElem`, `ureadElem`, `writeElem`, `uwriteElem`
  (`Interfaces/ByteRepr.lean`), `HasFlatRepr.readFlat` and `writeFlat` (`Interfaces/HasFlatRepr/OfFlatFn.lean`),
  `STensor.readFlat` and `writeFlat` (`Data/STensor/HasFlatRepr.lean`, with `lcProof` bounds in `readFlatImpl`
  and `writeFlatImpl`; reached from the block products and the tensors of small matrices);
* `implemented_by`, in `Data/ArrayType/TensorType.lean`: `ArrayType.copyGather` (the body of
  `Tensor.gather`, whose run-time body `copyGatherImpl` has `lcProof` bounds, and which the radix sort of `compress` and `compressByInner` call: `Internal/CooTensor/Sort.lean`
  uses `Tensor.gather` for `lookupComp` and the digits, `bucket?` and `Buffer.getNat!`), and `copySlice`,
  `copySliceSelf`, `swapSliceSelf`; and `Tensor.View.extract` (`Data/Tensor/View.lean`, reached from
  `CsrMatrix.row`).

`Tensor.bucket?` and its loops (`bucketCounts`, `bucketMaps`) are ordinary definitions over `Buffer.getNat!`,
`get!` and `set!`: their laws are about the code, and the three primitives are the trusted part. `Tensor.gather`
is `copyGather`, whose logical body is a safe `ofFnBlocks` and whose run-time body is `copyGatherImpl`; the
equation between the two is a trust of NumLean, and the sort uses only the law `Tensor.getElem_gather` of the
logical body (`NUMLEAN_GAPS.md`, "A stable radix sort of keys below a bound"). The package's
own `…Impl` functions at `d28b635` had the same status: an `implemented_by` body with `lcProof` bounds and no
theorem of equality with the logical body.

### Proof cost

**From the records.** The per-phase tables of Phases 1 to 5 give, per operation, the kernel lines (kernels,
formulas, wrappers and dispatch) and the proof lines. Their sums, as recorded (the tables count differently:
the Phase 1 and Phase 2 tables are non-blank lines with docstrings, Phases 3 to 5 exclude comments and
docstrings, and some entries are "about"; a spec file that serves several operations is counted once, with the
first operation that uses it):

| phase | kernel, formula, wrapper, dispatch | proofs | source |
| --- | --- | --- | --- |
| 1 (`IndexArray`, six operations) | 126 | 297 | the table of the Phase 1 summary |
| 2 (`positions`, `countPointers`, `gatherAt`) | 333 | 874 | the table of the Phase 2 summary |
| 3 (`toDense` ×4, `ofDense`, `add`, `axpy`) | 400 | 1650 | the tables of the Phase 3 record |
| 4 (the five products) | 1210 (594 kernels, 616 dispatch and products) | 1344 (998 kernel specs, 215 `SegmentLoop.lean`, 131 `StepSpec.lean`) | the tables of the Phase 4 record and summary |
| 5 (`compress`, `compressByInner`) | 382 (205 kernels, 177 dispatch) | 1147 | the table of the Phase 5 summary |
| total | 2451 | 5312 | |

So the recorded proofs are about 2.2 times the code of the kernels, formulas and dispatch. Proof lines over
kernel-side lines per operation, from the same tables: `foldl` 1.0, `map` 1.8, `isBounded` and `isSorted` 2.2,
`isOffsetsValid` 3.6, `findSorted` 2.7; `positions` 2.3, `countPointers` 3.7, `gatherAt` 1.4;
`SparseVector.toDense` 8.5 (the scatter lemma, shared by three operations), `CooTensor.toDense` 1.7,
`CscMatrix.toDense` 6.2, `axpy` 5.4, `ofDense` 3.2, `add` 3.4; the products 0.7 to 0.9 for their own kernel
specification (120 to 361 lines against 162 to 428), the shared `SegmentLoop.lean` and `StepSpec.lean` (346
lines) not counted; `compress` and `compressByInner` together 3.0.

**Measured.** Non-blank lines of `NumLeanSparse/**/*.lean` without comments (`--` lines and `/- … -/` blocks,
docstrings and module docstrings included), at `d28b635` and at `09d845c`, by the script below (`python3 -I
loc.py d28b635`, `python3 -I loc.py 09d845c`, run from this worktree; `wc -l` is the raw line count of the same
files). The file kinds are by name: a file in `Internal/` whose name ends in `Spec.lean` or `Lemmas.lean`, or
`SegmentLoop.lean`, is *specification*; every other file of `Internal/` is *other* (kernels, formulas,
dispatch, the `_eq` theorems of the dispatch, and the small proof files such as `Storage.lean` and
`Fold.lean`); a top-level file ending in `Lemmas.lean` is tier 2, the other top-level files are tier 1.
`NumLeanSparse.lean` (62 code lines then, 94 now) is not counted.

```python
import re, subprocess, sys

def strip(text):
    """Remove `--` comments and (nested) `/- … -/` blocks, docstrings included."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i): depth += 1; i += 2
        elif depth and text.startswith('-/', i): depth -= 1; i += 2
        elif depth: out.append('\n' if text[i] == '\n' else ''); i += 1
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n': i += 1
        else: out.append(text[i]); i += 1
    return ''.join(out)

def lines(rev, path):
    text = subprocess.run(['git', 'show', f'{rev}:{path}'], capture_output=True, text=True, check=True).stdout
    return sum(1 for l in strip(text).splitlines() if l.strip()), len(text.splitlines())

rev = sys.argv[1]
files = [f for f in subprocess.run(['git', 'ls-tree', '-r', '--name-only', rev, 'NumLeanSparse'],
                                   capture_output=True, text=True, check=True).stdout.split() if f.endswith('.lean')]
spec = re.compile(r'(Spec|Lemmas)\.lean$|/SegmentLoop\.lean$')
tot = {}
for f in files:
    kind = ('internal-spec' if spec.search(f) else 'internal-other') if '/Internal/' in f else \
           ('tier2' if f.endswith('Lemmas.lean') else 'tier1')
    a, b = lines(rev, f)
    t = tot.setdefault(kind, [0, 0, 0]); t[0] += 1; t[1] += a; t[2] += b
for k, (n, a, b) in sorted(tot.items()): print(f'{rev[:7]} {k:15} files {n:3}  code {a:5}  wc -l {b:5}')
```

| kind | files then | files now | code lines then | code lines now | `wc -l` then | `wc -l` now |
| --- | --- | --- | --- | --- | --- | --- |
| `Internal/`, specification | 4 | 23 | 216 | 4887 | 339 | 6501 |
| `Internal/`, other | 42 | 55 | 3857 | 5697 | 6371 | 9143 |
| `Internal/`, all | 46 | 78 | 4073 | 10584 | 6710 | 15644 |
| tier 1 | 10 | 10 | 1062 | 1032 | 2259 | 2242 |
| tier 2 (`*Lemmas.lean`) | 5 | 5 | 461 | 457 | 696 | 690 |
| tier 1 and tier 2 | 15 | 15 | 1523 | 1489 | 2955 | 2932 |

`Internal/` grows by 8934 raw lines (6710 to 15644), of which the specification files are 6162 (339 to 6501) and
the other files 2772; tier 1 and tier 2 lose 23 raw lines. The specification files are the lower bound of the
proofs, since the proofs of the dispatch files and of `Storage.lean`, `Fold.lean` and the like are counted in
*other*. The `Internal/` files that are not specification grow by 1840 code lines: the dispatch files (the
safe `withStorage` and the dispatch of each operation: `Dispatch.lean`, `MatrixDispatch.lean`,
`CompressDispatch.lean`, …) and the formulas, less the unsafe dispatch and bodies that left (`Kernels.lean` of
the products 213 to 142 raw lines).

**The hardest proof.** By the ratio of proof to kernel lines, `ScatterSpec.lean` (411 code lines for the 45-line
scatter kernel, shared by `toDense` of three types: about 9) and `RunsSpec.lean` (388 for about 45 lines of
`runLoop` and `runNumbers`: about 8.6) are the highest, and `MergeSpec.lean` (659 for about 110) is the largest
file. The hardest, by what the proof has to establish at once, is `runNumbers_spec` (`Internal/CooTensor/
RunsSpec.lean`): along any stable sort of the keys, the loop that pushes each distinct key once and writes the
run number of every source entry computes the distinct keys in increasing order and `slot[k] = r ↔ key k =
idx[r]`. The state has four components (the previous key, the run count, the store of keys, the buffer of run
numbers), the invariant is kept by two branches that differ (a repeated key: `runState_eq`, 47 lines; a new key,
which pushes and writes: `runState_ne`, 85 lines, the longest lemma of the file), and the law needs three
facts from outside the loop at the same time: the stability of the sort (`StableSortOf`, `SortSpec.lean`), the
injectivity of the permutation (the writes go to distinct source positions), and the exact `USize` arithmetic
of the counters. Before it comes the order of the radix passes (`SortSpec.lean`, 317 lines), whose rewrite of
the sort plan inside the kernel's `match` ran out of heartbeats and was solved by stating the lemmas over free
`bits` and `passes` (Phase 5 record, `compress`).

### Run time

**The IR tests.** `git diff --shortstat d28b635 09d845c -- 'NumLeanSparseTests/*IR.lean'`: 7 files changed, 592
insertions, 191 deletions; and `NumLeanSparseTests/DispatchCheck.lean` is new (318 lines). Of the 120 assertion
lines of the seven IR files at `d28b635` (lines that start with `assert…`, `checkDispatch…`, `checkNested…`,
`checkLoop`, `unless` or `throwError`, compared after normalising white space), 104 are present verbatim now; the
16 that are not were absorbed or changed as follows.

* Unchanged, in all seven files: the assertions on the loops. Each specialised loop passes the hot-path preset
  (`assertHotPath`) and has no `box`, `unbox` or `Nat.` (`assertIRLacks … ["box ", "unbox ", "Nat."]`); the
  families contain the packed reads (`ureadUInt32`, `ureadUInt64`) and the unboxed float operations
  (`ureadFloat`, `uwriteFloat`, `Float.add`, `Float.mul`); the family has no `app `, `pap ` or
  `IndexInteger.mk`. For `SparseMatrixProductIR.lean` all 34 assertion lines are present and the file has 36 now.
* Added: `DispatchCheck.lean` with `checkDispatch` (one operation on one array) and `checkNestedDispatch` (two
  arrays, nine kernel copies), which assert the shape of the new dispatch: one size test against the closed
  `USize.size` per array (`Nat.decLt` on a `_closed_` constant), the formula called once, in the cold branch,
  one specialised kernel per storage, no closure and no instance object; negative tests (`IndexArrayIR.lean`:
  a kernel shared by the three storages is rejected; `CompressedIR.lean`: a nested dispatch whose function is
  two instructions is rejected); tier-1 probes (a `@[noinline]` caller of the `@[inline]` public operation, to
  see what an importer gets); and the probe of `gatherIndices`. The probes of `compress`, `compressByInner` and
  the others existed at `d28b635` and now also run `checkDispatch`.
* Absorbed into `checkDispatch`/`checkNestedDispatch`: the family-wide `["app ", "pap ", "IndexInteger.mk"]`
  assertion of `IndexArrayIR.lean`, `CooTensorIR.lean` (`compressProbe`), `CompressedIR.lean`
  (`compressByInnerProbe`) and `SparseVectorIR.lean` (`ofDenseProbe`), and the loop-per-width and
  branch-per-storage checks of `IndexArrayIR.lean`; the two `checkDispatch` calls on `sumImpl` and
  `increasingImpl` there now name their formula.
* Changed: `assertIRLacks countPointersProbe ["Nat.decLt", "Nat.decLe"]` on the family is gone, because the size
  rule puts a `Nat.decLt` in the family; the loops keep the assertion. The `"instSTensorOps"` needle of the two
  block probes is replaced by `coldInstances` (below). `assertIRHas gatherProbe` gained `ureadUInt64`.
* The probes themselves changed from the unsafe functions (`segmentProductStorage` in
  `SparseMatrixProductIR.lean`, `gatherAtImpl` in `GatherIR.lean`) to the safe dispatch of `Internal/` that the
  public operation calls.

**Exemptions** that the new checks need, and why (`NumLeanSparseTests/DispatchCheck.lean`,
`NumLeanSparseTests/*IR.lean`):

* `coldSize` (`Nat.shiftRight`): `Buffer.size`, the byte size shifted by 2 or 3, once before a loop. It existed at
  `d28b635` as a local `meta def` of `IndexArrayIR.lean` and is now shared.
* `Nat.mul` and `Nat.shiftRight`: the offset arithmetic of `Buffer.push`, and of `HasFlatRepr.get`/`set` at
  `k * nX` (`NUMLEAN_GAPS.md`, "`Buffer.push` without `Nat` arithmetic" and the end of "A law of
  `STensor.unrolledSum` with no algebraic structure"). Used by the probes of `positions`, `countPointers`,
  `gatherIndices` (the Phase 5 summary says its probe needs no exemption; `CompressedIR.lean` lists `Nat.mul`),
  `compressByInner`, `CooTensor.toDense`, `compress` and `SparseVector.add`. The code was there at `d28b635`;
  its IR tests did not assert the preset on those loops, and the new ones do, with this exemption.
* `Nat.decLt` (the `0 < n` test of `runNumbers`), `ByteArray.emptyWithCapacity` (the one allocation of the run
  store), `ctor_0[Prod.mk]` (the state pair that a loop returns at its exit: `mergeLoop`, `runLoop`): work
  once per call, not per entry (`Nat.decLt` and `emptyWithCapacity` in `compressProbe`; `Prod.mk` in
  `compressProbe` and the probe of `add`).
* `Nat.land` (the digits of a radix pass over a `Nat` store, taken only where the bound exceeds `USize.size`) and
  `Nat.beq` (the run loop on an input store of `Nat`s with a 32-bit output): copies that are not the hot path of
  a 64-bit machine, compiled in every family because the test of the bound runs at run time.
* `Nat.add` as a `sizeCalls` entry: the size `nOuter + 1` of the pointers is a `Nat.add` before the size test.
* `coldInstances` (the formula is `@[nospecialize]`, so its cold call passes the instance objects of `Float64`,
  closed constants built once): the block products (`STensor.matVecMul` at a concrete scalar and a symbolic shape
  does not compile, `NUMLEAN_GAPS.md`), `compress` and `compressByInner`. The kernels and their loops have none.
* `NumLean.STensor.Float64.T3.mk` (the loop over the rows of the block product builds `x[o]` once per row) was
  already an `allow` entry at `d28b635`.

**What each call gained** (Phase 1 summary, Phase 2 summary, Phase 5 summary): one `Nat.decLt` against the
closed `USize.size` per input array (a literal size folds it into a closed constant), and in the branch where it
fails one call of the cold formula, which is a second body in the compiled code. `positions` and the products
have two arrays, so two size tests and nine kernel copies; `countPointers`, `gatherAt` and the one-array
operations have one test and three kernels; a caller with a variable `nOuter` has the `Nat.add` of `nOuter + 1`
before its test. `compressByInner` has one test more than the sum of its parts, because its gather of the outer
indices (`gatherIndices`) has its own `withStorage` and compares `nnz` with `USize.size` again. The loops are
unchanged. `gatherAt` on the 64-bit storage read in place through the local kernel now; at `d28b635` the same
storage called NumLean's `Tensor.gather` on the stored buffer (`Gather.Internal.gatherAtImpl`, the 64-bit
branch), and only the 32-bit and `Nat` storages ran the local kernel. Code size and compile time were not
measured.

**Benchmarks.** `perf/kernels/spmv.jsonl` and `perf/kernels/bsrmv.jsonl` (`scripts/bench_spmv.sh`,
`scripts/bench_bsrmv.sh`; ratio is lean/C, budget 1.5). No benchmark was run for this note. The "first pass"
runs are the benchmarks of the earlier plan (`ai/notes/sparse_first_pass_plan.md`) and the "now" runs are
commit `e721d06` (phase-4/s13, the end of the products); the runs were recorded in `f68a717`.

| run | commit | gated | rounds gated | `load_max` | ok |
| --- | --- | --- | --- | --- | --- |
| spmv, first pass | `3c45859` | yes | 4 of 4 | 2.53 | yes |
| spmv, now | `e721d06` | yes (but see below) | 4 of 4 | 8.92 | yes |
| bsrmv, first pass | `f47c994` | **no** | 1 of 4 | 4.34 | no (three of four over 1.5) |
| bsrmv, now | `e721d06` | yes | 4 of 4 | 2.88 | yes |

| kernel | first pass | now |
| --- | --- | --- |
| csr_matvec_laplace5_i32 | 1.049 | 0.852 |
| csr_matvec_laplace5_i64 | 1.114 | 0.901 |
| csr_vecmat_laplace5_i32 | 1.173 | 0.889 |
| csr_vecmat_laplace5_i64 | 1.220 | 0.940 |
| csr_matvec_random10_i32 | 1.012 | 1.022 |
| csr_matvec_random10_i64 | 1.023 | 1.144 |
| csr_vecmat_random10_i32 | 1.075 | 1.015 |
| csr_vecmat_random10_i64 | 1.162 | 1.144 |
| bsr3_matvec_laplace5_i32 | 1.302 (ungated) | 1.399 |
| bsr3_matvec_laplace5_i64 | 2.343 (ungated) | 1.448 |
| bsr3_vecmat_laplace5_i32 | 2.530 (ungated) | 1.285 |
| bsr3_vecmat_laplace5_i64 | 2.171 (ungated) | 1.423 |

Flags. The first-pass bsrmv numbers are ungated and settle nothing. The spmv run at `e721d06` is gated (each of
the 4 rounds ran after its gate opened: the pinned core idle and a 1-minute load average below 6,
`.lake/packages/NumLean/scripts/c_baseline.sh`), but `load_max` is 8.92, the highest load seen while the gate
was polled: the machine was loaded around the run, its timings were less quiet than the first pass, and the C
side moved by +24% to +90% between the two spmv runs (`c_ns`: for example `csr_vecmat_random10_i32` 22.8 ms then 43.2 ms; the Lean side, 26.8 ms then
40.5 ms), so the ratio of the two runs is a comparison between loaded machines. The bsrmv "now" run is gated with
a load of 2.88. No gated ratio is over its budget; the closest is 1.448. A quieter spmv rerun is open.

Whether the benchmarked code changed. Between the first pass and `d28b635`, `git diff --stat 3c45859 d28b635 --
NumLeanSparse` shows only the block-product files (new) and `Internal/SparseMatrixProduct/MatrixKernels.lean`
(the dense-matrix products, which the spmv benchmark does not call), and `git diff --stat f47c994 d28b635 --
NumLeanSparse` only `BlockMatrixProduct.lean`, whose difference without comments is line breaks. So the first-pass
numbers measure the row, scatter and block kernels as they were at `d28b635`. After `e721d06`: `git diff --stat
e721d06 09d845c -- NumLeanSparse NumLeanSparse.lean NumLeanSparseBench` shows 34 files. Compared without comments
(the `strip` function of `loc.py`) the files of the benchmarked path are identical: `SparseMatrixProduct.lean`,
`BlockMatrixProduct.lean`, `IndexArray.lean`, and `Internal/` `SparseMatrixProduct/{Kernels,ScatterKernels,
MatrixKernels,Spec}.lean`, `BlockMatrixProduct/Kernels.lean`, `IndexArray/{Dispatch,IndexInteger,Kernels}.lean`,
`Gather/Kernels.lean`, `Compressed/Fold.lean` and `CooTensor/Sort.lean`. The code that differs is `Raw.lean`
(`unsafeWithStorage` left for the tests), `Compressed/ConversionKernels.lean` (the dead `gatherStorage` removed),
and `Tensor.toFin_pair`, moved from `MatrixDispatch.lean` and `CscMatrix/ToDense.lean` to `Linear.lean`. The
rest of the 34 files is the Phase 5 work (`compress`, `compressByInner`, the sort and their specifications) and
the budget files and the `Main.lean` of the benchmark, whose changes are comments (`git diff e721d06 09d845c --
NumLeanSparseBench`). The benchmarked kernels were therefore not changed after the run.

`compress`, `compressByInner` and `CsrMatrix.toCsc`/`CscMatrix.toCsr` have no C benchmark (`NumLeanSparseBench/`
has `spmv` and `bsrmv` only), so their run time is checked by the IR tests and the run-time tests only; there is
no measured ratio for the sort.

### What was awkward

The "Awkward" lists of the Phase 1 to 5 records and summaries, merged without repeats and grouped by cause. A
citation names the record: "P1 summary 3" is the third awkward point of the Phase 1 summary, "P4 matMul" is the
Awkward list of the `matMul` record, "P3 add" that of `SparseVector.add`, and so on. Each point says where it
showed and what it cost.

**(a) Caused by the definition being the kernel**, that is, by the rule itself.

1. *Import order.* `IndexArray.lean` imports `Internal/`, so no `Internal` declaration can mention `IndexArray`:
   kernels and their theorems are stated on `Quot (Storage.Equiv)` and `entry x i`, and tier 1 restates them by
   unfolding `IndexArray n := Quot …` (P1 summary 1, P1 `foldl`). Cost: every `Internal` statement of the six
   `IndexArray` operations is in a second vocabulary. Under rule 3 the `Internal` body can mention the type.
2. *`attribute [irreducible] op` must follow the characterizing theorems* (P1 summary 2), because an irreducible
   definition blocks the `:= Internal.…` proof of its own theorem. The discipline "tier 2 goes through the
   theorems" is then enforced for definitional unfolding only; `unfold`/`simp [op]` in tier 2 is excluded by
   review (`grep`), not by the compiler. Cost: a review rule.
3. *The cold formula is a second body* (P1 summary 3; P2 summary, the fallback wrapper; P2 `positions`). The size
   rule keeps a cold branch with the meaning of the operation, and a kernel that gives `none` (a size that does
   not fit a `USize`, or pointers that are not those of a pattern) falls back to the formula, so the compiled code
   contains a second definition that never runs in practice and that the proofs need (`withStorage_eq`,
   `…Array_eq`). Cost: one `Nat.decLt` per input array per call, one cold call, and one `_eq` theorem per level
   of every dispatch. It goes with `Buffer.size_lt_usize_size` (group b, point 1).
4. *The function passed to `withStorage` must be exactly one call* (P1 summary 4, P1 `map`). A second instruction
   (`Quot.mk`) makes it a join point shared by the three branches, with boxed loops. It was found by the IR, not
   by the types, so each new operation needs an IR check of its caller. Cost: the `checkDispatch` machinery
   (`DispatchCheck.lean`, 318 lines) and its negative tests.
5. *Several `withStorage` calls per operation.* An output type chosen from a bound has one `withStorage` per
   output type (three size tests, one executed; P1 summary 5, P2 `countPointers`), and `positions` has four
   (P2 `positions`); proofs about an output store need `get_wrap_eq_toNat_uget`, because the output has no linked
   input. A nested dispatch over two arrays has two size tests and nine kernel copies, and a caller with a
   variable `nOuter` has the `Nat.add` of `nOuter + 1` before its test (P2 `positions`, P2 summary, P4
   `matVecMul`). Cost: code size (nine copies per product kernel; not measured) and an exemption in the checks.
6. *The dispatch is copied six times* (P4 summary; "a third copy" in P4 `matMul`, "a fourth copy" in
   P4 `blockVecMatMul`): row, scatter, `rowMatrix`, `scatterMatrix`, `blockProduct`, `blockScatter`. A generic
   dispatch would pass the kernel as an argument, and the specialiser would no longer turn it into a loop per
   storage (P4 `vecMatMul`). Cost: five dispatch files of 83 to 220 code lines each (`RowDispatch.lean`,
   `ScatterDispatch.lean` and `MatrixDispatch.lean` of the sparse products, and the two of the block products).
7. *Specialisation attributes.* A definition that passes its function argument on to a `Fin.foldl` loop is not
   specialised unless it is marked, so `CompressedLayout.foldSegment` and `foldInner` are `@[specialize]`, or the
   formula's cold copy keeps a closure (P4 `matVecMul`, `vecMatMul`, summary; `NUMLEAN_GAPS.md`). Generic formulas
   are built from `ArrayType.ofFn` directly, since `Tensor.flatEquiv.symm` leaves `pap`/`app` closures (P3
   `axpy`), and `compressFormula`, `compressByInnerFormula` and the block formulas are
   `@[noinline, nospecialize]`, because their specialised copy builds a closure in the family (P5 `compress`,
   `compressByInner`, summary; P4 `blockMatVecMul`). The block formulas cannot be specialised at all
   (`STensor.matVecMul` at a symbolic shape does not compile, `NUMLEAN_GAPS.md`, "Code generation of
   `STensor.matVecMul` at a concrete scalar"), so their cold calls pass instance objects (the `coldInstances`
   exemption), the shape is a `Nat` that the specialiser does not specialise on, and the block products must be
   called at a literal shape (P4 `blockMatVecMul`, summary). Cost: a step built in the inlined `blockProduct` and
   passed through two dispatch levels with an erased proof `hstep`, and a second one, `hload`, for the scatter
   (P4 `blockMatVecMul`, `blockVecMatMul`).
8. *The IR checks and the loops.* A loop test written as a `Nat` comparison failed the hot-path preset, which the
   old IR test did not read: `scatterLoop` and `scatterAddLoop` changed their test to `k < nnz.toUSize`, the only
   change of a kernel in each of those steps (P3 `SparseVector.toDense`, `CooTensor.toDense`). The loops of a copy
   that the specialisation cache shares belong to another declaration's family, so `checkDispatchLoops` follows
   the specialised callees (`reachableSpecs`; P3 `CsrMatrix.toDense`, P4 `matVecMul`, tier-1 probes), and a formula
   generic in the entry type is recognised through its copies (P2 `gatherAt`, P3 `add`). The remaining exemptions
   are in `### Run time`. Cost: changes to `DispatchCheck.lean` in four phases.
9. *`Sigma` results and dependent equality of layouts.* Operations that build a `SparseVector` or a
   `CompressedLayout` return `Σ nnz, …` from `Internal`, and their law is an equality of dependent structures
   indexed by `nnz`; `show` and `rw` on unreduced projections of built structures fail, so every such law goes
   through `sigma_eq_of_entries` or `eq_of_entries`, stated on entries (P3 `ofDense`, P3 summary, P5
   `compressByInner`, P5 summary). Cost: one entry-wise lemma per operation.
10. *Public bodies expose their proofs.* A private lemma cannot be used by an `@[inline]` body, so
    `sorted_bounded_of_entries` is public (P3 `ofDense`); a `variable (hσ : StableSortOf (fun k =>
    L.pattern.indices[k]) σ)` made Lean cache the side proof of `L.pattern.indices[k]` as a private auxiliary that
    every public statement referred to, and an importer failed with "unknown constant `_private…_proof_11`"; the
    hypothesis is now a binder of each theorem (P5 `compressByInner`, P5 summary). `gatherIndices` is `@[inline]`
    and so not compiled once, so that an importing probe can read its IR (P5 summary).
11. *Heartbeats in the kernel's `match`.* The rewrite of the sort plan inside the kernel's `match` ran out of
    heartbeats; lemmas over free `bits` and `passes` (`sortPasses_spec`, `passDigits_sortPlan`) fix it and the
    kernel stayed as it was (P5 `compress`, P5 summary).
12. *Where the effort went.* The proof of a segment kernel is a `Fin.foldl` over the segments, one slot observation
    and the inner loop as a fold; the kernel is 80 lines, its specification 120, and the shared loop lemmas 215
    (P4 `matVecMul`). The proofs of Phase 5 are about 940 lines for about 160 lines of kernel (P5 `compress`).
    No definitional use of an old body turned up (P2 summary; P3 `SparseVector.toDense`), so the one-line
    definition blocked no proof apart from point 2.

**(b) Caused by facts NumLean lacks**, which any rule that proves facts about running code would also hit. Each has
its entry in `NUMLEAN_GAPS.md` (see `### What NumLean would need to adopt the rule`).

1. *`size < USize.size`.* The logic has no such lemma for `Array` or `Buffer`; this is the reason for the size
   rule (P1 summary 3; decision 6 above) and for the hypotheses `n < USize.size`, `nI < USize.size`,
   `p + q < USize.size` that the dispatches test and the kernels carry (P3 summary, P3 `add`). `IndexInteger` reads
   a store only at `USize` positions, so the position of an entry is exact only under this bound.
2. *The `USize` enumeration and lawful range loops.* NumLean's `foldRcoNativeLoop_eq_foldl` and
   `rcoNativeEntriesFrom_nat_map_val` cover the `Std.Rco` loop and the `Nat` enumeration, and the kernels run loops
   written by hand on `USize` (no `Std.Rco` object per segment), so the package proved the `USize` enumeration,
   `rangeLoop_eq_foldl` (a loop given by its unfolding equation is a `Fin.foldl`) and `obs_foldl_eq_foldl` (the
   observation of one slot of a `Fin.foldl` of writes) itself, in `IndexIntegerLemmas.lean` and `SegmentLoop.lean`
   (P4 `matVecMul`; P3 summary for the form of the scatter lemma, `scatter_obs_eq_foldl`). Early exit
   (`allRange`, `allAdjacent`) is local too, with the bounded `∀` as its law (P1 `isBounded`), and so is the sum
   that continues an accumulator (`Fin.foldl_add_eq_add_sum`, `Compressed/Fold.lean`). The exact `USize`
   arithmetic that these loops and every `USize` position need, stated without wrap-around (`toNat_mul_of_lt`,
   `toNat_affine_toUSize`, `toNat_mul_block`, …), is local as well, in `Internal/IndexArray/USize.lean` (P2
   summary, the facts kept in the `IndexArray` base; P4 `matMul`). Cost: the 215-line `SegmentLoop.lean`, the
   278-line `IndexIntegerLemmas.lean` and the 57 code lines of `USize.lean`, reused by every kernel.
3. *`copyGather` is `implemented_by`.* `Tensor.gather` is `ArrayType.copyGather`, whose run-time body is
   `copyGatherImpl` with `lcProof` bounds, so the 64-bit `gatherAt` no longer calls NumLean's gather (it runs the
   local kernel, which reads the words in place) and the sort uses only the law `Tensor.getElem_gather` (P2
   `gatherAt`, P2 summary, P5 summary).
4. *The certificate of `bucket?`.* No theorem says that `bucket?` accepts keys in range, so `sortPermutation`
   returns `none` there and the dispatches keep their formula fallback (P5 summary). NumLean has no composition of
   two `LookupMap`s (`lookupComp` is local) and no lemma between a `Tensor` entry and `getNat!`
   (`getNat!_data_eq`, which rests on `getElem_eq_get_data`, the read of a tensor's storage; P5 `compress`, P4
   `matVecMul`).
5. *Flat positions and reindexing.* `Tensor.getElem_reindex_of_fin` and `…_to_fin` are stated for `I : Type`, and
   nothing states the flat position of a pair: two primed reindex copies and, until Phase 6 s1, three copies of
   `toFin_pair` (P3 `CsrMatrix.toDense`, P4 `matVecMul`, `matMul`, summary; the divisions `(o * nL + l) / nL = o`
   need `nL > 0`, which comes from `l : Fin nL`, P4 `matMul`).
6. *`Nat` arithmetic in `Buffer.push` and `HasFlatRepr.get`/`set`.* Offsets are `Nat`s, so the loops that push or
   read whole `X`s have `Nat.mul` and `Nat.shiftRight` (P2 `positions`, `countPointers`; P3 `CooTensor.toDense`,
   `add`), the exemptions of `### Run time`.
7. *`STensor.matVecMul` at a concrete scalar and a symbolic shape does not compile* (P4 `blockMatVecMul`), the
   cause of the `nospecialize` of point (a) 7. `STensor.unrolledSum` has no law without algebraic structure either (`unrolledSum_eq_foldl`, P4 summary, "Carried into Phase 5").

**(c) Tooling.**

1. `Fin` coercions `↑⟨j, _⟩` are opaque to `omega` (P1 summary 6); `show` the `Nat` goal first.
2. `rw [le_iff_toNat_le]` instantiates at `Nat` unless the type is given as `(ι := ι)` (P1 summary 6, P1
   `isOffsetsValid`).
3. `if_pos`, `dif_pos` and the `cond_eq` forms are deprecated at this toolchain (`dite_eq_left_of_eq_true`,
   `ite_eq_left_of_eq_true`; P1 summary 6, P1 `findSorted`); `generalize` of a loop result fails when the proofs of
   the final read depend on it, so the proof splits the `if`s (P1 `findSorted`).
4. `simp` with the test `0 < size s` rewrites `∃ h : 0 < size s` of the formula side to `∃ _ : True` (P1
   `isOffsetsValid`); a `Fin.foldl` goal needs `Batteries.Data.Fin.Fold` imported (P1 `foldl`); a `rw` under the
   proof of `Nat.mul_add_lt_mul_of_lt_of_lt_right` is not type correct, so the position is stated as a `show` of its
   value first (P4 `matMul`).
5. `SparseVector.Internal.entry` and `IndexArray.Internal.entry` have the same name in namespaces the file opens
   (P3 `SparseVector.toDense`); files split out of a kernel file lose its imports (P4 `matVecMul`, `vecMatMul`,
   `matMul`).

Not counted above: the duplicate `toFin_pair` and the "reference" wording of `Internal` docstrings (P4 summary),
closed by Phase 6 s1 and s3, and the spmv benchmark that ran at a load of 8.92 (P4 summary), which is open (see
`### Run time`).

### What NumLean would need to adopt the rule

**The lemmas.** Those that a rule "the definition is the code that runs, its meaning a theorem below it" needs,
each with the entry of `NUMLEAN_GAPS.md` that states it (heading in quotes) and the NumLean file it goes in. The
first five rows are the lemmas named by the plan; the others are the lemmas that the records name. The last
column is the point of `### What was awkward` that lists the lemma: (b)n is point n of group (b), (a)7 point 7 of
group (a). `Buffer.pushAt` and the other entries that only remove IR exemptions (group (b), point 6) are not in the
table, since no proof of a law about running code needs them.

| lemma | entry of `NUMLEAN_GAPS.md` | file | what it removes | listed in |
| --- | --- | --- | --- | --- |
| `Buffer.size_lt_usize_size` | "A bound on the size of an `Array` or `Buffer` in the logic" | `Data/Buffer/Basic.lean` | the size rule: the `Nat.decLt` per array, the cold formula as a second body, the `hn` hypotheses (group a, point 3 and the size-test part of point 5) | (b)1 |
| `rcoNativeEntriesFrom_usize_map_toNat` | "The enumeration of a `USize` range" | `Interfaces/Fold/RcoNative.lean` | the local copy in `IndexIntegerLemmas.lean` | (b)2 |
| `rangeLoop_eq_foldl`, `obs_foldl_eq_foldl` | "The enumeration of a `USize` range" (second part) | `Interfaces/Fold/RcoNative.lean`, next to `foldRcoNativeLoop_eq_foldl` | the local copies in `SegmentLoop.lean` | (b)2 |
| `allRcoNative_eq_true`, with `Buffer.allRange`, `Buffer.allAdjacent` | "Early-exit loops over a `USize` range" | `Interfaces/Fold/RcoNative.lean`, `Data/Buffer/Ops.lean` | `IndexInteger.allRange`, `allAdjacent` | (b)2 |
| `Tensor.bucket?_eq_some_of_keysInRange` | "A stable radix sort of keys below a bound" | `Data/Tensor/Bucket.lean` | the `none` branches of `compressKernel` and `compressByInnerKernel` and their formula fallbacks | (b)4 |
| `LookupMap.comp`, `radixSort?` | the same entry | `Data/Tensor/Lookup.lean`, `Data/Tensor/Bucket.lean` | `lookupComp`, `sortPermutation` (if `radixSort?` is the code its theorems speak about, as the entry says) | (b)4 |
| `ArrayType.scatterBlocks`, `scatterAddBlocks`, with the scatter lemma `scatter_obs_eq_foldl` | "A scatter of blocks through an index table", "A scatter-add through an index table" | `Interfaces/ArrayType.lean` | `scatterLoop`, `copyBlock`, `scatterAddKernel` | (b)2 (the scatter law) |
| `Fin.foldl_add_eq_add_sum` | "A `Fin.foldl` that adds, from any start" | `Mathlib/Data/Fin/Foldl.lean` | the local copy in `Compressed/Fold.lean` | (b)2 |
| `STensor.unrolledSum_eq_foldl` | "A law of `STensor.unrolledSum` with no algebraic structure" | `Data/STensor/Sum.lean` | `unrolledSum_eq_foldl_of_le`, `unrolledSum_eq_foldl` | (b)7 |
| `Tensor.toFin_pair`, `Tensor.getElem_reindex_of_fin'`, `…_to_fin'` | "Smaller gaps: lemmas and an attribute" | `Interfaces/IndexType.lean`, `Data/Tensor/Reshape.lean` | the local copies in `Compressed/Linear.lean`, `SparseMatrixProduct/RowDispatch.lean` | (b)5 |
| `getNat!_data_eq`, `getElem_eq_get_data` | "Smaller gaps: lemmas and an attribute" | `Data/Tensor/Lookup.lean`, `Data/Tensor/Basic.lean` | the local copies in `CooTensor/Sort.lean`, `SparseMatrixProduct/KernelsSpec.lean` | (b)4 |
| the no-overflow `USize` facts of `IndexArray.Internal` (`toNat_mul_of_lt`, `toNat_affine_toUSize`, `toNat_mul_block`, …) | "Smaller gaps: lemmas and an attribute" (added by this step) | `Mathlib/Data/UInt.lean` | `Internal/IndexArray/USize.lean` (57 code lines) | (b)2 |
| `@[specialize]` on a definition that passes its function to `Fin.foldl` | "Smaller gaps: lemmas and an attribute" | the `Fin.foldl` loop or its callers | the two attributes on `foldSegment`, `foldInner` | (a)7 |

Not every entry of `NUMLEAN_GAPS.md` is needed to prove a law about running code: "`Buffer.push` without `Nat`
arithmetic", "The number of elements of a `Buffer` as a `USize`" and "Reads and writes of a small tensor at a
`USize` offset" remove IR exemptions and one `Nat` operation per call, and the entries on `Ragged`, `IndexArray`,
`IndexInteger`, `Tensor.transposeBlocks` and the products are what the merge adds. The one finding of this step is
that the local `toNat_add_of_lt` of `Internal/IndexArray/USize.lean` duplicates `USize.toNat_add_of_lt_size` of the
pin (`Mathlib/Data/UInt.lean`); it is recorded in the entry above and not fixed here, since this step changes no
Lean file.

**A lawful loop API.** What the kernels needed, and NumLean's loops do not give, is stated in the entries above:

* A range loop over `USize` given by its unfolding equation (`loop k s = if k < stop then loop (k + 1) (step k s)
  else s`), with the law "it is a `Fin.foldl` of the steps" (`rangeLoop_eq_foldl`) and the enumeration of the
  `USize` range (`rcoNativeEntriesFrom_usize_map_toNat`). NumLean has the law for the `Std.Rco` loop
  (`foldRcoNativeLoop_eq_foldl`) and the `Nat` enumeration (`rcoNativeEntriesFrom_nat_map_val`).
* A loop that stops early, with the decided bounded `∀` as its law (`allRcoNative_eq_true`).
* In-place writes observed per slot: a state that changes one slot per step, and the law that the observation of a
  slot after the loop is the fold of the conditional updates from the start observation (`obs_foldl_eq_foldl`,
  `scatter_obs_eq_foldl`, with the corollaries for an injective table and for a position that is never hit). The
  array laws it rests on are already NumLean's (`Buffer.get_set_eq`, `get_set_ne`, `ArrayType.uget_uset_eq`,
  `uget_uset_ne`, `Buffer.uget_eq_get`).
* A law for the sums that continue an accumulator (`Fin.foldl_add_eq_add_sum`).

**NumLean's own trusted sites at the pin** (`612b185`, `.lake/packages/NumLean/NumLean`, read only). Two counts.
The first is of occurrences in the source, comments removed, by kind and directory
(`python3 -I pin_sites.py .lake/packages/NumLean/NumLean`, with the script below saved as `pin_sites.py`):

```python
import collections, os, re, sys

def strip(text):
    """Remove `--` comments and (nested) `/- … -/` blocks, docstrings included."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i): depth += 1; i += 2
        elif depth and text.startswith('-/', i): depth -= 1; i += 2
        elif depth: out.append('\n' if text[i] == '\n' else ''); i += 1
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n': i += 1
        else: out.append(text[i]); i += 1
    return ''.join(out)

kinds = ['implemented_by', 'extern', 'lcProof', 'unsafe', 'unsafeCast']
pats = {k: re.compile(r'\b' + k + r'\b') for k in kinds}
root = sys.argv[1]                                  # .lake/packages/NumLean/NumLean
tot = collections.defaultdict(collections.Counter)
for dp, _, fs in os.walk(root):
    for f in fs:
        if f.endswith('.lean'):
            parts = os.path.relpath(os.path.join(dp, f), root).split(os.sep)
            top = '/'.join(parts[:2]) if parts[0] in ('Data', 'Interfaces') and len(parts) > 2 else parts[0]
            text = strip(open(os.path.join(dp, f)).read())
            for k in kinds: tot[top][k] += len(pats[k].findall(text))
print('directory', *kinds, sep='\t')
for top in sorted(tot):
    if any(tot[top].values()): print(top, *[tot[top][k] for k in kinds], sep='\t')
print('total', *[sum(t[k] for t in tot.values()) for k in kinds], sep='\t')
```

| directory | `implemented_by` | `extern` | `lcProof` | `unsafe` | `unsafeCast` |
| --- | --- | --- | --- | --- | --- |
| `Data/ArrayType` | 24 | 0 | 52 | 52 | 0 |
| `Data/Buffer` | 10 | 0 | 16 | 11 | 1 |
| `Data/ByteRepr` | 0 | 30 | 0 | 4 | 0 |
| `Data/STensor` | 2 | 0 | 3 | 2 | 0 |
| `Data/Scalars` | 16 | 14 | 3 | 12 | 0 |
| `Data/Tensor` | 3 | 0 | 8 | 13 | 0 |
| `Interfaces` (the files directly in it) | 8 | 0 | 10 | 8 | 0 |
| `Interfaces/HasFlatRepr` | 2 | 0 | 3 | 3 | 0 |
| `Meta`, `Tactic` | 2 | 0 | 0 | 7 | 0 |
| total | 67 | 44 | 95 | 112 | 1 |

(`Algorithms/` and `Mathlib/` have none.) The second is of declarations, by what the `implemented_by` points at,
from the environment of `import NumLean` (`lake env lean pairs.lean`, with the script below saved as `pairs.lean`;
it counts the constants of the modules `NumLean.*` that carry `implemented_by` or `extern`; the totals differ from
the source counts by occurrences that are not declarations, and by two `implemented_by` in `Meta/Visualize` that
the source does not spell out):

```lean
import NumLean
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless m.toString.startsWith "NumLean." do continue
    let parts := m.toString.splitOn "."
    let top := String.intercalate "/" (parts.drop 1 |>.take 2)
    if let some impl := Compiler.getImplementedBy? env n then
      let unsafeImpl := match env.find? impl with
        | some c => c.isUnsafe
        | none => false
      rows := rows.push s!"{top}\t{if unsafeImpl then "implemented_by unsafe" else "implemented_by safe"}\t{n}"
    else if isExtern env n then
      rows := rows.push s!"{top}\textern\t{n}"
  for r in rows.qsort (· < ·) do
    IO.println r
```

* **`extern`: 40 declarations**, in `Data/ByteRepr` (30: the `Bytes` reads, writes, allocation and copies) and
  `Data/Scalars` (10: the `Complex64.Native` kernels and the `FastLiterals`). They are foreign code and stay
  trusted under either rule; the logical model beside them is what a theorem is stated against.
* **`implemented_by`: 69 declarations**, of which 63 point at an `unsafe def` and 6 at a safe one (the
  `exactCeil`, `exactFloor`, `exactRound` of `Float32` and `Float64`, in `Data/Scalars`, whose implementation is
  already Lean code and whose equation would be a theorem). The 63 are the pairs of a logical definition and an
  unsafe Lean body that the rule would turn into one definition plus a theorem: `Data/ArrayType` 24 (the strided
  copies, gathers and slices, and the tensor kernels `tensorMap`, `tensorZip`, `tensorAxpy`, `tensorDot`,
  `tensorGemm`, `tensorScatterAdd` and the like), `Data/Buffer` 10 (`get!`, `getD`, `getNat!`, `set!`, `uninit`,
  the in-place builders), `Data/Scalars` 10 (`Complex64` wrappers of the native kernels and `AdaptiveFloat`),
  `Interfaces/ByteRepr` 8, `Data/Tensor` 3, `Data/STensor` 2, `Interfaces/HasFlatRepr` 2, and 4 in
  `Tactic/ApplyRuleSets` and `Meta/Visualize`, which are not run-time kernels. The 95 `lcProof` (52 in
  `Data/ArrayType`) are the facts those bodies assume, that is, the proof obligations of the rule.
* **Reached by this package**: of the 32 pin constants that `NumLeanSparse` reaches (`### Trusted code`), 13 are
  `extern` (`Data/ByteRepr`) and 19 are `implemented_by` with an unsafe body: `Data/Buffer` 6 (`getNat!`, `get!`,
  `set!`, `uninit`, `ofFnInPlaceGen`, `ofFnBlocksInPlace`), `Interfaces/ByteRepr` 4, `Data/ArrayType` 4
  (`copyGather`, `copySlice`, `copySliceSelf`, `swapSliceSelf`), `Interfaces/HasFlatRepr` 2, `Data/STensor` 2
  (`readFlat`, `writeFlat`) and `Data/Tensor` 1 (`View.extract`).
* **The ones this package worked around**: `copyGather` (`copyGatherImpl`, with `lcProof` bounds), which the sort
  keeps behind its law only; `bucket?`, an ordinary definition over `getNat!`, `get!` and `set!` whose acceptance
  of keys in range is not a theorem (the entry "A stable radix sort of keys below a bound"); and
  `STensor.readFlat`/`writeFlat` (`readFlatImpl`, `writeFlatImpl`, with `lcProof` bounds), replaced locally by
  `blockRead` and `blockWrites`, which take their bounds as proofs.

**Tooling.** `scripts/check_trusted.py` (the five kinds, an allow-list in which every entry is permanent and a
stale entry fails, exit 1 on a new site) and the dispatch checks of `NumLeanSparseTests/DispatchCheck.lean`
(`checkDispatch`, `checkNestedDispatch`, the exemptions, the negative tests of `IndexArrayIR.lean` and
`CompressedIR.lean`) would live next to `NumLean.CodegenCheck` (`NumLean/Meta/CodegenCheck.lean`) and
`scripts/codegen_check.py`, which rule 3 names as the check that generated code is unchanged. The dispatch checks
are what finds a violation of the one-call rule (group a, point 4), which the types do not.

**Entries added to `NUMLEAN_GAPS.md` by this step**: `getElem_eq_get_data` (the composition of NumLean's two
halves of the read of a tensor's storage) and the no-overflow `USize` arithmetic of
`Internal/IndexArray/USize.lean`, both in "Smaller gaps: lemmas and an attribute". Every other lemma named in the
records already had its entry.

### Recommendation

I recommend a split, not a wholesale inversion: keep C5d rule 3 for foreign code and the wrappers of native kernels (the 40 `extern` declarations and the `Complex64` and `AdaptiveFloat` bodies of `Data/Scalars`, whose run-time body is not something a Lean proof can state a law about) and adopt the inverted rule for an `implemented_by` whose unsafe body is Lean code over the primitives (the 49 pairs of `Data/ArrayType`, `Data/Buffer`, `Data/Tensor`, `Data/STensor` and `Interfaces`), where the definition can be the code and its meaning a theorem below it. The evidence of this package: trust falls from 105 sites to the 2 of the permanent view `unsafeStorage`, and every theorem is about the code that runs; the price is proof, about 2.2 times the kernel, formula and dispatch lines in the records (5312 against 2451), with the specification files of `Internal/` growing from 216 to 4887 code lines and `Internal/` from 6710 to 15644 raw lines, while tier 1 and tier 2 shrink by 23 raw lines and tier 1 still reads as a one-line body with the theorem that says what it is; run time did not change: the loops are the same (the loop assertions of the IR tests are unchanged), each dispatch adds one `Nat.decLt` per input array plus a cold call, and the gated ratios are 0.85 to 1.14 (spmv, load 8.92, a quiet rerun open) and 1.29 to 1.45 (bsrmv), all within the 1.5 budget. The awkwardness does not mostly come from missing facts: of the 12 points of group (a), which the rule itself causes, `Buffer.size_lt_usize_size` removes exactly the size test, the cold formula (the second body) and the `hn` hypotheses, that is, point 3 and the size-test part of point 5, and it shrinks parts of points 4, 6 and 8 (the dispatch becomes a match on the storage with no cold branch); points 1 (import order), 2 (`attribute [irreducible]` after the theorems, enforced by `grep`), 7 (specialisation attributes), 9 (`Sigma` results and dependent layouts), 10 (the private auxiliary from a `variable` binder), 11 (heartbeats in the kernel's `match`) and 12 (the effort in the loop lemmas) stay under any form of the rule, as do the dispatch copies of point 6 and the one-call rule of point 4. Group (b), the 7 points of missing facts, needs separate conditions, which are the loop lemmas and the `bucket?` lemma below, and group (c) is tooling. These are the conditions, in the order of work: first `Buffer.size_lt_usize_size`, for the removal above; then the `USize` enumeration, `rangeLoop_eq_foldl`, `obs_foldl_eq_foldl`, `allRcoNative_eq_true` and the no-overflow `USize` facts, so that a kernel's law is stated against NumLean's loops and not local ones (group (b), point 2); then `Tensor.bucket?_eq_some_of_keysInRange` (group (b), point 4) and the scatter law of `ArrayType.scatterBlocks` (`scatter_obs_eq_foldl`, group (b), point 2); then the migration of the `Data/ArrayType` and `Data/Buffer` pairs one family at a time (the `copyGather` of group (b), point 3, is the first of them, since the sort depends on it), each `lcProof` becoming a hypothesis, with `check_trusted.py` and the dispatch checks moved next to `NumLean.CodegenCheck` so that "no site beyond the foreign code" is enforced and not stated. Without the first condition the inverted rule costs a second body and a size test in every operation, and rule 3 with its equation checked by tests, which is what the package had at `d28b635`, is then the cheaper rule and the weaker guarantee. The choice is the owner's and is not settled here: this paragraph weighs the evidence, and NumLean's rules are untouched, while the `AGENTS.md` of this package records the template that the package follows (the one-line public operation, the three rules added in Phase 6 on trusted code, the single `USize.size` comparison and the IR check of a new dispatch).
