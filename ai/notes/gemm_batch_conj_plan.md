# GEMM: batch group, conjugated operands, no zero fill; complex kernels (2026-11-12)

The GEMM gaps that Sympert U2 measured, and the complex half of the kernel layer. Source of the decisions:
`~/Documents/PersonalManager/projects/NumLeanGaps.md` § 1–2 (S1, S3, S5, S4) and Sympert's
`NUMLEAN_GAPS.md` (U2, merged as Sympert PR #2), which measures each workaround:

| gap | Sympert workaround cost |
|---|---|
| S1 batched GEMM, batch index in all layouts (= LeanAD G33) | one GEMM per k′: 1024 calls in D, 64 per output q in the contraction |
| S3 GEMM with a conjugated operand | separate `conj` pass, 0.11 of one GEMM, 1536 extra calls in D |
| S5 `matMul` zero fill before the GEMM (= NumLeanOpenCL O11) | 1.1 µs (nBand²), 46 µs (m·nBand) on the host; one launch each on OpenCL |
| S4 max-\|·\| over a complex tensor | 5 calls plus a host loop |

Base: master at or after `b38be9f` (kernel map, PR #22). Never `lake update`, never `lake clean`, never build
Mathlib (it is cached).

## Checked on master, 2026-11-12 (`b38be9f`)

(State before phase 1: `tensorGemm`/`tensorGemv` below have the old signature, see `### Phase 1 decisions` for the current one.)

- `TensorRingOps Ks K` (`NumLean/Interfaces/TensorAlgebra.lean:27`): `tensorGemm alpha beta A amap B bmap C cmap
  hcmap` with `amap : Layout (.prod is ks) h(an)`, `bmap : Layout (.prod ks js) h(bn)`,
  `cmap : Layout (.prod is js) h(cn)`, `cmap.Injective`; `tensorGemv` likewise over `(.prod rows cols)`.
  `LawfulTensorRingOps.toVector_tensorGemm` (line 171) states it against `Vector.tensorGemm`
  (`Data/Vector/TensorAlgebra/Core.lean`); `get_tensorGemm`, `get_tensorGemm_rowMajor` (lines 384–442).
- Implementations: generic `instTensorRingOpsOfArrayType` (`Data/ArrayType/TensorAlgebra.lean:280`), strided
  (`Data/ArrayType/StridedTensorAlgebra.lean`), native Complex64 (`c/complex64_tensor_ops.c`,
  `numlean_complex64_tensor_gemm` line 389, panel-packed; `Data/Scalars/Complex64/NativeTensorAlgebra.lean`).
  Rounding laws: `Interfaces/Rounding/TensorRingOps.lean`, `Interfaces/Rounding/ComplexTensorRingOps.lean`,
  `Data/ArrayType/TensorRounding.lean`, `ComplexTensorRounding.lean`, `Data/Tensor/Algebra/MatrixRounding.lean`.
- Callers in NumLean: `Data/Tensor/Algebra/VMul.lean` (`matMul` line 71, `matVecMul`), `Data/Tensor/View.lean`
  (`View.matMul` line 409), `ViewMatMul.lean`, `Equiv.lean`. Downstream callers of `tensorGemm`/`tensorGemv`:
  SciLeanFMM, NumLeanOpenCL (it also *implements* `TensorRingOps` for `CLBuffer`), SciLeanAMR.
- `Shape p := HTuple Nat p` (`Data/Tensor/Shape.lean:35`).
- Kernel layer (PR #22): `NumLean/Interfaces/Kernel/{Expr,Compile,CExpr,Register}.lean`, `KernelExpr K nvar nparam`
  (real only), `compile_kernel`; `TensorKernelOps` (`Interfaces/TensorKernel.lean:42`) inside `RealModelOps`.
  `ComplexModelOps R K Ks` (`Interfaces/ComplexModel.lean:21`) takes `[RealModelOps R Rs]` as a parameter and
  extends `RCOps R K`, `ArrayType Ks K`, `TensorRingOps Ks K`, …; `RCOps` has `make`, `re`, `im`, `cabs`,
  `cexp`, … (`Interfaces/Algebra/RCLike/Basic.lean:29`).

## Design rules (fixed)

1. **One method, replaced, not added.** `tensorGemm` gains a batch shape `bs` seen by **all three** layouts:
   `amap : Layout (.prod bs (.prod is ks))`, `bmap : Layout (.prod bs (.prod ks js))`,
   `cmap : Layout (.prod bs (.prod is js))`. A layout that ignores the batch axis (stride 0) marks a shared
   operand; `cmap` stays injective. Today's call is the rank-0 batch. No second method, no compatibility wrapper
   (disruptive phase; callers are updated in the same phase).
2. **Conjugation is a flag of the operand.** `conjA conjB : Bool` on `tensorGemm` (and `conjA` on `tensorGemv`):
   the spec reads `star a` for a conjugated operand. Transposition stays a layout matter. At real scalars
   (`star = id`) the flags change nothing, and the instance may ignore them; state that as a lemma.
3. **No zero fill: `beta : Option K`, and a method without `C`** (owner, 2026-11-12).
   - `beta : Option K` on `tensorGemm` and `tensorGemv` (same signature break as rules 1, 2). `some b` is today's
     `alpha • (A B) + b • C`; `none` means `C` is a destination only: not read, every selected entry overwritten
     with `alpha • (A B)`, so a dead buffer is reused without a fill. `Vector.tensorGemm`/`tensorGemv` match on
     it. Today `+ beta * Cij` in the vector spec (`Data/Vector/TensorAlgebra/Core.lean:163`) is the only thing
     that forces `0 * NaN = NaN`; no law needs it, and at `ℝ` both forms agree. No runtime `beta = 0` test
     (needs `DecidableEq K`, unclear at `-0`).
   - `tensorGemmNew`, `tensorGemvNew` for fresh outputs (`matMul`, `matVecMul`): no `C` argument, entries
     `alpha • (A B)`. A `C : Tensor` must be a real value, so an uninitialized buffer cannot be passed in; the
     fresh allocation happens inside each instance and never escapes. **No public `ArrayType.uninit`** or
     uninitialized tensor type; instances use their own private allocation (native C: `malloc`; generic: build
     the result in one pass, which it already does).
4. **Specs stay vector-level and exact in shape.** `Vector.tensorGemm` grows the batch and the flags; the
   rounding laws are restated per batch entry (the batch is independent; conjugation is exact), with the same
   error bound form as today. No new float identity.
5. **Complex kernels are two-sorted.** A complex map like `fun z => cabs z` goes from `K` to `R`, which
   `KernelExpr K` (one type) cannot express. The complex expression has two sorts, real and complex:
   real-sort constructors as `KernelExpr`; complex-sort `var`, `param`, `lit`, `add`, `sub`, `mul`, `div`, `neg`,
   `conj`; crossings `make : R → R → K`, `re`, `im`, `cabs` (`K → R`), each meaning the `RCOps` operation.
   No `cexp`/`clog`/trigonometry in this plan. The class `ComplexTensorKernelOps Ks K` assumes
   `[RCOps R K] [ArrayType Ks K]` and is extended by `ComplexModelOps`, as `TensorKernelOps` is by `RealModelOps`.
   Methods take `f` and the tree (host runs `f`, laws about `f` only), exactly as in `kernel_map_plan.md`.
6. **Kernels, not flat loops.** Generic code reaches GEMM through the class; no batch loop of single GEMMs in
   library code. Names follow the naming rules of `NumLean/Interfaces/README.md`; record the chosen user-facing
   names in the plan note.

## Phase 1: Batch group and conjugation flags in `tensorGemm` [done]
Workflow-step-build: changed

- [x] New `tensorGemm` signature (rules 1, 2, and `beta : Option K` of rule 3) in `TensorRingOps`, `Vector.tensorGemm` and its lemmas,
  `LawfulTensorRingOps.toVector_tensorGemm`, `get_tensorGemm`, `get_tensorGemm_rowMajor`; `conjA` on `tensorGemv`.
- [x] Instances: generic, strided, native Complex64 (the C kernel loops the batch outside the panel loop and applies
  `conj` while packing; one exported function, not one per flag combination unless measured faster).
- [x] Rounding laws (rule 4) for the batched, conjugated form.
- [x] Every NumLean caller passes the rank-0 batch, `false, false` and `some beta`; behaviour unchanged.
- [x] Tests (`Tests/GemmBatchConj.lean`, plus the ported old tests): batched against a loop of single GEMMs (bit-equal at `Float64` and `Complex64`, since each entry is the
  same fold); shared operand by a stride-0 layout; conjugated operands against `star` applied first; real scalars
  ignore the flags; `beta := none` overwrites a destination filled with NaN and gives the same result as `some 0` on a zero destination.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings, tests above pass, axiom check standard only.
**Met** (gate passed): the build is clean, every test passes (run in the Lean server with the native library loaded), axioms standard.

### Phase 1 decisions

Done; the code is the reference, these are the settled names and conventions.

- Argument order (`Vector.tensorGemm`, and the same in `TensorRingOps.tensorGemm`, `ArrayType.tensorGemm`):
  `tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap`, with `beta : Option K`;
  `tensorGemv conjA alpha beta A amap x xmap y ymap hymap`. `[Star K]` joins the scalar
  classes of both.
- The batch is the first factor of every layout source: `amap : Layout (.prod bs (.prod is ks))`,
  `bmap : Layout (.prod bs (.prod ks js))`, `cmap : Layout (.prod bs (.prod is js))`. The index of an
  entry is `b.prod (i.prod j)`. The rank-0 batch (`bs = h()`, the unit shape) is what an unbatched caller passes.
- Entry of `Vector.tensorGemm`: `s := alpha * fold over k of starIf conjA a * starIf conjB b`, then
  `match beta with | some β => s + β * Cij | none => s`. `getElem_tensorGemm` (sum form) and
  `getElem_tensorGemm_eq_foldl` (left fold from `zero`, at `cmap (b.prod (i.prod j))`) state this; `none` leaves `C` unread.
  `get_tensorGemm`/`atLayout_tensorGemm` take the entry `b i j`; `get_tensorGemm_rowMajor` takes `b : FinHTuple bs`.
- Helpers (all exist):
  - `starIf (c : Bool) : K → K` (`NumLean/Mathlib/Algebra/Star/StarIf.lean`, simp lemmas `starIf_false`, `starIf_true`;
    imported in `NumLean.lean`).
  - `FinHTupleMap.unitBatch` (a layout over `.prod is ks` becomes one over `.prod .unit (.prod is ks)`; lemmas
    `eval_unitBatch`, `injective_unitBatch`, `rangeNat_unitBatch`, `rangeNatInv_unitBatch`). Callers write
    `(layout).unitBatch` and get injectivity by `grind`.
  - `Tensor.walk3` (with `walk3Rec`, `walk3Then`) in `Data/Tensor/LayoutWalk.lean`: three-layout profile-specialized walk.
  - Strided generic loops: `gemmBatchStrided`, `gemmRowsStrided`, `gemmRun`/`gemmWithBeta`, `gemvRun`/`gemvWithBeta`.
    `conjA`/`conjB` and `beta` are dispatched once per call (operand map `fun a => a` or `star`; store
    `uset y i (s + β * uget y i)` or `uset y i s`, since phase 2), never per element.
  - Native Complex64: one exported function each, `numlean_complex64_tensor_gemm(conjA, conjB, hasBeta, alpha, beta, desc, A, B, C)`
    and `..._gemv(conjA, hasBeta, …)`; the descriptor lists the batch shape first and each layout's offset and strides
    `batch, rows, cols` (documented at the entry point). The batch loop is outermost, conjA/conjB are applied while
    packing/reading through macro-instantiated loops (no per-element branch), `none` uses `ax_store` (no read of `C`).
    Bit-equal to the generic loops in all scratch cases. `-ffp-contract=off` stays.
- Flags lemma (rule 2), at three levels, with `hstar : ∀ x : K, star x = x` as first explicit argument (no `TrivialStar` class):
  `Vector.tensorGemv_conj_eq`/`tensorGemm_conj_eq` (`Lemmas.lean`), `TensorRingOps.tensorGemv_conj_eq`/`tensorGemm_conj_eq`
  (under `LawfulTensorRingOps`; `TensorAlgebra.lean`), `ArrayType.tensorGemv_conj_eq`/`tensorGemm_conj_eq`
  (`TensorRounding.lean`, via `LawfulRoundingROps.star_eq`). An instance that ignores the flags at a real scalar discharges
  its `toVector_*` law with the `Vector` lemma.
- Rounding laws (rule 4): `LawfulRoundingTensorRingOps.tensorGemv_error_le`/`tensorGemm_error_le` and the complex
  `ComplexTensorRingOps` fields take the flags, `beta : Option`, and for gemm the entry `b i j`. The exact value has no `star`
  (real) or `starIf` on the operands (complex, same norms); `β := (beta.map toReal).getD 0`; the bound form is today's.
  New toolkit lemmas: `Rounding.scaled_foldl_mul_error_le`, `norm_scaled_foldl_mul_error_le` (the `none` case),
  `isFinite_im_of_starIf_mul`, `isFinite_im_of_isFinite_dotLoop_starIf`, `LawfulRoundingRCOps.toComplex_starIf`.
- Callers: `matMul`, `View.matMulAdd` and `MatrixRounding` pass `false false (1 : R) (some 0 | some 1)` with `unitBatch` layouts;
  `matVecMul`/`vecMatMul` pass `false (1 : R) (some 0)`. Public statements of the products did not change. `matMul` still
  allocated `replicate 0` as the destination (removed in phase 2).
- Tests: `Tests/GemmBatchConj.lean` (`NumLean.Tests.GemmBatchConj.run`, called from `main`); test-local layout builders
  `slice`, `rmOp`, `trOp`, `sharedOp` (shared = batch stride 0) there. Note for tests of `beta := none`: entries of `y`/`C`
  outside the selected layout are not written, so the destination must be dense for a no-NaN check.
- Leftovers for later phases: the generic Complex64 path still boxes its accumulator (the native instance is the fast path);
  downstream repositories (NumLeanOpenCL, SciLeanFMM, SciLeanAMR) still use the old signature, see phase 5.

## Phase 2: GEMM and GEMV without the zero fill [done]

- [x] `tensorGemmNew`, `tensorGemvNew` (rule 3) in `TensorRingOps` with their laws; instances (generic, strided,
  native Complex64), each allocating privately.
- [x] `matMul`, `matVecMul`, `View.matMul` and the other callers that allocate a zero output use them.
- [x] IR or allocation check: `matMul` at `Float64` performs no fill pass (one allocation, no write before the GEMM).

**Exit criterion:** builds with no new warnings; `matMul`/`matVecMul` results bit-equal to master on the tests;
the check above passes.
**Met** (gate passed): the build is clean, axioms standard, the IR check is a `run_meta` (passes with the build). Caveats: the
bit-equality references re-run master's formulas in the current tree, not master's own build; the gate reviewer could not
run the `tests` executable, the runtime result rests on the step reports (`tests done!`).

### Phase 2 decisions

- Signatures (`TensorRingOps`, `ArrayType`, and the `Vector` specs, same argument order):
  `tensorGemvNew conjA alpha A amap x xmap : Tensor K (Fin rows.numel)` and
  `tensorGemmNew conjA conjB alpha A amap B bmap : Tensor K (Fin (bs.prod (is.prod js)).numel)`, with
  `amap : Layout (.prod rows cols) h(an)`, `xmap : Layout cols h(xn)`, and for gemm the batch layouts of
  `tensorGemm`. The output is the dense row-major tensor of the product: entry `b i j` sits at
  `toFin (b.prod (i.prod j))` (`get_tensorGemmNew`, `get_tensorGemvNew`, both `@[simp]`).
- No output layout, no destination: with an output layout the generic instance could not tell a dense output (push
  in walk order) from a strided one (it would have to fill first), and a transposed output is a layout matter of the
  operands, `Cᵀ = Bᵀ Aᵀ`: the caller swaps and transposes `A` and `B` and reads the result row-major. The output is
  allocated inside the instance and never escapes before it is complete.
- Callers have operands whose output size is stated differently (`m * n` against `(h(m, n)).numel`): they cast the size
  with a zero-cost `Tensor.reindex` or a `{ data, size_data }` rebuild, not with a copy.
- The specs are the `none` product on a placeholder destination at `rowMajorMap` (`Vector.tensorGemvNew` is
  `Vector.tensorGemv … none … (Vector.replicate _ 0) (rowMajorMap rows)`); `Vector.tensorGemvNew_eq_tensorGemv`,
  `tensorGemmNew_eq_tensorGemm` state that the placeholder is irrelevant, at the three levels (`Vector`, `ArrayType`,
  `TensorRingOps` under `LawfulTensorRingOps`), as do the entry lemmas and `tensorGemvNew_conj_eq`/`tensorGemmNew_conj_eq`.
- Law placement: the exact laws are the `LawfulTensorRingOps` fields `toVector_tensorGemvNew`/`toVector_tensorGemmNew`
  (against `Vector.tensorGemvNew`/`tensorGemmNew`). The rounding laws are fields `tensorGemvNew_error_le`/
  `tensorGemmNew_error_le` in both rounding classes (`LawfulRoundingTensorRingOps`, `ComplexTensorRingOps`), in today's
  bound form with `β = 0`, no destination.
- The generic instance (`ArrayType.tensorGemvNewImpl`/`tensorGemmNewImpl`) allocates once with
  `ArrayType.emptyWithCapacity` of the output numel and pushes each entry in walk order (`gemvRun`/`gemmRun` with
  `store := fun y _ s => ArrayType.push y s` at the row-major output layout): the `k`-th push is entry `k`. The loops
  are the loops of `tensorGemm`; the `store` argument replaced the `update` argument of phase 1 (`gemvRowsStrided`,
  `gemmColsStrided`, `gemmRowsStrided`, `gemmBatchStrided`), so a `some β` store is `uset y i (s + β * uget y i)` and a
  `none` store `uset y i s`. At a compile-time constant shape the compiler lifts `emptyWithCapacity` into a shared
  closed constant (the first push copies it), as it does in `layoutGatherImpl`; a runtime shape is not affected.
- The native Complex64 instance (`Complex64.tensorGemvNew`/`tensorGemmNew`, `@[implemented_by …Native]`, logical body
  `ArrayType.*New`; `NativeTensorAlgebra.lean`) runs the existing kernel on a private `Bytes.allocUninit (n * 16)` with
  `hasBeta = false` and the output layout `rowMajorMap` (via `Layout.pushTo`), wrapped by `tensorOfData`; no C change.
  Trust: the kernel stores every output entry (also at inner dimension 0) and reads none; the row-major layout covers all `n`
  entries; the fresh array is exclusive. `instTensorRingOpsOfArrayType`, `instLawfulTensorRingOpsArray` and
  `instTensorRingOpsBufferComplex64` fill the new fields.
- Rounding proofs: `ArrayType.lawfulRoundingTensorRingOps`/`lawfulRoundingComplexTensorRingOps` prove the `New` laws
  directly from the fold entry lemmas `ArrayType.get_tensorGemvNew_eq_foldl`/`get_tensorGemmNew_eq_foldl` (read at `toFin`),
  not through `tensorGemmNew_eq_tensorGemm`. The `Vector` lemmas `*New_eq_tensorGemv/Gemm` need only `[Add K] [Mul K] [Zero K]
  [Star K]` (ArrayType scalars are `RingOps`). `TensorRingOps.val_toFin_finHTuple` is now public;
  `FinHTupleMap.mem_rangeNat_rowMajorMap` is new.
- Callers: `matMul`/`matVecMul`/`vecMatMul` (`VMul.lean`) call `tensorGemmNew false false (1 : R)` (`unitBatch` row-major
  operands) and `tensorGemvNew false (1 : R)` (`vecMatMul` keeps its column-major `amap`); `View.matMul`/`matVecMul`/
  `vecMatMul` call the class methods directly on the layouts of the `InjectiveView.*Add` forms (untouched). No `replicate` is
  left in any product, and no other NumLean caller allocates a zero output. The size is cast with `Tensor.reindex`
  (`Nat.mul_one`/`Nat.one_mul`, `card_eq_numel`). `Equiv.lean`, `MatrixRounding.lean`, `ViewMatMul.lean` are re-proved through
  `get_tensorGemvNew`/`get_tensorGemmNew` with their public statements unchanged (the `γ(N+2)` of the general law stays).
- Downstream: the two new class fields (and the changed laws) are an intended API break for instances outside NumLean
  (NumLeanOpenCL); see phase 5.
- Tests: `Tests/GemmBatchConj.lean` (fresh-output checks at generic `Float64`/`Complex64`, class level at `Buffer Float` and
  native `Buffer Complex64`, bit-equal to the `none` call on a NaN destination and to the `Vector` reference, all flags and
  layouts, empty cases; sizes with `nj ≥ 4`, `nj % 4 ≠ 0`); `Tests/MatMulNoFill.lean` also compares the six products
  bit for bit with master's formulas at `Float64`, `Float32`, `Complex64` over 12 sizes (inner dimension 0, empty outputs);
  `Tests/TensorRounding.lean` has the four rounding examples.
- IR check: `Tests/MatMulNoFill.lean`, a `run_meta` with `NumLean.CodegenCheck` on `matMulF64` (`A *ᵥ B` at `Float64`, sizes
  as arguments so that `emptyWithCapacity` is not hoisted into a shared closed constant) and the control
  `masterMatMulF64` (the master formula: `tensorGemm … (some 0)` on `Tensor.replicate 0`). Both are defined before
  `sizeCase`/`suite`, so the compiler's specializations are created under their names (the family of a declaration is
  found by name; a specialization already made for an earlier `*ᵥ` in the module is reused under that name instead), and
  the control is not named `matMulF64…` for the same reason (the family of `matMulF64` is the names containing it). It
  asserts: (1) the family of `matMulF64` has `gemmBatchStrided`/`gemmRowsStrided`/`gemmColsStrided`/`mulAddStrided` with
  `Float.mul`/`Float.add`; (2) it has none of `replicate`, `ofUFn`, `allocUninit`, `unshareUninit` (the control's fill);
  (3) exactly one `ByteArray.emptyWithCapacity` and no other array allocation (`mkEmpty`, `Array.emptyWithCapacity`);
  the loops (specializations of the four loop names) pass `assertHotPath` with only the `Nat.shiftRight`/`Nat.mul`/`Bytes`
  push operations allowed, and the family has no `pap`/`app`; (4) the control's family contains `Tensor.replicate`,
  `Buffer.ofUFn.loop` and `Bytes.allocUninit` and no `emptyWithCapacity`, so the needles of (2) are not stale. Pointing
  the assertion of (2) at the control makes the build fail on `replicate`.
- Expected bit-equality with master: the old `matMul` filled `0` and ran `some 0`, i.e. `s + 0 * c` with `c = +0`. A
  fold from `+0` is never `-0`, so `s + 0 * 0 = s`, and the new product (`none`) returns the same bits.

## Phase 3: User API: batched and conjugated products [done]

- [x] User-facing operations on `Tensor` (and `View` where `matMul` exists): batched matrix product over a leading
  batch axis, with one operand shared; conjugate-transpose products (`Aᴴ B`, `A Bᴴ`). Check `VMul.lean`,
  `View.lean`, `ViewMatMul.lean` for existing names and extend them before adding new ones. `@[simp]` entry
  lemmas in `x[b, i, j]` form.
- [x] Tests (`Tests/BatchConjMatMul.lean`): exact `simp` examples, and bit-for-bit run-time checks at `Float` and
  `Complex64` over batch 0/1/3, inner dimension 0, strided and transposed views.
- [x] Benchmark (`Benchmarks/`, gated by `scripts/c_baseline.sh`, idle machine): Sympert's shapes (nBand = 50,
  nG = 2000, batch 64, `Complex64` and `Float64`). Budgets: batched GEMM ≤ 1.0× a loop of single GEMMs over the
  same data (should be faster at small sizes); conjugated GEMM ≤ 1.05× plain GEMM (vs ≈ 1.11× for conj pass +
  GEMM today); `matMul` ≤ master. Numbers recorded in this note, flagged if ungated.

**Exit criterion:** builds, tests, budgets met or the miss explained and accepted by the owner. **Met**: the six
misses of the gated run 4 are accepted by the owner (see `### Phase 3 results`).

### Phase 3 decisions

Names (rule 6), all in `NumLean/Data/Tensor/Algebra/VMul.lean` unless noted:

- `Tensor.batchMatMul`: `A : S × I × J`, `B : S × J × L`, slice `s` of the result is `A[s] *ᵥ B[s]`; one
  `tensorGemmNew` call with batch shape `h(nS)`. Entry lemma `getElem_batchMatMul`
  (`BatchConjMatMul.lean`).
- `Tensor.batchMatMulSharedLeft`: `A : I × J` shared, `B : S × J × L`.
- `Tensor.batchMatMulSharedRight`: `A : S × I × J`, `B : J × L` shared.
- `Tensor.conjTransposeMatMul`: `Aᴴ B`, with `A : J × I`.
- `Tensor.matMulConjTranspose`: `A Bᴴ`, with `B : L × J`.
- `View.batchMatMul`, `View.conjTransposeMatMul`, `View.matMulConjTranspose`.

Reasons:

- Named functions, not `*ᵥ` instances: `Tensor R (S × I × J)` is also the matrix `Tensor R (S × (I × J))`,
  whose `*ᵥ` already has a meaning (`Interfaces/Algebra/MatrixOps.lean`).
- No lazy `ᴴ` wrapper type: tensors have no transpose. Conjugation is the `conjA`/`conjB` flag of
  `tensorGemmNew`, and transposition is a layout.
- A shared operand is a layout with batch stride 0. On `View`, a shared operand is a view whose layout
  ignores the batch coordinate, so there is a single `View.batchMatMul`.
- The entry lemmas are exact (`LawfulTensorRingOps`), like `getElem_matMul`.

Settled details:

- Each operation is one `tensorGemmNew` call (no loop, replication, conjugation pass or copy). The conjugate
  products set the flag on the transposed operand (`true false`, `false true`) and read it through
  `Layout.colMajor` (`Tensor`) or the swapped view layout (`View`), with `.unitBatch` layouts. The shared
  operands use `…comp (FinHTupleMap.sndMap h(nS) _)`; the lemma `FinHTupleMap.eval_comp_sndMap` is in
  `FinHTupleMap.lean`.
- Entry lemmas: `getElem_batchMatMul`, `getElem_batchMatMulSharedLeft`, `getElem_batchMatMulSharedRight`,
  `getElem_conjTransposeMatMul`, `getElem_matMulConjTranspose` (all `@[simp]`, in `BatchConjMatMul.lean`),
  `matrixEquiv_conjTransposeMatMul`, `matrixEquiv_matMulConjTranspose`; on views (`ViewMatMul.lean`)
  `getElem_*_toView` and `*_toView` for all three products. Private helpers `getElem_gemmOut_fin` and
  `getElem_gemmOutUnit_fin` give an entry of any cast GEMM output, generic in layouts and flags.
- Write `star (A[j, i])` with parentheses: `star A[j, i]` does not parse (the argument is read as the core
  single-index `A[j]`). Write sums as `∑ j : Fin 4` / `∑ j : J` so the index type is determined.
- `BatchConjMatMul.lean` has `{I J L S : Type*}` (not `Type`) so that the lemmas apply to view index types.
- Index goals over shared or unit-batch layouts need `simp only [FinHTuple.prod, FinHTupleMap.eval_comp_sndMap]`
  (resp. `FinHTupleMap.eval_unitBatch`) before the main `simp`.
- Tests compare bit for bit (same left fold over `j` from `0`, `star` exact); the benchmark's harness is
  copied from `KernelMapBenchmark`, shapes passed as run-time arguments.

### Phase 3 results

`scripts/c_baseline.sh --bench gemm_batch_conj` (`Benchmarks/GemmBatchConjBenchmark.lean`, budget
`Benchmarks/CBaseline/gemm_batch_conj.budget`) at Sympert's shapes (nBand = 50, nG = 2000, batch 64).
Ratio is new/ref (median over the rounds of the per-round ratio); times are ms per call (median over
the rounds of the per-round minimum). `perf/kernels/gemm_batch_conj.jsonl` has four lines, runs 1 to
3 for commit `d3842f1` and run 4 for commit `887c153` (no code differs between the two: `887c153`
only adds this note; the benchmark executable was up to date, `lake build gemmBatchConjBenchmark`
had nothing to rebuild):

| run | cpu | `gated` | `rounds_gated` | max load | note |
|-----|-----|---------|----------------|----------|------|
| 1   | 11  | false (**UNGATED**) | 4 of 8  | 2.23 | sibling thread cpu10 5–12% busy in 4 rounds; **superseded by run 4** |
| 2   | 11  | false (**UNGATED**) | 3 of 8  | 4.89 | other jobs on the machine; **superseded by run 4** |
| 3   | 1   | true                | 8 of 8  | 3.82 | the idle core pair 0/1, `GATE_TRIES=12`; **superseded by run 4** |
| 4   | 1   | **true**            | 16 of 16 | 5.35 | the idle core pair 0/1 (checked: cpu0 and cpu1 at 0 to 2 % in every gate; cpu 11 was not used, its sibling is shared with other jobs), `GATE_TRIES=40`, 16 rounds; the load was 5.35 at the first gate and 1.3 to 2.2 in the later rounds (all below `GATE_LOAD` 6). **The run the budgets are judged on.** |

No code was changed for run 4 (no wrapper, strided loop, C kernel or class method).

**Run 4** (gated, 16 of 16 rounds, cpu 1), with the ratios of the control run on the same core
immediately after it (`--lines new` against `--lines new`, same 16 gated rounds, `gated` true, max
load 5.82, written to a file outside `perf/kernels/`):

| kernel | n | new ms | ref ms | ratio | budget | ok | control ratio (identical code) |
|--------|---|--------|--------|-------|--------|----|-------------------------------|
| `bmm_small_f64` | 1 | 2.929 | 2.742 | 1.009 | 1.0 | **no** | 1.012 |
| `bmm_large_f64` | 1 | 217.322 | 196.408 | 1.124 | 1.0 | **no** | 0.992 |
| `conj_tn_f64` | 1 | 3.731 | 3.702 | 1.006 | 1.05 | yes | 0.974 |
| `conj_nt_f64` | 1 | 1.869 | 1.917 | 0.987 | 1.05 | yes | 0.976 |
| `matmul_f64` | 1 | 2.976 | 2.947 | 1.012 | 1.0 | **no** | 0.972 |
| `matmul_thin_f64` | 1 | 1.877 | 1.972 | 0.966 | 1.0 | yes | 0.995 |
| `bmm_small_c64` | 1 | 5.368 | 5.715 | 0.953 | 1.0 | yes | 0.997 |
| `bmm_large_c64` | 1 | 217.451 | 213.819 | 1.015 | 1.0 | **no** | 1.003 |
| `conj_tn_c64` | 1 | 3.650 | 3.432 | 1.067 | 1.05 | **no** | 0.998 |
| `conj_nt_c64` | 1 | 3.361 | 3.360 | 1.002 | 1.05 | yes | 0.972 |
| `matmul_c64` | 1 | 3.303 | 3.213 | 1.022 | 1.0 | **no** | 1.005 |
| `matmul_thin_c64` | 1 | 3.332 | 4.064 | 0.827 | 1.0 | yes | 1.006 |

Six of twelve lines are over their budget in this run (the script's exit code is 1, `ok` is false in
the record). The guards of the two modes are equal for all 12 kernels (checked in the smoke run of
s7).

**The harness noise (run 4's control).** The control, identical code on both sides, gave ratios from
0.972 to 1.012 over the twelve kernels (`bmm_small_f64` 1.012, `conj_nt_c64` 0.972, `matmul_f64`
0.972, `bmm_large_f64` 0.992): on this idle core, noise on a single ratio is about ±3 %. A ratio
that is within about 3 % of the budget cannot be told from a tie with this harness. This is much
tighter than the ±5 to ±10 % of the control of run 3 (below), which ran while other jobs used the
machine.

**Verdicts** (on run 4; the ratios of runs 1 to 3 are in the superseded table below).

* *Batched ≤ 1.0× a loop of single GEMMs.* Over the budget in three of the four lines, but only one is
  beyond the noise of the control. `bmm_small_f64` 1.009 (control 1.012) and `bmm_large_c64` 1.015
  (control 1.003) are ties within the noise; `bmm_small_c64` is 0.953, faster than the loop, as the
  plan expected. **`bmm_large_f64` is 1.124, 12 % over, against a control of 0.992**, so this one is
  not noise of this run. It is not stable between runs either: 0.958 in the gated run 3 (new 222.4
  ms, ref 250.4 ms), 1.009 and 1.233 in the ungated runs 1 and 2; the ref side took 196 ms in
  run 4 and 250 ms in run 3 on the same core, the new side 217 ms and 222 ms, so the two gated
  runs differ in how fast the ref ran, not the new side. The new side allocates its output in each
  call and the ref reuses a destination allocated outside the timed region (first-touch of 64 · nI ·
  nL entries per call), which is a plausible contribution at the large size, but this was not tested
  here.
* *Conjugated ≤ 1.05× plain GEMM (against ≈ 1.11× for a conj pass + GEMM before).* The ref here is
  the plain GEMM on a copy with `star` applied outside the timed region, so the ratio is that of the
  conjugation flag alone. Within budget: `conj_tn_f64` 1.006, `conj_nt_f64` 0.987, `conj_nt_c64`
  1.002. **Over: `conj_tn_c64` 1.067** (control 0.998, so not noise); it is also 1.065 in the gated
  run 3 and 1.030 and 1.024 in the ungated runs. The conjugation flag at `Complex64` in the `Aᴴ B`
  form costs about 6 to 7 % in the gated runs and at most a few percent in all the others; the
  ≈ 1.11× of the old conj pass + GEMM was not re-measured here, only quoted from the plan, and the
  flag is below it in every gated run. The note has no codegen explanation for the extra cost of the
  `conj_tn_c64` line beyond the flag itself: the IR check of s8 (below) only shows that no wrapper
  adds work.
* *`matMul` ≤ master.* `matmul_f64` 1.012 (control 0.972) and `matmul_c64` 1.022 (control 1.005)
  are over the budget by 1 to 2 %, inside the ±3 % noise of the control: ties. `matmul_thin_f64`
  0.966 and `matmul_thin_c64` 0.827 are within budget. Run 3 had `matmul_f64` 1.127 and
  `matmul_thin_f64` 1.103; neither repeats on the idle run 4 (1.012 and 0.966), so those two were
  most likely noise of the shared machine. The explanation for the owner, from the generated C of the
  benchmark (`lean -c`), unchanged: at `Float` all three
  GEMM families (`tensorGemm … (some 0)` of the master formula and of the loop of single GEMMs, and
  `tensorGemmNew` of the new products) call one and the same specialized `mulAddStrided`, the dot
  loop over `k`, so the inner loop is literally the same code; they differ only in how the entry of
  the output is written: the master loop reads the destination (`beta * c`, `beta = 0`) and writes it
  after a zero-fill pass of the destination, the `tensorGemmNew` loop only writes. The new path does
  less work per output entry, and nothing in the wrappers (`Tensor.matMul`, `batchMatMul`,
  `conjTransposeMatMul`, `matMulConjTranspose`) is unspecialized: each is a specialized copy in the
  benchmark, with no closure call or boxing in the loops. No wrapper was changed.

**Over budget.** Strictly, six of the twelve budget lines are over in the gated idle run 4:
`bmm_small_f64` 1.009, `bmm_large_f64` 1.124, `matmul_f64` 1.012, `bmm_large_c64` 1.015,
`conj_tn_c64` 1.067 and `matmul_c64` 1.022. Their control ratios are 1.012, 0.992, 0.972, 1.003,
0.998 and 1.005. Four of them (`bmm_small_f64`, `matmul_f64`, `bmm_large_c64`, `matmul_c64`) are
within about 2 % of the budget, inside the ±3 % noise of the control; for them the codegen
explanation above applies (same inner loop, the new side writes each output entry without a
read or a zero fill), and the measurement shows no difference. Two are beyond the control:
`bmm_large_f64` (1.124, unstable: 0.958 in run 3) and `conj_tn_c64` (1.067, repeatable in the gated
runs: 1.065 and 1.067, 0.015 and 0.017 above its budget of 1.05). A change to a strided loop, the C kernel or a class method is not proposed, because the IR shows no
extra work on the new side.

**Phase 3 met (owner's decision, 2026-11-12 17:20):** the owner accepts all six budget misses of the
gated run 4 listed above; no further benchmark runs and no kernel changes for them.
Later phases do not re-run this benchmark for these lines.

#### Runs 1 to 3 (superseded by run 4)

Kept for the record. Run 3 was gated, runs 1 and 2 were ungated.

Run 3 (gated) and the ratios of the ungated runs 1 and 2:

| kernel | n | new ms | ref ms | ratio (run 3) | budget | ok | ratio run 1 (ungated) | ratio run 2 (ungated) |
|--------|---|--------|--------|---------------|--------|----|-----------------------|-----------------------|
| `bmm_small_f64` | 1 | 3.350 | 4.007 | 0.945 | 1.0 | yes | 0.904 | 1.691 |
| `bmm_large_f64` | 1 | 222.366 | 250.361 | 0.958 | 1.0 | yes | 1.009 | 1.233 |
| `conj_tn_f64` | 1 | 4.476 | 4.741 | 0.953 | 1.05 | yes | 1.019 | 0.998 |
| `conj_nt_f64` | 1 | 2.357 | 2.346 | 1.024 | 1.05 | yes | 1.040 | 1.167 |
| `matmul_f64` | 1 | 3.938 | 3.510 | 1.127 | 1.0 | **no** | 1.064 | 1.051 |
| `matmul_thin_f64` | 1 | 2.366 | 2.187 | 1.103 | 1.0 | **no** | 0.956 | 1.198 |
| `bmm_small_c64` | 1 | 6.657 | 6.170 | 0.953 | 1.0 | yes | 0.985 | 0.987 |
| `bmm_large_c64` | 1 | 271.251 | 271.325 | 1.001 | 1.0 | **no** | 1.082 | 0.837 |
| `conj_tn_c64` | 1 | 4.359 | 3.629 | 1.065 | 1.05 | **no** | 1.030 | 1.024 |
| `conj_nt_c64` | 1 | 3.970 | 4.056 | 0.936 | 1.05 | yes | 1.095 | 1.051 |
| `matmul_c64` | 1 | 3.891 | 4.165 | 0.969 | 1.0 | yes | 1.041 | 1.041 |
| `matmul_thin_c64` | 1 | 3.850 | 4.540 | 0.824 | 1.0 | yes | 0.969 | 1.082 |

**The harness noise of run 3.** A control run of the same executable against itself (`--lines new` on both
sides, same core 1, 8 of 8 rounds gated; not recorded in `perf/kernels/`) gave ratios of
0.88 to 1.085 for kernels whose two sides are identical: `bmm_small_f64` 1.085, `matmul_f64` 1.053,
`bmm_large_f64` 1.025, `matmul_thin_c64` 0.881, the other eight within 0.98 to 1.012. A single
ratio within about ±5 % (±10 % for the small f64 kernels) is therefore not a difference between the
two sides on this shared machine, which also runs other workflows.

## Phase 4: Complex kernels (S4) [done]

- [x] The two-sorted complex kernel expression (rule 5), its `eval`, the C-expression printer for complex sorts
  (as `CExpr.lean` does for real), and `compile_kernel` rules for the complex constructors and crossings
  (structural only; captured scalars of either sort become parameters).
- [x] `ComplexTensorKernelOps Ks K` with complex→complex map and zip, and map-reduce with a **real** result (max, sum);
  `Lawful*` counterpart; generic host instance; `ComplexModelOps` extends it; instances at `Complex64`, `Complex32`,
  `ℂ` through the generic one.
- [x] User API as for real (`Tensor.map`, `zipWith`, `mapMax`, `mapSum`, overloaded or named per the existing
  naming); `x.mapMax (fun z => RCOps.cabs z)` is the max-|·| of S4, with its law in `x[i]` form.
- [x] Tests at `Complex64`: max-|·| and Frobenius-norm-squared (`mapSum (fun z => re z * re z + im z * im z)`)
  against `Tensor.ofFn`/`Fin.foldl` references (bit-equal).

### Phase 4 decisions

- **Expression types** (`NumLean/Interfaces/Kernel/ComplexExpr.lean`, one `mutual` block):
  `ComplexKernelExpr (R K : Type) (nvar nrparam ncparam : Nat)` and
  `RealKernelExpr (R K : Type) (nvar nrparam ncparam : Nat)`. `nvar` complex inputs, `nrparam` real
  parameters, `ncparam` complex parameters. `deriving Repr`; no `BEq`/`Hashable` (as `KernelExpr`).
- **`ComplexKernelExpr` constructors:** `var (i : Fin nvar)`, `param (i : Fin ncparam)`, `lit (c : K)`,
  `add`, `sub`, `mul`, `div`, `neg`, `conj`, and the crossing `make (a b : RealKernelExpr …)`.
- **`RealKernelExpr` constructors:** `param (i : Fin nrparam)`, `lit (c : R)`, `add sub mul div neg abs sqrt
  exp log sin cos min max`, and the crossings `re`, `im`, `cabs` (one `ComplexKernelExpr` subtree each).
  **There is no real `var`**: every input is complex and its real part is `re (var i)`.
- **Evaluation:** `ComplexKernelExpr.eval k vars rparams cparams : K` and `RealKernelExpr.eval … : R`
  (`[ROps R] [RCOps R K]`), a mutual structural pair with `rfl` simp lemmas `eval_<constructor>` in each
  namespace; `conj ↦ star`, `make ↦ RCOps.make`, `re/im/cabs ↦ RCOps.re/im/cabs`.
- **Predicates** (plain `def`s): `IsComplexKernel`, `IsComplexKernel₁` (`f : K → K`), `IsComplexKernel₂`
  (`f : K → K → K`), `IsRealKernel` (`f : (Fin nvar → K) → R`), `IsRealKernel₁` (`f : K → R`), with
  `isComplexKernel₁_iff`, `isComplexKernel₂_iff`, `isRealKernel₁_iff` in the `![v]` form, and
  `IsComplexKernel.eval_eq`, `IsRealKernel.eval_eq`. Parameters are passed as `(rparams) (cparams)`.
- **Crossing simp lemmas** are stated with the constructor spelled out
  (`(RealKernelExpr.re a).eval … = RCOps.re (a.eval …)`), because `a.re` does not resolve on a
  `ComplexKernelExpr`.
- **C printer** (`Kernel/ComplexCExpr.lean`): `ComplexKernelExpr.toCExpr`/`RealKernelExpr.toCExpr k names`, fully
  parenthesised, C99 `<complex.h>` spelling (reference only; OpenCL C prints its own). Names: input `v{i}`, real
  parameter `p{i}`, complex parameter `q{i}`. `ComplexKernelCNames R K` has `real : KernelCNames R`, `lit`, `make`,
  `re`, `im`, `cabs`, `conj`. Tables: `ComplexKernelCNames.cComplex64` (`Complex64/Kernel.lean`: `CMPLX`, `creal`,
  `cimag`, `cabs`, `conj`) and `cComplex32` (`Complex32/Kernel.lean`: `CMPLXF`, `crealf`, `cimagf`, `cabsf`,
  `conjf`); literals `CMPLX(<hex re>, <hex im>)`.
- **`compile_kernel` rules** (`Kernel/ComplexCompile.lean`, in the existing `compile_kernel` ruleset, meta-imported
  by the `Kernel.lean` bundle): theorem rules `ComplexKernelExpr.compile_<constructor>` (`var add sub mul div neg
  conj make`) and `RealKernelExpr.compile_<constructor>` (`add` … `max`, `re im cabs`); rule procedures
  `ComplexKernelExpr.compileLit`/`RealKernelExpr.compileLit` (priority `high`, `KernelExpr.isKernelLiteral`, the
  literal's sort is the goal's) and `…compileUnsupported` (priority `0`, error `compile_kernel: unsupported complex
  term` / `unsupported real term`). The goals are `IsComplexKernel₁/₂`, `IsRealKernel₁` with the parameter vectors
  given; a given tree must be written out (a named tree `def` is not unfolded at reducible transparency). The
  projection `Complex64.re` is not accepted for `RCOps.re`.
- **Captured scalars (parameters) of complex kernels** (`Kernel/ComplexCompile.lean`): a collection rule per sort,
  `ComplexKernelExpr.compileCollectParams`/`RealKernelExpr.compileCollectParams` (priority `high + 2`, never closes
  the goal). On the root goal, while `rparams` or `cparams` is a metavariable, it sets them as follows. The walk goes
  left to right through arguments of type `R` or `K` only (not under binders, not into type or instance arguments).
  Every maximal subterm without the inputs that is not a literal goes to the vector of its type: `R` → `rparams`,
  `K` → `cparams`. Each vector is deduplicated syntactically, in order of first occurrence, and `nrparam`/`ncparam`
  get the counts. A closed compound is one parameter of its own type: `RCOps.cabs c` is one real parameter (and `c` is
  not collected), and `RCOps.make s t` is one complex parameter. A count fixed to another number fails with
  `compile_kernel: the term captures n real|complex scalars … but the number of real|complex parameters is m`. The
  walk is the real one generalized to a list of types (`KernelExpr.collectParamsOfTypes`; `collectParams` is its
  one-type case), and the vector assignment is shared (`KernelExpr.assignParamVector`). A parameter rule per sort,
  `…compileParam` (priority `default + 1`), turns a closed non-literal term found in its sort's vector into
  `param i`, proved by `Eq.refl`. See the next item for binders.
- **Binders** (`evalCompileKernel`, `Kernel/Compile.lean`): `compileKernelGoalArgs?` returns a
  `CompileKernelGoalArgs` (number of arguments, tree position, and per parameter vector the positions of its count,
  vector, scalar type, and of the count in the tree's type) for `IsKernel*` (one vector) and `IsComplexKernel`,
  `IsComplexKernel₁/₂`, `IsRealKernel`, `IsRealKernel₁` (two vectors). Each of the counts, the tree and the vectors
  that is a metavariable or an applied one (`?k' c`, under a binder closed by the elaborator) is replaced by a fresh
  metavariable in the goal's context; after the search the originals are unified with the results. So complex
  kernels compile under `fun c =>`, `do` loops, `have`, `let` and applied `fun s => …`, with the real kernels' forms:
  a `have`-bound scalar stays a variable in the vector (`![s]`), a `let`-bound one is replaced by its value
  (`![t + t]`).

- **Classes and instances** (`NumLean/Interfaces/ComplexTensorKernel.lean`, modelled on `TensorKernel.lean`):
  `ComplexTensorKernelOps Ks K` (`{R : outParam Type} [ROps R] [RCOps R K] [ArrayType Ks K]`) with methods
  `tensorMap`, `tensorZip` (complex→complex) and `tensorMapMax`, `tensorMapSum` (complex→`R`), each taking `f`, the
  tree and the two parameter vectors `rparams`/`cparams`; `LawfulComplexTensorKernelOps` states
  `toVector_tensorMap`, `toVector_tensorZip`, `tensorMapMax_eq_foldl`, `tensorMapSum_eq_vector_tensorSum` on `f` only.
  Entry lemmas in `ComplexTensorKernelOps`: `get_tensorMap`, `get_tensorZip` (simp), `get_tensorMap_id`,
  `get_tensorZip_id`. Generic host instance `instComplexTensorKernelOpsOfArrayType` (priority low) and
  `instLawfulComplexTensorKernelOpsOfArrayType` in `Data/ArrayType/ComplexTensorKernel.lean`
  (`ArrayType.complexTensorMap/Zip/MapMax/MapSum`, `@[implemented_by]` unsafe `complexTensor*Impl` wrappers in
  `StridedTensorKernel.lean`). The shared strided loops there were relaxed: `mapStrided`/`zipStrided` need only
  `ArrayType`, `mapSumStrided {R} [Add R]` (sum from `0 : R`), `mapMaxStrided {R} [ROps R]`. `ComplexModelOps`
  extends `ComplexTensorKernelOps Ks K` and `LawfulComplexModelOps` extends `LawfulComplexTensorKernelOps Ks K`; the
  `Complex64`, `Complex32` and `ℂ` instances write no kernel field and get it from the generic instance (rfl
  coherence tests in `Tests/ComplexTensorKernelCoherence.lean`). `cmapMax` is defined for `Fin (n + 1)` indices only,
  as `mapMax`.

- **User API names** (rule 6; `NumLean/Data/Tensor/ComplexMap.lean`): `Tensor.cmap`, `Tensor.czipWith`,
  `Tensor.cmapMax`, `Tensor.cmapSum`, with the `c` prefix of `RCOps.cexp`/`cabs`. `cmap`/`czipWith` are
  complex→complex; `cmapMax`/`cmapSum` take `f : K → R` and return `R`. Reason: the real
  `Tensor.map`/`zipWith`/`mapMax`/`mapSum` are bound to `ROps K` and `KernelExpr`, and one name cannot serve
  both without changing the real API. Laws under `LawfulComplexTensorKernelOps`: `getElem_cmap`,
  `getElem_czipWith` (simp), `cmap_eq_ofFn`, `czipWith_eq_ofFn`, `cmapMax_eq_foldl`, `cmapSum_eq_foldl`,
  `cmapSum_eq_foldl_fin`. The maximum modulus of S4 is `x.cmapMax fun z => RCOps.cabs z`. The reindex
  helpers `Tensor.getElem_reindex_of_fin`/`getElem_reindex_to_fin` of `Map.lean` are now public and shared.

- **IR check (exit criterion)** (`Tests/ComplexTensorKernelIR.lean`, `run_meta` assertions in the build): the host
  `x.cmapMax fun z => RCOps.cabs z` at `Complex64^[1024]` is the specialized `mapMaxStrided` loop
  (`Float.isNaN`/`Float.decLt` of `ROps.max`, one direct `Complex64.abs` call per element): no `app`, no
  `pap`, no `KernelExpr`/`ComplexKernelExpr`/`RealKernelExpr` in the family, so there is no closure call per
  element. `x.cmapSum fun z => re z * re z + im z * im z` is the specialized `mapSumStrided` loop with
  `Float.mul`/`Float.add` only and passes the whole `assertHotPath` preset. **Leftover of the generic path**:
  `Complex64.abs` is not inlined, so `cmapMax` builds one `Complex64` constructor
  (`ctor_0.0.16[NumLean.Complex64.mk]`, from the two `ureadFloat`s, `dec`ed after the call) per element, as the
  boxed accumulator of Phase 1 was a leftover of the generic path; `@[unbox]` has no effect in Lean 4.35.
  `assertHotPath` on `maxAbsC64` is pinned with `allow := ["ctor_0.0.16[NumLean.Complex64.mk]"]` and the
  test checks these are exactly the two violations (one before the loop, one in it). No change to the scalar
  definitions in this phase; inlining `Complex64.abs` (or specializing it to its two float arguments) would
  remove it.

**Exit criterion:** builds with no new warnings; tests pass; IR check that the host `mapMax` of `cabs` at
`Complex64` is a loop with no closure call per element.

## Phase 5: Documentation and downstream notes [done]

- [x] Interfaces README: the new `tensorGemm` signature (batch, flags), the no-fill methods, complex kernels.
  Also: the trust bullet in `NumLean/Interfaces/README.md` names only the real model classes as depending on the
  trusted `implemented_by` bodies; add `LawfulComplexModelOps` (now through `LawfulComplexTensorKernelOps`).
- [x] Downstream notes in this plan note (section `## Downstream notes`): **NumLeanOpenCL** must update its
  `TensorRingOps` instance to the new signature (batch = one more grid dimension, conj in the load) and add
  `tensorGemmNew`, plus the complex kernel printer; **SciLeanFMM**, **SciLeanAMR** call sites (rank-0 batch,
  `false, false`, `some beta`); **Sympert** can drop workarounds (a), (b1), (c), (d); **LeanAD** G33.

**Exit criterion:** docs and notes written; builds.
**Met**: `lake build NumLeanAll Tests` passed (3954 jobs); only Markdown changed.

### Phase 5 decisions

- Where the documentation went (`NumLean/Interfaces/README.md`): the section
  `## Matrix products: batch, conjugation, fresh outputs` (before `## Element-wise code: Tensor.map`, linked from the
  Algebra bullet of `### Layers`) has the `tensorGemm`/`tensorGemv` signature with the batch and the flags, `beta :
  Option`, the fresh-output methods, the laws and the user API (`batchMatMul`, the shared forms, `conjTransposeMatMul`,
  `matMulConjTranspose`, the `View` forms), with examples quoted from `Tests/BatchConjMatMul.lean`. The subsection
  `### Complex element-wise code: Tensor.cmap` (end of the element-wise section) has the complex kernels, with the
  examples quoted from `Tests/ComplexTensorMap.lean` and the error quoted from `Tests/ComplexKernelExpr.lean`. The stale
  GEMM passages (identity views, BLAS-1 fast path, exact sums, rounding fields, trusted run-time code) and the Algebra
  and element-wise kernel bullets were updated in the same files.
- Trust bullet corrected: the README said that the `implemented_by` bodies of the kernel classes are the trusted
  refinement of "`LawfulRealModelOps` at `Float64` and `Float32`". There is no such instance (`grep -rn
  LawfulRealModelOps NumLean`: `instLawfulRealModelOpsReal` at `ℝ` and `instLawfulComplexModelOpsComplex` at `ℂ`, both in
  `Data/Scalars/Real/RealModel.lean`). The text now says that the model classes take their kernel laws from the kernel
  instances: `LawfulRealModelOps` through its parent `LawfulTensorKernelOps` and `LawfulComplexModelOps` through its
  parent `LawfulComplexTensorKernelOps`; the pins `Tests/ComplexTensorMap.lean` and `Tests/ComplexTensorKernelIR.lean`
  are named. The `lcProof` file count (17 besides the README) was re-checked and unchanged.
- The downstream repositories (NumLeanOpenCL, SciLeanFMM, SciLeanAMR, Sympert, NumLeanAD) were read, with the commits and
  line numbers of the next section, and not changed.

## Downstream notes

Checked against the sources on 2026-11-12; no downstream repository was modified.

- **NumLeanOpenCL** (`~/scilean/NumLeanOpenCL`, master `e70f0e3`). Needs a port, not part of this plan.
  - `instTensorRingOpsCLBuffer` (`NumLeanOpenCL/Data/Ring/Instances.lean:38`) sets `tensorGemv := CLScalar.tensorGemv`
    and `tensorGemm := CLScalar.tensorGemm` (kernels in `Data/Ring/Gemv.lean`, `Data/Ring/Gemm.lean`; the specification
    `Spec/Gemv.lean`, `OpenCL.Spec.tensorGemv`): they must take the new signatures. The batch is one more grid dimension
    (or folded into the row group); `conjA`/`conjB` are applied in the operand load, with no per-element branch (as the C
    kernel of NumLean applies `conj` while packing); `none` must not read `C`. The `some β` entry is `alpha * acc + β * c`,
    the `none` entry `alpha * acc`, with `acc` the left fold from `0` (`Vector.tensorGemm`).
  - The instance must also add the fields `tensorGemvNew` and `tensorGemmNew` (both, not only gemm). They allocate the
    device output privately: there is no `ArrayType.uninit` (rule 3), and the output is the dense row-major tensor with
    entry `b i j` at `toFin (b.prod (i.prod j))`.
  - Its rounding instances (`Data/Ring/Rounding.lean:333-347`: `LawfulRoundingTensorRingOps` at `CLBuffer Float32` and
    `CLBuffer Float64`, `LawfulRoundingComplexTensorRingOps` at `CLBuffer Complex32` and `CLBuffer Complex64`, built by
    `CLScalar.lawfulRoundingTensorRingOps`/`lawfulRoundingComplexTensorRingOps`, whose proofs state `tensorGemm` at lines
    187 and 276) need the changed `tensorGemv_error_le`/`tensorGemm_error_le` and the new
    `tensorGemvNew_error_le`/`tensorGemmNew_error_le`.
  - Its tests build calls of `ArrayType.tensorGemm`/`TensorRingOps.tensorGemm`/`tensorGemv`, which have the new
    signature: `Tests/OpenCLTests/RingGemm.lean`, `RingGemv.lean`, `RingMatrix.lean`, `RingInstance.lean`, `FMA.lean`.
  - Its gap (O11 in this plan; the section "`matVecMul`/`matMul` allocate and fill a zero output" of its
    `NUMLEAN_GAPS.md`) is closed by the `New` methods: `matMul`, `matVecMul` and `vecMatMul` no longer fill. The
    suggested `tensorGemvNew`/`tensorGemmNew` were added with the contract "`alpha * acc`". On the signed zero raised
    there: `none` gives `alpha * acc` exactly; at `alpha = 1` (`matMul`) the fold starts from `+0`, so `acc` is never `-0`
    and the bits are those of the old `some 0` product (phase 2). The suggested class-level `ArrayType.uninit` was not
    added (owner decision, rule 3).
  - Complex kernel printer: when the device `ComplexTensorKernelOps` instance is written (after the O9 device
    `TensorKernelOps`), it prints the two-sorted tree (`ComplexKernelExpr`/`RealKernelExpr`) with its own OpenCL printer,
    not `ComplexKernelExpr.toCExpr`: the C99 spelling uses complex `*`/`/`, which are not componentwise on `double2`.
    Real parameters `p{i}` and complex parameters `q{i}` are kernel arguments, and the kernel cache is keyed on the printed
    string, never on a tree value (no `BEq`/`Hashable`). For a lawful device instance the device complex `*`, `/` and
    `cabs` would have to be NumLean's `Complex64` formulas; otherwise lawfulness is out of scope, as for `exp`/`sin`.
- **SciLeanFMM** (`~/scilean/SciLeanFMM`, master `f0e4c85`) and **SciLeanAMR** (`~/scilean/SciLeanAMR`, master `05b7b6e`).
  Their own sources have no `tensorGemm`/`tensorGemv` call (grep over `*.lean`, excluding `.lake*` and `.agentcall`: no
  hit in either; the hits are the vendored NumLean). FMM uses `*ᵥ` and `Tensor.getElem_matVecMul`/`getElem_matMul`
  (`SciLeanFMM/Spec/Laplace2D/TensorSpec.lean:28,34`), whose statements are unchanged, so it needs no port and gets the
  no-fill products for free; AMR does not use the products at all. A direct call added later follows the rule: `.unitBatch`
  layouts, `false false`, `some beta`; `tensorGemmNew`/`tensorGemvNew` for a fresh output; `none` for a dead destination.
  AMR's request for an uninitialised array (`NUMLEAN_GAPS.md` section 12, item 1, `FloatArray.uninit`) is not served by
  this plan: only GEMM outputs skip the fill. Its status table already records 12.1 as fixed through `Buffer.uninit`.
- **Sympert** (U2 on branch `forge/plan/api-kernels-plan`, worktree
  `~/Documents/sympert/.agentcall/api-kernels-plan-phase-4`; `NUMLEAN_GAPS.md`, "Phase 3 index"; read with `git -C
  ~/Documents/sympert show forge/plan/api-kernels-plan:NUMLEAN_GAPS.md`). It can drop:
  - (a) `Impl.conj` (3 calls: `imData`, `ofRealData`, `tensorAxpy`) before `gemmTInto`. Replace with the flag
    (`tensorGemm true false …`) or `Tensor.conjTransposeMatMul`/`View.conjTransposeMatMul`.
  - (b1) one GEMM per k′. Replace with one `tensorGemm` with `bs = h(nk)`: the Gram matrices `D[k′]ᴴ D[k′]` and the
    contraction `Y · D_{k′}` (`gemmRightInto`, `gemmLeftTInto`) become one call each. Caveat (its s6 section): `D[k′] =
    R_{k′}ᴴ T_{k′}` has a different `m` per k′, so `D` itself needs the rotations stacked or padded, or a grouped batched
    product, which is (b2)/(f) and out of scope here.
  - (c) `Impl.maxAbs` (5 calls, a host loop, 3 temporaries, rounded squares). Replace with `x.cmapMax fun z =>
    RCOps.cabs z` (`cmapMax_eq_foldl`): exact `cabs`, defined on `Fin (n + 1)`, so the caller handles the empty case.
  - (d) the zero tensor / `beta = 0` of `gemmMid` (`Sympert/Internal/Impl/Kernels.lean`, "into a zero tensor (one fill,
    gap (d))"). Replace with `tensorGemm … none` into an existing destination, or a `New` product; `Tensor.matMul` and
    `View.matMul` no longer fill.
  - The direct calls to port: `Sympert/Internal/Impl/Kernels.lean` lines 271, 284, 307, 320, 333
    (`TensorRingOps.tensorGemm (Ks := Cs) 1 0 …` in `gemmTInto`, `gemmTSliceInto`, `gemmRightInto`, `gemmLeftTInto`,
    `gemmMid`: it becomes `false false 1 (some 0 | none) …` with batch layouts), and `Sympert/Internal/Spec/Kernels.lean`
    `get_gemm_at` (line 188) and `get_gemm_outside` (line 215), which rewrite with `TensorRingOps.get_tensorGemm`: the
    statement now has the batch index, `starIf` and the `Option` match.
  - (b2), (e), (f) remain for the gather plan.
- **LeanAD G33** (`~/Documents/NumLeanAD/ai/notes/numlean_gaps.md`, section G33; the rule in
  `NumLeanAD/Rules/NumLean/VecFwd.lean`, "`*ᵥ`: the forward derivative per column", which applies `matMul` per column and
  reassembles with `ofCols`). `C[i, l, m] = Σ_j A[i, j, m] B[j, l]` and `Σ_j A[i, j] B[j, l, m]` are one
  `tensorGemm`/`tensorGemmNew` with `bs = h(nM)` and the constant operand shared (batch stride 0), or one
  `View.batchMatMul` with a broadcast view; this replaces the per-column `matMul` and `ofCols`. Output order:
  `tensorGemmNew`/`View.batchMatMul` put the batch first (`M × I × L`); the `(I × L) × M` order of G33 needs
  `tensorGemm … none` with that `cmap` into an existing buffer. Also, by the layout arithmetic (strides, not run): with
  one operand shared the product needs no batch. In `Σ_j A[i, j] B[j, l, m]` the pair `(l, m)` is a column group
  `js = h(nL, nM)` of `B` (strides `M`, `1`, inner stride `L · M`), so it is one unbatched `tensorGemmNew` whose
  row-major output is exactly `[I, L, M]`; in `Σ_j A[i, j, m] B[j, l]` the pair `(i, m)` is a row group `is = h(nI, nM)`
  (strides `J · M`, `1`, inner stride `M`), whose row-major output is `[I, M, L]`. The sparse half of G33
  (`SparseVector`) is not covered.

## Out of scope

Batch chosen through a lookup map (S2), resident gather (S7), segmented gather (Sympert f): the gather plan after
this one. Complex `cexp`/`clog`/trigonometry in kernels, element index or array reads in kernels. The NumLeanOpenCL
instance itself. Updating downstream repositories.
