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

## Phase 1: Batch group and conjugation flags in `tensorGemm`
Workflow-step-build: changed

- New `tensorGemm` signature (rules 1, 2, and `beta : Option K` of rule 3) in `TensorRingOps`, `Vector.tensorGemm` and its lemmas,
  `LawfulTensorRingOps.toVector_tensorGemm`, `get_tensorGemm`, `get_tensorGemm_rowMajor`; `conjA` on `tensorGemv`.
- Instances: generic, strided, native Complex64 (the C kernel loops the batch outside the panel loop and applies
  `conj` while packing; one exported function, not one per flag combination unless measured faster).
- Rounding laws (rule 4) for the batched, conjugated form.
- Every NumLean caller passes the rank-0 batch, `false, false` and `some beta`; behaviour unchanged.
- Tests: batched against a loop of single GEMMs (bit-equal at `Float64` and `Complex64`, since each entry is the
  same fold); shared operand by a stride-0 layout; conjugated operands against `star` applied first; real scalars
  ignore the flags; `beta := none` overwrites a destination filled with NaN and gives the same result as `some 0` on a zero destination.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings, tests above pass, axiom check standard only.

### Phase 1 decisions

- Argument order (`Vector.tensorGemm`, and the same in `TensorRingOps.tensorGemm`):
  `tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap`, with `beta : Option K`;
  `tensorGemv conjA alpha beta A amap x xmap y ymap hymap`. `[Star K]` joins the scalar
  classes of both.
- The batch is the first factor of every layout source: `amap : Layout (.prod bs (.prod is ks))`,
  `bmap : Layout (.prod bs (.prod ks js))`, `cmap : Layout (.prod bs (.prod is js))`. The index of an
  entry is `b.prod (i.prod j)`. The rank-0 batch (`bs = h()`, the unit shape) is what an unbatched caller passes.
- Entry of `Vector.tensorGemm`: `s := alpha * fold over k of starIf conjA a * starIf conjB b`, then
  `match beta with | some β => s + β * Cij | none => s`. `getElem_tensorGemm` (sum form) and
  `getElem_tensorGemm_eq_foldl` (left fold, at `cmap (b.prod (i.prod j))`) state this.
- Helper names planned for this phase: `starIf` (`NumLean/Mathlib/Algebra/Star/StarIf.lean`, done
  in step s1; its import into `NumLean.lean` comes at the end of the phase), `FinHTupleMap.unitBatch`
  (turns a layout over `.prod is ks` into one over `.prod .unit (.prod is ks)`, the rank-0 batch for callers),
  `Tensor.walk3` (the three-operand walk of a batched product), and the C entry flags (`conjA`, `conjB` and the
  batch extents passed to the one exported `numlean_complex64_tensor_gemm`).

## Phase 2: GEMM and GEMV without the zero fill

- `tensorGemmNew`, `tensorGemvNew` (rule 3) in `TensorRingOps` with their laws; instances (generic, strided,
  native Complex64), each allocating privately.
- `matMul`, `matVecMul`, `View.matMul` and the other callers that allocate a zero output use them.
- IR or allocation check: `matMul` at `Float64` performs no fill pass (one allocation, no write before the GEMM).

**Exit criterion:** builds with no new warnings; `matMul`/`matVecMul` results bit-equal to master on the tests;
the check above passes.

## Phase 3: User API: batched and conjugated products

- User-facing operations on `Tensor` (and `View` where `matMul` exists): batched matrix product over a leading
  batch axis, with one operand shared; conjugate-transpose products (`Aᴴ B`, `A Bᴴ`). Check `VMul.lean`,
  `View.lean`, `ViewMatMul.lean` for existing names and extend them before adding new ones. `@[simp]` entry
  lemmas in `x[b, i, j]` form.
- Benchmark (`Benchmarks/`, gated by `scripts/c_baseline.sh`, idle machine): Sympert's shapes (nBand = 50,
  nG = 2000, batch 64, `Complex64` and `Float64`). Budgets: batched GEMM ≤ 1.0× a loop of single GEMMs over the
  same data (should be faster at small sizes); conjugated GEMM ≤ 1.05× plain GEMM (vs ≈ 1.11× for conj pass +
  GEMM today); `matMul` ≤ master. Numbers recorded in this note, flagged if ungated.

**Exit criterion:** builds, tests, budgets met or the miss explained and accepted by the owner.

## Phase 4: Complex kernels (S4)

- The two-sorted complex kernel expression (rule 5), its `eval`, the C-expression printer for complex sorts
  (as `CExpr.lean` does for real), and `compile_kernel` rules for the complex constructors and crossings
  (structural only; captured scalars of either sort become parameters).
- `ComplexTensorKernelOps Ks K` with complex→complex map and zip, and map-reduce with a **real** result (max, sum);
  `Lawful*` counterpart; generic host instance; `ComplexModelOps` extends it; instances at `Complex64`, `Complex32`,
  `ℂ` through the generic one.
- User API as for real (`Tensor.map`, `zipWith`, `mapMax`, `mapSum`, overloaded or named per the existing
  naming); `x.mapMax (fun z => RCOps.cabs z)` is the max-|·| of S4, with its law in `x[i]` form.
- Tests at `Complex64`: max-|·| and Frobenius-norm-squared (`mapSum (fun z => re z * re z + im z * im z)`)
  against `Tensor.ofFn`/`Fin.foldl` references (bit-equal).

**Exit criterion:** builds with no new warnings; tests pass; IR check that the host `mapMax` of `cabs` at
`Complex64` is a loop with no closure call per element.

## Phase 5: Documentation and downstream notes

- Interfaces README: the new `tensorGemm` signature (batch, flags), the no-fill methods, complex kernels.
- Downstream notes in this plan note: **NumLeanOpenCL** must update its `TensorRingOps` instance to the new
  signature (batch = one more grid dimension, conj in the load) and add `tensorGemmNew`, plus the complex kernel
  printer; **SciLeanFMM**, **SciLeanAMR** call sites (rank-0 batch, `false, false`, `some beta`); **Sympert** can drop
  workarounds (a), (b1), (c), (d); **LeanAD** G33.

**Exit criterion:** docs and notes written; builds.

## Out of scope

Batch chosen through a lookup map (S2), resident gather (S7), segmented gather (Sympert f): the gather plan after
this one. Complex `cexp`/`clog`/trigonometry in kernels, element index or array reads in kernels. The NumLeanOpenCL
instance itself. Updating downstream repositories.
