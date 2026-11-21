# Porting a NumLeanKernel file into `NumLean/Kernel/`: what changed

For whoever ports a file of NumLeanKernel (`main` or `cpu-c`) onto the branch `kernel-port`, and for the authors
of code that builds on the kernel language (NumLeanOpenCL, NumLeanAD). The plan and its log are in
`ai/notes/kernel_port_plan.md`.

## Mechanical changes

* Files are modules: `module`, `public import …` (exact modules, no umbrella), a `/-! # … -/` module docstring,
  `@[expose] public section`. Front ends (`MacroM`, `TermElabM`) are in a `public meta section` and are imported
  with `public meta import`.
* The namespace is `NumLean.KernelLang` (it was `KernelLang`).
* Names: the per-element `Kernel out` is **`ElemKernel out`**; `WKernel` is **`Kernel`**; `WStmt` is **`Prog`**;
  `WState` is `GroupState`; `WKernelOps` is **`KernelOps`** (the only class). `workgroup%` is `kernel%` (the form
  with `-> [outputs]`). `GroupKernel` is not ported.
* Old `NumLean/Kernel` (`KernelExpr`, `compile_kernel`) is `NumLean/Kernel/MapExpr/` (`MapExpr`, `IsMap₁`,
  `compile_map`).
* A converter for the mechanical part exists outside the repository (header, namespace, renames, import map);
  what it does is the list above.

## Where a file goes (`ai/skills/code-structure/SKILL.md`)

| Source | Target |
|---|---|
| `X.lean` (definitions) | `…/X.lean`, definitions only; a theorem stays only if a definition needs it (`@[csimp]`, a proof obligation), named in the module docstring |
| `XLemmas.lean` | the proofs in `…/Internal/X.lean`, theorem names unchanged; a short public `…/XLemmas.lean` that imports it and lists the theorems to use (the statements should move there, `:= Internal.…`) |
| `IR/` | `Kernel/IR/` (machinery: `IR/Internal/`) |
| `Launch/Tensor*`, `Launch/WorkGroup/Tensor*`, `Scatter/Store*`, `Scatter/Layout*` | `Kernel/Run/` (`Buffers`, `Tensor`, `Stores`, `StoreKernel`, `Layout`, with `Run/Internal/`) |
| `Launch/WorkGroup.lean`, `Launch/WorkGroup/Steps.lean` | `Kernel/IR/Prog.lean`, `IR/Steps.lean` |
| `Lib/`, `Ops/` | `Kernel/Lib/`, `Kernel/Ops/` |
| `Scatter/Relation*` | `Kernel/Scatter/` |
| `Launch/Range`, `Bound`, `Machine`, `Print`, `Group`, `CPU/`, `NumLeanKernelOpenCL/` | not ported yet (analysis, code generation, backends: phases 3 to 6 of the plan) |

## The launch grid has one meaning

Before, a work-group program got the position of its group as parameters. Now it reads it from its context, as a
per-element body does.

* `wsig S shared d` has the parameters `lid :: counters d ++ S.params` (no `group`); `usig S d` has
  `counters d ++ S.params`.
* `Kernel.body : Prog sig shared 0 (counters laxes.length)`. `Kernel.asig` and `Kernel.gparams` are gone.
* `wctx gdims params bufs g δ sh lid` has `gid := g` and `odims := gdims`; `uctx gdims params bufs g δ` likewise.
  They took the group size `lsize` first; they take the extents `gdims` of the grid of groups.
* `Prog.eval`, `Prog.RaceFree`, `Stmt.StepSafe` take `gdims` after `lsize`.
* In `kernel%`, `groups [gy, gx]` names `Expr.gaxis 2 0`, `Expr.gaxis 2 1`, and `group` is `Expr.gid`. In a
  work-group program `gid` is the position of the **group** (it was `group * l + lid`).
* The value of `Expr.gaxis r k` for the group `g` is `axisIndex gdims g r k`: along the first axis there is no
  `% extent` (`g / stride`). For one axis it is `g` (`Lemmas.axisIndex_one`).

In a proof: one more argument `gdims` (`_`) for `eval`, `RaceFree`, `StepSafe`, `wctx`, `uctx` and the lemmas about
them; the group indices out of the parameter environments (`(I, J, K, ())`, not
`(axisEnv 2 [gyn, gxn] g).append (I, J, K, ())`); `axisIndex`, `axisStride` in the `simp` sets where `axisEnv`
served the group (the local indices of a work item are still `axisEnv` in `Kernel.initState`); a raw
`Expr.param (.there …)` has one or more `.there` fewer.

## Outputs are flat buffers of scalars

* `Kernel.outStores k … j = (k.stores …).flatMap (Write.scalarsAt j)`; it was `.filterMap (Write.realAt j)`.
  `Write.realAt` is gone: `Write.scalarsAt`, with `Write.Lemmas.scalarsAt_real`, `scalarsAt_arr`,
  `scalarsAt_of_idx_ne`. A store of a small array is the stores of its components.
* In a proof: `List.filterMap_flatMap` becomes `List.flatMap_assoc`, `List.mem_filterMap` becomes
  `List.mem_flatMap`.

## Per-element kernels

There is no class and no `OutT` for them. `ElemKernel.toKernel` is the kernel (one work item per group, one step
that stores the result at `gid`), and

* `ElemKernel.run (k : ElemKernel .real) params ins J : R^[J]`, `ElemKernel.Lemmas.getElem_run`;
* `ElemKernel.runArr (k : ElemKernel (.arr s)) params ins J : Tensor (SmallTensor R s) J`,
  `ElemKernel.Lemmas.getElem_runArr`;
* `ElemKernel.runFlat` (the flat storage), `getElem_runFlat`.

`Kernel.evalTensor` of a per-element kernel, `Kernel.Lemmas.getElem_run_real`, `getElem_run_arr` and their `_fin`
forms are these: `getElem_run_real_fin … len e` is `ElemKernel.Lemmas.getElem_run k params ins (Fin len) e`, whose
work item `(IndexType.toFin e).val` is `e.val` by definition. A file that launches a per-element kernel imports
`Run/ElemKernel.lean` (and `Run/ElemKernelLemmas.lean` for proofs), not `Run/Buffers.lean` alone;
`read_ofTensor` is `AnyBuf.Lemmas.read_ofTensor`. The specification is still `ElemKernel.evalAt`.

## Store kernels

`StoreKernel` (three bodies) is kept as a way to write and to specify; `StoreKernel.toKernel` is what runs.

* `Grid` has a third field: `⟨n, dims, n_eq⟩` with `n_eq : n = axesSize dims`.
* `StoreKernel.run k params ins n init h` as before. `StoreKernelOps`, `StoreKernel.evalTensor`, `insWith`,
  `outVar`, `withContents`, `evalLive` are gone; `StoreKernel.Lemmas.getElem_run`, `getElem_runInPlace` are the
  element theorems (`Run/StoreKernel/RunLemmas.lean`, with `Lemmas.initFn_fin`), and `evalSeq_dest`,
  `evalSeq_untouched`, `evalSeq_perm`, `mem_stores` are in `Run/StoreKernelLemmas.lean`.
* `StoreKernel.runInPlace k params ins n j h hs`: `ins` are all the inputs, `j : Var k.sig.bufs .real` is the
  buffer that is the output, the result is `Tensor R (Fin (ins.get j).size)`. It was
  `k.runInPlace hb params rest n y h hs`.
* **`StoreKernel.InPlace … n m j` is about loads**, and `j` is the position of the buffer (`0`, not `.here`).
  It was "the result does not depend on the buffer where other slots store". Prove it with
  `StoreKernel.Lemmas.inPlace_of_own` (the three bodies load the buffer only at the destination of the slot),
  by the tactic `inplace_of_own k` for a kernel that is a constant, and with the no-load lemmas of the index
  expressions for a family (`Expr.Lemmas.loads_layoutPos`, `loads_posAt`, … in `Lib/Internal/UpdateN.lean`).
  No injectivity or stride hypothesis is needed. A kernel that also loads the buffer elsewhere needs the
  hypothesis that those locations are not destinations (`axpySelfS_inPlace`, with
  `StoreKernel.Lemmas.mem_dests`). `Update.Lemmas.read_withGet` and `own` are gone.
* For a general `Kernel`: `Kernel.InPlace`, `Kernel.runInPlace` (`Run/Tensor.lean`).

## Small changes

* `SmallTensorOps ℤ` is `SmallTensor.packedOps (Array ℤ)` (`SmallTensor/Scalars.lean`); `vecFamily` and
  `smallTensorOpsOfVector` are not ported.
* `Reduce.gidx` is gone (the index of a group is `(g : Int)`). `Gemm.gy gyn gxn g` is `g / gxn`
  (`Gemm.Lemmas.gy_eq`); `dest_inj`, `reg_dest_inj` have no hypothesis on the groups; `regCtx` has no `wy wx`.
* `derive_steps` exports the definitions it adds.
