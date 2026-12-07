# Kernel renames of December 2026 (for downstream packages)

What changed names or places in `NumLean/Kernel/` in the readability pass after PR #35, for a package that uses the
kernel language (NumLeanOpenCL, SciLeanAMR). Paths are relative to `NumLean/Kernel/`; module names follow the paths.

## Operations whose definition changed

These are the changes that are more than a new name.

| Before | After | What to do downstream |
|---|---|---|
| `Ops.gemmNew alpha A amap B bmap tune` (the device driver: register-blocked tiles) | `Ops.gemmNewByBlocks alpha A amap B bmap tune` (`Ops/GemmBlocks.lean`) | A backend that wants the tiles calls `gemmNewByBlocks`. |
| `Ops.gemm … tune` | `Ops.gemmByBlocks … tune` | The same. |
| `Ops.Internal.gemmNewRef`, `Ops.Internal.gemmRef` | `Ops.gemmNew`, `Ops.gemm` (`Ops/Gemm.lean`): the plain product, one launch of `gemmBatch`, **no `tune` argument** | `Ops.gemmNew` no longer picks tiles: on a device it is an entry per work item. |
| `Ops.Internal.gemmNew_eq`, `gemm_eq` | `Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`, `gemmByBlocks_eq_gemm` (also under `Ops.Internal`) | |
| `Ops.Lemmas.getElem_gemmNew`, `gemmNew_eq_tensorGemmNew`, `gemm_eq_tensorGemm`, `gemmNew_error_le`, `gemm_error_le` (about the driver) | `getElem_gemmNewByBlocks`, `gemmNewByBlocks_eq_tensorGemmNew`, `gemmByBlocks_eq_tensorGemm`, `gemmNewByBlocks_error_le`, `gemmByBlocks_error_le`; the old names are now the theorems about the plain product | |
| `Ops.update`, `Ops.scal` (case split, numbers computed once) | the same names are the plain launch; the old bodies are `Ops.Internal.updateImpl`, `Ops.Internal.scalImpl` (`Ops/Internal/UpdateImpl.lean`), swapped in by `@[csimp]` (`Ops.Lemmas.update_eq_updateImpl`, `scal_eq_scalImpl`) | Nothing: compiled code of `Ops.update`, `axpy`, `mul`, `copySlice`, `scal` runs the fast bodies. Import `Ops/Update.lean` (not only an `Internal` file) where they are compiled. |
| `Ops.Internal.updateRef`, `axpyRef`, `scalRef`, `mulRef` | `Ops.update`, `Ops.axpy`, `Ops.scal`, `Ops.mul` | Theorems named `…updateRef…`, `…axpyRef…`, `…scalRef…`, `…mulRef…` lost the `Ref`. |
| `Ops.Internal.update_eq`, `axpy_eq`, `scal_eq`, `mul_eq` (fast form = reference form) | removed | Delete the rewrite. |
| `Ops.updateWith`, `Ops.scalWith` | `Ops.Internal.updateWith`, `Ops.Internal.scalWith` | |
| `Host.tensorRingOpsModel`: matrix product inherited from the device structure (`gemmNew … {}`) | `Host.tensorRingOpsSpec`: the plain `Ops.gemm`, `Ops.gemmNew` | |

## Files

| Before | After |
|---|---|
| `IR/Basic.lean` | `IR/Ty.lean` (types, `Env`, `Range`, `Var`, `Sig`), `IR/Prim.lean` (`LibOp`, `Prim`), `IR/Basic.lean` (`Expr`, `Stmt`, `Body`, `ElemKernel`), `IR/Uses.lean` (`dimUses`, `userPrims`, `axisRanks`, `loadBufs`, `storesTo`, `noAssign`) |
| `Run/Tensor.lean`, `Run/TensorLemmas.lean` | `Run/Independent.lean` + `IndependentLemmas.lean` (race-freedom, independence, in-place propositions), `Run/Launch.lean` + `LaunchLemmas.lean` (the reference, `KernelOps`, the launches) |
| `Scatter.lean`, `Scatter/Relation*.lean`, `Scatter/AccessPattern*.lean` | `Relation.lean`, `Relation/Rel*.lean`, `Relation/AccessPattern*.lean` |
| `Ops/Axpy.lean`, `Ops/Update.lean`, `Ops/Scatter.lean`, `Ops/Copy.lean` (and their `…Lemmas`, `Internal/…`) | `Ops/Update.lean`, `Ops/UpdateLemmas.lean`, `Ops/Internal/Update.lean`, `Ops/Internal/UpdateImpl.lean` |
| `Ops/Gemm.lean` (device driver) | `Ops/GemmBlocks.lean`; `Ops/Gemm.lean` is the plain product |
| `Tuning.lean` | `TuningFiles.lean` (namespace `KernelLang.Tuning` unchanged) |
| `DeviceTune.lean` | `Ops/DeviceTune.lean` |
| `Host/Ops/MapMax.lean` (the instances `instTensorKernelOpsF64`, `…F32` and their constructions) | `Host/MapAuto.lean`; the lawful instances are in `Host/MapAutoLemmas.lean` |
| `Complex/Lib/LanesGemm*.lean`, `Complex/Ops/LanesGemm*.lean`, `Complex/Internal/LanesGemm.lean`, `LanesGemmOps.lean` | `…/GemmTiled*.lean`, `Internal/GemmTiled.lean`, `GemmTiledOps.lean` |

## Launch helpers moved out of `Ops/Axpy.lean`

| Before | After |
|---|---|
| `Ops.axpyGrid` | `Layout.grid2` (`Run/Layout.lean`) |
| `Ops.axpyInts` | `Layout.ints2` |
| `Ops.gridD` | `Grid.ofAxes` |
| `Ops.layoutList` | `Layout.ints1List` |
| `Ops.axesList` | `Axes.axesIntsList` |
| `Ops.Lemmas.one_axes1`, `one_axes2`, `one_grid1`, `one_grid2`, `one_ints0`, `one_ints2` | `Layout.Lemmas.one_…` (`Run/LayoutLemmas.lean`) |
| `Ops.Lemmas.layoutList_ints1` | `Layout.Lemmas.ints1List_ints1` |
| `Ops.Lemmas.axpy_length_strides` | `Layout.Lemmas.ints2_length_strides` (`Lib/Update/LayoutLemmas.lean`) |
| `Ops.Lemmas.axpy_posX`, `axpy_posY`, `axpy_posY_inj` | `Layout.Lemmas.posN_ints2_x`, `posN_ints2_y`, `posN_ints2_y_inj` |
| `Ops.Lemmas.axpySelf_disj` | `Layout.Lemmas.posN_ints2_disj` |
| `Ops.scalAll` (in `Ops/Gemm.lean`) | `Ops.scalAll` (in `Ops/Update.lean`) |
| `ElemKernel.dimArgs` | removed (unused) |

## Renamed identifiers

Each name is replaced wherever it stands as a whole word or between underscores, so the theorems follow
(`caxpyR_eq_tensorAxpy` is `caxpy_eq_tensorAxpy`, `getElem_cgemvNewR` is `getElem_cgemvNew`, `wsig_…` is
`stepSig_…`). The same replacement, in this order, updates a downstream package:

| Before | After | Where |
|---|---|---|
| `caxpyR` | `caxpy` | Complex |
| `cmulR` | `cmul` | Complex |
| `cscalR` | `cscal` | Complex |
| `caxpySelfR` | `caxpySelf` | Complex |
| `cdotR` | `cdot` | Complex |
| `csumR` | `csum` | Complex |
| `cgerR` | `cger` | Complex |
| `cgemvNewR` | `cgemvNew` | Complex |
| `cgemvR` | `cgemv` | Complex |
| `cgemmNewR` | `cgemmNew` | Complex |
| `cgemmR` | `cgemm` | Complex |
| `cgemvNewP` | `cgemvNewPairs` | Complex |
| `cgemmNewP` | `cgemmNewPairs` | Complex |
| `csumL` | `csumByLanes` | Complex |
| `cdotL` | `cdotByLanes` | Complex |
| `csumPartialsL` | `csumPartialsByLanes` | Complex |
| `cdotPartialsL` | `cdotPartialsByLanes` | Complex |
| `cgemvNewL` | `cgemvNewByLanes` | Complex |
| `cgemvL` | `cgemvByLanes` | Complex |
| `cgemvNewPL` | `cgemvNewByLanesPairs` | Complex |
| `cgemmNewL` | `cgemmNewByTiles` | Complex |
| `cgemmL` | `cgemmByTiles` | Complex |
| `cgemmNewLP` | `cgemmNewByTilesPairs` | Complex |
| `cgemmNewLF` | `cgemmNewFused` | Complex |
| `cgemmLF` | `cgemmFused` | Complex |
| `cgemmNewLFP` | `cgemmNewFusedPairs` | Complex |
| `cupdK` | `cupd` | Complex |
| `coperandD` | `operandPairs` | Complex |
| `gemmD` | `gemmDevice` | Complex (`Cx.`) |
| `gemmF` | `gemmFused` | Complex (`Cx.`) |
| `regBF` | `regBFused` | Complex (`Cx.`) |
| `csumN` | `csumLanesN` | Complex lemma names |
| `cdotN` | `cdotLanesN` | Complex lemma names |
| `cgemvN` | `cgemvLanesN` | Complex lemma names |
| `copySliceR` | `copySlice` | Ops |
| `copySliceC` | `copySlice` | Host.Ops |
| `mapMaxR` | `mapMax` | Ops |
| `scatterAddRed` | `scatterAdd` | Ops |
| `scatterAddR` | `scatterXpby` | Ops |
| `scatterR` | `scatterSet` | Ops |
| `newVal` | `scatterOptValue` | Ops |
| `mapK` | `mapAll` | Ops, Host |
| `zipK` | `zipAll` | Ops, Host |
| `gmap` | `gatherMap` | Ops |
| `rgmap` | `gatherRealMap` | Ops |
| `wsig` | `stepSig` | IR |
| `usig` | `uniformSig` | IR |
| `wctx` | `stepCtx` | IR |
| `uctx` | `uniformCtx` | IR |
| `ssize` | `sharedSizes` | IR (`Kernel.`) |
| `laxes` | `groupAxes` | IR (`Kernel.`) |
| `lsize` | `groupSize` | IR (`Kernel.`) |
| `tensorRingOpsOfKernels` | `tensorRingOpsByLanes` | `Ring/TensorRingOps.lean`; inside longer names too |
| `tensorRingOpsModel` | `tensorRingOpsSpec` | `Host/Ring.lean`; inside longer names too (`lawfulRoundingTensorRingOpsSpec`) |
| `tensorRingOpsAutoModel` | `tensorRingOpsAutoSpec` | `Host/Auto.lean` |

As a `sed` script (GNU `sed -E`, `\b` does not treat `_` as a boundary, so the patterns spell the boundary out):

```sh
s/(^|[^A-Za-z0-9])caxpyR([^A-Za-z0-9]|$)/\1caxpy\2/g
s/(^|[^A-Za-z0-9])cmulR([^A-Za-z0-9]|$)/\1cmul\2/g
s/(^|[^A-Za-z0-9])cscalR([^A-Za-z0-9]|$)/\1cscal\2/g
s/(^|[^A-Za-z0-9])caxpySelfR([^A-Za-z0-9]|$)/\1caxpySelf\2/g
s/(^|[^A-Za-z0-9])cdotR([^A-Za-z0-9]|$)/\1cdot\2/g
s/(^|[^A-Za-z0-9])csumR([^A-Za-z0-9]|$)/\1csum\2/g
s/(^|[^A-Za-z0-9])cgerR([^A-Za-z0-9]|$)/\1cger\2/g
s/(^|[^A-Za-z0-9])cgemvNewR([^A-Za-z0-9]|$)/\1cgemvNew\2/g
s/(^|[^A-Za-z0-9])cgemvR([^A-Za-z0-9]|$)/\1cgemv\2/g
s/(^|[^A-Za-z0-9])cgemmNewR([^A-Za-z0-9]|$)/\1cgemmNew\2/g
s/(^|[^A-Za-z0-9])cgemmR([^A-Za-z0-9]|$)/\1cgemm\2/g
s/(^|[^A-Za-z0-9])cgemvNewP([^A-Za-z0-9]|$)/\1cgemvNewPairs\2/g
s/(^|[^A-Za-z0-9])cgemmNewP([^A-Za-z0-9]|$)/\1cgemmNewPairs\2/g
s/(^|[^A-Za-z0-9])csumL([^A-Za-z0-9]|$)/\1csumByLanes\2/g
s/(^|[^A-Za-z0-9])cdotL([^A-Za-z0-9]|$)/\1cdotByLanes\2/g
s/(^|[^A-Za-z0-9])csumPartialsL([^A-Za-z0-9]|$)/\1csumPartialsByLanes\2/g
s/(^|[^A-Za-z0-9])cdotPartialsL([^A-Za-z0-9]|$)/\1cdotPartialsByLanes\2/g
s/(^|[^A-Za-z0-9])cgemvNewL([^A-Za-z0-9]|$)/\1cgemvNewByLanes\2/g
s/(^|[^A-Za-z0-9])cgemvL([^A-Za-z0-9]|$)/\1cgemvByLanes\2/g
s/(^|[^A-Za-z0-9])cgemvNewPL([^A-Za-z0-9]|$)/\1cgemvNewByLanesPairs\2/g
s/(^|[^A-Za-z0-9])cgemmNewL([^A-Za-z0-9]|$)/\1cgemmNewByTiles\2/g
s/(^|[^A-Za-z0-9])cgemmL([^A-Za-z0-9]|$)/\1cgemmByTiles\2/g
s/(^|[^A-Za-z0-9])cgemmNewLP([^A-Za-z0-9]|$)/\1cgemmNewByTilesPairs\2/g
s/(^|[^A-Za-z0-9])cgemmNewLF([^A-Za-z0-9]|$)/\1cgemmNewFused\2/g
s/(^|[^A-Za-z0-9])cgemmLF([^A-Za-z0-9]|$)/\1cgemmFused\2/g
s/(^|[^A-Za-z0-9])cgemmNewLFP([^A-Za-z0-9]|$)/\1cgemmNewFusedPairs\2/g
s/(^|[^A-Za-z0-9])cupdK([^A-Za-z0-9]|$)/\1cupd\2/g
s/(^|[^A-Za-z0-9])coperandD([^A-Za-z0-9]|$)/\1operandPairs\2/g
s/(^|[^A-Za-z0-9])gemmD([^A-Za-z0-9]|$)/\1gemmDevice\2/g
s/(^|[^A-Za-z0-9])gemmF([^A-Za-z0-9]|$)/\1gemmFused\2/g
s/(^|[^A-Za-z0-9])regBF([^A-Za-z0-9]|$)/\1regBFused\2/g
s/(^|[^A-Za-z0-9])csumN([^A-Za-z0-9]|$)/\1csumLanesN\2/g
s/(^|[^A-Za-z0-9])cdotN([^A-Za-z0-9]|$)/\1cdotLanesN\2/g
s/(^|[^A-Za-z0-9])cgemvN([^A-Za-z0-9]|$)/\1cgemvLanesN\2/g
s/(^|[^A-Za-z0-9])copySliceR([^A-Za-z0-9]|$)/\1copySlice\2/g
s/(^|[^A-Za-z0-9])copySliceC([^A-Za-z0-9]|$)/\1copySlice\2/g
s/(^|[^A-Za-z0-9])mapMaxR([^A-Za-z0-9]|$)/\1mapMax\2/g
s/(^|[^A-Za-z0-9])scatterAddRed([^A-Za-z0-9]|$)/\1scatterAdd\2/g
s/(^|[^A-Za-z0-9])scatterAddR([^A-Za-z0-9]|$)/\1scatterXpby\2/g
s/(^|[^A-Za-z0-9])scatterR([^A-Za-z0-9]|$)/\1scatterSet\2/g
s/(^|[^A-Za-z0-9])newVal([^A-Za-z0-9]|$)/\1scatterOptValue\2/g
s/(^|[^A-Za-z0-9])mapK([^A-Za-z0-9]|$)/\1mapAll\2/g
s/(^|[^A-Za-z0-9])zipK([^A-Za-z0-9]|$)/\1zipAll\2/g
s/(^|[^A-Za-z0-9])gmap([^A-Za-z0-9]|$)/\1gatherMap\2/g
s/(^|[^A-Za-z0-9])rgmap([^A-Za-z0-9]|$)/\1gatherRealMap\2/g
s/(^|[^A-Za-z0-9])wsig([^A-Za-z0-9]|$)/\1stepSig\2/g
s/(^|[^A-Za-z0-9])usig([^A-Za-z0-9]|$)/\1uniformSig\2/g
s/(^|[^A-Za-z0-9])wctx([^A-Za-z0-9]|$)/\1stepCtx\2/g
s/(^|[^A-Za-z0-9])uctx([^A-Za-z0-9]|$)/\1uniformCtx\2/g
s/(^|[^A-Za-z0-9])ssize([^A-Za-z0-9]|$)/\1sharedSizes\2/g
s/(^|[^A-Za-z0-9])laxes([^A-Za-z0-9]|$)/\1groupAxes\2/g
s/(^|[^A-Za-z0-9])lsize([^A-Za-z0-9]|$)/\1groupSize\2/g
s/ensorRingOpsAutoModel/ensorRingOpsAutoSpec/g
s/ensorRingOpsModel/ensorRingOpsSpec/g
s/ensorRingOpsOfKernels/ensorRingOpsByLanes/g
```

Run it twice: a pattern consumes the character after a match, so two matches separated by one character need a
second pass.

## Later in the same pass

| Before | After |
|---|---|
| `LazyCached.table`, `LazyCached.get`, `LazyCached.Lemmas.get_table` in `Lib/MapLayout.lean` | the same names in `Run/Cached.lean` |
| `Gemm.Lemmas.evalGroup_eq`, `independent`, `store_mem`, `dest_inj`, `dest_surj`, `stepsSafe` (about `gemmTiled`) | `Gemm.Lemmas.evalGroup_tiled`, `tiled_independent`, `tiled_store_mem`, `tiled_dest_inj`, `tiled_dest_surj`, `tiled_stepsSafe` |
| `Ops.cdotSpec`, `csumSpec`, `cgemvEntry`, `cgemmEntry` in `Complex/Internal/Products.lean` | the same names in `Complex/Ops/Products.lean` |
| `Codegen.sharedElem` | `Codegen.tyOf` |
