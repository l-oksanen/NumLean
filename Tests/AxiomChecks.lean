/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Tests.Audit
import Tests.Kernel.Complex.Lanes
import Tests.Kernel.Complex.Products
import Tests.Kernel.Host.Axioms
import Tests.Kernel.Lib.BlasTheorems
import Tests.Kernel.Lib.GemmTheorems
import Tests.Kernel.Lib.GemvTheorems
import Tests.Kernel.Lib.ReduceTheorems
import Tests.Kernel.Lib.UpdateLayout
import Tests.Kernel.Ops.GemmRank
import Tests.Kernel.Ops.GemvRank
import Tests.Kernel.Ops.GerRank
import Tests.Kernel.Ops.OpsRank
import Tests.Kernel.Ops.ReduceRank
import Tests.Kernel.Ops.UpdateRank
import Tests.Kernel.Relation.GridTheorems
import Tests.Kernel.Relation.RelationTheorems
import Tests.Kernel.Relation.TableTheorems
import Tests.Kernel.Ring.ReduceChunk
import Tests.Kernel.Ring.TensorRingOps
import Tests.Kernel.Run.PDETheorems
import Tests.Kernel.Run.StoreAxioms
import Tests.Rounding.ExactnessAxioms
import Tests.SmallTensor.Axioms
import Tests.Tensor.TensorEquivAxioms

/-!
# The axioms of the library and of single theorems

These files are no modules. A module sees no proof of another module, so it cannot say which axioms the proof uses.
-/

/--
info: 'NumLean.KernelLang.Host.Lemmas.tensorRingOpsSpec_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Host.Lemmas.tensorRingOpsSpec_real_eq

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gerGathered_eq_tensorGer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gerGathered_eq_tensorGer

/--
info: 'NumLean.KernelLang.Ops.Lemmas.sumByLanes_eq_tensorSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.sumByLanes_eq_tensorSum

/--
info: 'NumLean.KernelLang.Ops.Lemmas.axpy_eq_tensorAxpy_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.axpy_eq_tensorAxpy_real

/--
info: 'NumLean.KernelLang.Ops.Lemmas.axpySelf_eq_tensorAxpySelf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.axpySelf_eq_tensorAxpySelf

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemmNewByBlocks_eq_tensorGemmNew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemmNewByBlocks_eq_tensorGemmNew

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemmByBlocks_eq_tensorGemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemmByBlocks_eq_tensorGemm

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemvByLanes_eq_tensorGemv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemvByLanes_eq_tensorGemv

/--
info: 'NumLean.KernelLang.Ops.Lemmas.dotByLanes_eq_tensorDot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.dotByLanes_eq_tensorDot

/--
info: 'NumLean.KernelLang.Lemmas.tensorRingOpsByLanes_real_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Lemmas.tensorRingOpsByLanes_real_eq

/--
info: 'NumLean.KernelLang.Lemmas.lawfulTensorRingOps_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Lemmas.lawfulTensorRingOps_real

/--
info: 'NumLean.Tests.KernelLang.PDE.assembleT_eq_assembleRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.PDE.assembleT_eq_assembleRef

/--
info: 'NumLean.KernelLang.Cx.Lemmas.tensorRingOpsLanes_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.tensorRingOpsLanes_complex_eq

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemv_eq_tensorGemv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemv_eq_tensorGemv

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cgemm_eq_tensorGemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cgemm_eq_tensorGemm

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cdot_eq_tensorDot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cdot_eq_tensorDot

/--
info: 'NumLean.KernelLang.Ops.Lemmas.csum_eq_tensorSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.csum_eq_tensorSum

/--
info: 'NumLean.Tests.KernelLang.Update.axpyL_eq_tensorAxpy_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Update.axpyL_eq_tensorAxpy_real

/--
info: 'NumLean.Tests.KernelLang.Reduce.sumTwice_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Reduce.sumTwice_eq_sum

/--
info: 'NumLean.Tests.KernelLang.Relations.shiftMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Relations.shiftMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Gemm.gemmTiledT_eq_matMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Gemm.gemmTiledT_eq_matMul

/--
info: 'NumLean.Tests.KernelLang.Relations.gridMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Relations.gridMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMul_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Relations.tableMul_adjoint

/--
info: 'NumLean.Tests.KernelLang.Relations.tableMul_adjoint_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Relations.tableMul_adjoint_table

/--
info: 'NumLean.Tests.KernelLang.Blas.vecMatT_eq_vecMatMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Blas.vecMatT_eq_vecMatMul

/--
info: 'NumLean.Tests.KernelLang.Blas.outerT_eq_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Blas.outerT_eq_outer

/--
info: 'NumLean.Tests.KernelLang.Blas.axpyT_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Blas.axpyT_eq

/--
info: 'NumLean.Tests.KernelLang.Gemv.gemvT_eq_matVecMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.Tests.KernelLang.Gemv.gemvT_eq_matVecMul
