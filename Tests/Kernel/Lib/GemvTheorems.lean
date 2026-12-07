/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Relation.TableTheorems
public import Tests.Kernel.Util
public meta import NumLean
public meta import Tests.Kernel.Util
public meta import Tests.Kernel.Relation.TableTheorems
public import Tests.Kernel.Lib.Examples.Gemv
public meta import Tests.Kernel.Lib.Examples.Gemv

/-!
# The matrix-vector kernel is the matrix-vector product

`gemvT` is one launch of `gemv` on tensors: `A : R^[I, K]`, `x : R^[K]`, the result in `R^[I]`.

* `getElem_gemvT`: **in every model**, the entry `i` of the result is the fold of the terms `A[i, k] * x[k]` in the
  order of `k`, from `0`: on the floats this fixes the bits.
* `gemvT_eq_matVecMul`: **over `ℝ`**, the result is NumLean's `A *ᵥ x`.

`gemvTest` checks on host tensors (the interpreter) that the launch and the plain fold agree bit for bit (the
same on device tensors is in NumLeanOpenCL's tests).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Gemv

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE NumLean.Tests.KernelLang.Relations
open NumLean.Tests.KernelLang.Examples

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The matrix-vector product on tensors: one launch of `gemv` over the rows. -/
def gemvT {I K : Nat} (A : R^[I, K]) (x : R^[K]) : R^[I] :=
  gemv.run ((K : Int), ()) (↑A, (↑x, ())) (Fin I)

/-- **The entries of the launch, in every model**: the fold of the `K` terms `A[i, k] * x[k]` in the order of
`k`. -/
theorem getElem_gemvT {I K : Nat} (A : R^[I, K]) (x : R^[K]) (i : Fin I) :
    (gemvT A x)[i] = accSum 0 (fun k => getZ (flatT A) (((i.val * K + k : Nat)) : Int) * getZ x ((k : Nat) : Int)) K := by
  refine (ElemKernel.Lemmas.getElem_run gemv _ _ (Fin I) i).trans ?_
  refine (Gemv.Lemmas.evalAt_eq K (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view i.val [I]).trans ?_
  refine NumLean.KernelLang.Lemmas.accSum_congr _ _ fun k _ => ?_
  rw [read_view_flat', read_view]

end

/-- **Over `ℝ` the launch is the matrix-vector product.** -/
theorem gemvT_eq_matVecMul {I K : Nat} (A : ℝ^[I, K]) (x : ℝ^[K]) : gemvT A x = A *ᵥ x := by
  apply Tensor.Lemmas.ext
  intro i
  rw [getElem_gemvT, Tensor.Lemmas.getElem_matVecMul, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getZ_flat_pos A (i, k), getZ_natCast x k.val k.isLt]

/--
info: 'NumLean.Tests.KernelLang.Gemv.gemvT_eq_matVecMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gemvT_eq_matVecMul

/-- The launch on host tensors against the plain fold, bit for bit. -/
def gemvTest (I K : Nat) : IO Unit := do
  let A : Float32^[I, K] := Tensor.ofFn fun ik => Float32.ofNat ((ik.1.val * 31 + ik.2.val * 17 + 3) % 29) * 0.125 - 1.5
  let x : Float32^[K] := Tensor.ofFn fun k => Float32.ofNat ((k.val * 13 + 5) % 23) * 0.25 - 2
  let host : Float32^[I] := gemvT A x
  let aArr := A.data.toArray
  let xArr := x.data.toArray
  let ref : Array Float32 := Array.ofFn fun (i : Fin I) =>
    (List.range K).foldl (fun acc k => acc + aArr[i.val * K + k]! * xArr[k]!) 0
  check (mism32 host.data.toArray ref == 0) s!"gemv {I}x{K}: differs from the plain fold"

#eval gemvTest 17 23
#eval gemvTest 1 1
#eval gemvTest 8 100

end NumLean.Tests.KernelLang.Gemv
