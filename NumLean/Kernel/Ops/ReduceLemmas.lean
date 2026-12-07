/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Internal.Reduce

/-!
# The sum and the dot product: what they compute

The theorems about the reductions of `Ops/Reduce.lean`, in the namespace `Ops.Lemmas`, proved in
`Ops/Internal/Reduce.lean`:

* `sumByLanes_eq_tensorSum`, `dotByLanes_eq_tensorDot`: **over `ℝ`, `sumByLanes G` and `dotByLanes G` are NumLean's
  `tensorSum` and `tensorDot`**, for layouts of any shape and every number of groups `G > 0` (where `star` is the
  identity);
* `getElem_sumByChunks`, `getElem_dotByChunks`: **in every model**, the result of `sumByChunks` (`dotByChunks`) is
  the halving tree over the `16` lane sums (lane dot products: every product added by one fused multiply-add); a
  lane adds the entries at the positions of the layout (`Reduce.laneSumF`, `Reduce.laneDotF` with the stride `16`);
* `sumByChunks_eq_tensorSum`, `dotByChunks_eq_tensorDot`: **over `ℝ` they are NumLean's `tensorSum` and
  `tensorDot`**.

The entries of the launches by lanes in every model, and the relation of `sumByLanes` with the two launches of
`Ops.sumRef` (the form with the tensors of zeros as arguments, for the proofs), are in `Ops/Internal/Reduce.lean`
(`Ops.Internal.sumByLanes_one`, `sumByLanes_eq_sumRef`, `getElem_sumPartialsRef`). The theorems about
`sumByChunksDense`, `dotByChunksDense` are in `Ops/ReduceDenseLemmas.lean`. The rounding bounds are in
`Ring/RoundingLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The sum in the order of the host, in every model**: the halving tree over the `16` lane sums; the lane `v`
adds the entries of the layout at the row-major positions `v, v + 16, …`, from `0`. -/
theorem getElem_sumByChunks {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    (sumByChunks xs xmap)[(0 : Fin 1)] = Reduce.tree 4 (fun v => Reduce.laneSumF (AnyBuf.ofTensor xs).view
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
      (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 :=
  Internal.getElem_sumByChunks xs xmap

/-- **The dot product in the order of the host, in every model**: the halving tree over the `16` lane dot
products; the lane `v` adds the products of the entries of the two layouts at the row-major positions
`v, v + 16, …`, each by one fused multiply-add, from `0`. -/
theorem getElem_dotByChunks {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) :
    (dotByChunks xs xmap ys ymap)[(0 : Fin 1)]
      = Reduce.tree 4 (fun v => Reduce.laneDotF (AnyBuf.ofTensor xs).view (AnyBuf.ofTensor ys).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) (2 ^ 4) (v : Int)) 4 0 :=
  Internal.getElem_dotByChunks xs xmap ys ymap

end

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ] [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]

/-- **Over `ℝ`, `sumByLanes` is NumLean's `tensorSum`**, for layouts of any shape and every number of groups. -/
theorem sumByLanes_eq_tensorSum (G : Nat) (hG : 0 < G) {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) :
    (sumByLanes G xs xmap)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap :=
  Internal.sumByLanes_eq_tensorSum G hG xs xmap

/-- **Over `ℝ`, `dotByLanes` is NumLean's `tensorDot`**, for layouts of any shape and every number of groups
(`star` is the identity on a real scalar). -/
theorem dotByLanes_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) (G : Nat) (hG : 0 < G) {n m : Nat} (xs : ℝ^[n])
    (xmap : Layout shape h(n)) (ys : ℝ^[m]) (ymap : Layout shape h(m)) :
    (dotByLanes G xs xmap ys ymap)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap :=
  Internal.dotByLanes_eq_tensorDot hstar G hG xs xmap ys ymap

/-- **Over `ℝ`, `sumByChunks` is NumLean's `tensorSum`**, for layouts of any shape. -/
theorem sumByChunks_eq_tensorSum {n : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n)) :
    (sumByChunks xs xmap)[(0 : Fin 1)] = TensorRingOps.tensorSum (Ks := Rs) xs xmap :=
  Internal.sumByChunks_eq_tensorSum xs xmap

/-- **Over `ℝ`, `dotByChunks` is NumLean's `tensorDot`**, for layouts of any shape (`star` is the identity on a
real scalar). -/
theorem dotByChunks_eq_tensorDot (hstar : ∀ x : ℝ, star x = x) {n m : Nat} (xs : ℝ^[n]) (xmap : Layout shape h(n))
    (ys : ℝ^[m]) (ymap : Layout shape h(m)) :
    (dotByChunks xs xmap ys ymap)[(0 : Fin 1)] = TensorRingOps.tensorDot (Ks := Rs) xs xmap ys ymap :=
  Internal.dotByChunks_eq_tensorDot hstar xs xmap ys ymap

end Real

end NumLean.KernelLang.Ops.Lemmas
