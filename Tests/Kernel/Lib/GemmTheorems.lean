module

public import NumLean
public import Tests.Kernel.Scatter.RelationTheorems
public import NumLean.Kernel.Lib.GemmLemmas

/-!
# The tiled and the register-blocked products are the matrix product

`gemmTiledT`, `getElem_gemmTiledT`, `gemmTiledT_eq_matMul`: the same three for the plainer kernel `gemmTiled`.

`gemmRegT` is the launch of `gemmReg` as a function on tensors: `A : R^[I, K]`, `B : R^[K, J]`, the result in
`R^[I * J]` (row-major), over a grid of `⌈I / bm⌉ x ⌈J / bn⌉` groups. It goes through `Kernel.run`, with the proof
that the launch is independent (`Gemm.Lemmas.reg_independent`): on device tensors it is one launch of the
kernel.

* `getElem_gemmRegT`: **in every model**, the entry `(i, j)` of the result is `Gemm.entry … i j K`: the terms
  `A[i, k] * B[k, j]` added in the order of `k`, from `0`, each by one fused multiply-add. On the floats this fixes
  the bits.
* `gemmRegT_eq_matMul`: **over `ℝ`**, the result is NumLean's matrix product `A *ᵥ B`, entry by entry.

For every shape of the work-group and of the entries of a work item, every vector width, and all sizes.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Gemm

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.PDE NumLean.Tests.KernelLang.Relations

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The register-blocked product on tensors: one launch of `gemmReg` over the grid that covers the product, into
`zero`. -/
def gemmRegT (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) {I J K : Nat} (A : R^[I, K]) (B : R^[K, J])
    (zero : R^[I * J]) : R^[I * J] :=
  (gemmReg wy wx gm gn kv v).run ((I : Int), ((J : Int), ((K : Int), ()))) (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ()))
    [(I + wy * (gm * v) - 1) / (wy * (gm * v)), (J + wx * (gn * v) - 1) / (wx * (gn * v))] zero
    (Gemm.Lemmas.reg_independent wy wx gm gn kv v hv hkv I J K _ _ _ _ _)

/-- The grid of `⌈n / b⌉` tiles of `b` covers `n`. -/
theorem lt_grid {n b i : Nat} (hb : 0 < b) (hi : i < n) : i < (n + b - 1) / b * b := by
  have h1 := Nat.div_add_mod (n + b - 1) b
  have h2 := Nat.mod_lt (n + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

/-- **The entries of the register-blocked product, in every model**: the fold of the `K` terms
`A[i, k] * B[k, j]` in the order of `k`, each added by one fused multiply-add. -/
theorem getElem_gemmRegT (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hbm : 0 < wy * (gm * v))
    (hbn : 0 < wx * (gn * v)) {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) (zero : R^[I * J]) (i : Fin I)
    (j : Fin J) (h : i.val * J + j.val < I * J) :
    (gemmRegT wy wx gm gn kv v hv hkv A B zero)[(⟨i.val * J + j.val, h⟩ : Fin (I * J))]
      = Gemm.entry (AnyBuf.ofTensor A).view (AnyBuf.ofTensor B).view J K i.val j.val K :=
  Kernel.Lemmas.getElem_run_of_store _ _ _ _ _ _ _ _ h
    (Gemm.Lemmas.reg_store_mem wy wx gm gn kv v hv hkv I J K _ _ _ _ i.val j.val i.isLt j.isLt
      (lt_grid hbm i.isLt) (lt_grid hbn j.isLt))

/-- The tiled product on tensors: one launch of `gemmTiled` over the grid that covers the product, into `zero`. -/
def gemmTiledT (ts : Nat) {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) (zero : R^[I * J]) : R^[I * J] :=
  (gemmTiled ts).run ((I : Int), ((J : Int), ((K : Int), ()))) (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ()))
    [(I + ts - 1) / ts, (J + ts - 1) / ts] zero (Gemm.Lemmas.independent ts I J K _ _ _ _ _)

/-- **The entries of the tiled product, in every model**: the fold of the `K` terms in the order of `k`. -/
theorem getElem_gemmTiledT (ts : Nat) (hts : 0 < ts) {I J K : Nat} (A : R^[I, K]) (B : R^[K, J]) (zero : R^[I * J])
    (i : Fin I) (j : Fin J) (h : i.val * J + j.val < I * J) :
    (gemmTiledT ts A B zero)[(⟨i.val * J + j.val, h⟩ : Fin (I * J))]
      = Gemm.entry (AnyBuf.ofTensor A).view (AnyBuf.ofTensor B).view J K i.val j.val K :=
  Kernel.Lemmas.getElem_run_of_store _ _ _ _ _ _ _ _ h
    (Gemm.Lemmas.store_mem ts I J K _ _ _ _ i.val j.val i.isLt j.isLt (lt_grid hts i.isLt) (lt_grid hts j.isLt))

end

/-- Over `ℝ` the fold of the `K` terms is the entry of the matrix product. -/
theorem entry_eq_matMul {I J K : Nat} (A : ℝ^[I, K]) (B : ℝ^[K, J]) (i : Fin I) (j : Fin J) :
    Gemm.entry (AnyBuf.ofTensor A).view (AnyBuf.ofTensor B).view J K i.val j.val K = (A *ᵥ B)[i, j] := by
  rw [Tensor.Lemmas.getElem_matMul, Gemm.Lemmas.entry_real]
  rw [NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [read_view_flat', read_view_flat', getZ_flat_pos A (i, k), getZ_flat_pos B (k, j)]

/-- **Over `ℝ` the tiled product is the matrix product**, for every tile size and all sizes. -/
theorem gemmTiledT_eq_matMul (ts : Nat) (hts : 0 < ts) {I J K : Nat} (A : ℝ^[I, K]) (B : ℝ^[K, J])
    (zero : ℝ^[I * J]) (i : Fin I) (j : Fin J) (h : i.val * J + j.val < I * J) :
    (gemmTiledT ts A B zero)[(⟨i.val * J + j.val, h⟩ : Fin (I * J))] = (A *ᵥ B)[i, j] := by
  rw [getElem_gemmTiledT ts hts, entry_eq_matMul]

/--
info: 'NumLean.Tests.KernelLang.Gemm.gemmTiledT_eq_matMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gemmTiledT_eq_matMul

/-- **Over `ℝ` the register-blocked product is the matrix product**: every entry of the launch is the entry of
`A *ᵥ B`, for every shape of the work-group, vector width and sizes. -/
theorem gemmRegT_eq_matMul (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hbm : 0 < wy * (gm * v))
    (hbn : 0 < wx * (gn * v)) {I J K : Nat} (A : ℝ^[I, K]) (B : ℝ^[K, J]) (zero : ℝ^[I * J]) (i : Fin I) (j : Fin J)
    (h : i.val * J + j.val < I * J) :
    (gemmRegT wy wx gm gn kv v hv hkv A B zero)[(⟨i.val * J + j.val, h⟩ : Fin (I * J))] = (A *ᵥ B)[i, j] := by
  rw [getElem_gemmRegT wy wx gm gn kv v hv hkv hbm hbn, entry_eq_matMul]

/--
info: 'NumLean.Tests.KernelLang.Gemm.gemmRegT_eq_matMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gemmRegT_eq_matMul

end NumLean.Tests.KernelLang.Gemm
