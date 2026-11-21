module

public import NumLean.Kernel.Host.GemvMat
public import NumLean.Kernel.Host.ReduceFastLemmas
public import NumLean.Kernel.Ops.GemvMatLemmas

/-!
# The matrix-vector product of a matrix with compiled launches: it is the operation of `Ops/`

The theorems about the operations of `Host/GemvMat.lean`, in the namespace `Host.Ops.Lemmas`: each compiled form,
for any codes, is the operation in the order of the host of `Ops/ReduceChunk.lean`, through any instance of
`KernelOps R`.

* `Host.Compiled.Lemmas.runAt64T_eq`, `Host.Code.Lemmas.run64T_eq_run`: a launch by the C with 64-bit integers
  after the straight-line test is the launch;
* `gemvRowsMat_eq`, `gemvNewMat_eq`, `gemvSetMat_eq`: the compiled `gemvRowsMat`, `gemvNewMat`, `gemvSetMat` are
  `Ops.gemvRowsMat`, `Ops.gemvNewMat`, `Ops.gemvSetMat`;
* `gemvRowsCB_eq`: the launch of `gemvChunkN4` on a buffer that is read as the gathered vector is
  `Ops.gemvRowsC`;
* **`gemvRowsM_eq`, `gemvNewM_eq`, `gemvM_eq`**: the compiled `gemvRowsM`, `gemvNewM`, `gemvM` are
  `Ops.gemvRowsC`, `Ops.gemvNewC`, `Ops.gemvC`.

So the theorems of `Ops/ReduceChunkLemmas.lean` (the entries in every model, the equality with NumLean's
`TensorRingOps` over the reals) and the rounding bounds of `Ring/ReduceChunkLemmas.lean` hold for them.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The output number `o` of a launch by the C with 64-bit integers, after the straight-line test, is the
reference.** -/
theorem Compiled.Lemmas.runAt64T_eq (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    c.runAt64T params ins gdims o init = c.k.evalTensorAt params ins gdims o init := by
  unfold Compiled.runAt64T
  split
  · exact Host.Lemmas.semantics_eq _
  · rfl
  · rfl
  · rfl

/-- **The launch of the compiled code of `k` by the C with 64-bit integers, after the straight-line test, is the
launch of `k`**, through any instance of `KernelOps`. -/
theorem Code.Lemmas.run64T_eq_run [KernelOps R] {k : Kernel} (c : Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    c.run64T params ins gdims init h = k.run params ins gdims init h := by
  obtain ⟨c, rfl⟩ := c
  exact (Compiled.Lemmas.runAt64T_eq c params ins gdims 0 init).trans
    (KernelOps.run_eq c.k params ins gdims init h).symm

end

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The compiled `gemvRowsMat` is `Ops.gemvRowsMat`. -/
theorem Lemmas.gemvRowsMat_eq (M : MatCodes R) {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvRowsMat M A amap x xmap zero = KernelLang.Ops.gemvRowsMat A amap x xmap zero := by
  unfold gemvRowsMat
  split
  · exact Code.Lemmas.run64T_eq_run _ _ _ _ _ _
  · exact Code.Lemmas.run64T_eq_run M.gemvMatChunk4N _ _ _ _ _

/-- The compiled `gemvNewMat` is `Ops.gemvNewMat`. -/
theorem Lemmas.gemvNewMat_eq (M : MatCodes R) {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvNewMat M alpha A amap x xmap zero = KernelLang.Ops.gemvNewMat alpha A amap x xmap zero := by
  unfold gemvNewMat
  split
  · exact Code.Lemmas.run64T_eq_run _ _ _ _ _ _
  · exact Code.Lemmas.run64T_eq_run M.gemvMatSet4N _ _ _ _ _

/-- The compiled `gemvSetMat` is `Ops.gemvSetMat`. -/
theorem Lemmas.gemvSetMat_eq (M : MatCodes R) {I K an xn yn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf I) h(yn)) (hy : ymap.Injective) :
    gemvSetMat M alpha A amap x xmap y ymap hy = KernelLang.Ops.gemvSetMat alpha A amap x xmap y ymap hy := by
  unfold gemvSetMat
  split
  · exact Code.Lemmas.run64T_eq_run _ _ _ _ _ _
  · exact Code.Lemmas.run64T_eq_run M.gemvMatSet4N _ _ _ _ _

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The compiled launch of the rows on a buffer is the launch of the kernel, for integers given by any equal
function. -/
theorem Lemmas.gemvRunB_eq (C : ChunkCodes R) {an : Nat} (A : R^[an]) (gx : AnyBuf R .real) (r K G : Nat)
    (f g : Nat → Int) (hfg : f = g) (zero : R^[G]) :
    C.gemvChunkN4.run64 r ((K : Int), Env.ints f _) (AnyBuf.ofTensor A, (gx, ())) [G] zero
        (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ G G)
      = (gemvChunkN4 r).run ((K : Int), Env.ints g _) (AnyBuf.ofTensor A, (gx, ())) [G] zero
        (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ G G) := by
  subst hfg
  exact Family.Lemmas.run64_eq_run _ _ _ _ _ _ _

/-- **The launch of `gemvChunkN4` on a buffer that is read as the gathered vector is `Ops.gemvRowsC`**: the
lanes of a row read the entries below the number of columns only. -/
theorem Lemmas.gemvRowsCB_eq (C : ChunkCodes R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (gx : AnyBuf R .real) (zero : R^[rows.numel])
    (hgx : ∀ e : Nat, e < cols.numel →
      gx.view.read (e : Int) = (AnyBuf.ofTensor (Layout.gather x xmap)).view.read (e : Int)) :
    gemvRowsCB C A amap gx zero = KernelLang.Ops.gemvRowsC A amap x xmap zero := by
  unfold gemvRowsCB
  rw [Lemmas.gemvRunB_eq C A gx _ _ _ _ _
    ((Host.Lemmas.getD_axesIntsArr _ _).trans (Host.Lemmas.ints1_eq amap)) zero]
  refine Tensor.Lemmas.ext fun i => ?_
  rw [KernelLang.Ops.Lemmas.getElem_gemvRowsC]
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  have hlane : (fun v : Nat => Reduce.rowLane (AnyBuf.ofTensor A).view gx.view
        (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
        (cols.numel : Int) (2 ^ 4) (i.val : Int) (v : Int))
      = fun v : Nat => Reduce.rowLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor (Layout.gather x xmap)).view
        (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length))
        (cols.numel : Int) (2 ^ 4) (i.val : Int) (v : Int) := by
    funext v
    rw [← hL]
    exact Reduce.Lemmas.rowLane_congr _ _ _ _ cols.numel (2 ^ 4) (by norm_num) _ v hgx
  rw [← hlane]
  refine Kernel.Lemmas.getElem_run_of_store (gemvChunkN 4 (Layout.dims1 amap).length) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvChunkN 4 (Layout.dims1 amap).length).outStores
    ((cols.numel : Int), Env.ints (Layout.ints1 amap) (3 * (Layout.dims1 amap).length + 1))
    ((AnyBuf.ofTensor A).view, (gx.view, ())) [rows.numel] 0
  rw [Reduce.Lemmas.outStores_gemvChunkN]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **The compiled `gemvRowsM` is `Ops.gemvRowsC`**: the same rows of `A x`, for shapes of any rank. -/
theorem Lemmas.gemvRowsM_eq (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRowsM M L C A amap x xmap zero = KernelLang.Ops.gemvRowsC A amap x xmap zero := by
  unfold gemvRowsM
  split
  · exact (Lemmas.gemvRowsMat_eq M A _ x _ _).trans (KernelLang.Ops.Lemmas.gemvRowsMat_eq A _ x _ _)
  · exact Lemmas.gemvRowsCB_eq C A _ x _ _ _ fun e he => Lemmas.read_rowMajorBuf L x _ e he

/-- **The compiled `gemvNewM` is `Ops.gemvNewC`**: the fresh product `alpha * A x`. -/
theorem Lemmas.gemvNewM_eq (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (alpha : R)
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn))
    (zero : R^[rows.numel]) :
    gemvNewM M L C alpha A amap x xmap zero = KernelLang.Ops.gemvNewC alpha A amap x xmap zero := by
  unfold gemvNewM
  split
  · exact (Lemmas.gemvNewMat_eq M alpha A _ x _ _).trans (KernelLang.Ops.Lemmas.gemvNewMat_eq alpha A _ x _ _)
  · unfold KernelLang.Ops.gemvNewC
    rw [Lemmas.scalAll_eq, Lemmas.gemvRowsCB_eq C A _ x _ _ _ fun e he => Lemmas.read_rowMajorBuf L x _ e he]

/-- **The compiled `gemvM` is `Ops.gemvC`**: `y := alpha A x + beta y` through layouts of any rank. -/
theorem Lemmas.gemvM_eq (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn yn : Nat} (alpha : R)
    (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn))
    (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) :
    gemvM M L C alpha beta A amap x xmap y ymap hy zero
      = KernelLang.Ops.gemvC alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvM
  split
  · cases beta with
    | none =>
      exact (Lemmas.gemvSetMat_eq M alpha A _ x _ y _ _).trans
        (KernelLang.Ops.Lemmas.gemvSetMat_eq alpha A _ x _ y _ _ _)
    | some β =>
      refine Eq.trans ?_ (KernelLang.Ops.Lemmas.gemvAddMat_eq alpha β A _ x _ y _ _ _)
      exact (Lemmas.scatterOpt_eq L (some β) _ y _ _).trans
        (congrArg (fun P => KernelLang.Ops.scatterOpt (some β) P y _ _) (Lemmas.gemvNewMat_eq M alpha A _ x _ _))
  · unfold KernelLang.Ops.gemvC KernelLang.Ops.gemvNewC
    rw [Lemmas.scatterOpt_eq, Lemmas.scalAll_eq,
      Lemmas.gemvRowsCB_eq C A _ x _ _ _ fun e he => Lemmas.read_rowMajorBuf L x _ e he]

end NumLean.KernelLang.Host.Ops
