module

public import NumLean.Kernel.Host.Ops.Direct
public import NumLean.Kernel.Host.Ops.AxpySelfLemmas
public import NumLean.Kernel.Host.Ops.GerLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.Ops.ReduceLemmas

/-!
# Launches on the operands themselves: the operations are the operations

`Host.Ops.Lemmas.axpyDirect_eq`, `scalDirect_eq`, `mulDirect_eq`, `axpySelfDirect_eq`, `sumByChunksDirect_eq`, `dotByChunksDirect_eq`,
`gerByRowsDirect_eq`: the operation by the launch on the operands is the compiled operation of `Host/Ops.lean`
(`Host/Ops/Reduce.lean`, …), for any codes, so it is the operation of `Ops/` it is named after.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- `axpyDirect` is the compiled `axpy`, so `Ops.axpy`. -/
theorem axpyDirect_eq [Direct R] (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyDirect L a xs xmap ys ymap hymap = KernelLang.Ops.axpy a xs xmap ys ymap hymap := by
  refine Eq.trans ?_ (Lemmas.axpy_eq L a xs xmap ys ymap hymap)
  unfold axpyDirect
  split
  · split
    · rfl
    · next he =>
      split
      · rfl
      unfold axpy update KernelLang.Ops.update
      simp only [he, ↓reduceDIte]
      unfold KernelLang.Ops.updateWith
      rw [Subsingleton.elim (instKernelOpsDefault : KernelOps R) ‹KernelOps R›]
      refine (Direct.axpyLeaf_eq _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      refine (Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := updN .axpy) _ _ _ _ _ _ _ _).trans ?_
      refine (Family.Lemmas.runInPlaceStoreKernel_eq (fam := updN .axpy) Family.nil _ _ _ _ _ _ _ (team := 1)).symm.trans ?_
      unfold Family.runInPlaceStoreKernel
      exact Family.Lemmas.runInPlace_eq (Family.nil : Family (fun r => (updN .axpy r).toKernel) R) 1
        (a, (Layout.offZ _, (Layout.leafStride _, (Layout.offZ _, (Layout.leafStride _, ())))))
        (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) [_] .here _ _
  · rfl

/-- `scalDirect` is the compiled `scal`, so `Ops.scal`. -/
theorem scalDirect_eq [Direct R] (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : scalDirect L a xs xmap hx = KernelLang.Ops.scal a xs xmap hx := by
  refine Eq.trans ?_ (Lemmas.scal_eq L a xs xmap hx)
  unfold scalDirect
  split
  · split
    · rfl
    · next he =>
      split
      · rfl
      unfold scal KernelLang.Ops.scal
      simp only [he, ↓reduceDIte]
      unfold KernelLang.Ops.scalWith
      rw [Subsingleton.elim (instKernelOpsDefault : KernelOps R) ‹KernelOps R›]
      refine (Direct.scalLeaf_eq _ _ _ _ _).trans (Eq.symm ?_)
      refine (Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := scalN) _ _ _ _ _ _ _ _).trans ?_
      refine (Family.Lemmas.runInPlaceStoreKernel_eq (fam := scalN) Family.nil _ _ _ _ _ _ _ (team := 1)).symm.trans ?_
      unfold Family.runInPlaceStoreKernel
      exact Family.Lemmas.runInPlace_eq (Family.nil : Family (fun r => (scalN r).toKernel) R) 1
        (a, (Layout.offZ _, (Layout.leafStride _, ())))
        (AnyBuf.ofTensor xs, ()) [_] .here _ _
  · rfl

/-- `mulDirect` is the compiled `mul`, so `Ops.mul`. -/
theorem mulDirect_eq [Direct R] (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mulDirect L xs xmap ys ymap hy = KernelLang.Ops.mul xs xmap ys ymap hy := by
  refine Eq.trans ?_ (Lemmas.mul_eq L xs xmap ys ymap hy)
  unfold mulDirect
  split
  · split
    · rfl
    · next he =>
      split
      · rfl
      unfold mul update KernelLang.Ops.update
      simp only [he, ↓reduceDIte]
      unfold KernelLang.Ops.updateWith
      rw [Subsingleton.elim (instKernelOpsDefault : KernelOps R) ‹KernelOps R›]
      refine (Direct.mulLeaf_eq _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      refine (Family.Lemmas.runInPlaceStoreKernelOr_eq (fam := updN .mul) _ _ _ _ _ _ _ _).trans ?_
      refine (Family.Lemmas.runInPlaceStoreKernel_eq (fam := updN .mul) Family.nil _ _ _ _ _ _ _ (team := 1)).symm.trans ?_
      unfold Family.runInPlaceStoreKernel
      exact Family.Lemmas.runInPlace_eq (Family.nil : Family (fun r => (updN .mul r).toKernel) R) 1
        ((0 : R), (Layout.offZ _, (Layout.leafStride _, (Layout.offZ _, (Layout.leafStride _, ())))))
        (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) [_] .here _ _
  · rfl

/-- `axpySelfDirect` is the compiled `axpySelf`, so `Ops.axpySelf`. -/
theorem axpySelfDirect_eq [Direct R] (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    {team : Nat → Nat} :
    axpySelfDirect F a data srcMap dstMap hd h team = KernelLang.Ops.axpySelf a data srcMap dstMap hd h := by
  unfold axpySelfDirect
  split
  · split
    · exact Lemmas.axpySelf_eq F a data _ _ _ _
    · next he =>
      split
      · unfold axpySelfThreaded
        exact Lemmas.axpySelf_eq F a data _ _ _ _
      refine Eq.trans ?_ (Lemmas.axpySelf_eq F a data _ _ _ _ (team := 1))
      unfold axpySelf
      simp only [he, ↓reduceDIte]
      unfold axpySelfWith Family.runInPlaceStoreKernel
      refine (Direct.axpySelfLeaf_eq _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Family.Lemmas.runInPlace_eq F 1
        (a, (Layout.offZ _, (Layout.leafStride _, (Layout.offZ _, (Layout.leafStride _, ())))))
        (AnyBuf.ofTensor data, ()) [_] .here _ _
  · exact Lemmas.axpySelf_eq F a data _ _ _ _

omit [KernelOps R] in
/-- A launch of a member of a family is the reference. -/
theorem run_eval {fam : Nat → Kernel} (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    F.run r params ins gdims init h = (fam r).evalTensorAt params ins gdims 0 init := by
  let _ : KernelOps R := instKernelOpsDefault
  exact (Family.Lemmas.run_eq_run F r params ins gdims init h).trans
    (Kernel.Lemmas.run_eq (fam r) params ins gdims init h)

omit [KernelOps R] in
/-- The launch of the sum on one normalised axis is the reference of `sumChunkN4 1`. -/
theorem sumByChunksAxes_one (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (N e : Nat) (off s : Int) (zero1 : R^[1]) :
    sumByChunksAxes C xs N off [(e, [s])] zero1
      = (sumChunkN4 1).evalTensorAt ((N : Int), ((1 : Int), ((e : Int), (off, (s, ()))))) (AnyBuf.ofTensor xs, ())
          [1] 0 zero1 := by
  unfold sumByChunksAxes
  exact run_eval C.sumChunkN4 1 _ _ _ _ _

/-- `sumByChunksDirect` is the compiled `sumByChunksDense`, so `Ops.sumByChunksDense`. -/
theorem sumByChunksDirect_eq [Direct R] (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    sumByChunksDirect C xs xmap = KernelLang.Ops.sumByChunksDense xs xmap := by
  refine Eq.trans ?_ (Lemmas.sumByChunksDense_eq C xs xmap)
  unfold sumByChunksDirect
  split
  · simp only [sumByChunksDense]
    split
    · rfl
    · next e xmap he =>
      unfold sumByChunks
      rw [KernelLang.Ops.Lemmas.one_axes1 xmap he, sumByChunksAxes_one, Direct.sumLeaf_eq]
      rfl
  · rfl

omit [KernelOps R] in
/-- The launch of the dot product on one normalised axis is the reference of `dotChunkN4 1`. -/
theorem dotByChunksAxes_one (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (ys : R^[m]) (N e : Nat) (offx offy sx sy : Int)
    (zero1 : R^[1]) :
    dotByChunksAxes C xs ys N offx offy [(e, [sx, sy])] zero1
      = (dotChunkN4 1).evalTensorAt ((N : Int), ((1 : Int), ((e : Int), (offx, (sx, (offy, (sy, ())))))))
          (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] 0 zero1 := by
  unfold dotByChunksAxes
  exact run_eval C.dotChunkN4 1 _ _ _ _ _

/-- `dotByChunksDirect` is the compiled `dotByChunksDense`, so `Ops.dotByChunksDense`. -/
theorem dotByChunksDirect_eq [Direct R] (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) : dotByChunksDirect C xs xmap ys ymap = KernelLang.Ops.dotByChunksDense xs xmap ys ymap := by
  refine Eq.trans ?_ (Lemmas.dotByChunksDense_eq C xs xmap ys ymap)
  unfold dotByChunksDirect
  split
  · simp only [dotByChunksDense]
    split
    · rfl
    · next e xmap ymap he =>
      unfold dotByChunks
      rw [show Layout.axes2 xmap ymap = Layout.axes2 xmap ymap from rfl, KernelLang.Ops.Lemmas.one_axes2 xmap ymap he, dotByChunksAxes_one,
        Direct.dotLeaf_eq]
      rfl
  · rfl

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `gerByRowsDirect` is the compiled `gerByRows`, so `Ops.gerByRows`. -/
theorem gerByRowsDirect_eq [Direct R] (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerByRowsDirect G L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerByRows alpha x xmap y ymap A amap ha := by
  refine Eq.trans ?_ (Lemmas.gerByRows_eq G L alpha x xmap y ymap A amap ha)
  unfold gerByRowsDirect
  split
  · next I J xmap ymap amap ha =>
    show _ = gerByRowsMat G alpha x xmap y ymap A amap ha (L.team (I * J))
    split
    · rfl
    refine Eq.trans ?_ ((Lemmas.gerByRowsMat_eq G alpha x xmap y ymap A amap ha (team := 1)).trans
      (Lemmas.gerByRowsMat_eq G alpha x xmap y ymap A amap ha).symm)
    unfold gerByRowsMat
    by_cases hcs : Layout.colStride amap ≤ Layout.rowStride amap
    · simp only [hcs, ↓reduceIte]
      unfold gerRowsMat StoreKernel.runInPlaceHost
      refine (Direct.gerRows_eq _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Code.Lemmas.runInPlace_eq G.rows _ (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())))
        [_] .here _ _
    · simp only [hcs, ↓reduceIte]
      unfold gerColsMat StoreKernel.runInPlaceHost
      refine (Direct.gerCols_eq _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Code.Lemmas.runInPlace_eq G.cols _ (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())))
        [_] .here _ _
  · next h =>
    unfold gerByRows
    split
    · exact (h _ _ _ _ _ _ rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl).elim
    · rfl

end NumLean.KernelLang.Host.Ops.Lemmas
