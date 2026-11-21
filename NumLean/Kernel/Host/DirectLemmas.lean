module

public import NumLean.Kernel.Host.Direct
public import NumLean.Kernel.Host.AxpySelfLemmas
public import NumLean.Kernel.Host.GerRowsLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ReduceFastLemmas

/-!
# Launches on the operands themselves: the operations are the operations

`Host.Ops.Lemmas.axpyRP_eq`: the operation by the launch on the operands is the compiled operation of
`Host/Ops.lean`, for any codes; so it is the operation of `Ops/` (`Host/OpsLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-- `axpyRP` is the compiled `axpyR`. -/
theorem axpyRP_eq [Direct R] (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyRP L a xs xmap ys ymap hymap = axpyR L a xs xmap ys ymap hymap := by
  unfold axpyRP
  split
  · split
    · rfl
    · next he =>
      unfold axpyR
      simp only [he, ↓reduceDIte]
      unfold axpyWith Family.runInPlaceS
      refine (Direct.axpy1_eq _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Family.Lemmas.runInPlace_eq L.axpyN 1
        (a, (Layout.offZ _, (stride1 _, (Layout.offZ _, (stride1 _, ())))))
        (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) [_] .here _ _
  · rfl

/-- `scatterOpP` is the compiled `scatterOp`. -/
theorem scatterOpP_eq [Direct R] (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterOpP L op c P C cmap hc = scatterOp L op c P C cmap hc := by
  unfold scatterOpP
  split
  · split
    · rfl
    · next he =>
      unfold scatterOp
      simp only [he, ↓reduceDIte]
      unfold scatterOpWith Family.runInPlaceS
      refine (Direct.upd1_eq _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Family.Lemmas.runInPlace_eq (L.scatterOpK op) 1 (c, (Layout.offZ _, (stride1 _, ())))
        (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) [_] .here _ _
  · rfl

/-- `scalRP` is the compiled `scalR`. -/
theorem scalRP_eq [Direct R] (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : scalRP L a xs xmap hx = scalR L a xs xmap hx :=
  scatterOpP_eq L .scal a _ xs xmap hx

/-- `mulRP` is the compiled `mulR`. -/
theorem mulRP_eq [Direct R] (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) : mulRP L xs xmap ys ymap hy = mulR L xs xmap ys ymap hy := by
  unfold mulRP
  split
  · split
    · rfl
    · next he =>
      unfold mulR
      simp only [he, ↓reduceDIte]
      unfold mulWith Family.runInPlaceS
      refine (Direct.mul1_eq _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Family.Lemmas.runInPlace_eq L.mulK 1
        ((0 : R), (Layout.offZ _, (stride1 _, (Layout.offZ _, (stride1 _, ())))))
        (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) [_] .here _ _
  · rfl

/-- `axpySelfDP` is the compiled `axpySelfD`. -/
theorem axpySelfDP_eq [Direct R] (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    axpySelfDP F a data srcMap dstMap hd h = axpySelfD F a data srcMap dstMap hd h := by
  unfold axpySelfDP
  split
  · split
    · rfl
    · next he =>
      unfold axpySelfD
      simp only [he, ↓reduceDIte]
      unfold axpySelfWith Family.runInPlaceS
      refine (Direct.axpySelf1_eq _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Family.Lemmas.runInPlace_eq F 1
        (a, (Layout.offZ _, (stride1 _, (Layout.offZ _, (stride1 _, ())))))
        (AnyBuf.ofTensor data, ()) [_] .here _ _
  · rfl

/-- A launch of a member of a family by the C with 64-bit integers is the reference. -/
theorem run64_eval {fam : Nat → Kernel} (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    F.run64 r params ins gdims init h = (fam r).evalTensorAt params ins gdims 0 init := by
  let _ : KernelOps R := instKernelOpsDefault
  exact (Family.Lemmas.run64_eq_run F r params ins gdims init h).trans
    (KernelOps.run_eq (fam r) params ins gdims init h)

/-- The launch of the sum on one normalised axis is the reference of `sumChunkN4 1`. -/
theorem sumCA_one (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (N e : Nat) (off s : Int) (zero1 : R^[1]) :
    sumCA C xs N off [(e, [s])] zero1
      = (sumChunkN4 1).evalTensorAt ((N : Int), ((1 : Int), ((e : Int), (off, (s, ()))))) (AnyBuf.ofTensor xs, ())
          [1] 0 zero1 := by
  unfold sumCA
  exact run64_eval C.sumChunkN4 1 _ _ _ _ _

/-- `sumCP` is the compiled `sumC`. -/
theorem sumCP_eq [Direct R] (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) :
    sumCP C xs xmap zero1 = sumC C xs xmap zero1 := by
  unfold sumCP
  split
  · split
    · rfl
    · next e xmap he =>
      unfold sumC
      rw [Lemmas.axes1_leaf xmap he, sumCA_one, Direct.sum1_eq]
      rfl
  · rfl

/-- The launch of the dot product on one normalised axis is the reference of `dotChunkN4 1`. -/
theorem dotCA_one (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (ys : R^[m]) (N e : Nat) (offx offy sx sy : Int)
    (zero1 : R^[1]) :
    dotCA C xs ys N offx offy [(e, [sx, sy])] zero1
      = (dotChunkN4 1).evalTensorAt ((N : Int), ((1 : Int), ((e : Int), (offx, (sx, (offy, (sy, ())))))))
          (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] 0 zero1 := by
  unfold dotCA
  exact run64_eval C.dotChunkN4 1 _ _ _ _ _

/-- `dotCP` is the compiled `dotC`. -/
theorem dotCP_eq [Direct R] (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero1 : R^[1]) : dotCP C xs xmap ys ymap zero1 = dotC C xs xmap ys ymap zero1 := by
  unfold dotCP
  split
  · split
    · rfl
    · next e xmap ymap he =>
      unfold dotC
      rw [show dotAxes xmap ymap = axpyAxes xmap ymap from rfl, Lemmas.axes2_leaf xmap ymap he, dotCA_one,
        Direct.dot1_eq]
      rfl
  · rfl

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- `gerDP` is the compiled `gerD`. -/
theorem gerDP_eq [Direct R] (G : GerCodes R) (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn])
    (xmap : Layout rows h(xn)) (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    gerDP G L alpha x xmap y ymap A amap ha = gerD G L alpha x xmap y ymap A amap ha := by
  unfold gerDP
  split
  · next I J xmap ymap amap ha =>
    show _ = gerMat G alpha x xmap y ymap A amap ha
    unfold gerMat
    by_cases hcs : colStride amap ≤ rowStride amap
    · simp only [hcs, ↓reduceIte]
      unfold gerRowsL StoreKernelP.runInPlaceHost
      refine (Direct.gerRows_eq _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Code.Lemmas.runInPlace_eq G.rows _ (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())))
        [_] .here _ _
    · simp only [hcs, ↓reduceIte]
      unfold gerColsL StoreKernelP.runInPlaceHost
      refine (Direct.gerCols_eq _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
      exact Code.Lemmas.runInPlace_eq G.cols _ (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())))
        [_] .here _ _
  · next h =>
    unfold gerD
    split
    · exact (h _ _ _ _ _ _ rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl).elim
    · rfl

end NumLean.KernelLang.Host.Ops.Lemmas
