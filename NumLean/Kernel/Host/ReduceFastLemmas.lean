module

public import NumLean.Kernel.Host.GemmFastLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ReduceFast

/-!
# The reductions in the order of the host with compiled launches: they are the operations of `Ops/`

`Host.Family.Lemmas.run64_eq_run`: the launch of a member of a family by the C with 64-bit integers is the
launch of that kernel. `Host.Lemmas.getD_axesIntsArr`: the integers read from the array are the integers.

`Host.Ops.Lemmas.sumC_eq`, `dotC_eq`, `gemvRowsC_eq`, `gemvNewC_eq`, `gemvC_eq`: an operation of
`Host/ReduceFast.lean`, for any codes, is the operation of `Ops/ReduceChunk.lean` it copies, through any instance
of `KernelOps R`. So the theorems of `Ops/ReduceChunkLemmas.lean` (the entries in every model, the equality with
NumLean's `TensorRingOps` over the reals) and the rounding bounds of `Ring/ReduceChunkLemmas.lean` hold for the
compiled operations.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The launch of a member of a family by the C with 64-bit integers is the launch of that kernel**, through any
instance of `KernelOps`. -/
theorem Family.Lemmas.run64_eq_run {R Rs : Type} [ROps R]
    {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] {fam : Nat → Kernel}
    (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    F.run64 r params ins gdims init h = (fam r).run params ins gdims init h := by
  unfold Family.run64
  split
  · exact Code.Lemmas.run64_eq_run _ params ins gdims init h
  · exact (Host.Lemmas.semantics_eq _).trans (KernelOps.run_eq (fam r) params ins gdims init h).symm

/-- **The integers read from the array are the integers**: the entry `j` of `Host.axesIntsArr` is
`Axes.axesInts` at `j`. -/
theorem Lemmas.getD_axesIntsArr (dims : List Nat) (tail : List Int) :
    (fun j => (axesIntsArr dims tail).getD j 0) = Axes.axesInts dims tail := by
  funext j
  simp [axesIntsArr, Axes.axesInts]

/-- The integers of one layout on its normalised axes (`Layout.ints1`), as `Axes.axesInts`. -/
theorem Lemmas.ints1_eq {q : NumLean.Tensor.Rank} {shape : NumLean.Tensor.Shape q} {m : Nat}
    (l : NumLean.Tensor.Layout shape h(m)) :
    Axes.axesInts ((Layout.axes1 l).map (·.1)) (Layout.offZ l :: Axes.strides (Layout.axes1 l) 0)
      = Layout.ints1 l := rfl

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

section

variable {q : Rank} {shape : Shape q}

/-- The compiled launch of the sum is the launch of the kernel, for integers given by any equal function. -/
theorem Lemmas.sumRun_eq (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (r N : Nat) (f g : Nat → Int) (hfg : f = g)
    (zero1 : R^[1]) :
    C.sumChunkN4.run64 r ((N : Int), Env.ints f _) (AnyBuf.ofTensor xs, ()) [1] zero1
        (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)
      = (sumChunkN4 r).run ((N : Int), Env.ints g _) (AnyBuf.ofTensor xs, ()) [1] zero1
        (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1) := by
  subst hfg
  exact Family.Lemmas.run64_eq_run _ _ _ _ _ _ _

/-- The compiled `sumC` is `Ops.sumC`. -/
theorem Lemmas.sumC_eq (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) :
    sumC C xs xmap zero1 = KernelLang.Ops.sumC xs xmap zero1 :=
  Lemmas.sumRun_eq C xs _ _ _ _ ((Host.Lemmas.getD_axesIntsArr _ _).trans (Host.Lemmas.ints1_eq xmap)) zero1

/-- The compiled launch of the dot product is the launch of the kernel, for integers given by any equal
function. -/
theorem Lemmas.dotRun_eq (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (ys : R^[m]) (r N : Nat) (f g : Nat → Int)
    (hfg : f = g) (zero1 : R^[1]) :
    C.dotChunkN4.run64 r ((N : Int), Env.ints f _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)
      = (dotChunkN4 r).run ((N : Int), Env.ints g _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1) := by
  subst hfg
  exact Family.Lemmas.run64_eq_run _ _ _ _ _ _ _

/-- The compiled `dotC` is `Ops.dotC`. -/
theorem Lemmas.dotC_eq (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero1 : R^[1]) :
    dotC C xs xmap ys ymap zero1 = KernelLang.Ops.dotC xs xmap ys ymap zero1 :=
  Lemmas.dotRun_eq C xs ys _ _ _ _ (Host.Lemmas.getD_axesIntsArr _ _) zero1

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The compiled launch of the rows is the launch of the kernel, for integers given by any equal function. -/
theorem Lemmas.gemvRun_eq (C : ChunkCodes R) {an xn : Nat} (A : R^[an]) (gx : R^[xn]) (r K G : Nat)
    (f g : Nat → Int) (hfg : f = g) (zero : R^[G]) :
    C.gemvChunkN4.run64 r ((K : Int), Env.ints f _) (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [G] zero
        (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ G G)
      = (gemvChunkN4 r).run ((K : Int), Env.ints g _) (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [G] zero
        (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ G G) := by
  subst hfg
  exact Family.Lemmas.run64_eq_run _ _ _ _ _ _ _

/-- The compiled `gemvRowsC` is `Ops.gemvRowsC`. -/
theorem Lemmas.gemvRowsC_eq (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRowsC L C A amap x xmap zero = KernelLang.Ops.gemvRowsC A amap x xmap zero := by
  unfold gemvRowsC
  rw [Lemmas.gather_eq]
  exact Lemmas.gemvRun_eq C A _ _ _ _ _ _ ((Host.Lemmas.getD_axesIntsArr _ _).trans (Host.Lemmas.ints1_eq amap)) zero

/-- The compiled `gemvNewC` is `Ops.gemvNewC`. -/
theorem Lemmas.gemvNewC_eq (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvNewC L C alpha A amap x xmap zero = KernelLang.Ops.gemvNewC alpha A amap x xmap zero := by
  unfold gemvNewC KernelLang.Ops.gemvNewC
  rw [Lemmas.scalAll_eq, Lemmas.gemvRowsC_eq]

/-- The compiled `gemvC` is `Ops.gemvC`. -/
theorem Lemmas.gemvC_eq (L : LibCodes R) (C : ChunkCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R)
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) :
    gemvC L C alpha beta A amap x xmap y ymap hy zero
      = KernelLang.Ops.gemvC alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvC KernelLang.Ops.gemvC
  rw [Lemmas.scatterOpt_eq, Lemmas.gemvNewC_eq]

end NumLean.KernelLang.Host.Ops
