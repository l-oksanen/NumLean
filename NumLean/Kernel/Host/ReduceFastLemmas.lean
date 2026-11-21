module

public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ReduceFast

/-!
# The reductions in the order of the host with compiled launches: they are the operations of `Ops/`

`Host.Ops.Lemmas.sumC_eq`, `dotC_eq`, `gemvRowsC_eq`, `gemvNewC_eq`, `gemvC_eq`: an operation of
`Host/ReduceFast.lean`, for any codes, is the operation of `Ops/ReduceChunk.lean` it copies, through any instance
of `KernelOps R`. So the theorems of `Ops/ReduceChunkLemmas.lean` (the entries in every model, the equality with
NumLean's `TensorRingOps` over the reals) and the rounding bounds of `Ring/ReduceChunkLemmas.lean` hold for the
compiled operations.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

section

variable {q : Rank} {shape : Shape q}

/-- The compiled `sumC` is `Ops.sumC`. -/
theorem Lemmas.sumC_eq (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) :
    sumC C xs xmap zero1 = KernelLang.Ops.sumC xs xmap zero1 :=
  Family.Lemmas.run_eq_run _ _ _ _ _ _ _

/-- The compiled `dotC` is `Ops.dotC`. -/
theorem Lemmas.dotC_eq (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero1 : R^[1]) :
    dotC C xs xmap ys ymap zero1 = KernelLang.Ops.dotC xs xmap ys ymap zero1 :=
  Family.Lemmas.run_eq_run _ _ _ _ _ _ _

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The compiled `gemvRowsC` is `Ops.gemvRowsC`. -/
theorem Lemmas.gemvRowsC_eq (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRowsC L C A amap x xmap zero = KernelLang.Ops.gemvRowsC A amap x xmap zero := by
  unfold gemvRowsC
  rw [Lemmas.gather_eq]
  exact Family.Lemmas.run_eq_run _ _ _ _ _ _ _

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
