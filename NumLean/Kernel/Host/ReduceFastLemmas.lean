module

public import NumLean.Kernel.Host.GemmFastLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ReduceFast

/-!
# The reductions in the order of the host with compiled launches: they are the operations of `Ops/`

`Host.Lemmas.getD_axesIntsArr`: the integers read from the array are the integers.

`Host.Ops.Lemmas.sumC_eq`, `dotC_eq`: an operation of
`Host/ReduceFast.lean`, for any codes, is the operation of `Ops/ReduceChunk.lean` it copies, through any instance
of `KernelOps R`. So the theorems of `Ops/ReduceChunkLemmas.lean` (the entries in every model, the equality with
NumLean's `TensorRingOps` over the reals) and the rounding bounds of `Ring/ReduceChunkLemmas.lean` hold for the
compiled operations.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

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
    C.sumChunkN4.run r ((N : Int), Env.ints f _) (AnyBuf.ofTensor xs, ()) [1] zero1
        (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)
      = (sumChunkN4 r).run ((N : Int), Env.ints g _) (AnyBuf.ofTensor xs, ()) [1] zero1
        (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1) := by
  subst hfg
  exact Family.Lemmas.run_eq_run _ _ _ _ _ _ _

/-- The compiled `sumC` is `Ops.sumC`. -/
theorem Lemmas.sumC_eq (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) :
    sumC C xs xmap zero1 = KernelLang.Ops.sumC xs xmap zero1 :=
  Lemmas.sumRun_eq C xs _ _ _ _ ((Host.Lemmas.getD_axesIntsArr _ _).trans (Host.Lemmas.ints1_eq xmap)) zero1

/-- The compiled launch of the dot product is the launch of the kernel, for integers given by any equal
function. -/
theorem Lemmas.dotRun_eq (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (ys : R^[m]) (r N : Nat) (f g : Nat → Int)
    (hfg : f = g) (zero1 : R^[1]) :
    C.dotChunkN4.run r ((N : Int), Env.ints f _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)
      = (dotChunkN4 r).run ((N : Int), Env.ints g _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1) := by
  subst hfg
  exact Family.Lemmas.run_eq_run _ _ _ _ _ _ _

/-- The compiled `dotC` is `Ops.dotC`. -/
theorem Lemmas.dotC_eq (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero1 : R^[1]) :
    dotC C xs xmap ys ymap zero1 = KernelLang.Ops.dotC xs xmap ys ymap zero1 :=
  Lemmas.dotRun_eq C xs ys _ _ _ _ (Host.Lemmas.getD_axesIntsArr _ _) zero1

end

end NumLean.KernelLang.Host.Ops
