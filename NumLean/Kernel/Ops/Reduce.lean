module

public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Tensor

/-!
# The sum through NumLean's layouts of any rank

`sumR G xs xmap`: the sum of the entries of `xs` that the layout `xmap : Layout shape h(n)` selects, for **any
shape**: the arguments of NumLean's `tensorSum`. Two launches: `sumLanesN8` over `G` groups on the normalised axes
of the shape (a contiguous layout of any rank is one axis: `x[offset + e * stride]`), then the sum of the `G`
partial sums by one group (`sumPartials`, `Lib/ReduceRun.lean`). `sumPartialsR` is the first launch.

The theorems are in `Ops/ReduceLemmas.lean`, proved in `Ops/Internal/Reduce.lean`: in every model the entry `g` of
the first launch is the halving tree over the lane sums of the group `g` (`Lemmas.getElem_sumPartialsR`), and over
`ℝ` `sumR` is NumLean's `tensorSum`, for every number of groups `G > 0` (`Lemmas.sumR_eq_tensorSum`).

No theorem is kept here: the proof the launch takes is `Reduce.Lemmas.sumN_independent` (`Lib/ReduceNLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The partial sums of the entries of a layout over `G` groups of `256` lanes, into `zero`. -/
def sumPartialsR (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) : R^[G] :=
  (sumLanesN8 (Layout.dims1 xmap).length).run ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
    (AnyBuf.ofTensor xs, ()) [G] zero (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- **The sum of the entries of a layout of any shape**: what NumLean's `tensorSum` takes. The partial sums of `G`
groups, then their sum by one group; `zero` and `zero1` are tensors of zeros the launches store into. -/
def sumR (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (sumPartialsR G xs xmap zero) zero1

end

end NumLean.KernelLang.Ops
