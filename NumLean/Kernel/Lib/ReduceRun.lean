module

public import NumLean.Kernel.Lib.Internal.Reduce

/-!
# The sum and the dot product on tensors

`sumT` and `dotT`: two launches each. The first computes the partial sums of `G` groups of `256` lanes
(`sumLanes8`, `dotLanes8`), the second adds the `G` partial sums with one group. Both launches go through
`Kernel.run`, with the proofs that they are independent (`Reduce.Lemmas.sum_independent`, `dot_independent`).

The kernels are constants (`sumLanes8`, `dotLanes8`): a launch finds the plan of a kernel by the kernel object, so
a kernel of a family is bound once.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The lane sums with `2 ^ 8` lanes per group. -/
def sumLanes8 : Kernel := sumLanes 8

/-- The lane dot products with `2 ^ 8` lanes per group. -/
def dotLanes8 : Kernel := dotLanes 8

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The partial sums of `x` over `G` groups of `256` lanes, into `zero`. -/
def sumPartials (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) : R^[G] :=
  sumLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] zero
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

/-- **The sum of the entries of `x`**: the partial sums of `G` groups, then their sum by one group. `zero` and
`zero1` are tensors of zeros the launches store into. -/
def sumT (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (sumPartials G x zero) zero1

/-- The partial dot products of `x` and `y` over `G` groups of `256` lanes, into `zero`. -/
def dotPartials (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) : R^[G] :=
  dotLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())) [G] zero
    (Reduce.Lemmas.dot_independent 8 _ _ _ _ G G)

/-- **The dot product of `x` and `y`**: the partial dot products of `G` groups, then their sum by one group. -/
def dotT (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (dotPartials G x y zero) zero1

end

end NumLean.KernelLang
