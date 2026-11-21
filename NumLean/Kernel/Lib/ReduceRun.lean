module

public import NumLean.Kernel.Lib.Internal.Reduce

/-!
# The sum and the dot product on tensors

`sumT` and `dotT`: two launches each. The first computes the partial sums of `G` groups of `256` lanes
(`sumLanes8`, `dotLanes8`), the second adds the `G` partial sums with one group. Both launches go through
`Kernel.run`, with the proofs that they are independent (`Reduce.Lemmas.sum_independent`, `dot_independent`).

`sumPartialsNew`, `dotPartialsNew`, `sumTNew`, `dotTNew` are the same launches into fresh outputs
(`Kernel.runNew`), with no tensor of zeros to be given; the compiled `sumPartials`, `dotPartials`, `sumT`, `dotT`
are these. Proof obligations kept here (the `@[csimp]` equations and what they need):
`Lemmas.sumPartials_eq_new`, `dotPartials_eq_new`, `sumT_eq_new`, `dotT_eq_new`, `sumPartials_eq_impl`,
`dotPartials_eq_impl`, `sumT_eq_impl`, `dotT_eq_impl`.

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

/-! ### Into fresh outputs

The launches above store to every entry of their output, so the tensors of zeros they are given do not matter
(`Lemmas.sumPartials_eq_new`, `Lemmas.dotPartials_eq_new`). The launches below take none: they are
`Kernel.runNew`, one allocation and one launch on a device. The compiled `sumPartials`, `dotPartials`, `sumT` and
`dotT` are these (`@[csimp]`), with the tensors of zeros ignored: a caller that builds them only for the call
does not build them in the compiled code, once the call is inlined. -/

/-- The partial sums of `x` over `G` groups of `256` lanes, into a fresh output. -/
def sumPartialsNew (G : Nat) {n : Nat} (x : R^[n]) : R^[G] :=
  sumLanes8.runNew ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] G
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

/-- **The sum of the entries of `x`**, into fresh outputs: the partial sums of `G` groups, then their sum by one
group. It is `sumT G x zero zero1` for any `zero` and `zero1` (`Lemmas.sumT_eq_new`). -/
def sumTNew (G : Nat) {n : Nat} (x : R^[n]) : R^[1] :=
  sumPartialsNew 1 (sumPartialsNew G x)

/-- The partial dot products of `x` and `y` over `G` groups of `256` lanes, into a fresh output. -/
def dotPartialsNew (G : Nat) {n : Nat} (x y : R^[n]) : R^[G] :=
  dotLanes8.runNew ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())) [G] G
    (Reduce.Lemmas.dot_independent 8 _ _ _ _ G G)

/-- **The dot product of `x` and `y`**, into fresh outputs. It is `dotT G x y zero zero1` for any `zero` and
`zero1` (`Lemmas.dotT_eq_new`). -/
def dotTNew (G : Nat) {n : Nat} (x y : R^[n]) : R^[1] :=
  sumPartialsNew 1 (dotPartialsNew G x y)

/-- The compiled `sumPartials`: the tensor of zeros is not used. -/
@[inline] def sumPartials.impl (G : Nat) {n : Nat} (x : R^[n]) (_zero : R^[G]) : R^[G] := sumPartialsNew G x

/-- The compiled `dotPartials`: the tensor of zeros is not used. -/
@[inline] def dotPartials.impl (G : Nat) {n : Nat} (x y : R^[n]) (_zero : R^[G]) : R^[G] := dotPartialsNew G x y

/-- The compiled `sumT`: the tensors of zeros are not used. -/
@[inline] def sumT.impl (G : Nat) {n : Nat} (x : R^[n]) (_zero : R^[G]) (_zero1 : R^[1]) : R^[1] := sumTNew G x

/-- The compiled `dotT`: the tensors of zeros are not used. -/
@[inline] def dotT.impl (G : Nat) {n : Nat} (x y : R^[n]) (_zero : R^[G]) (_zero1 : R^[1]) : R^[1] :=
  dotTNew G x y

/-! ### Proof obligations: the compiled launches -/

/-- **The partial sums do not depend on the tensor they are stored into**: every group stores its entry. -/
theorem Lemmas.sumPartials_eq_new (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) :
    sumPartials G x zero = sumPartialsNew G x := by
  refine Kernel.Lemmas.run_eq_runNew_of_covers (sumLanes 8) _ _ _ _ _ fun g => ?_
  constructor
  show _ ∈ (sumLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ()) [G] 0
  rw [Reduce.Lemmas.outStores_sum]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **The partial dot products do not depend on the tensor they are stored into.** -/
theorem Lemmas.dotPartials_eq_new (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) :
    dotPartials G x y zero = dotPartialsNew G x y := by
  refine Kernel.Lemmas.run_eq_runNew_of_covers (dotLanes 8) _ _ _ _ _ fun g => ?_
  constructor
  show _ ∈ (dotLanes 8).outStores _ ((AnyBuf.ofTensor x).view, ((AnyBuf.ofTensor y).view, ())) [G] 0
  rw [Reduce.Lemmas.outStores_dot]
  exact List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- The sum does not depend on the tensors of zeros it is given. -/
theorem Lemmas.sumT_eq_new (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (zero1 : R^[1]) :
    sumT G x zero zero1 = sumTNew G x := by
  unfold sumT sumTNew
  rw [Lemmas.sumPartials_eq_new G x zero, Lemmas.sumPartials_eq_new 1 _ zero1]

/-- The dot product does not depend on the tensors of zeros it is given. -/
theorem Lemmas.dotT_eq_new (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) (zero1 : R^[1]) :
    dotT G x y zero zero1 = dotTNew G x y := by
  unfold dotT dotTNew
  rw [Lemmas.dotPartials_eq_new G x y zero, Lemmas.sumPartials_eq_new 1 _ zero1]

/-- The compiled `sumPartials` launches into a fresh output. -/
@[csimp] theorem Lemmas.sumPartials_eq_impl : @sumPartials = @sumPartials.impl := by
  funext R Rs _ Rt _ _ _ _ G n x zero
  exact Lemmas.sumPartials_eq_new G x zero

/-- The compiled `dotPartials` launches into a fresh output. -/
@[csimp] theorem Lemmas.dotPartials_eq_impl : @dotPartials = @dotPartials.impl := by
  funext R Rs _ Rt _ _ _ _ G n x y zero
  exact Lemmas.dotPartials_eq_new G x y zero

/-- The compiled `sumT` launches into fresh outputs. -/
@[csimp] theorem Lemmas.sumT_eq_impl : @sumT = @sumT.impl := by
  funext R Rs _ Rt _ _ _ _ G n x zero zero1
  exact Lemmas.sumT_eq_new G x zero zero1

/-- The compiled `dotT` launches into fresh outputs. -/
@[csimp] theorem Lemmas.dotT_eq_impl : @dotT = @dotT.impl := by
  funext R Rs _ Rt _ _ _ _ G n x y zero zero1
  exact Lemmas.dotT_eq_new G x y zero zero1

end

end NumLean.KernelLang
