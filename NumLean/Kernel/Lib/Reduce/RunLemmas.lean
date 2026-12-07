/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Reduce.Run

/-!
# The sum on tensors: what the launches compute

The theorems about the launch `sumPartials` of `Lib/Reduce/Run.lean`, in the namespace `Reduce.Lemmas`, proved in
`Lib/Internal/Reduce/Run.lean`:

* `getElem_sumPartials`: **in every model**, the entry `g` of the launch is the halving tree `Reduce.tree` over
  the lane sums (`Reduce.laneSum`) of the group `g`;
* `sumPartials_one'`: over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the
  tensors.

The proof obligations of the compiled launch, `Reduce.Lemmas.sumPartials_eq_new` and
`Reduce.Lemmas.sumPartials_eq_impl`, are in `Lib/Reduce/Run.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Reduce

open NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries of the lane sums, in every model**: the halving tree over the lane sums of the group. -/
theorem Lemmas.getElem_sumPartials (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) (g : Fin G) :
    (sumPartials G x zero)[g] = Reduce.tree 8 (fun v => Reduce.laneSum (AnyBuf.ofTensor x).view (n : Int)
      ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Internal.getElem_sumPartials G x zero g

end

/-- Over `ℝ` the sum by one group of the partial sums is their sum, for every storage of the tensors. -/
theorem Lemmas.sumPartials_one' {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]
    [HasDefaultFlatRepr ℝ Rs] [ArrayType Rs ℝ] [KernelOps ℝ] {G : Nat} (part : ℝ^[G]) (zero1 : ℝ^[1]) :
    (sumPartials 1 part zero1)[(0 : Fin 1)] = ∑ g : Fin G, part[g] :=
  Internal.sumPartials_one' part zero1

end NumLean.KernelLang.Reduce
