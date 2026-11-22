module

public import NumLean.Kernel.Lib.GemvMatLemmas
public import NumLean.Kernel.Lib.Internal.GemvMatSet

/-!
# `alpha * A x` stored through a layout in one launch: what it computes

The theorems about `gemvMatSet` (`Lib/GemvMatSet.lean`), in the namespace `Reduce.Lemmas`; the long proofs are in
`Lib/Internal/GemvMatSet.lean`.

* (`Reduce.Internal.chunkBodyS_group`, in the file of the proofs: what a group of a program
  `Reduce.chunkBodyS` stores: the function `φ` of its last step of the halving tree over its lanes;)
* `gemvMatSet_group`: **what a group of `gemvMatSet` stores**, in every model: at `yo + g * ys`, `alpha` times the
  halving tree over the lanes `Reduce.matLane` of the row `g`: `alpha` times what a group of `gemvMatChunk` stores
  (`Reduce.Lemmas.gemvMatChunk_group`);
* `outStores_gemvMatSet`: the stores of a launch;
* `gemvMatSet_independent`: the launch is independent when different rows have different destinations.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A group of `gemvMatSet`**: the row of its index: it stores one value, at `yo + g * ys`: `alpha` times the
halving tree over the lanes of the row (`Reduce.matLane`), with the integers `f 0, …, f 4` as `ao`, `ar`, `ac`,
`xo`, `xs`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.gemvMatSet_group (lg : Nat) (K : Int) (f : Nat → Int) (yo ys : Int) (alpha : R)
    (A x : BufView R .real) (G g : Nat) :
    (gemvMatSet lg).body.RaceFree (R := R) (gemvMatSet lg).lsize [G]
      (paramsS K f yo ys alpha) (A, (x, ())) g () (gemvMatSet lg).initState ∧
    (gemvMatSet lg).evalGroup (R := R) (paramsS K f yo ys alpha) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := yo + (g : Int) * ys,
           val := alpha * tree lg
             (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0 }] :=
  Internal.gemvMatSet_group lg K f yo ys alpha A x G g

/-- The stores of a launch of `gemvMatSet` to the output: for every row `g`, `alpha` times its value at
`yo + g * ys`. -/
theorem Lemmas.outStores_gemvMatSet (lg : Nat) (K : Int) (f : Nat → Int) (yo ys : Int) (alpha : R)
    (A x : BufView R .real) (G : Nat) :
    (gemvMatSet lg).outStores (R := R) (paramsS K f yo ys alpha) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          (yo + (g : Int) * ys,
            alpha * tree lg
              (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.gemvMatSet_group lg K f yo ys alpha A x G g).2]
  rfl

/-- **The launch of `gemvMatSet` is independent** when different rows have different destinations, for every
input, layout and output size. -/
theorem Lemmas.gemvMatSet_independent (lg : Nat) (K : Int) (f : Nat → Int) (yo ys : Int) (alpha : R)
    (A x : BufView R .real) (G m : Nat)
    (hinj : ∀ g g' : Nat, g < G → g' < G → yo + (g : Int) * ys = yo + (g' : Int) * ys → g = g') :
    (gemvMatSet lg).Independent (R := R) (paramsS K f yo ys alpha) (A, (x, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.gemvMatSet_group lg K f yo ys alpha A x G g).1) ?_
  rw [Lemmas.outStores_gemvMatSet]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => yo + (g : Int) * ys) _
    fun g s g' s' hg hs hg' hs' _ he => ?_
  exact ⟨hinj g g' hg hg' he, by omega⟩

end Reduce

end NumLean.KernelLang
