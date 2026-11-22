module

public import NumLean.Kernel.Lib.Internal.GemvMat
public import NumLean.Kernel.Run.StoresLemmas

/-!
# The rows of a matrix through any layout: what they compute

The theorems about `gemvMatChunk` (`Lib/GemvMat.lean`), in the namespace `Reduce.Lemmas`; the long proofs are in
`Lib/Internal/GemvMat.lean`.

* `gemvMatChunk_group`: **what a group stores**, in every model: at its own position, the halving tree
  `Reduce.tree` over the values `Reduce.matLane` of its `2 ^ lg` lanes; and in every step its stores to the shared
  array go to different locations (`Prog.RaceFree`);
* `outStores_gemvMatChunk`: the stores of a launch: for every group `g` of the grid, its value at `(g : Int)`;
* `gemvMatChunk_independent`: the launch is independent, the proposition that `Kernel.run` demands;
* `lane_entry_lt`: the columns of a lane are below `K`;
* `matLane_eq_rowLane`: **the lane is the lane `Reduce.rowLane` of `gemvChunkN`** on a matrix and a vector whose
  reads are the same; so a group of `gemvMatChunk` stores what a group of `gemvChunkN` stores for them
  (`Reduce.Lemmas.gemvChunkN_group`);
* `rowLane_congr`: `Reduce.rowLane` reads the columns below `K` of the vector only.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A group of `gemvMatChunk`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.matLane`), with the integers `f 0, …, f 4` as `ao`, `ar`, `ac`, `xo`, `xs`; its stores to the shared
array go to different locations in every step. In every model. -/
theorem Lemmas.gemvMatChunk_group (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvMatChunk lg).body.RaceFree (R := R) (gemvMatChunk lg).lsize [G]
      (K, Env.ints f 5) (A, (x, ())) g () (gemvMatChunk lg).initState ∧
    (gemvMatChunk lg).evalGroup (R := R) (K, Env.ints f 5) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0 }] :=
  Internal.gemvMatChunk_group lg K f A x G g

/-- The stores of a launch of `gemvMatChunk` to the output: for every row, its value at its index. -/
theorem Lemmas.outStores_gemvMatChunk (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvMatChunk lg).outStores (R := R) (K, Env.ints f 5) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int),
            tree lg (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.gemvMatChunk_group lg K f A x G g).2]
  rfl

/-- **The launch of `gemvMatChunk` is independent**, for every input, layout, number of rows and output size. -/
theorem Lemmas.gemvMatChunk_independent (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvMatChunk lg).Independent (R := R) (K, Env.ints f 5) (A, (x, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.gemvMatChunk_group lg K f A x G g).1) ?_
  rw [Lemmas.outStores_gemvMatChunk]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

omit [ROps R] [SmallTensorOps R Rt] in
/-- **The columns of a lane are below `K`**: the entry number `i` of the lane `v` of `L` lanes over `K` columns
is the column `v + i * L`, below `K`. -/
theorem Lemmas.lane_entry_lt (K L v i : Nat) (hL : 0 < L) (hi : i < laneCount (K : Int) (L : Int) (v : Int)) :
    v + i * L < K :=
  Internal.lane_entry_lt K L v i hL hi

/-- **The lane of `gemvMatChunk` is the lane of `gemvChunkN`** (`Reduce.rowLane`) on a matrix and a vector whose
reads are the same: when the entry `(row, e)` of `A` at `ao + row * ar + e * ac` is the entry that `A'` has at
`F (row * K + e)`, and the entry of `x` at `xo + e * xs` is the entry `e` of `x'`, for every column `e` below
`K`. In every model. -/
theorem Lemmas.matLane_eq_rowLane (A x A' x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L)
    (ao ar ac xo xs row : Int) (v : Nat)
    (hA : ∀ e : Nat, e < K → A.read (ao + row * ar + (e : Int) * ac) = A'.read (F (row * (K : Int) + (e : Int))))
    (hx : ∀ e : Nat, e < K → x.read (xo + (e : Int) * xs) = x'.read (e : Int)) :
    matLane A x (K : Int) (L : Int) ao ar ac xo xs row (v : Int) = rowLane A' x' F (K : Int) (L : Int) row (v : Int) :=
  Internal.matLane_eq_rowLane A x A' x' F K L hL ao ar ac xo xs row v hA hx

/-- **The lane of a row reads the columns below `K` of the vector only**: `Reduce.rowLane` is the same on two
vectors whose entries below `K` are the same. In every model. -/
theorem Lemmas.rowLane_congr (A x x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L) (row : Int)
    (v : Nat) (hx : ∀ e : Nat, e < K → x.read (e : Int) = x'.read (e : Int)) :
    rowLane A x F (K : Int) (L : Int) row (v : Int) = rowLane A x' F (K : Int) (L : Int) row (v : Int) :=
  Internal.rowLane_congr A x x' F K L hL row v hx

end Reduce

end NumLean.KernelLang
