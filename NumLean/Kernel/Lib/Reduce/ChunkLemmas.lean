/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Reduce.Chunk
public import NumLean.Kernel.Run.StoresLemmas

/-!
# Reductions on the host: what the lanes over consecutive memory compute

The theorems about the kernels of `Lib/Reduce/Chunk.lean`, in the namespace `Reduce.Lemmas`, proved in
`Lib/Internal/Reduce/Chunk.lean`:

* `sumChunkN_group`, `dotChunkN_group`, `gemvChunkN_group`: **what a group stores**, in every model: at its own
  position, the halving tree `Reduce.tree` over the values of its `2 ^ lg` lanes, the lane `v` being
  `Reduce.laneSumF`, `Reduce.laneDotF` (the entries at the row-major positions `v, v + 2 ^ lg, …` of the layouts,
  added in this order from `0`) or `Reduce.rowLane` (the columns `v, v + 2 ^ lg, …` of the row of the group);
  together with the fact that in every step its stores to the shared array go to different locations
  (`Prog.RaceFree`);
* `outStores_sumChunkN`, `outStores_dotChunkN`, `outStores_gemvChunkN`: the stores of a launch: for every group
  `g` of the grid, its value at `(g : Int)`;
* `sumChunkN_independent`, `dotChunkN_independent`, `gemvChunkN_independent`: the launch is independent, the
  proposition that `Kernel.run` demands;
* `outStores_gemvChunkN_eq`: a launch of `gemvChunkN lg r` stores what a launch of `gemvLanesN lg r` stores;
* `chunkBodyS_group`, `chunkBody_group`: what a group of any program `Reduce.chunkBodyS` (`Reduce.chunkBody`)
  stores: two loops of the group of which one runs, whose step updates the sum of every work item; a step for the
  block that is not whole; the tree; the last step (the store of the sum at `part[g]`); from which the kernels are
  proved;
* `gemvMatChunk_group`, `outStores_gemvMatChunk`, `gemvMatChunk_independent`: the same for `gemvMatChunk`, the
  lanes being `Reduce.matLane`; `lane_entry_lt`: the columns of a lane are below `K`; `matLane_eq_rowLane`: **the
  lane of `gemvMatChunk` is the lane `Reduce.rowLane` of `gemvChunkN`** on a matrix and a vector whose reads are
  the same; `rowLane_congr`: `Reduce.rowLane` reads the columns below `K` of the vector only;
* `gemvMatSet_group`, `outStores_gemvMatSet`: what a group and a launch of `gemvMatSet` store: at `yo + g * ys`,
  `alpha` times what a group of `gemvMatChunk` stores; `gemvMatSet_independent`: the launch is independent when
  different rows have different destinations.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a group of `Reduce.chunkBodyS` stores.** The hypotheses on the loops and on the step after them are
those of `Reduce.Lemmas.chunkBody_group`; in the last step `s1` the lane `0`, holding the sum `a`, stores `φ a`
at `gi`. The group stores one value, at `gi`: `φ` of the halving tree over the folds of `U v` over `C v`
counters, from `0`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.chunkBodyS_group (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat) (gi : Int) (φ : R → R)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = if v < 1 then [outWrite gi (φ a)] else [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (chunkBodyS lg ps bs fullF sF fullG sG tc sT s1).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((chunkBodyS lg ps bs fullF sF fullG sG tc sT s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st).out
      = [{ τ := .real, target := .here, idx := gi,
           val := φ (tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0) }] :=
  Internal.chunkBodyS_group lg fullF sF fullG sG tc sT s1 gdims params bufs g QF QG Q T U C gi φ hQF hQG hGe hGw hcase
    htc hTe hTw h1w hC hQ0 st hsz hpv hout

/-- **What a group of `Reduce.chunkBody` stores.** The general loop replaces the sum `a` of the work item `v` by
`U v j a` for the counter `j`. Of the two loops one runs `Q` blocks and the other none, and the step of the first
loop, when it runs, does what the general step does (`hcase`); in the step after them the work items with `T v`
run the update for the counter `Q`. When `C v` is `Q`, and one more for the work items with `T v`, the group
stores one value at its index: the halving tree over the folds of `U v` over `C v` counters, from `0`: what a
group of `Reduce.lanesBody` stores when a lane runs `C v` iterations of `U v`. Its stores to the shared array go
to different locations in every step. In every model. -/
theorem Lemmas.chunkBody_group (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (chunkBody lg ps bs fullF sF fullG sG tc sT).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((chunkBody lg ps bs fullF sF fullG sG tc sT).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0 }] :=
  Internal.chunkBody_group lg fullF sF fullG sG tc sT gdims params bufs g QF QG Q T U C hQF hQG hGe hGw hcase htc hTe
    hTw hC hQ0 st hsz hpv hout

/-- **A group of `sumChunkN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at its index: the halving tree over the lane sums of its `2 ^ lg` lanes, the lane
`v` being the sum of the entries of the layout at the row-major positions `v, v + 2 ^ lg, …` below `n`
(`Reduce.laneSumF` with the stride `2 ^ lg`). In every model. -/
theorem Lemmas.sumChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumChunkN lg r).body.RaceFree (R := R) (sumChunkN lg r).groupSize [G]
      (n, Env.ints f (3 * r + 1)) (x, ()) g () (sumChunkN lg r).initState ∧
    (sumChunkN lg r).evalGroup (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0 }] :=
  Internal.sumChunkN_group lg r n f x G g

/-- The stores of a launch of `sumChunkN` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sumChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumChunkN lg r).outStores (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0) :=
  Internal.outStores_sumChunkN lg r n f x G

/-- **The launch of `sumChunkN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.sumChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumChunkN lg r).Independent (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] m :=
  Internal.sumChunkN_independent lg r n f x G m

/-- **A group of `dotChunkN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes, the lane `v` being the fused sum of the products of the entries of the two layouts at the
row-major positions `v, v + 2 ^ lg, …` below `n` (`Reduce.laneDotF` with the stride `2 ^ lg`); its stores to the
shared array go to different locations in every step. In every model. -/
theorem Lemmas.dotChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotChunkN lg r).body.RaceFree (R := R) (dotChunkN lg r).groupSize [G]
      (n, Env.ints f (4 * r + 2)) (x, (y, ())) g () (dotChunkN lg r).initState ∧
    (dotChunkN lg r).evalGroup (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
             (2 ^ lg) (v : Int)) lg 0 }] :=
  Internal.dotChunkN_group lg r n f x y G g

/-- The stores of a launch of `dotChunkN` to the output: for every group, its value at its index. -/
theorem Lemmas.outStores_dotChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotChunkN lg r).outStores (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
            (2 ^ lg) (v : Int)) lg 0) :=
  Internal.outStores_dotChunkN lg r n f x y G

/-- **The launch of `dotChunkN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Lemmas.dotChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotChunkN lg r).Independent (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] m :=
  Internal.dotChunkN_independent lg r n f x y G m

/-- **A group of `gemvChunkN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.rowLane`): what a group of `gemvLanesN` stores. In every model. -/
theorem Lemmas.gemvChunkN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvChunkN lg r).body.RaceFree (R := R) (gemvChunkN lg r).groupSize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvChunkN lg r).initState ∧
    (gemvChunkN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] :=
  Internal.gemvChunkN_group lg r K f A x G g

/-- The stores of a launch of `gemvChunkN` to the output: for every row, its value at its index. -/
theorem Lemmas.outStores_gemvChunkN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int),
            tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) :=
  Internal.outStores_gemvChunkN lg r K f A x G

/-- **The launch of `gemvChunkN` is independent**, for every input, layout, number of rows and output size. -/
theorem Lemmas.gemvChunkN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvChunkN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m :=
  Internal.gemvChunkN_independent lg r K f A x G m

/-- **The launches of `gemvChunkN` and of `gemvLanesN` store the same**: for every row, the same value at its
index, in every model. -/
theorem Lemmas.outStores_gemvChunkN_eq (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0 :=
  Internal.outStores_gemvChunkN_eq lg r K f A x G

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

end Reduce

end NumLean.KernelLang

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A group of `gemvMatChunk`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.matLane`), with the integers `f 0, …, f 4` as `ao`, `ar`, `ac`, `xo`, `xs`; its stores to the shared
array go to different locations in every step. In every model. -/
theorem Lemmas.gemvMatChunk_group (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvMatChunk lg).body.RaceFree (R := R) (gemvMatChunk lg).groupSize [G]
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

/-- **A group of `gemvMatSet`**: the row of its index: it stores one value, at `yo + g * ys`: `alpha` times the
halving tree over the lanes of the row (`Reduce.matLane`), with the integers `f 0, …, f 4` as `ao`, `ar`, `ac`,
`xo`, `xs`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.gemvMatSet_group (lg : Nat) (K : Int) (f : Nat → Int) (yo ys : Int) (alpha : R)
    (A x : BufView R .real) (G g : Nat) :
    (gemvMatSet lg).body.RaceFree (R := R) (gemvMatSet lg).groupSize [G]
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
