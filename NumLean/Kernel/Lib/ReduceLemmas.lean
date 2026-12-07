/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Reduce

/-!
# Reductions: what the halving tree and the lane programs compute

The theorems about `sumLanes` and the lane programs of `Lib/Reduce.lean`, in the namespace `Reduce.Lemmas`,
proved level by level in `Lib/Internal/Reduce.lean`:

* `evalGroup_sum`: **what a group of `sumLanes` stores**, in every model: at its own position, the halving tree
  `Reduce.tree` of the sums of its lanes; `sum_group`: the same, with the fact that in every step its stores to the
  shared array go to different locations (`Prog.RaceFree`);
* `outStores_sum`: the stores of a launch: for every group `g` of the grid, its value at `(g : Int)`;
* `sum_independent`: the launch is independent, the proposition that `Kernel.run` demands;
* `levels_inv`: **the halving tree in shared memory computes `Reduce.tree`**;
* `lanes_out`: what a group of any program of the shape of `sumLanes` stores (a step that computes the lane
  values, the levels of the tree, a step in which the first work item stores);
* `lanesBody_group`, `lanesBodyF_group`: what a group of a general lane program (`Reduce.lanesBody`,
  `Reduce.lanesBodyF`) stores, for a lane kernel of one's own: the kernels of `Lib/Reduce/Lanes.lean` are proved
  from them.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **The halving tree in shared memory computes `Reduce.tree`.** From a state in which the work item `v` of
`2 ^ lg` holds `f v` and the shared array holds these values, after the levels the work item `v` holds
`tree lg f lg v`; nothing is stored to the outputs, and in every step the stores to the shared array go to
different locations. -/
theorem Lemmas.levels_inv (lg : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (st : GroupState R [Ty.real] S.outs (2 ^ lg) [.real, .int, .int]) (f : Nat → R) (p : Nat → Int)
    (hsz : st.sh.1.size = 2 ^ lg) (hpv : ∀ v (h : v < 2 ^ lg), st.pv[v] = (f v, p v, (v : Int), ()))
    (hbuf : ∀ v, v < 2 ^ lg → st.sh.1.get v = f v) :
    (levels (S := S) lg).RaceFree (2 ^ lg) gdims params bufs g () st ∧
    ((levels (S := S) lg).eval (2 ^ lg) gdims params bufs g () st).out = st.out ∧
    ∀ v (h : v < 2 ^ lg), ((levels (S := S) lg).eval (2 ^ lg) gdims params bufs g () st).pv[v]
      = (tree lg f lg v, p v, (v : Int), ()) :=
  Internal.levels_inv lg gdims params bufs g st f p hsz hpv hbuf

/-- **What a group of a lane program stores.** A program of the shape of `sumLanes`: a first step
in which the work item `v` computes its lane value `lane v` and stores it to the shared array, the levels of the
tree, and a last step in which the first work item stores its sum at `gi` of the output. The group stores one
value: the sum of the tree of the lane values, `tree lg lane lg 0`; and in every step its stores to the shared
array go to different locations (`lanes_outF` for the identity). -/
theorem Lemmas.lanes_out (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi a] else [])
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st ∧
    ((Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := gi, val := tree lg lane lg 0 }] :=
  Internal.lanes_out lg gdims params bufs g s0 s1 lane pval gi h0e h0w h1w st hsz hpv hout

/-- **A group of a general lane program with a last step of its own**: it stores one value to the output, at the
index of the group: `Fv` of the halving tree over the values of its `2 ^ lg` lanes, each the fold of the update
from `0`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.lanesBodyF_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (fin : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (Fv : R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (hf : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      fin.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = Fv ρ.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBodyF lg ps bs cnt upd fin).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBodyF lg ps bs cnt upd fin).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := Fv (tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0) }] :=
  Internal.lanesBodyF_group lg cnt upd fin gdims params bufs g C U Fv hc hu hf st hsz hpv hout

/-- **A group of a general lane program**: its stores to the shared array go to different locations in every
step, and it stores one value to the output, at the index of the group: the halving tree over the values of its
`2 ^ lg` lanes, each the fold of the update from `0`. In every model. -/
theorem Lemmas.lanesBody_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBody lg ps bs cnt upd).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBody lg ps bs cnt upd).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0 }] :=
  Internal.lanesBody_group lg cnt upd gdims params bufs g C U hc hu st hsz hpv hout

/-- **A group of `sumLanes`**: in every step its stores to the shared array go to different locations, and it stores
one value to the output, at the index of the group: the sum of the halving tree over the lane values of its
`2 ^ lg` lanes. In every model. -/
theorem Lemmas.sum_group (lg : Nat) (n P : Int) (x : BufView R .real) (G g : Nat) :
    (sumLanes lg).body.RaceFree (R := R) (sumLanes lg).groupSize [G] (n, (P, ()))
      (x, ()) g () (sumLanes lg).initState ∧
    (sumLanes lg).evalGroup (R := R) (n, (P, ())) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.sum_group lg n P x G g

/-- **What a group of `sumLanes` stores**, in every model. -/
theorem Lemmas.evalGroup_sum (lg : Nat) (n P : Int) (x : BufView R .real) (G g : Nat) :
    (sumLanes lg).evalGroup (R := R) (n, (P, ())) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.evalGroup_sum lg n P x G g

/-- The stores of a launch of `sumLanes` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sum (lg : Nat) (n P : Int) (x : BufView R .real) (G : Nat) :
    (sumLanes lg).outStores (R := R) (n, (P, ())) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0) :=
  Internal.outStores_sum lg n P x G

/-- **The launch of `sumLanes` is independent**, for every input, grid of groups and output size: `Kernel.run` can
be called. -/
theorem Lemmas.sum_independent (lg : Nat) (n P : Int) (x : BufView R .real) (G m : Nat) :
    (sumLanes lg).Independent (R := R) (n, (P, ())) (x, ()) [G] m :=
  Internal.sum_independent lg n P x G m

end Reduce

end NumLean.KernelLang
