/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.MapReduce
public import NumLean.Kernel.Lib.Reduce.Lanes

/-!
# The sum of an element-wise map by lanes, the tree at the loads (`MapExpr.sumLanesN`)

`MapExpr.sumLanesN k lg r`: **the lane sums of the tree `k` at the entries of a layout of `r` axes, and the
halving tree of every group**: the lane `p = g L + v` (`L = 2 ^ lg`) adds `k(x[pos e])` for the row-major positions
`e = p, p + P, …` below `n`, in this order, from `0`, the tree evaluated at the load; the halving tree adds the
lanes and the group stores its sum at `part[g]`. That is `sumLanesN` (`Lib/Reduce/Lanes.lean`) of the tensor of the
tree at the entries of the layout (what `MapExpr.gmapN` stores), read through the identity layout: the same
additions in the same order, without the fresh tensor of the gather (`Ops.Lemmas.mapSumByLanes_eq`,
`Kernel/Ops/MapSumLemmas.lean`). A device launches it (`Ops.mapSumByLanes`, `Kernel/Ops/MapSum.lean`); the other
kernels of the reductions are in `Lib/Reduce.lean`.

Parameters: `n`, `P`, then the row-major strides of the `r` axes, their extents, the offset and the strides of
the layout (the `3 r + 1` integers of `sumLanesN`), then the parameters and the literals of the tree. Buffer: `x`.

`MapExpr.sumLanesFam k r` (`lg = 8`), `sumLanesFamTable`, `sumLanesFamCached`: the kernels of a tree by the number
of axes, each built when it is first read (`LazyCached`, `Lib/MapLayout.lean`).

The definitions before the kernel (`sumPs`, `sumW`, `sumInt`, `sumReal`, `sumPar`, `sumEntry`, `sumCnt`, `sumUpd`)
are its parameters and the count and the update of a lane; `sumParams` is the values of the parameters, and
`laneMapSumF` the value of a lane (the specification side).

The theorems are in `Lib/MapSumLemmas.lean`, proved in `Lib/Internal/MapSum.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang

variable {K : Type} {nparam : Nat}

/-! ### The parameters of `sumLanesN`, and the count and the update of a lane

What the kernel `sumLanesN` below is built from: its parameters, how its steps reach them, and the two
expressions it hands to the lane program `Reduce.lanesBody`. -/

/-- The parameters of `sumLanesN k lg r`: `n`, `P`, the `3 r + 1` integers of the layout, the parameters and the
literals of the tree. -/
@[reducible] def sumPs (k : MapExpr K 1 nparam) (r : Nat) : List Ty :=
  Reduce.psDot (3 * r + 1) ++ List.replicate (nparam + k.nlits) Ty.real

/-- The context of the steps of `sumLanesN k lg r`. -/
@[reducible] def sumW (k : MapExpr K 1 nparam) (r : Nat) : Sig := stepSig (Reduce.sigU (k.sumPs r) [.real]) [Ty.real] 0

/-- An integer of the layout as the steps of `sumLanesN` see it: behind the local index, `n` and `P`. -/
def sumInt (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (3 * r + 1) Ty.int) .int) :
    Var (k.sumW r).params .int :=
  .there (.there (.there (Var.inl v)))

/-- A real parameter of `sumLanesN` (a parameter or a literal of the tree), as the steps see it. -/
def sumReal (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (nparam + k.nlits) Ty.real) .real) :
    Var (k.sumW r).params .real :=
  .there (.there (.there (Var.inr _ v)))

/-- The real parameter `j` of `sumLanesN` (`0` beyond them). -/
def sumPar (k : MapExpr K 1 nparam) (r : Nat) (j : Nat) : Expr (k.sumW r) [.int, .real, .int, .int] .real :=
  if h : j < nparam + k.nlits then .param (k.sumReal r (rvar _ j h)) else .litNat 0

/-- The row-major position of the entry number `j` of the lane `v`: `g L + v + j P`. The locals are
`(j, acc, p, v)`. -/
def sumEntry (k : MapExpr K 1 nparam) (lg r : Nat) : Expr (k.sumW r) [.int, .real, .int, .int] .int :=
  .ibin .add
    (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there (.there .here)))))
    (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- The number of entries of the lane `v`: `(n - (g L + v) + P - 1) / P`. The locals are `(acc, p, v)`. -/
def sumCnt (k : MapExpr K 1 nparam) (lg r : Nat) : Expr (k.sumW r) [.real, .int, .int] .int :=
  .ibin .div
    (.ibin .sub
      (.ibin .add
        (.ibin .sub (.param (.there .here))
          (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here)))))
        (.param (.there (.there .here))))
      (.litInt 1))
    (.param (.there (.there .here)))

/-- The update of a lane: `acc + k(x[pos e])`, the tree at the entry at the row-major position `e = sumEntry`. -/
def sumUpd (k : MapExpr K 1 nparam) (lg r : Nat) : Expr (k.sumW r) [.int, .real, .int, .int] .real :=
  .rbin .add (.var (.there .here))
    (k.toIR (fun _ => .load (.there .here)
        (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) (k.sumInt r) (k.sumEntry lg r)))
      (k.sumPar r) 0)

/-! ### The kernel `sumLanesN` and its family -/

/-- **The lane sums of the tree `k` at the entries of a layout of `r` axes, and the halving tree of every group**:
the lane `p = g L + v` adds `k(x[pos e])` for the row-major positions `e = p, p + P, …` below `n`, from `0`, and
the group stores the halving tree of its lanes at `part[g]`. -/
def sumLanesN (k : MapExpr K 1 nparam) (lg r : Nat) : Kernel where
  sig := Reduce.sigU (k.sumPs r) [.real]
  shared := [.real]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Reduce.lanesBody lg (k.sumPs r) [.real] (k.sumCnt lg r) (k.sumUpd lg r)

/-- The kernels `sumLanesN k 8 r` of a tree, a family indexed by the number of axes. -/
def sumLanesFam (k : MapExpr K 1 nparam) (r : Nat) : Kernel := k.sumLanesN 8 r

/-- The kernels `sumLanesFam k 0, …, sumLanesFam k 4`, each built when it is first read. -/
def sumLanesFamTable (k : MapExpr K 1 nparam) : Array (Thunk Kernel) := LazyCached.table 5 k.sumLanesFam

/-- `sumLanesFam k r` from its table. -/
@[inline] def sumLanesFamCached (k : MapExpr K 1 nparam) (r : Nat) : Kernel :=
  LazyCached.get k.sumLanesFamTable k.sumLanesFam r

/-- The parameters of `sumLanesN k lg r`: `n`, `P`, the integers `f` of the layout, the parameters of the tree. -/
def sumParams {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
    [NumLean.SmallTensorOps R Rt] [Zero R] (k : MapExpr R 1 nparam) (r : Nat) (n P : Int) (f : Nat → Int)
    (params : Fin nparam → R) : Env R (k.sumPs r) :=
  (n, (P, Env.append (Env.ints f (3 * r + 1)) (k.kernelParams params)))

end NumLean.MapExpr

namespace NumLean.MapExpr

open NumLean.KernelLang

variable {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
  [NumLean.SmallTensorOps R Rt] {nparam : Nat}

/-- **The lane `p` of the sum of the tree `k` at the entries `x[F e]`**, for the row-major positions
`e = p, p + P, …` below `n`: added in this order, from `0`. It is `Reduce.laneSumF` of the values of the tree. -/
def laneMapSumF (k : MapExpr R 1 nparam) (params : Fin nparam → R) (x : BufView R .real) (F : Int → Int)
    (n P p : Int) : R :=
  forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + k.eval (fun _ => x.read (F (p + i * P))) params) 0

end NumLean.MapExpr
