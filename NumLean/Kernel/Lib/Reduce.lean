module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Steps

/-!
# Reductions: the sum and the dot product as a fixed tree

`P = G L` **lanes**: `G` work-groups of `L = 2 ^ lg` work items. The lane `p = g L + v` adds the entries
`p, p + P, p + 2 P, …` below `n` in this order, from `0` (in every step all lanes read one contiguous block of `P`
entries). The `L` lane sums of a group go to shared memory and are added by the halving tree: for
`s = L / 2, …, 1` the lane `v < s` adds the sum of the lane `v + s` to its own; the group stores the sum of the
lane `0` at `part[g]`.

* `sumLanes lg`: the entries are `x[i]`.
* `dotLanes lg`: the entries are `x[i] * y[i]`, each added by one fused multiply-add.

A sum or a dot product is two launches: the lanes over `G` groups, then `sumLanes` over one group on the `G`
partial sums. What is added to what is fixed by `n`, `G` and `L`, so the result does not depend on the device.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The lane sums of `x` and the halving tree of every group: `part[g]` is the sum of the lanes of the group `g`.
`n` is the number of entries and `P` the number of lanes (`groups * 2 ^ lg`). -/
def sumLanes (lg : Nat) : Kernel :=
  workgroup% (n P : int) [x] -> [part] shared [buf[2 ^ lg]] items [v < 2 ^ lg] groups [g] =>
    let p := g * ↑(2 ^ lg) + v
    let mut acc : real := 0
    for j in [0 : (n - p + P - 1) / P] do
      acc := acc + x[p + j * P]
    buf[v] := acc
    syncgroup
    -- the halving tree: a level adds the upper half of the first `2 s` lane sums onto the lower half. A work item
    -- keeps its sum in `acc`; a step either reads the shared array or stores to it
    for% lvl in [0:lg] do
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        acc := acc + buf[v + ↑(2 ^ (lg - 1 - lvl))]
      syncgroup
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        buf[v] := acc
      syncgroup
    if v < 1 then
      part[g] := acc

/-- The lane sums of the products `x[i] * y[i]`, each added by one fused multiply-add, and the halving tree of
every group. -/
def dotLanes (lg : Nat) : Kernel :=
  workgroup% (n P : int) [x, y] -> [part] shared [buf[2 ^ lg]] items [v < 2 ^ lg] groups [g] =>
    let p := g * ↑(2 ^ lg) + v
    let mut acc : real := 0
    for j in [0 : (n - p + P - 1) / P] do
      acc := fma(x[p + j * P], y[p + j * P], acc)
    buf[v] := acc
    syncgroup
    -- the halving tree: a level adds the upper half of the first `2 s` lane sums onto the lower half. A work item
    -- keeps its sum in `acc`; a step either reads the shared array or stores to it
    for% lvl in [0:lg] do
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        acc := acc + buf[v + ↑(2 ^ (lg - 1 - lvl))]
      syncgroup
      if v < ↑(2 ^ (lg - 1 - lvl)) then
        buf[v] := acc
      syncgroup
    if v < 1 then
      part[g] := acc

derive_steps sumLanes
derive_steps dotLanes

namespace Reduce

/-- A level of the halving tree, the step that reads: the work item `v < s` adds the sum of the lane `v + s`. The
private variables are `(acc, p, v)`, the shared array is the first buffer. -/
def levelRead {S : Sig} (s : Int) : Stmt (wsig S [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s))
    (Stmt.assign .here (Expr.rbin RBin.add (Expr.var .here)
      (Expr.loadN .here [Expr.ibin IBin.add (Expr.var (.there (.there .here))) (Expr.litInt s)])))
    Stmt.skip

/-- A level of the halving tree, the step that stores: the work item `v < s` stores its sum at `buf[v]`. -/
def levelStore {S : Sig} (s : Int) : Stmt (wsig S [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s))
    (Stmt.store .here (Expr.var (.there (.there .here))) (Expr.var .here)) Stmt.skip

/-- The levels of the tree over `2 ^ lg` lanes, one after the other: the strides `2 ^ (lg - 1), …, 2, 1`. -/
def levels {S : Sig} (lg : Nat) : Prog S [Ty.real] 0 [.real, .int, .int] :=
  Prog.seqOf (List.ofFn fun lvl : Fin lg =>
    (Prog.step (levelRead ((2 : Int) ^ (lg - 1 - lvl.val)))).seq
      ((Prog.step (levelStore ((2 : Int) ^ (lg - 1 - lvl.val)))).seq Prog.skip))

variable {R : Type} [ROps R]

/-- **The halving tree**: the sums of `2 ^ lg` lanes after `k` levels. The level `k` adds, for the lanes below
`2 ^ (lg - 1 - k)`, the sum of the lane that far above. After `lg` levels the lane `0` holds the sum of the
tree. -/
def tree (lg : Nat) (f : Nat → R) : Nat → Nat → R
  | 0, v => f v
  | k + 1, v => if v < 2 ^ (lg - 1 - k) then tree lg f k v + tree lg f k (v + 2 ^ (lg - 1 - k)) else tree lg f k v

/-- The number of entries of the lane `p` of `P` lanes over `n` entries: `p, p + P, …` below `n`. -/
def laneCount (n P p : Int) : Nat := ((n - p + P - 1).tdiv P).toNat

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The sum of the lane `p`: the entries `x[p], x[p + P], …` added in this order, from `0`. -/
def laneSum (x : BufView R .real) (n P p : Int) : R :=
  forLoop 0 (laneCount n P p) (fun i acc => acc + x.read (p + i * P)) 0

/-- The dot product of the lane `p`: the products `x[i] * y[i]` for `i = p, p + P, …`, each added by one fused
multiply-add, from `0`. -/
def laneDot (x y : BufView R .real) (n P p : Int) : R :=
  forLoop 0 (laneCount n P p) (fun i acc => ROps.fma (x.read (p + i * P)) (y.read (p + i * P)) acc) 0

/-- The index of the group `g` of a grid of `G` groups along its axis. -/
def gidx (G g : Nat) : Int := ((g / 1 % G : Nat) : Int)

end Reduce

/-- The body of `sumLanes`: the lane sums, the levels of the tree, the store of the group's sum. -/
theorem sumLanes.body_eq' (lg : Nat) :
    (sumLanes lg).body =
      Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step (sumLanes.step0 lg)).seq
          ((Reduce.levels lg).seq ((Prog.step (sumLanes.step1 lg)).seq Prog.skip)))) := rfl

/-- The body of `dotLanes`. -/
theorem dotLanes.body_eq' (lg : Nat) :
    (dotLanes lg).body =
      Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step (dotLanes.step0 lg)).seq
          ((Reduce.levels lg).seq ((Prog.step (dotLanes.step1 lg)).seq Prog.skip)))) := rfl

end NumLean.KernelLang
