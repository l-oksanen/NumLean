/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Reduce.Lanes

/-!
# Complex reductions as a fixed tree: lanes on buffers of `real[2]`

The complex counterparts of `Lib/Reduce.lean` and `Lib/Reduce/Lanes.lean`, for a device backend: a sum, a dot
product and the rows of a matrix-vector product of complex tensors, in parallel. `P = G L` lanes: `G` work-groups
of `L = 2 ^ lg` work items. A lane accumulates complex terms (a `real[2]`), from `0`, in the order of its entries;
the `L` lane values of a group go to a shared array of `real[2]` and are added, part by part, by the halving tree
of the real reductions (for `s = L / 2, …, 1` the lane `v < s` adds the value of the lane `v + s` to its own); the
lane `0` stores the value of the group at `part[g]`.

What is added to what is fixed by the number of entries, `G` and `L`, so the result does not depend on the
device. It is **not the left fold of NumLean's specification**: on floats these kernels satisfy the rounding law
(`LawfulRoundingComplexTensorRingOps`, `Complex/TensorRingOpsLemmas.lean`), not `LawfulTensorRingOps`. The
exact-order kernels are `csumK`, `cdotK`, `cgemvK` (`Complex/Lib/Dense.lean`).

The arithmetic is that of `Complex/Pair.lean`: an entry of a sum is added by `Cx.add`, a product by `Cx.muladd`,
so every part of a lane and of the tree is a chain of the real operations of NumLean's complex scalars, and their
rounding laws apply as they are.

* `Cx.Lanes.body lg ps bs cnt upd fin`: a general complex lane program: the lane `v` runs `cnt` iterations of
  `acc := upd` from `0` (`Cx.Lanes.stepU`); the tree (`Cx.Lanes.levels`); the lane `0` stores `fin` (an expression
  of the value of the tree, for instance its product with a parameter) at `part[g]` (`Cx.Lanes.stepV`);
* `csumLanesN lg r`: the entries `x[xpos e]` of a layout over `r` axes, for the row-major positions `e` of the
  lane `p = g L + v`: `p, p + P, …` below `n`;
* `cdotLanesN lg r`: the products `conj(x[xpos e]) * y[ypos e]` of two layouts over `r` axes (the first argument
  conjugated: the sesquilinear dot product of NumLean's `tensorDot`);
* `cgemvLanesN conjA lg ra rx`: the rows of a matrix-vector product: the group `g` is the row `g` of a matrix
  given by a layout over `ra` axes (`rows x cols`), its lane `v` adds the products
  `op(A[apos (g K + k)]) * x[xpos k]` for the columns `k = v, v + L, …` below `K` (`x` through a layout over `rx`
  axes; `op` conjugates when `conjA` is set), and the group stores `alpha` times the value of the tree;
* `csumLanesN8`, `cdotLanesN8`, `cgemvLanesN8`: the kernels with `2 ^ 8` lanes per group, from tables built once
  for the first ranks (a backend keeps what it knows about a kernel by the kernel object); `cgemvLanesN6`,
  `cgemvLanesN5`: the rows with `2 ^ 6` and `2 ^ 5` lanes; `cgemvLanesNc conjA lg ra rx`: `cgemvLanesN` that takes
  the kernel from the table of its number of lanes.

The specifications, on pairs (in every model): `Cx.tree` (the halving tree with `Cx.add`), `Cx.laneSumF`,
`Cx.laneDotF`, `Cx.rowLane` (the lanes, which are `Cx.laneAdd` and `Cx.laneMulAdd` of what they read, by
definition); `Cx.reduce2` (the two launches of a sum or a dot product), `Cx.reduceL` (one launch for one group,
else `reduce2`); `Cx.part` (a part of a pair by its number).

The theorems are listed in `Complex/Lib/LanesLemmas.lean` and proved in `Complex/Internal/Lanes.lean`.

Proof obligations kept here (the `@[csimp]` equations of the tables): `csumLanesN8.Lemmas.eq_cached`,
`cdotLanesN8.Lemmas.eq_cached`, `cgemvLanesN8.Lemmas.eq_cached`, `cgemvLanesN6.Lemmas.eq_cached`,
`cgemvLanesN5.Lemmas.eq_cached`, `cgemvLanesNc.Lemmas.eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The halving tree on pairs: the values of `2 ^ lg` lanes after `k` levels. The level `k` adds
(`Cx.add`: part by part), for the lanes below `2 ^ (lg - 1 - k)`, the value of the lane that far above. After
`lg` levels the lane `0` holds the value of the tree. Its parts are the real trees (`Reduce.tree`) of the parts
(`Cx.Internal.re_tree`, `im_tree`). -/
def tree (lg : Nat) (f : Nat → SmallTensor R h(2)) : Nat → Nat → SmallTensor R h(2)
  | 0, v => f v
  | k + 1, v =>
    if v < 2 ^ (lg - 1 - k) then add (tree lg f k v) (tree lg f k (v + 2 ^ (lg - 1 - k))) else tree lg f k v

/-- A lane of a sum: the pairs `rd e` for the positions `e = p, p + P, …` below `n`, added (`Cx.add`) in this
order, from `0`. -/
def laneAdd (rd : Int → SmallTensor R h(2)) (n P p : Int) : SmallTensor R h(2) :=
  forLoop 0 (Reduce.laneCount n P p) (fun i acc => add acc (rd (p + i * P))) 0

/-- A lane of a sum of products: the products `a e * b e` for the positions `e = p, p + P, …` below `n`, each
added by `Cx.muladd` in this order, from `0`. -/
def laneMulAdd (a b : Int → SmallTensor R h(2)) (n P p : Int) : SmallTensor R h(2) :=
  forLoop 0 (Reduce.laneCount n P p) (fun i acc => muladd acc (a (p + i * P)) (b (p + i * P))) 0

/-- The two launches of a reduction, on pairs: `G` groups of `2 ^ 8` lanes, the lane `p` with the value
`lane p`; the value of the group `g` is the tree over its lanes `g 2 ^ 8 + w`; then one group of `2 ^ 8` lanes adds
the values of the `G` groups (the lane `v` adds the groups `v, v + 2 ^ 8, …` below `G`) and the tree adds its
lanes. -/
def reduce2 (G : Nat) (lane : Nat → SmallTensor R h(2)) : SmallTensor R h(2) :=
  tree 8 (fun v => laneAdd (fun e => tree 8 (fun w => lane (e.toNat * 2 ^ 8 + w)) 8 0)
    (G : Int) ((2 ^ 8 : Nat) : Int) (v : Int)) 8 0

/-- The launches of a reduction, on pairs: for one group (`G = 1`) the one launch, the tree over its `2 ^ 8`
lanes; else the two launches (`reduce2`). -/
def reduceL (G : Nat) (lane : Nat → SmallTensor R h(2)) : SmallTensor R h(2) :=
  if G = 1 then tree 8 lane 8 0 else reduce2 G lane

/-- The sum of the lane `p` of the entries at the positions `F e` of `x`, for the row-major positions
`e = p, p + P, …` below `n`: added in this order, from `0`. -/
def laneSumF (x : BufView R (.vec 2)) (F : Int → Int) (n P p : Int) : SmallTensor R h(2) :=
  forLoop 0 (Reduce.laneCount n P p) (fun i acc => add acc (x.read (F (p + i * P)))) 0

/-- The dot product of the lane `p` of the entries of two layouts (at the positions `Fx e`, `Fy e` of `x`, `y`)
for the row-major positions `e = p, p + P, …` below `n`: the products `conj(x) * y`, each added by `Cx.muladd`,
from `0`. -/
def laneDotF (x y : BufView R (.vec 2)) (Fx Fy : Int → Int) (n P p : Int) : SmallTensor R h(2) :=
  forLoop 0 (Reduce.laneCount n P p)
    (fun i acc => muladd acc (conj (x.read (Fx (p + i * P)))) (y.read (Fy (p + i * P)))) 0

/-- The lane `v` of the row `row` of a matrix-vector product: the products `op(A[FA (row K + k)]) * x[Fx k]` for
the columns `k = v, v + L, …` below `K`, each added by `Cx.muladd`, from `0`; `op` conjugates when `conjA` is
set. -/
def rowLane (conjA : Bool) (A x : BufView R (.vec 2)) (FA Fx : Int → Int) (K L row v : Int) : SmallTensor R h(2) :=
  forLoop 0 (Reduce.laneCount K L v)
    (fun i acc => muladd acc (conjIf conjA (A.read (FA (row * K + (v + i * L))))) (x.read (Fx (v + i * L)))) 0

/-- The part number `c` of a pair: the real part for `c = 0`, else the imaginary part. The scalar a store of the
pair at the index `i` of an output of `real[2]` puts at `2 i + c` of its flat storage. -/
def part (c : Nat) (p : SmallTensor R h(2)) : R := if c = 0 then re p else im p

namespace Lanes

/-- The signature of a complex lane program with the parameters `ps` and the input buffers `bs`: one output of
`real[2]`. -/
@[reducible] def sigC (ps bs : List Ty) : Sig := { params := ps, bufs := bs, outs := [.vec 2] }

/-- A level of the halving tree, the step that reads: the work item `v < s` adds the value of the lane `v + s`.
The private variables are `(acc, p, v)`, the shared array is the first buffer. -/
def levelRead {S : Sig} (s : Int) : Stmt (stepSig S [Ty.vec 2] 0) [.vec 2, .int, .int] :=
  Stmt.ite (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s))
    (Stmt.assign .here (Expr.cadd (Expr.var .here)
      (Expr.load .here (Expr.ibin IBin.add (Expr.var (.there (.there .here))) (Expr.litInt s)))))
    Stmt.skip

/-- A level of the halving tree, the step that stores: the work item `v < s` stores its value at `buf[v]`. -/
def levelStore {S : Sig} (s : Int) : Stmt (stepSig S [Ty.vec 2] 0) [.vec 2, .int, .int] :=
  Stmt.ite (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s))
    (Stmt.store .here (Expr.var (.there (.there .here))) (Expr.var .here)) Stmt.skip

/-- The levels of the tree over `2 ^ lg` lanes, one after the other: the strides `2 ^ (lg - 1), …, 2, 1`. -/
def levels {S : Sig} (lg : Nat) : Prog S [Ty.vec 2] 0 [.vec 2, .int, .int] :=
  Prog.seqOf (List.ofFn fun lvl : Fin lg =>
    (Prog.step (levelRead ((2 : Int) ^ (lg - 1 - lvl.val)))).seq
      ((Prog.step (levelStore ((2 : Int) ^ (lg - 1 - lvl.val)))).seq Prog.skip))

/-- The first step of a complex lane program: the lane `v` of the group runs `cnt` iterations of
`acc := upd`, from `0`, and stores the result at `buf[v]`. `cnt` sees the locals `(acc, p, v)` (with
`p = g L + v`, `g` the index of the group) and `upd` sees `(j, acc, p, v)`: which entries a lane adds, and how, is
theirs. -/
def stepU (lg : Nat) (ps bs : List Ty)
    (cnt : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] .int)
    (upd : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.int, .vec 2, .int, .int] (.vec 2)) :
    Stmt (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] :=
  (Stmt.assign (.there .here)
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here))))).seq
    ((Stmt.assign .here (.vconst (.litNat 0))).seq
      ((Stmt.forRange (.litInt 0) cnt (Stmt.assign (.there .here) upd)).seq
        (Stmt.store .here (.var (.there (.there .here))) (.var .here))))

/-- The last step of a complex lane program: the lane `0` stores `fin`, an expression of the value of the
tree (the local `acc`), at `part[g]`. -/
def stepV (ps bs : List Ty)
    (fin : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] (.vec 2)) :
    Stmt (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] :=
  Stmt.ite (.icmp .lt (.var (.there (.there .here))) (.litInt 1))
    (Stmt.store (.there .here) (.gaxis 1 0) fin) Stmt.skip

/-- A general complex lane program: the first step `stepU`, the halving tree, the store of the group
(`stepV`). -/
def body (lg : Nat) (ps bs : List Ty)
    (cnt : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] .int)
    (upd : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.int, .vec 2, .int, .int] (.vec 2))
    (fin : Expr (stepSig (sigC ps bs) [Ty.vec 2] 0) [.vec 2, .int, .int] (.vec 2)) :
    Prog (sigC ps bs) [Ty.vec 2] 0 [.int] :=
  Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf (Ty.vec 2))
    ((Prog.step (stepU lg ps bs cnt upd)).seq
      ((levels lg).seq ((Prog.step (stepV ps bs fin)).seq Prog.skip))))

/-- The parameters of `csumLanesN` and `cdotLanesN`: `n`, `P`, then `N` integers. -/
@[reducible] def psDot (N : Nat) : List Ty := .int :: .int :: List.replicate N Ty.int

/-- An integer parameter of `csumLanesN` or `cdotLanesN` as its steps see it: behind the local index, `n` and
`P`. -/
def liftDot {N : Nat} {bs : List Ty} (v : Var (List.replicate N Ty.int) .int) :
    Var (stepSig (sigC (psDot N) bs) [Ty.vec 2] 0).params .int :=
  .there (.there (.there v))

/-- The number of entries of the lane `g L + v` of `P` lanes over `n` entries: `(n - (g L + v) + P - 1) / P`.
The locals are `(acc, p, v)`. -/
def dotCount (lg N : Nat) (bs : List Ty) : Expr (stepSig (sigC (psDot N) bs) [Ty.vec 2] 0) [.vec 2, .int, .int] .int :=
  .ibin .div
    (.ibin .sub
      (.ibin .add
        (.ibin .sub (.param (.there .here))
          (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here)))))
        (.param (.there (.there .here))))
      (.litInt 1))
    (.param (.there (.there .here)))

/-- The row-major position of the entry number `j` of the lane `v` of `P` lanes: `g L + v + j P` (`g` is the
index of the group). The locals are `(j, acc, p, v)`. -/
def dotEntry (lg N : Nat) (bs : List Ty) :
    Expr (stepSig (sigC (psDot N) bs) [Ty.vec 2] 0) [.int, .vec 2, .int, .int] .int :=
  .ibin .add
    (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there (.there .here)))))
    (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- The parameters of `cgemvLanesN`: `K`, `alpha`, then `N` integers. -/
@[reducible] def psGemv (N : Nat) : List Ty := .int :: .vec 2 :: List.replicate N Ty.int

/-- An integer parameter of `cgemvLanesN` as its steps see it: behind the local index, `K` and `alpha`. -/
def liftGemv {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (stepSig (sigC (psGemv N) [.vec 2, .vec 2]) [Ty.vec 2] 0).params .int :=
  .there (.there (.there v))

/-- The column of the entry number `j` of the lane `v`: `v + j L`. The locals are `(j, acc, p, v)`. -/
def gemvCol (lg N : Nat) :
    Expr (stepSig (sigC (psGemv N) [.vec 2, .vec 2]) [Ty.vec 2] 0) [.int, .vec 2, .int, .int] .int :=
  .ibin .add (.var (.there (.there (.there .here)))) (.ibin .mul (.var .here) (.litInt (2 ^ lg)))

end Lanes

end Cx

/-- The lane sums of the complex entries of a layout over `r` axes, and the halving tree of every group:
`part[g]` is the sum of the lanes of the group `g`. The lane `p = g L + v` adds the entries `x[xpos e]` for the
row-major positions `e = p, p + P, …` below `n`, from `0`. Parameters: the number of entries `n`, the number of
lanes `P`, then the row-major strides of the `r` axes, their extents, the offset and the `r` strides of the
layout (`Layout.ints1`). Buffer: `x`, of `real[2]`. -/
def csumLanesN (lg r : Nat) : Kernel where
  sig := { params := Cx.Lanes.psDot (3 * r + 1), bufs := [.vec 2], outs := [.vec 2] }
  shared := [.vec 2]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Cx.Lanes.body lg (Cx.Lanes.psDot (3 * r + 1)) [.vec 2] (Cx.Lanes.dotCount lg (3 * r + 1) [.vec 2])
    (Expr.cadd (Expr.var (.there .here))
      (Expr.load (.there .here)
        (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) Cx.Lanes.liftDot
          (Cx.Lanes.dotEntry lg (3 * r + 1) [.vec 2]))))
    (Expr.var .here)

/-- The lane dot products of the complex entries of two layouts over `r` axes, and the halving tree of every
group. The lane `p = g L + v` adds the products `conj(x[xpos e]) * y[ypos e]` for the row-major positions
`e = p, p + P, …` below `n`, each by `Cx.muladd`, from `0`.
Parameters: `n`, `P`, then the row-major strides of the `r` axes, their extents, the offset and the strides of
the layout of `x`, the offset and the strides of the layout of `y` (`Ops.dotInts`). Buffers: `x`, `y`, of
`real[2]`. -/
def cdotLanesN (lg r : Nat) : Kernel where
  sig := { params := Cx.Lanes.psDot (4 * r + 2), bufs := [.vec 2, .vec 2], outs := [.vec 2] }
  shared := [.vec 2]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Cx.Lanes.body lg (Cx.Lanes.psDot (4 * r + 2)) [.vec 2, .vec 2]
    (Cx.Lanes.dotCount lg (4 * r + 2) [.vec 2, .vec 2])
    (Expr.cmuladd (Expr.var (.there .here))
      (Expr.cconj (Expr.load (.there .here)
        (Expr.posAt r (4 * r + 2) 0 (2 * r) (by omega) (by omega) Cx.Lanes.liftDot
          (Cx.Lanes.dotEntry lg (4 * r + 2) [.vec 2, .vec 2]))))
      (Expr.load (.there (.there .here))
        (Expr.posAt r (4 * r + 2) 0 (3 * r + 1) (by omega) (by omega) Cx.Lanes.liftDot
          (Cx.Lanes.dotEntry lg (4 * r + 2) [.vec 2, .vec 2]))))
    (Expr.var .here)

/-- The rows of a complex matrix-vector product as lanes: the group `g` is the row `g` of a matrix given by a
layout over `ra` axes (`rows x cols`), and its lane `v` adds the products `op(A[apos (g K + k)]) * x[xpos k]` for
the columns `k = v, v + L, …` below `K`, each by `Cx.muladd`, from `0`; `op` conjugates when `conjA`
is set, and `x` is read through its layout over `rx` axes. The halving tree adds the lanes and the group stores
`alpha` times the row (`Cx.mul`) at `part[g]`. Parameters: `K`, `alpha`, then the `3 ra + 1` integers of the
layout of `A` (`Layout.ints1`), then the `3 rx + 1` integers of the layout of `x`. Buffers: `A`, `x`, of
`real[2]`. -/
def cgemvLanesN (conjA : Bool) (lg ra rx : Nat) : Kernel where
  sig := { params := Cx.Lanes.psGemv (3 * ra + 1 + (3 * rx + 1)), bufs := [.vec 2, .vec 2], outs := [.vec 2] }
  shared := [.vec 2]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Cx.Lanes.body lg (Cx.Lanes.psGemv (3 * ra + 1 + (3 * rx + 1))) [.vec 2, .vec 2]
    -- the number of columns of the lane: `(K - v + L - 1) / L`
    (.ibin .div
      (.ibin .sub
        (.ibin .add (.ibin .sub (.param (.there .here)) (.var (.there (.there .here)))) (.litInt (2 ^ lg)))
        (.litInt 1))
      (.litInt (2 ^ lg)))
    (Expr.cmuladd (Expr.var (.there .here))
      (Expr.cconjIf conjA (Expr.load (.there .here)
        (Expr.posAt ra (3 * ra + 1 + (3 * rx + 1)) 0 (2 * ra) (by omega) (by omega) Cx.Lanes.liftGemv
          (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here)))
            (Cx.Lanes.gemvCol lg (3 * ra + 1 + (3 * rx + 1)))))))
      (Expr.load (.there (.there .here))
        (Expr.posAt rx (3 * ra + 1 + (3 * rx + 1)) (3 * ra + 1) (3 * ra + 1 + 2 * rx) (by omega) (by omega)
          Cx.Lanes.liftGemv (Cx.Lanes.gemvCol lg (3 * ra + 1 + (3 * rx + 1))))))
    (Expr.cmul (Expr.param (.there (.there .here))) (Expr.var .here))

/-! ### The kernels with `2 ^ 8` lanes, built once -/

/-- The complex lane sums of a layout over `r` axes with `2 ^ 8` lanes per group. -/
def csumLanesN8 (r : Nat) : Kernel := csumLanesN 8 r

/-- The kernels `csumLanesN8 0, …, csumLanesN8 8`, built once: a launch finds the kernel object. -/
def csumLanesN8.table : Array Kernel := Cached.table 9 csumLanesN8

/-- `csumLanesN8 r` from the table. -/
def csumLanesN8.cached (r : Nat) : Kernel := Cached.get csumLanesN8.table csumLanesN8 r

/-- The compiled `csumLanesN8` takes the kernel from the table. -/
@[csimp] theorem csumLanesN8.Lemmas.eq_cached : @csumLanesN8 = @csumLanesN8.cached := Cached.Lemmas.eq_get 9 _

/-- The complex lane dot products of two layouts over `r` axes, with `2 ^ 8` lanes per group. -/
def cdotLanesN8 (r : Nat) : Kernel := cdotLanesN 8 r

/-- The kernels `cdotLanesN8 0, …, cdotLanesN8 8`, built once. -/
def cdotLanesN8.table : Array Kernel := Cached.table 9 cdotLanesN8

/-- `cdotLanesN8 r` from the table. -/
def cdotLanesN8.cached (r : Nat) : Kernel := Cached.get cdotLanesN8.table cdotLanesN8 r

/-- The compiled `cdotLanesN8` takes the kernel from the table. -/
@[csimp] theorem cdotLanesN8.Lemmas.eq_cached : @cdotLanesN8 = @cdotLanesN8.cached := Cached.Lemmas.eq_get 9 _

/-- The rows of a complex matrix-vector product through layouts over `ra` and `rx` axes, with `2 ^ 8` lanes per
group. -/
def cgemvLanesN8 (conjA : Bool) (ra rx : Nat) : Kernel := cgemvLanesN conjA 8 ra rx

/-- The kernels `cgemvLanesN8 false ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN8.tablePlain : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN8 false)

/-- The kernels `cgemvLanesN8 true ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN8.tableConj : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN8 true)

/-- `cgemvLanesN8 conjA ra rx` from the table of the flag. -/
def cgemvLanesN8.cached (conjA : Bool) (ra rx : Nat) : Kernel :=
  match conjA with
  | false => Cached.get2 cgemvLanesN8.tablePlain (cgemvLanesN8 false) ra rx
  | true => Cached.get2 cgemvLanesN8.tableConj (cgemvLanesN8 true) ra rx

/-- The compiled `cgemvLanesN8` takes the kernel from the tables. -/
@[csimp] theorem cgemvLanesN8.Lemmas.eq_cached : @cgemvLanesN8 = @cgemvLanesN8.cached := by
  funext conjA ra rx
  cases conjA <;> exact (Cached.Lemmas.get2_table2 5 3 _ ra rx).symm

/-- The rows of a complex matrix-vector product through layouts over `ra` and `rx` axes, with `2 ^ 6` lanes per
group. -/
def cgemvLanesN6 (conjA : Bool) (ra rx : Nat) : Kernel := cgemvLanesN conjA 6 ra rx

/-- The kernels `cgemvLanesN6 false ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN6.tablePlain : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN6 false)

/-- The kernels `cgemvLanesN6 true ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN6.tableConj : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN6 true)

/-- `cgemvLanesN6 conjA ra rx` from the table of the flag. -/
def cgemvLanesN6.cached (conjA : Bool) (ra rx : Nat) : Kernel :=
  match conjA with
  | false => Cached.get2 cgemvLanesN6.tablePlain (cgemvLanesN6 false) ra rx
  | true => Cached.get2 cgemvLanesN6.tableConj (cgemvLanesN6 true) ra rx

/-- The compiled `cgemvLanesN6` takes the kernel from the tables. -/
@[csimp] theorem cgemvLanesN6.Lemmas.eq_cached : @cgemvLanesN6 = @cgemvLanesN6.cached := by
  funext conjA ra rx
  cases conjA <;> exact (Cached.Lemmas.get2_table2 5 3 _ ra rx).symm

/-- The rows of a complex matrix-vector product through layouts over `ra` and `rx` axes, with `2 ^ 5` lanes per
group. -/
def cgemvLanesN5 (conjA : Bool) (ra rx : Nat) : Kernel := cgemvLanesN conjA 5 ra rx

/-- The kernels `cgemvLanesN5 false ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN5.tablePlain : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN5 false)

/-- The kernels `cgemvLanesN5 true ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def cgemvLanesN5.tableConj : Array (Array Kernel) := Cached.table2 5 3 (cgemvLanesN5 true)

/-- `cgemvLanesN5 conjA ra rx` from the table of the flag. -/
def cgemvLanesN5.cached (conjA : Bool) (ra rx : Nat) : Kernel :=
  match conjA with
  | false => Cached.get2 cgemvLanesN5.tablePlain (cgemvLanesN5 false) ra rx
  | true => Cached.get2 cgemvLanesN5.tableConj (cgemvLanesN5 true) ra rx

/-- The compiled `cgemvLanesN5` takes the kernel from the tables. -/
@[csimp] theorem cgemvLanesN5.Lemmas.eq_cached : @cgemvLanesN5 = @cgemvLanesN5.cached := by
  funext conjA ra rx
  cases conjA <;> exact (Cached.Lemmas.get2_table2 5 3 _ ra rx).symm

/-- `cgemvLanesN conjA lg ra rx` with the kernels of `2 ^ 5`, `2 ^ 6` and `2 ^ 8` lanes from their tables: the
kernel of `Ops.cgemvNewByLanesPairs`, whose number of lanes is chosen by the shape (`Ops.gemvLanesD`). -/
def cgemvLanesNc (conjA : Bool) (lg ra rx : Nat) : Kernel := cgemvLanesN conjA lg ra rx

/-- `cgemvLanesNc conjA lg ra rx` from the table of its number of lanes. -/
def cgemvLanesNc.cached (conjA : Bool) (lg ra rx : Nat) : Kernel :=
  if lg = 8 then cgemvLanesN8.cached conjA ra rx
  else if lg = 6 then cgemvLanesN6.cached conjA ra rx
  else if lg = 5 then cgemvLanesN5.cached conjA ra rx
  else cgemvLanesN conjA lg ra rx

/-- The compiled `cgemvLanesNc` takes the kernel from the table of its number of lanes. -/
@[csimp] theorem cgemvLanesNc.Lemmas.eq_cached : @cgemvLanesNc = @cgemvLanesNc.cached := by
  funext conjA lg ra rx
  unfold cgemvLanesNc.cached
  split_ifs with h8 h6 h5
  · subst h8; exact congrFun (congrFun (congrFun cgemvLanesN8.Lemmas.eq_cached conjA) ra) rx
  · subst h6; exact congrFun (congrFun (congrFun cgemvLanesN6.Lemmas.eq_cached conjA) ra) rx
  · subst h5; exact congrFun (congrFun (congrFun cgemvLanesN5.Lemmas.eq_cached conjA) ra) rx
  · rfl

end NumLean.KernelLang
