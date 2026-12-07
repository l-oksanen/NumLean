/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Run.Cached

/-!
# Reductions on a device: lanes through layouts of any rank

The lane programs of `Lib/Reduce.lean` on the entries of layouts over `r` axes. The lanes run over the row-major
positions `e` of the entries (`p, p + P, …` below `n`), and the entry at the position `e` is `x[Expr.posAt e]`:
its position in the layout, from its indices along the axes. For one axis this is `x[offset + e * stride]`. The
halving tree and the store of the group's value are those of `sumLanes` (`Reduce.levels`).

* `sumLanesN lg r`: the sum of the entries of a layout. Parameters: `n`, `P`, then `3 r + 1` integers: the strides
  of the axes in the row-major numbering, the extents of the axes, the offset of the layout, the strides of the
  layout;
* `dotLanesN lg r`: the dot product of the entries of two layouts, every product added by one fused multiply-add;
* `gemvLanesN lg r`: the group is a row of a matrix given by a layout, its lanes run over the columns, `x` is
  row-major. No operation launches it: it is the reference form of the proofs about the next one
  (`Kernel/Ops/Internal/Gemv.lean`);
* `gemvLanesAN lg ra rx`: the same with the vector through its layout and `alpha` in the kernel (below);
* `sumLanesN8`, `dotLanesN8`, `gemvLanesAN8`: the kernels with `2 ^ 8` lanes per group, from tables built once
  (`r ≤ 8`; `ra ≤ 4`, `rx ≤ 2`, `Kernel/Run/Cached.lean`); `gemvLanesAN6`, `gemvLanesAN5` with `2 ^ 6` and `2 ^ 5`
  lanes, and `gemvLanesANc lg`: `gemvLanesAN lg` from the table of its number of lanes;
* `gemvLanesN8` and its table: used by tests only.

A device launches them: `Ops.sumByLanes` and `Ops.dotByLanes` (`Kernel/Ops/Reduce.lean`) launch `sumLanesN8` and
`dotLanesN8`, `Ops.gemvNewByLanes` (`Kernel/Ops/Gemv.lean`) launches `gemvLanesANc`. The other kernels of the
reductions are in `Lib/Reduce.lean`.

`dotLanesN`, `gemvLanesN` and `gemvLanesAN` are general lane programs (`Reduce.lanesBody`, `Reduce.lanesBodyF`:
any number of iterations and any update per lane).

The theorems are in `Lib/Reduce/LanesLemmas.lean`, in the namespace `Reduce.Lemmas`. Proof obligations of the
compiled code (the kernels of the first ranks are built once, in a table): `sumLanesN8.Lemmas.eq_cached`,
`dotLanesN8.Lemmas.eq_cached`, `gemvLanesN8.Lemmas.eq_cached`, `gemvLanesAN8.Lemmas.eq_cached`,
`gemvLanesAN6.Lemmas.eq_cached`, `gemvLanesAN5.Lemmas.eq_cached`, `gemvLanesANc.Lemmas.eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- The parameters of `sumLanesN` and `dotLanesN`: `n`, `P`, then `N` integers. -/
@[reducible] def psDot (N : Nat) : List Ty := .int :: .int :: List.replicate N Ty.int

/-- The signature of a lane program with `N` integer parameters after `n` and `P`. -/
@[reducible] def sigN (N : Nat) : Sig := sigU (psDot N) [.real]

/-- An integer parameter of a lane program, as its steps see it: behind the local index, `n` and `P`. -/
def liftN {N : Nat} (v : Var (List.replicate N Ty.int) .int) : Var (stepSig (sigN N) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The row-major position of the entry number `j` of the lane: `p + j * P`. The locals are `(j, acc, p, v)`. -/
def laneEntry (N : Nat) : Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- **The first step of a lane program over a layout**: the lane `p = g L + v` (`g` is the index of the group,
`Expr.gaxis 1 0`) adds the entries
`x[ix (p + j P)]` for `j` below the number of entries of the lane, from `0`, and stores the sum at `buf[v]`.
`ix` is the position in the buffer of the entry at a row-major position. -/
def lanesStep0 (lg N : Nat)
    (ix : Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) :
    Stmt (stepSig (sigN N) [Ty.real] 0) [.real, .int, .int] :=
  (Stmt.assign (.there .here)
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here))))).seq
    ((Stmt.assign .here (.litNat 0)).seq
      ((Stmt.forRange (.litInt 0)
          (.ibin .div
            (.ibin .sub
              (.ibin .add
                (.ibin .sub (.param (.there .here)) (.var (.there .here)))
                (.param (.there (.there .here))))
              (.litInt 1))
            (.param (.there (.there .here))))
          (Stmt.assign (.there .here)
            (.rbin .add (.var (.there .here)) (.load (.there .here) (ix (laneEntry N)))))).seq
        (Stmt.store .here (.var (.there (.there .here))) (.var .here))))

/-- The last step of a lane program: the lane `0` stores the sum of the group at `part[g]` (`lanesStepV`). -/
def lanesStep1 (N : Nat) : Stmt (stepSig (sigN N) [Ty.real] 0) [.real, .int, .int] := lanesStepV (psDot N) [.real]

end Reduce

/-- **The lane sums of the entries of a layout over `r` axes, and the halving tree of every group**: `part[g]`
is the sum of the lanes of the group `g`. Parameters: the number of entries `n`, the number of lanes `P`, then the
row-major strides of the `r` axes, their extents, the offset and the `r` strides of the layout. -/
def sumLanesN (lg r : Nat) : Kernel where
  sig := { params := .int :: .int :: List.replicate (3 * r + 1) Ty.int, bufs := [.real], outs := [.real] }
  shared := [.real]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body :=
    Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
      ((Prog.step (Reduce.lanesStep0 lg (3 * r + 1)
          (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) Reduce.liftN))).seq
        ((Reduce.levels lg).seq ((Prog.step (Reduce.lanesStep1 (3 * r + 1))).seq Prog.skip))))

namespace Reduce

/-- An integer parameter of `dotLanesN` as its steps see it: behind the local index, `n` and `P`. -/
def liftDot {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (stepSig (sigU (psDot N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The row-major position of the entry number `j` of the lane `v` of `P` lanes: `g L + v + j P` (`g` is the index
of the group). The locals are `(j, acc, p, v)`. -/
def dotEntry (lg N : Nat) : Expr (stepSig (sigU (psDot N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add
    (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there (.there .here)))))
    (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- An integer parameter of `gemvLanesN` as its steps see it: behind the local index and `K`. -/
def liftGemv {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (stepSig (sigU (psC N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there v)

/-- The column of the entry number `j` of the lane `v`: `v + j L`. The locals are `(j, acc, p, v)`. -/
def gemvCol (lg N : Nat) : Expr (stepSig (sigU (psC N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add (.var (.there (.there (.there .here)))) (.ibin .mul (.var .here) (.litInt (2 ^ lg)))

end Reduce

/-- **The lane dot products of the entries of two layouts over `r` axes, and the halving tree of every group.**
The lane `p = g L + v` adds the products `x[xpos e] * y[ypos e]` for the row-major positions `e = p, p + P, …`
below `n`, each by one fused multiply-add, from `0`. Parameters: `n`, `P`, then the row-major strides of the `r`
axes, their extents, the offset and the strides of the layout of `x`, the offset and the strides of the layout of
`y`. Buffers: `x`, `y`. -/
def dotLanesN (lg r : Nat) : Kernel where
  sig := { params := Reduce.psDot (4 * r + 2), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Reduce.lanesBody lg (Reduce.psDot (4 * r + 2)) [.real, .real]
    -- the number of entries of the lane: `(n - (g L + v) + P - 1) / P`
    (.ibin .div
      (.ibin .sub
        (.ibin .add
          (.ibin .sub (.param (.there .here))
            (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here)))))
          (.param (.there (.there .here))))
        (.litInt 1))
      (.param (.there (.there .here))))
    (Lib.fma.call
      (Expr.load (.there .here)
          (Expr.posAt r (4 * r + 2) 0 (2 * r) (by omega) (by omega) Reduce.liftDot (Reduce.dotEntry lg (4 * r + 2))),
        Expr.load (.there (.there .here))
          (Expr.posAt r (4 * r + 2) 0 (3 * r + 1) (by omega) (by omega) Reduce.liftDot (Reduce.dotEntry lg (4 * r + 2))),
        Expr.var (.there .here), PUnit.unit))

/-- **The rows of a matrix-vector product as lanes**: the group `g` is the row `g` of a matrix given by a layout
over `r` axes (`rows x cols`), and its lane `v` adds the products `A[apos (g K + k)] * x[k]` for the columns
`k = v, v + L, …` below `K`, each by one fused multiply-add, from `0`; the halving tree adds the lanes and the
group stores the row at `part[g]`. `x` is row-major. Parameters: `K`, then the row-major strides of the `r` axes,
their extents, the offset and the strides of the layout of `A`. Buffers: `A`, `x`. -/
def gemvLanesN (lg r : Nat) : Kernel where
  sig := { params := Reduce.psC (3 * r + 1), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Reduce.lanesBody lg (Reduce.psC (3 * r + 1)) [.real, .real]
    -- the number of columns of the lane: `(K - v + L - 1) / L`
    (.ibin .div
      (.ibin .sub
        (.ibin .add (.ibin .sub (.param (.there .here)) (.var (.there (.there .here)))) (.litInt (2 ^ lg)))
        (.litInt 1))
      (.litInt (2 ^ lg)))
    (Lib.fma.call
      (Expr.load (.there .here)
          (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) Reduce.liftGemv
            (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here)))
              (Reduce.gemvCol lg (3 * r + 1)))),
        Expr.load (.there (.there .here)) (Reduce.gemvCol lg (3 * r + 1)),
        Expr.var (.there .here), PUnit.unit))

/-! ## The matrix-vector product with the vector through its layout and the scaling in the kernel

`gemvLanesN lg r` computes the rows of `A x` for a row-major `x`: an operation that takes `x`
through a layout gathers it first (a launch), and one that returns `alpha * A x` scales the rows afterwards
(another launch). `gemvLanesAN lg ra rx` is the same lane program with both inside:

* the group `g` is the row `g` of a matrix given by a layout over `ra` axes (`rows x cols`), and its lane `v` adds
  the products `A[apos (g K + k)] * x[xpos k]` for the columns `k = v, v + L, …` below `K`, each by one fused
  multiply-add, from `0`: **`x` is read through its layout** over `rx` axes;
* the halving tree adds the lanes, and the group stores **`alpha` times the row** at `part[g]`.

So `alpha * A x` through layouts is one launch. The entries are those of the three launches, bit for bit: the
same lanes, the same tree, the same product with `alpha` (`Ops.Internal.gemvNewByLanes_eq`, `Ops/Internal/Gemv.lean`).

Parameters: `K`, `alpha`, then the `3 ra + 1` integers of the layout of `A` (`Layout.ints1`), then the
`3 rx + 1` integers of the layout of `x`. Buffers: `A`, `x`.

The program is `Reduce.lanesBodyF` with the last step `alpha * acc`; a lane is `Reduce.rowLaneX`.
-/

namespace Reduce

/-- The parameters of `gemvLanesAN`: `K`, `alpha`, then `N` integers. -/
@[reducible] def psGemvA (N : Nat) : List Ty := .int :: .real :: List.replicate N Ty.int

/-- An integer parameter of `gemvLanesAN` as its steps see it: behind the local index, `K` and `alpha`. -/
def liftGemvA {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (stepSig (sigU (psGemvA N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The column of the entry number `j` of the lane `v`: `v + j L`. The locals are `(j, acc, p, v)`. -/
def gemvColA (lg N : Nat) :
    Expr (stepSig (sigU (psGemvA N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add (.var (.there (.there (.there .here)))) (.ibin .mul (.var .here) (.litInt (2 ^ lg)))

end Reduce

/-- **The rows of `alpha * A x` as lanes, through the layouts of `A` and of `x`**: the group `g` is the row `g`
of a matrix given by a layout over `ra` axes (`rows x cols`), and its lane `v` adds the products
`A[apos (g K + k)] * x[xpos k]` for the columns `k = v, v + L, …` below `K`, each by one fused multiply-add, from
`0`; `x` is read through its layout over `rx` axes. The halving tree adds the lanes and the group stores `alpha`
times the row at `part[g]`. Parameters: `K`, `alpha`, then the `3 ra + 1` integers of the layout of `A`
(`Layout.ints1`), then the `3 rx + 1` integers of the layout of `x`. Buffers: `A`, `x`. -/
def gemvLanesAN (lg ra rx : Nat) : Kernel where
  sig := { params := Reduce.psGemvA (3 * ra + 1 + (3 * rx + 1)), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  sharedSizes := [2 ^ lg]
  groupAxes := [2 ^ lg]
  body := Reduce.lanesBodyF lg (Reduce.psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real]
    -- the number of columns of the lane: `(K - v + L - 1) / L`
    (.ibin .div
      (.ibin .sub
        (.ibin .add (.ibin .sub (.param (.there .here)) (.var (.there (.there .here)))) (.litInt (2 ^ lg)))
        (.litInt 1))
      (.litInt (2 ^ lg)))
    (Lib.fma.call
      (Expr.load (.there .here)
          (Expr.posAt ra (3 * ra + 1 + (3 * rx + 1)) 0 (2 * ra) (by omega) (by omega) Reduce.liftGemvA
            (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here)))
              (Reduce.gemvColA lg (3 * ra + 1 + (3 * rx + 1))))),
        Expr.load (.there (.there .here))
          (Expr.posAt rx (3 * ra + 1 + (3 * rx + 1)) (3 * ra + 1) (3 * ra + 1 + 2 * rx) (by omega) (by omega)
            Reduce.liftGemvA (Reduce.gemvColA lg (3 * ra + 1 + (3 * rx + 1)))),
        Expr.var (.there .here), PUnit.unit))
    (.rbin .mul (.param (.there (.there .here))) (.var .here))

/-- The rows of `alpha * A x` through layouts over `ra` and `rx` axes, with `2 ^ 8` lanes per group. -/
def gemvLanesAN8 (ra rx : Nat) : Kernel := gemvLanesAN 8 ra rx

/-- The kernels `gemvLanesAN8 ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def gemvLanesAN8.table : Array (Array Kernel) := Cached.table2 5 3 gemvLanesAN8

/-- `gemvLanesAN8 ra rx` from the table. -/
def gemvLanesAN8.cached (ra rx : Nat) : Kernel := Cached.get2 gemvLanesAN8.table gemvLanesAN8 ra rx

/-- The compiled `gemvLanesAN8` takes the kernel from the table. -/
@[csimp] theorem gemvLanesAN8.Lemmas.eq_cached : @gemvLanesAN8 = @gemvLanesAN8.cached :=
  funext fun ra => funext fun rx => (Cached.Lemmas.get2_table2 5 3 gemvLanesAN8 ra rx).symm

/-- The rows of `alpha * A x` through layouts over `ra` and `rx` axes, with `2 ^ 6` lanes per group. -/
def gemvLanesAN6 (ra rx : Nat) : Kernel := gemvLanesAN 6 ra rx

/-- The kernels `gemvLanesAN6 ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def gemvLanesAN6.table : Array (Array Kernel) := Cached.table2 5 3 gemvLanesAN6

/-- `gemvLanesAN6 ra rx` from the table. -/
def gemvLanesAN6.cached (ra rx : Nat) : Kernel := Cached.get2 gemvLanesAN6.table gemvLanesAN6 ra rx

/-- The compiled `gemvLanesAN6` takes the kernel from the table. -/
@[csimp] theorem gemvLanesAN6.Lemmas.eq_cached : @gemvLanesAN6 = @gemvLanesAN6.cached :=
  funext fun ra => funext fun rx => (Cached.Lemmas.get2_table2 5 3 gemvLanesAN6 ra rx).symm

/-- The rows of `alpha * A x` through layouts over `ra` and `rx` axes, with `2 ^ 5` lanes per group. -/
def gemvLanesAN5 (ra rx : Nat) : Kernel := gemvLanesAN 5 ra rx

/-- The kernels `gemvLanesAN5 ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once. -/
def gemvLanesAN5.table : Array (Array Kernel) := Cached.table2 5 3 gemvLanesAN5

/-- `gemvLanesAN5 ra rx` from the table. -/
def gemvLanesAN5.cached (ra rx : Nat) : Kernel := Cached.get2 gemvLanesAN5.table gemvLanesAN5 ra rx

/-- The compiled `gemvLanesAN5` takes the kernel from the table. -/
@[csimp] theorem gemvLanesAN5.Lemmas.eq_cached : @gemvLanesAN5 = @gemvLanesAN5.cached :=
  funext fun ra => funext fun rx => (Cached.Lemmas.get2_table2 5 3 gemvLanesAN5 ra rx).symm

/-- **`gemvLanesAN lg ra rx` with the kernels of `2 ^ 5`, `2 ^ 6` and `2 ^ 8` lanes from their tables**: the kernel
of `Ops.gemvNewByLanes`, whose number of lanes is chosen by the shape (`Ops.gemvLanesD`). -/
def gemvLanesANc (lg ra rx : Nat) : Kernel := gemvLanesAN lg ra rx

/-- `gemvLanesANc lg ra rx` from the table of its number of lanes. -/
def gemvLanesANc.cached (lg ra rx : Nat) : Kernel :=
  if lg = 8 then gemvLanesAN8.cached ra rx
  else if lg = 6 then gemvLanesAN6.cached ra rx
  else if lg = 5 then gemvLanesAN5.cached ra rx
  else gemvLanesAN lg ra rx

/-- The compiled `gemvLanesANc` takes the kernel from the table of its number of lanes. -/
@[csimp] theorem gemvLanesANc.Lemmas.eq_cached : @gemvLanesANc = @gemvLanesANc.cached := by
  funext lg ra rx
  unfold gemvLanesANc.cached
  split_ifs with h8 h6 h5
  · subst h8; exact (congrFun (congrFun gemvLanesAN8.Lemmas.eq_cached ra) rx)
  · subst h6; exact (congrFun (congrFun gemvLanesAN6.Lemmas.eq_cached ra) rx)
  · subst h5; exact (congrFun (congrFun gemvLanesAN5.Lemmas.eq_cached ra) rx)
  · rfl

/-! ## The kernels built once -/

/-- The lane sums of a layout over `r` axes with `2 ^ 8` lanes per group. -/
def sumLanesN8 (r : Nat) : Kernel := sumLanesN 8 r

/-- The kernels `sumLanesN8 0, …, sumLanesN8 8`, built once: a launch finds the kernel object, with its printed
source and its bound. -/
def sumLanesN8.table : Array Kernel := Cached.table 9 sumLanesN8

/-- `sumLanesN8 r` from the table. -/
def sumLanesN8.cached (r : Nat) : Kernel := Cached.get sumLanesN8.table sumLanesN8 r

/-- The compiled `sumLanesN8` takes the kernel from the table. -/
@[csimp] theorem sumLanesN8.Lemmas.eq_cached : @sumLanesN8 = @sumLanesN8.cached := Cached.Lemmas.eq_get 9 _

/-- The lane dot products of two layouts over `r` axes, with `2 ^ 8` lanes per group. -/
def dotLanesN8 (r : Nat) : Kernel := dotLanesN 8 r

/-- The kernels `dotLanesN8 0, …, dotLanesN8 8`, built once. -/
def dotLanesN8.table : Array Kernel := Cached.table 9 dotLanesN8

/-- `dotLanesN8 r` from the table. -/
def dotLanesN8.cached (r : Nat) : Kernel := Cached.get dotLanesN8.table dotLanesN8 r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem dotLanesN8.Lemmas.eq_cached : @dotLanesN8 = @dotLanesN8.cached := Cached.Lemmas.eq_get 9 _

/-- The rows of a matrix-vector product through a layout over `r` axes, with `2 ^ 8` lanes per group. Used by
tests only. -/
def gemvLanesN8 (r : Nat) : Kernel := gemvLanesN 8 r

/-- The kernels `gemvLanesN8 0, …, gemvLanesN8 8`, built once. -/
def gemvLanesN8.table : Array Kernel := Cached.table 9 gemvLanesN8

/-- `gemvLanesN8 r` from the table. -/
def gemvLanesN8.cached (r : Nat) : Kernel := Cached.get gemvLanesN8.table gemvLanesN8 r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem gemvLanesN8.Lemmas.eq_cached : @gemvLanesN8 = @gemvLanesN8.cached := Cached.Lemmas.eq_get 9 _

end NumLean.KernelLang
