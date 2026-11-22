module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.ReduceN

/-!
# The matrix-vector product as lanes, with the vector through its layout and the scaling in the kernel

`gemvLanesN lg r` (`Lib/ReduceN.lean`) computes the rows of `A x` for a row-major `x`: an operation that takes `x`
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

* `Reduce.lanesStepF`, `Reduce.lanesBodyF`: a general lane program whose last step stores an expression `fin` of
  the value of the tree;
* `Reduce.rowLaneX`: the specification of a lane (it is `Reduce.rowLane` when `x` is read at `k`);
* `gemvLanesAN8 ra rx`: the kernels with `2 ^ 8` lanes per group, from a table built once for `ra ≤ 4`, `rx ≤ 2`.

The theorems are in `Lib/GemvLanesALemmas.lean`, proved in `Lib/Internal/GemvLanesA.lean`.

Proof obligation kept here: `gemvLanesAN8.Lemmas.eq_cached` (the `@[csimp]` equation of the table).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- **The last step of a lane program that stores an expression of the value of the tree**: the lane `0` stores
`fin` (which sees the locals `(acc, p, v)`, `acc` the value of the tree) at `part[g]`. -/
def lanesStepF (ps bs : List Ty) (fin : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real) :
    Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (.icmp .lt (.var (.there (.there .here))) (.litInt 1))
    (Stmt.store (.there .here) (.gaxis 1 0) fin) Stmt.skip

/-- **A general lane program with a last step of its own**: the first step `lanesStepU`, the halving tree, the
store of `fin` of the value of the group (`lanesStepF`). -/
def lanesBodyF (lg : Nat) (ps bs : List Ty)
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (fin : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real) :
    Prog (sigU ps bs) [Ty.real] 0 [.int] :=
  Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
    ((Prog.step (lanesStepU lg ps bs cnt upd)).seq
      ((levels lg).seq ((Prog.step (lanesStepF ps bs fin)).seq Prog.skip))))

/-- The parameters of `gemvLanesAN`: `K`, `alpha`, then `N` integers. -/
@[reducible] def psGemvA (N : Nat) : List Ty := .int :: .real :: List.replicate N Ty.int

/-- An integer parameter of `gemvLanesAN` as its steps see it: behind the local index, `K` and `alpha`. -/
def liftGemvA {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (wsig (sigU (psGemvA N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The column of the entry number `j` of the lane `v`: `v + j L`. The locals are `(j, acc, p, v)`. -/
def gemvColA (lg N : Nat) :
    Expr (wsig (sigU (psGemvA N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add (.var (.there (.there (.there .here)))) (.ibin .mul (.var .here) (.litInt (2 ^ lg)))

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The lane `v` of the row `row` of a matrix-vector product with `x` through a layout: the products
`A[FA (row K + k)] * x[Fx k]` for the columns `k = v, v + L, …` below `K`, each added by one fused multiply-add,
from `0`. -/
def rowLaneX (A x : BufView R .real) (FA Fx : Int → Int) (K L row v : Int) : R :=
  forLoop 0 (laneCount K L v)
    (fun i acc => ROps.fma (A.read (FA (row * K + (v + i * L)))) (x.read (Fx (v + i * L))) acc) 0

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
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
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

/-- The kernels `gemvLanesAN8 ra rx` for `ra ≤ 4`, `rx ≤ 2`, built once: the entry `(ra, rx)` is at
`ra * 3 + rx`. -/
def gemvLanesAN8.table : Array Kernel :=
  Array.ofFn (n := 15) fun k => gemvLanesAN 8 (k.val / 3) (k.val % 3)

/-- `gemvLanesAN8 ra rx` from the table. -/
def gemvLanesAN8.cached (ra rx : Nat) : Kernel :=
  if h : ra < 5 ∧ rx < 3 then
    gemvLanesAN8.table[ra * 3 + rx]'(by
      have : gemvLanesAN8.table.size = 15 := by simp [gemvLanesAN8.table]
      omega)
  else gemvLanesAN 8 ra rx

/-- The compiled `gemvLanesAN8` takes the kernel from the table. -/
@[csimp] theorem gemvLanesAN8.Lemmas.eq_cached : @gemvLanesAN8 = @gemvLanesAN8.cached := by
  funext ra rx
  unfold gemvLanesAN8 gemvLanesAN8.cached
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    simp only [gemvLanesAN8.table, Array.getElem_ofFn]
    have e2 : (ra * 3 + rx) / 3 = ra := by omega
    have e3 : (ra * 3 + rx) % 3 = rx := by omega
    rw [e2, e3]
  · rfl

end NumLean.KernelLang
