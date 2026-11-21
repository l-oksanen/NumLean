module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Reduce

/-!
# The sum through a layout of any rank

`sumLanesN lg r`: `sumLanes` for the entries of a layout over `r` axes. The lanes run over the row-major
positions `e` of the entries (`p, p + P, …` below `n`, as in `Lib/Reduce.lean`), and the entry at the position `e`
is `x[Expr.posAt e]`: its position in the layout, from its indices along the axes. For one axis this is
`x[offset + e * stride]`. The halving tree and the store of the group's sum are those of `sumLanes`
(`Reduce.levels`).

Parameters: `n`, `P`, then `3 r + 1` integers: the strides of the axes in the row-major numbering, the extents of
the axes, the offset of the layout, the strides of the layout.

The theorems are in `Lib/ReduceNLemmas.lean`.

Proof obligations of the compiled code (the kernels of the first ranks are built once, in a table): `sumLanesN8.Lemmas.eq_cached`.

`dotLanesN lg r` (two layouts, fused products) and `gemvLanesN lg r` (the group is a row of a matrix given by a
layout, its lanes run over the columns) are general lane programs (`Reduce.lanesBody`: any number of iterations
and any update per lane). More obligations of the compiled code: `dotLanesN8.Lemmas.eq_cached`,
`gemvLanesN8.Lemmas.eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- The signature of a lane program with `N` integer parameters after `n` and `P`. -/
@[reducible] def sigN (N : Nat) : Sig :=
  { params := .int :: .int :: List.replicate N Ty.int, bufs := [.real], outs := [.real] }

/-- An integer parameter of a lane program, as its steps see it: behind the local index, `n` and `P`. -/
def liftN {N : Nat} (v : Var (List.replicate N Ty.int) .int) : Var (wsig (sigN N) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The row-major position of the entry number `j` of the lane: `p + j * P`. The locals are `(j, acc, p, v)`. -/
def laneEntry (N : Nat) : Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- **The first step of a lane program over a layout**: the lane `p = g L + v` (`g` is the index of the group,
`Expr.gaxis 1 0`) adds the entries
`x[ix (p + j P)]` for `j` below the number of entries of the lane, from `0`, and stores the sum at `buf[v]`.
`ix` is the position in the buffer of the entry at a row-major position. -/
def lanesStep0 (lg N : Nat)
    (ix : Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) :
    Stmt (wsig (sigN N) [Ty.real] 0) [.real, .int, .int] :=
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

/-- The last step of a lane program: the lane `0` stores the sum of the group at `part[g]`. -/
def lanesStep1 (N : Nat) : Stmt (wsig (sigN N) [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (.icmp .lt (.var (.there (.there .here))) (.litInt 1))
    (Stmt.store (.there .here) (.gaxis 1 0) (.var .here)) Stmt.skip

/-- The signature of a lane program with the parameters `ps` and the input buffers `bs`. -/
@[reducible] def sigU (ps bs : List Ty) : Sig := { params := ps, bufs := bs, outs := [.real] }

/-- **The first step of a general lane program**: the lane `v` of the group runs `cnt` iterations of
`acc := upd`, from `0`, and stores the result at `buf[v]`. `cnt` sees the locals `(acc, p, v)` (with
`p = g L + v`, `g` the index of the group) and `upd` sees `(j, acc, p, v)`: which entries a lane adds, and how, is theirs. -/
def lanesStepU (lg : Nat) (ps bs : List Ty)
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real) :
    Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] :=
  (Stmt.assign (.there .here)
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there .here))))).seq
    ((Stmt.assign .here (.litNat 0)).seq
      ((Stmt.forRange (.litInt 0) cnt (Stmt.assign (.there .here) upd)).seq
        (Stmt.store .here (.var (.there (.there .here))) (.var .here))))

/-- The last step of a general lane program: the lane `0` stores the value of the group at `part[g]`. -/
def lanesStepV (ps bs : List Ty) : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (.icmp .lt (.var (.there (.there .here))) (.litInt 1))
    (Stmt.store (.there .here) (.gaxis 1 0) (.var .here)) Stmt.skip

/-- **A general lane program**: the first step `lanesStepU`, the halving tree, the store of the group. -/
def lanesBody (lg : Nat) (ps bs : List Ty)
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real) :
    Prog (sigU ps bs) [Ty.real] 0 [.int] :=
  Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
    ((Prog.step (lanesStepU lg ps bs cnt upd)).seq
      ((levels lg).seq ((Prog.step (lanesStepV ps bs)).seq Prog.skip))))

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The sum of the lane `p` of the entries at the positions `F e` of `x`, for the row-major positions
`e = p, p + P, …` below `n`: added in this order, from `0`. -/
def laneSumF (x : BufView R .real) (F : Int → Int) (n P p : Int) : R :=
  forLoop 0 (laneCount n P p) (fun i acc => acc + x.read (F (p + i * P))) 0

/-- The dot product of the lane `p` of the entries of two layouts (at the positions `Fx e`, `Fy e` of `x`, `y`) for
the row-major positions `e = p, p + P, …` below `n`: each product added by one fused multiply-add, from `0`. -/
def laneDotF (x y : BufView R .real) (Fx Fy : Int → Int) (n P p : Int) : R :=
  forLoop 0 (laneCount n P p) (fun i acc => ROps.fma (x.read (Fx (p + i * P))) (y.read (Fy (p + i * P))) acc) 0

/-- The lane `v` of the row `row` of a matrix-vector product: the products `A[F (row K + k)] * x[k]` for the
columns `k = v, v + L, …` below `K`, each added by one fused multiply-add, from `0`. -/
def rowLane (A x : BufView R .real) (F : Int → Int) (K L row v : Int) : R :=
  forLoop 0 (laneCount K L v) (fun i acc => ROps.fma (A.read (F (row * K + (v + i * L)))) (x.read (v + i * L)) acc) 0

end Reduce

/-- **The lane sums of the entries of a layout over `r` axes, and the halving tree of every group**: `part[g]`
is the sum of the lanes of the group `g`. Parameters: the number of entries `n`, the number of lanes `P`, then the
row-major strides of the `r` axes, their extents, the offset and the `r` strides of the layout. -/
def sumLanesN (lg r : Nat) : Kernel where
  sig := { params := .int :: .int :: List.replicate (3 * r + 1) Ty.int, bufs := [.real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body :=
    Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
      ((Prog.step (Reduce.lanesStep0 lg (3 * r + 1)
          (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) Reduce.liftN))).seq
        ((Reduce.levels lg).seq ((Prog.step (Reduce.lanesStep1 (3 * r + 1))).seq Prog.skip))))

namespace Reduce

/-- The parameters of `dotLanesN`: `n`, `P`, then `N` integers. -/
@[reducible] def psDot (N : Nat) : List Ty := .int :: .int :: List.replicate N Ty.int

/-- An integer parameter of `dotLanesN` as its steps see it: behind the local index, `n` and `P`. -/
def liftDot {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (wsig (sigU (psDot N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there (.there v))

/-- The row-major position of the entry number `j` of the lane `v` of `P` lanes: `g L + v + j P` (`g` is the index of the group). The locals are
`(j, acc, p, v)`. -/
def dotEntry (lg N : Nat) : Expr (wsig (sigU (psDot N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
  .ibin .add
    (.ibin .add (.ibin .mul (.gaxis 1 0) (.litInt (2 ^ lg))) (.var (.there (.there (.there .here)))))
    (.ibin .mul (.var .here) (.param (.there (.there .here))))

/-- The parameters of `gemvLanesN`: `K`, then `N` integers. -/
@[reducible] def psGemv (N : Nat) : List Ty := .int :: List.replicate N Ty.int

/-- An integer parameter of `gemvLanesN` as its steps see it: behind the local index and `K`. -/
def liftGemv {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (wsig (sigU (psGemv N) [.real, .real]) [Ty.real] 0).params .int :=
  .there (.there v)

/-- The column of the entry number `j` of the lane `v`: `v + j L`. The locals are `(j, acc, p, v)`. -/
def gemvCol (lg N : Nat) : Expr (wsig (sigU (psGemv N) [.real, .real]) [Ty.real] 0) [.int, .real, .int, .int] .int :=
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
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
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
  sig := { params := Reduce.psGemv (3 * r + 1), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.lanesBody lg (Reduce.psGemv (3 * r + 1)) [.real, .real]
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

/-- The lane sums of a layout over `r` axes with `2 ^ 8` lanes per group. -/
def sumLanesN8 (r : Nat) : Kernel := sumLanesN 8 r

/-- The kernels `sumLanesN8 0, …, sumLanesN8 8`, built once: a launch finds the kernel object, with its printed
source and its bound. -/
def sumLanesN8.table : Array Kernel := Array.ofFn (n := 9) fun k => sumLanesN 8 k.val

/-- `sumLanesN8 r` from the table. -/
def sumLanesN8.cached (r : Nat) : Kernel :=
  if h : r < sumLanesN8.table.size then sumLanesN8.table[r] else sumLanesN 8 r

/-- The compiled `sumLanesN8` takes the kernel from the table. -/
@[csimp] theorem sumLanesN8.Lemmas.eq_cached : @sumLanesN8 = @sumLanesN8.cached := by
  funext r
  unfold sumLanesN8 sumLanesN8.cached sumLanesN8.table
  split
  · simp
  · rfl

/-- The lane dot products of two layouts over `r` axes, with `2 ^ 8` lanes per group. -/
def dotLanesN8 (r : Nat) : Kernel := dotLanesN 8 r

/-- The kernels `dotLanesN8 0, …, dotLanesN8 8`, built once. -/
def dotLanesN8.table : Array Kernel := Array.ofFn (n := 9) fun k => dotLanesN 8 k.val

/-- `dotLanesN8 r` from the table. -/
def dotLanesN8.cached (r : Nat) : Kernel :=
  if h : r < dotLanesN8.table.size then dotLanesN8.table[r] else dotLanesN 8 r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem dotLanesN8.Lemmas.eq_cached : @dotLanesN8 = @dotLanesN8.cached := by
  funext r
  unfold dotLanesN8 dotLanesN8.cached dotLanesN8.table
  split
  · simp
  · rfl

/-- The rows of a matrix-vector product through a layout over `r` axes, with `2 ^ 8` lanes per group. -/
def gemvLanesN8 (r : Nat) : Kernel := gemvLanesN 8 r

/-- The kernels `gemvLanesN8 0, …, gemvLanesN8 8`, built once. -/
def gemvLanesN8.table : Array Kernel := Array.ofFn (n := 9) fun k => gemvLanesN 8 k.val

/-- `gemvLanesN8 r` from the table. -/
def gemvLanesN8.cached (r : Nat) : Kernel :=
  if h : r < gemvLanesN8.table.size then gemvLanesN8.table[r] else gemvLanesN 8 r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem gemvLanesN8.Lemmas.eq_cached : @gemvLanesN8 = @gemvLanesN8.cached := by
  funext r
  unfold gemvLanesN8 gemvLanesN8.cached gemvLanesN8.table
  split
  · simp
  · rfl

end NumLean.KernelLang
