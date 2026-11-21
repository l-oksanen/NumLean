module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.ReduceN

/-!
# Reductions for the host: the lanes over contiguous memory

The reductions of `Lib/Reduce.lean` and `Lib/ReduceN.lean` are written for a device: a lane is a work item that
walks the whole array with the stride `P`. Run one work item after the other, that is `2 ^ lg` passes over the
array, each with a large stride. The kernels here compute **a lane-and-tree sum of the same kind, in an order of
the loops that a host runs fast**: the group runs one loop over the blocks of `L = 2 ^ lg` consecutive entries,
and in a block the work item `v` adds the entry number `v` of the block to its sum. On the host a private variable
is an array with one entry per work item and a step is a loop over the work items, so a block is one loop of `L`
iterations over consecutive memory, which a C compiler turns into vector additions; the lane `v` of the group
still adds the entries `v, v + L, v + 2 L, …` in this order, from `0`.

```
   entries      0 1 2 … L-1 | L L+1 … 2L-1 | 2L …          | … n-1
   work item    0 1 2 … L-1 | 0 1   … L-1  | 0  …          | 0 1 …
                 one step      one step       one step        the last step: the items whose entry is below n
```

The program of a group (`Reduce.chunkBody`):

1. a loop of the group over the whole blocks; its step is the update of `acc` by every work item (there are two
   such loops, of which one runs: see below);
2. one step for the block that is not whole: the work items whose entry exists (`tc`) run the update once more,
   and every work item stores its sum at `buf[v]`;
3. the halving tree over the `L` sums in shared memory (`Reduce.levels`, of `Lib/Reduce.lean`), and the store of
   the sum of the group at `part[g]` (`Reduce.lanesStepV`).

* `sumChunkN lg r`: the sum of the entries of a layout over `r` axes: the lane `v` adds `x[pos (v + j L)]`;
* `dotChunkN lg r`: the dot product of the entries of two layouts, every product added by one fused
  multiply-add: the per-term operation of `dotLanesN`;
* `gemvChunkN lg r`: the group `g` is the row `g` of a matrix given by a layout, its lanes run over the columns:
  the lanes of `gemvLanesN`, so a group stores what a group of `gemvLanesN` stores.

**A contiguous layout is read as consecutive memory.** The entry at the row-major position `e` of a layout over
one axis is `x[offset + e * stride]`; with the stride a number of the launch, the C compiler cannot see that the
entries of a block are consecutive. So for one axis the loop over the whole blocks is there twice: a loop whose
step reads `x[offset + e]`, which runs all the whole blocks when the stride is `1` and none otherwise
(`Reduce.loopF`: its bound is `select(stride == 1, n, 0) / L`), followed by the general loop, whose step reads
`x[offset + e * stride]` and which runs the blocks the first did not (`Reduce.loopG`). Exactly one of the two runs
and they do the same when the stride is `1`, so the group computes what the general loop alone computes. No test
is inside a loop. A contiguous layout of any rank is one axis with the stride `1` after the normalisation of the
axes (`Axes.norm`). For another number of axes the first loop runs no block.

A group stores the halving tree over the lane values `Reduce.laneSumF`, `Reduce.laneDotF`, `Reduce.rowLane` of
`Lib/ReduceN.lean` with the stride `L` (`Lib/ReduceChunkLemmas.lean`): the value of `sumLanesN lg r` launched
over one group with `P = L` lanes, in every model. Every group of a launch of `sumChunkN` and `dotChunkN`
computes the sum of all the entries: these are launched over one group.

`sumChunkN4`, `dotChunkN4`, `gemvChunkN4` are the kernels with `L = 16`, which is what the operations of
`Ops/ReduceChunk.lean` launch.

Proof obligations of the compiled code (the kernels of the first ranks are built once, in a table):
`sumChunkN4.Lemmas.eq_cached`, `dotChunkN4.Lemmas.eq_cached`, `gemvChunkN4.Lemmas.eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- The parameters of a chunk kernel: the number of entries (of columns, for the rows of a matrix), then `N`
integers. -/
@[reducible] def psC (N : Nat) : List Ty := .int :: List.replicate N Ty.int

/-- An integer parameter of a chunk kernel as a step outside the loop of the group sees it: behind the local
index and the number of entries. -/
def liftC0 {N : Nat} {bs : List Ty} (v : Var (List.replicate N Ty.int) .int) :
    Var (wsig (sigU (psC N) bs) [Ty.real] 0).params .int :=
  .there (.there v)

/-- An integer parameter of a chunk kernel as the step of the loop of the group sees it: behind the local index,
the counter of the loop and the number of entries. -/
def liftC1 {N : Nat} {bs : List Ty} (v : Var (List.replicate N Ty.int) .int) :
    Var (wsig (sigU (psC N) bs) [Ty.real] 1).params .int :=
  .there (.there (.there v))

/-- The number of whole blocks of `2 ^ lg` among the entries, as a step outside the loop sees it. -/
def full0 (lg N : Nat) (bs : List Ty) {Γ : List Ty} : Expr (wsig (sigU (psC N) bs) [Ty.real] 0) Γ .int :=
  .ibin .div (.param (.there .here)) (.litInt (2 ^ lg))

/-- The entry of the work item `v` in the block of the counter of the loop of the group: `v + j * 2 ^ lg`. The
locals are `(acc, p, v)`. -/
def entry1 (lg N : Nat) (bs : List Ty) : Expr (wsig (sigU (psC N) bs) [Ty.real] 1) [.real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (.param (.there .here)) (.litInt (2 ^ lg)))

/-- The entry of the work item `v` in the block after the whole ones: `v + full * 2 ^ lg`. The locals are
`(acc, p, v)`. -/
def entry0 (lg N : Nat) (bs : List Ty) : Expr (wsig (sigU (psC N) bs) [Ty.real] 0) [.real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (full0 lg N bs) (.litInt (2 ^ lg)))

/-- The condition of the last step: the entry of the work item in the block after the whole ones exists. -/
def tailCond (lg N : Nat) (bs : List Ty) : Expr (wsig (sigU (psC N) bs) [Ty.real] 0) [.real, .int, .int] .bool :=
  .icmp .lt (entry0 lg N bs) (.param (.there .here))

/-- The position `offset + e` of the entry at the row-major position `e` of a layout over one axis with the
stride `1`: of `N` integer parameters, `B` is the offset. -/
def unitPos {S : Sig} {Γ : List Ty} (N B : Nat) (hB : B < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (e : Expr S Γ .int) : Expr S Γ .int :=
  .ibin .add (.param (lift (ivar N B hB))) e

/-- The condition "the stride of the layout is `1`": of `N` integer parameters, `B + 1` is the stride of the one
axis of the layout whose offset is the parameter `B`. -/
def unitStride {S : Sig} {Γ : List Ty} (N B : Nat) (hB : B + 1 < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) : Expr S Γ .bool :=
  .icmp .eq (.param (lift (ivar N (B + 1) hB))) (.litInt 1)

/-- An integer parameter of a chunk kernel as the bound of the loop of the group sees it: behind the number of
entries. -/
def liftCU {N : Nat} {bs : List Ty} (v : Var (List.replicate N Ty.int) .int) :
    Var (usig (sigU (psC N) bs) 0).params .int :=
  .there v

/-- **The number of blocks of the loop for contiguous layouts**: for a launch over one axis (`r = 1`), all the
whole blocks of `L` among the `n` entries when the strides are `1` (`c`) and none otherwise:
`select(c, n, 0) / L`; none for another number of axes. (The condition selects the dividend, not the quotient:
the analysis of the loads follows a counter below a quotient of `n`, `Machine/InBounds.lean`.) -/
def loopF {S : Sig} (r : Nat) (c : r = 1 → Expr S [] .bool) (n : Expr S [] .int) (L : Int) : Expr S [] .int :=
  if h : r = 1 then .ibin .div (.select (c h) n (.litInt 0)) (.litInt L) else .litInt 0

/-- **The number of blocks of the general loop**: the whole blocks that the loop for contiguous layouts does not
run: for a launch over one axis, none when the strides are `1` and all of them otherwise:
`select(c, 0, n) / L`; all of them, `n / L`, for another number of axes. -/
def loopG {S : Sig} (r : Nat) (c : r = 1 → Expr S [] .bool) (n : Expr S [] .int) (L : Int) : Expr S [] .int :=
  if h : r = 1 then .ibin .div (.select (c h) (.litInt 0) n) (.litInt L) else .ibin .div n (.litInt L)

/-- The step of the loop for contiguous layouts: `fast` for a launch over one axis; for another number of axes
the loop runs no block, and its step does nothing. -/
def fastStmt {S : Sig} {Γ : List Ty} (r : Nat) (fast : r = 1 → Stmt S Γ) : Stmt S Γ :=
  if h : r = 1 then fast h else .skip

/-- **The step after the loops of the group**: the work items whose entry in the block that is not whole exists
(`tc`) run the update once more (`sT`), and every work item stores its sum at `buf[v]`. The locals are
`(acc, p, v)`. -/
def chunkTail {ps bs : List Ty} (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) :
    Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] :=
  (Stmt.ite tc sT Stmt.skip).seq (Stmt.store .here (.var (.there (.there .here))) (.var .here))

/-- **A lane program in the order of the host**: two loops of the group over the whole blocks, of which one runs
(`fullF` blocks with the step `sF`, then `fullG` blocks with the step `sG`: the update of `acc` by every work
item, which sees the counter of the loop as its second parameter); the step `chunkTail tc sT` for the block that
is not whole; the halving tree; the store of the group. The private variables are `(acc, p, v)` as in
`Reduce.lanesBody` (`p` is not used), `acc` is `0` before the loops. -/
def chunkBody (lg : Nat) (ps bs : List Ty) (fullF : Expr (usig (sigU ps bs) 0) [] .int)
    (sF : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (usig (sigU ps bs) 0) [] .int)
    (sG : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) :
    Prog (sigU ps bs) [Ty.real] 0 [.int] :=
  Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.litNat 0)
    ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).seq
      ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).seq
        ((Prog.step (chunkTail tc sT)).seq
          ((levels lg).seq ((Prog.step (lanesStepV ps bs)).seq Prog.skip))))))

/-- The update of the sum, the general form: `acc := acc + x[pos e]` for the entry at the row-major position `e`
of a layout over `r` axes (`N = 3 r + 1` integers). `x` is the first buffer of the kernel. -/
def sumGen {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (.rbin .add (.var .here)
    (.load (.there .here) (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift e)))

/-- The update of the sum for one axis with the stride `1`: `acc := acc + x[offset + e]`. -/
def sumFast {d : Nat} (r : Nat) (h : r = 1)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (.rbin .add (.var .here)
    (.load (.there .here) (unitPos (3 * r + 1) (2 * r) (by omega) lift e)))

/-- The update of the dot product, the general form: `acc := fma(x[xpos e], y[ypos e], acc)` for the entry at the
row-major position `e` of two layouts over `r` axes (`N = 4 r + 2` integers). `x`, `y` are the buffers of the
kernel. -/
def dotGen {d : Nat} (r : Nat)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (Expr.posAt r (4 * r + 2) 0 (2 * r) (by omega) (by omega) lift e),
      Expr.load (.there (.there .here)) (Expr.posAt r (4 * r + 2) 0 (3 * r + 1) (by omega) (by omega) lift e),
      Expr.var .here, PUnit.unit))

/-- The update of the dot product for one axis with both strides `1`:
`acc := fma(x[xoffset + e], y[yoffset + e], acc)`. -/
def dotFast {d : Nat} (r : Nat) (h : r = 1)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (unitPos (4 * r + 2) (2 * r) (by omega) lift e),
      Expr.load (.there (.there .here)) (unitPos (4 * r + 2) (3 * r + 1) (by omega) lift e),
      Expr.var .here, PUnit.unit))

/-- The update of a row of the matrix-vector product, the general form: `acc := fma(A[apos ea], x[k], acc)` for
the entry at the row-major position `ea` of the layout of `A` over `r` axes (`N = 3 r + 1` integers) and the
column `k`. `A`, `x` are the buffers of the kernel. -/
def gemvGen {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift ea),
      Expr.load (.there (.there .here)) k, Expr.var .here, PUnit.unit))

/-- The update of a row of the matrix-vector product for a layout of `A` over one axis with the stride `1`:
`acc := fma(A[offset + ea], x[k], acc)`. -/
def gemvFast {d : Nat} (r : Nat) (h : r = 1)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (unitPos (3 * r + 1) (2 * r) (by omega) lift ea),
      Expr.load (.there (.there .here)) k, Expr.var .here, PUnit.unit))

end Reduce

/-- **The sum of the entries of a layout over `r` axes, by `2 ^ lg` lanes over consecutive entries**: the work
item `v` adds the entries `x[pos e]` for the row-major positions `e = v, v + L, …` below `n`, from `0`; the
halving tree adds the lanes and the group stores the sum at `part[g]`. Parameters: the number of entries `n`,
then the row-major strides of the `r` axes, their extents, the offset and the `r` strides of the layout. -/
def sumChunkN (lg r : Nat) : Kernel where
  sig := { params := Reduce.psC (3 * r + 1), bufs := [.real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.chunkBody lg (Reduce.psC (3 * r + 1)) [.real]
    (Reduce.loopF r (fun h => Reduce.unitStride (3 * r + 1) (2 * r) (by omega) Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.fastStmt r fun h => Reduce.sumFast r h Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.loopG r (fun h => Reduce.unitStride (3 * r + 1) (2 * r) (by omega) Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.sumGen r Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.tailCond lg _ _) (Reduce.sumGen r Reduce.liftC0 (Reduce.entry0 lg _ _))

/-- **The dot product of the entries of two layouts over `r` axes, by `2 ^ lg` lanes over consecutive
entries**: the work item `v` adds the products `x[xpos e] * y[ypos e]` for the row-major positions
`e = v, v + L, …` below `n`, each by one fused multiply-add, from `0`. Parameters: `n`, then the row-major strides
of the `r` axes, their extents, the offset and the strides of the layout of `x`, the offset and the strides of
the layout of `y`. Buffers: `x`, `y`. -/
def dotChunkN (lg r : Nat) : Kernel where
  sig := { params := Reduce.psC (4 * r + 2), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.chunkBody lg (Reduce.psC (4 * r + 2)) [.real, .real]
    (Reduce.loopF r (fun h => .and (Reduce.unitStride (4 * r + 2) (2 * r) (by omega) Reduce.liftCU)
      (Reduce.unitStride (4 * r + 2) (3 * r + 1) (by omega) Reduce.liftCU)) (.param .here) (2 ^ lg))
    (Reduce.fastStmt r fun h => Reduce.dotFast r h Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.loopG r (fun h => .and (Reduce.unitStride (4 * r + 2) (2 * r) (by omega) Reduce.liftCU)
      (Reduce.unitStride (4 * r + 2) (3 * r + 1) (by omega) Reduce.liftCU)) (.param .here) (2 ^ lg))
    (Reduce.dotGen r Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.tailCond lg _ _) (Reduce.dotGen r Reduce.liftC0 (Reduce.entry0 lg _ _))

/-- **The rows of a matrix-vector product, by `2 ^ lg` lanes over consecutive columns**: the group `g` is the row
`g` of a matrix given by a layout over `r` axes (`rows x cols`), and its work item `v` adds the products
`A[apos (g K + k)] * x[k]` for the columns `k = v, v + L, …` below `K`, each by one fused multiply-add, from `0`;
the halving tree adds the lanes and the group stores the row at `part[g]`. `x` is row-major. Parameters: `K`, then
the row-major strides of the `r` axes, their extents, the offset and the strides of the layout of `A`. Buffers:
`A`, `x`. -/
def gemvChunkN (lg r : Nat) : Kernel where
  sig := { params := Reduce.psC (3 * r + 1), bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.chunkBody lg (Reduce.psC (3 * r + 1)) [.real, .real]
    (Reduce.loopF r (fun h => Reduce.unitStride (3 * r + 1) (2 * r) (by omega) Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.fastStmt r fun h => Reduce.gemvFast r h Reduce.liftC1
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there (.there .here)))) (Reduce.entry1 lg _ _))
      (Reduce.entry1 lg _ _))
    (Reduce.loopG r (fun h => Reduce.unitStride (3 * r + 1) (2 * r) (by omega) Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.gemvGen r Reduce.liftC1
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there (.there .here)))) (Reduce.entry1 lg _ _))
      (Reduce.entry1 lg _ _))
    (Reduce.tailCond lg _ _)
    (Reduce.gemvGen r Reduce.liftC0
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (Reduce.entry0 lg _ _))
      (Reduce.entry0 lg _ _))

/-- The sum of a layout over `r` axes by `16` lanes over consecutive entries. -/
def sumChunkN4 (r : Nat) : Kernel := sumChunkN 4 r

/-- The kernels `sumChunkN4 0, …, sumChunkN4 8`, built once: a launch finds the kernel object, with its printed
source and its bound. -/
def sumChunkN4.table : Array Kernel := Array.ofFn (n := 9) fun k => sumChunkN 4 k.val

/-- `sumChunkN4 r` from the table. -/
def sumChunkN4.cached (r : Nat) : Kernel :=
  if h : r < sumChunkN4.table.size then sumChunkN4.table[r] else sumChunkN 4 r

/-- The compiled `sumChunkN4` takes the kernel from the table. -/
@[csimp] theorem sumChunkN4.Lemmas.eq_cached : @sumChunkN4 = @sumChunkN4.cached := by
  funext r
  unfold sumChunkN4 sumChunkN4.cached sumChunkN4.table
  split
  · simp
  · rfl

/-- The dot product of two layouts over `r` axes by `16` lanes over consecutive entries. -/
def dotChunkN4 (r : Nat) : Kernel := dotChunkN 4 r

/-- The kernels `dotChunkN4 0, …, dotChunkN4 8`, built once. -/
def dotChunkN4.table : Array Kernel := Array.ofFn (n := 9) fun k => dotChunkN 4 k.val

/-- `dotChunkN4 r` from the table. -/
def dotChunkN4.cached (r : Nat) : Kernel :=
  if h : r < dotChunkN4.table.size then dotChunkN4.table[r] else dotChunkN 4 r

/-- The compiled `dotChunkN4` takes the kernel from the table. -/
@[csimp] theorem dotChunkN4.Lemmas.eq_cached : @dotChunkN4 = @dotChunkN4.cached := by
  funext r
  unfold dotChunkN4 dotChunkN4.cached dotChunkN4.table
  split
  · simp
  · rfl

/-- The rows of a matrix-vector product through a layout over `r` axes, by `16` lanes over consecutive
columns. -/
def gemvChunkN4 (r : Nat) : Kernel := gemvChunkN 4 r

/-- The kernels `gemvChunkN4 0, …, gemvChunkN4 8`, built once. -/
def gemvChunkN4.table : Array Kernel := Array.ofFn (n := 9) fun k => gemvChunkN 4 k.val

/-- `gemvChunkN4 r` from the table. -/
def gemvChunkN4.cached (r : Nat) : Kernel :=
  if h : r < gemvChunkN4.table.size then gemvChunkN4.table[r] else gemvChunkN 4 r

/-- The compiled `gemvChunkN4` takes the kernel from the table. -/
@[csimp] theorem gemvChunkN4.Lemmas.eq_cached : @gemvChunkN4 = @gemvChunkN4.cached := by
  funext r
  unfold gemvChunkN4 gemvChunkN4.cached gemvChunkN4.table
  split
  · simp
  · rfl

end NumLean.KernelLang
