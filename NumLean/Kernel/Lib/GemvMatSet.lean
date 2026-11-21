module

public import NumLean.Kernel.Lib.GemvMat

/-!
# `alpha * A x` of a matrix through any layout, stored through a layout: one launch

`gemvMatChunk` (`Lib/GemvMat.lean`) stores the row `g` of `A x` at `part[g]`; the fresh product `alpha * A x` then
takes a second launch that scales the rows, and the product into a destination layout a third that stores them.
`gemvMatSet lg` is the same program of a group with another last step: the lane `0` stores `alpha * row` at
`yo + g * ys`:

```
   y[yo + g * ys] := alpha * (the halving tree over the 2 ^ lg lanes of the row g)
```

with the loops, the step for the block that is not whole and the halving tree of `gemvMatChunk`: the row is the
same value, and `alpha * row` is the expression of `scalS` (`Lib/Update.lean`). With `yo = 0` and `ys = 1` into a
tensor of zeros it is the fresh product; into `y` it is the product without `beta`.

* `Reduce.chunkBodyS`: `Reduce.chunkBody` with any last step in place of the store of the sum at `part[g]`;
* `Reduce.psS`, `Reduce.paramsS`, `Reduce.liftS0`, `liftS1`, `liftSU`, `fullS0`, `entryS1`, `entryS0`, `tailCondS`: the
  parameters of the kernel and the expressions of `Lib/ReduceChunk.lean` for them;
* `Reduce.setStep`: the last step;
* `gemvMatSet lg`; `gemvMatSet4` and `gemvMatSet4N` (the same kernel under two names, for two compiled codes)
  with `16` lanes.

Parameters: `K`, `ao`, `ar`, `ac`, `xo`, `xs`, then `yo`, `ys`, then `alpha`. Buffers: `A`, `x`. The theorems are
in `Lib/GemvMatSetLemmas.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- **A lane program in the order of the host with any last step**: `Reduce.chunkBody` with the step `s1` in
place of the step in which the lane `0` stores the sum of the group at `part[g]`. -/
def chunkBodyS (lg : Nat) (ps bs : List Ty) (fullF : Expr (usig (sigU ps bs) 0) [] .int)
    (sF : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (usig (sigU ps bs) 0) [] .int)
    (sG : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) :
    Prog (sigU ps bs) [Ty.real] 0 [.int] :=
  Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.litNat 0)
    ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).seq
      ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).seq
        ((Prog.step (chunkTail tc sT)).seq
          ((levels lg).seq ((Prog.step s1).seq Prog.skip))))))

/-- The parameters of `gemvMatSet`: the number of columns and the five integers of `gemvMatChunk`, then the
offset and the stride of the destination, then `alpha`. -/
@[reducible] def psS : List Ty := psC 5 ++ [.int, .int, .real]

/-- The values of the parameters of `gemvMatSet`: `K`, the five integers `f 0, …, f 4` of the layouts of the
matrix and of the vector (`ao`, `ar`, `ac`, `xo`, `xs`), the offset and the stride of the destination, `alpha`. -/
def paramsS {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (K : Int) (f : Nat → Int)
    (yo ys : Int) (alpha : R) : Env R psS :=
  (K, Env.append (Γ := List.replicate 5 Ty.int) (Δ := [.int, .int, .real]) (Env.ints f 5) (yo, (ys, (alpha, ()))))

/-- One of the five integers of the layouts as a step outside the loop of the group sees it. -/
def liftS0 {bs : List Ty} (v : Var (List.replicate 5 Ty.int) .int) :
    Var (wsig (sigU psS bs) [Ty.real] 0).params .int :=
  .there (.there (Var.inl v))

/-- One of the five integers of the layouts as the step of the loop of the group sees it. -/
def liftS1 {bs : List Ty} (v : Var (List.replicate 5 Ty.int) .int) :
    Var (wsig (sigU psS bs) [Ty.real] 1).params .int :=
  .there (.there (.there (Var.inl v)))

/-- One of the five integers of the layouts as the bound of the loop of the group sees it. -/
def liftSU {bs : List Ty} (v : Var (List.replicate 5 Ty.int) .int) : Var (usig (sigU psS bs) 0).params .int :=
  .there (Var.inl v)

/-- The number of whole blocks of `2 ^ lg` among the columns, as a step outside the loop sees it. -/
def fullS0 (lg : Nat) (bs : List Ty) {Γ : List Ty} : Expr (wsig (sigU psS bs) [Ty.real] 0) Γ .int :=
  .ibin .div (.param (.there .here)) (.litInt (2 ^ lg))

/-- The column of the work item `v` in the block of the counter of the loop of the group: `v + j * 2 ^ lg`. -/
def entryS1 (lg : Nat) (bs : List Ty) : Expr (wsig (sigU psS bs) [Ty.real] 1) [.real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (.param (.there .here)) (.litInt (2 ^ lg)))

/-- The column of the work item `v` in the block after the whole ones: `v + full * 2 ^ lg`. -/
def entryS0 (lg : Nat) (bs : List Ty) : Expr (wsig (sigU psS bs) [Ty.real] 0) [.real, .int, .int] .int :=
  .ibin .add (.var (.there (.there .here))) (.ibin .mul (fullS0 lg bs) (.litInt (2 ^ lg)))

/-- The condition of the step after the loops: the column of the work item in the block after the whole ones
exists. -/
def tailCondS (lg : Nat) (bs : List Ty) : Expr (wsig (sigU psS bs) [Ty.real] 0) [.real, .int, .int] .bool :=
  .icmp .lt (entryS0 lg bs) (.param (.there .here))

/-- **The last step of `gemvMatSet`**: the lane `0`, which holds the row, stores `alpha * row` at `yo + g * ys`
of the output. -/
def setStep (bs : List Ty) : Stmt (wsig (sigU psS bs) [Ty.real] 0) [.real, .int, .int] :=
  Stmt.ite (.icmp .lt (.var (.there (.there .here))) (.litInt 1))
    (Stmt.store (.there .here)
      (.ibin .add (.param (.there (.there (Var.inr (List.replicate 5 Ty.int) .here))))
        (.ibin .mul (.gaxis 1 0) (.param (.there (.there (Var.inr (List.replicate 5 Ty.int) (.there .here)))))))
      (.rbin .mul (.param (.there (.there (Var.inr (List.replicate 5 Ty.int) (.there (.there .here))))))
        (.var .here)))
    Stmt.skip

end Reduce

/-- **`alpha * A x` of a matrix through any layout, stored through a layout, by `2 ^ lg` lanes over the
columns**: the group `g` is the row `g`; its lanes and their halving tree are those of `gemvMatChunk`, and it
stores `alpha * row` at `y[yo + g * ys]`. Parameters: `K`, `ao`, `ar`, `ac`, `xo`, `xs`, `yo`, `ys`, `alpha`.
Buffers: `A`, `x`. -/
def gemvMatSet (lg : Nat) : Kernel where
  sig := { params := Reduce.psS, bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.chunkBodyS lg Reduce.psS [.real, .real]
    (Reduce.loopF 1 (fun _ => Reduce.matUnit Reduce.liftSU) (.param .here) (2 ^ lg))
    (Reduce.matFast Reduce.liftS1 (Reduce.entryS1 lg _))
    (Reduce.loopG 1 (fun _ => Reduce.matUnit Reduce.liftSU) (.param .here) (2 ^ lg))
    (Reduce.matGen Reduce.liftS1 (Reduce.entryS1 lg _))
    (Reduce.tailCondS lg _) (Reduce.matGen Reduce.liftS0 (Reduce.entryS0 lg _))
    (Reduce.setStep _)

/-- `alpha * A x` of a matrix through any layout, stored through a layout, by `16` lanes over the columns. -/
def gemvMatSet4 : Kernel := gemvMatSet 4

/-- `gemvMatSet4` again, as a second constant: the same kernel, to be compiled a second way
(`Host/Lib/GemvMat.lean`). -/
def gemvMatSet4N : Kernel := gemvMatSet 4

end NumLean.KernelLang
