/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.MapLayout

/-!
# The kernels of the reductions of an element-wise map (`MapExpr.gmapN`, `MapExpr.maxN`, `MapExpr.maxSegN`)

The reductions of `TensorKernelOps` (`tensorMapMax`, `tensorMapSum`) are a map followed by a fold. Their laws are
left folds (`Fin.foldl` of `ROps.max` from the first entry, `Vector.tensorSum` from `0`); a kernel keeps such a law
exactly only if it does the same operations in the same order. Three kernels of a real tree `k`:

* `MapExpr.gmapN k r`: **the tree at the entries of a layout, into a fresh output**: the work item `g` stores the
  tree at the entries of the inputs, each read at the position of the work item in its layout, at the entry `g` of
  the output (`dest = gid`); through the normalised axes of the layout (`Layout.grid1`) the work item `g` is the
  index `fromFin g` of the shape. Parameters as `MapExpr.mapN` (`MapExpr.layoutParams`). A device computes the
  entries of a reduction with it in parallel and folds them after (`Ops.gatherMap`, `Kernel/Ops/MapReduce.lean`);
* `MapExpr.maxN k r`: **the left fold of `ROps.max` over the tree at the entries of a layout, by one work item**:
  `acc := k(x[pos 0])`, then `acc := max(acc, k(x[pos e]))` for `e = 1, …, count - 1`, stored at the entry `0`. The
  position of the entry at the row-major position `e` is `Expr.posAt` with the integers of the layout on its `r`
  normalised axes (`Layout.ints1`). Parameters: the `3 r + 1` integers of the layout, the count, then the parameters
  and the literals of the tree. This is the fold of the law, operation by operation: a host runs it compiled
  (one loop over the memory), a device runs it on the entries that a gather computed (`k = var 0`); the operation
  is `Ops.mapMax`;
* `MapExpr.maxSegN k r`: **the same fold by segments, one work item a segment**: the work item `g` folds the tree at
  the `C` entries from `g C` on and stores the maximum of its segment at the entry `g`. Parameters: those of
  `maxN`, with the length `C` of a segment after the count. The left fold of the maxima of the segments is the
  left fold of all the entries when `ROps.max` is associative; a device runs it (`Ops.mapMaxSeg`,
  `Ops.mapMaxSeg2`).

Each kernel has its family by the number of axes, from a lazy table (`LazyCached`, `Lib/MapLayout.lean`):
`gmapFam`, `gmapFamCached`; `maxFam`, `maxFamCached`; `maxSegFam`, `maxSegFamCached`. The definitions before `maxN`
(`foldSig`, `foldInt`, `foldCount`, `foldReal`, `foldPar`, `foldEntry`) and before `maxSegN` (`segSig`, `segInt`,
`segCount`, `segLen`, `segReal`, `segPar`, `segBase`, `segEntry`) are the signature of the kernel and how its bodies
reach its parameters; `foldParams`, `segParams` are the values of the parameters.

The theorems are in `Lib/MapReduceLemmas.lean`, proved in `Lib/Internal/MapReduce.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang

variable {K : Type} {nvar nparam : Nat}

/-! ### The gather: `gmapN` and its family -/

/-- **The tree at the entries of a layout, into a fresh output**: the work item `g` stores the tree at the entries
of the inputs, each at the position of the work item in its layout, at the entry `g`. -/
def gmapN (k : MapExpr K nvar nparam) (r : Nat) : StoreKernel where
  sig := k.layoutSig r
  count := .ret (.litInt 1)
  dest := .ret .gid
  val := .ret (k.toIR (fun i => .load (rvar nvar i.val i.isLt) (k.posOf r i)) (k.parOfN r) 0)

/-- The kernels `(gmapN k r).toKernel` of a tree, a family indexed by the number of axes. -/
def gmapFam (k : MapExpr K nvar nparam) (r : Nat) : Kernel := (k.gmapN r).toKernel

/-- The kernels `gmapFam k 0, …, gmapFam k 4`, each built when it is first read. -/
def gmapFamTable (k : MapExpr K nvar nparam) : Array (Thunk Kernel) :=
  LazyCached.table 5 k.gmapFam

/-- `gmapFam k r` from its table. -/
@[inline] def gmapFamCached (k : MapExpr K nvar nparam) (r : Nat) : Kernel := LazyCached.get k.gmapFamTable k.gmapFam r

/-! ### The fold of the maximum: the parameters of `maxN`

The signature of the kernel `maxN` below and how its bodies reach its parameters. -/

/-- The signature of `maxN k r`: the `3 r + 1` integers of the layout, the count of the entries, the parameters and
the literals of the tree; the input as a buffer of reals. -/
@[reducible] def foldSig (k : MapExpr K 1 nparam) (r : Nat) : Sig :=
  { params := List.replicate (3 * r + 1) Ty.int ++ (Ty.int :: List.replicate (nparam + k.nlits) Ty.real),
    bufs := [.real] }

/-- An integer of the layout, as the bodies of `maxN k r` see it. -/
def foldInt (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (3 * r + 1) Ty.int) .int) :
    Var (ssig (k.foldSig r)).params .int :=
  .there (.there (Var.inl v))

/-- The count of the entries, as the bodies of `maxN k r` see it. -/
def foldCount (k : MapExpr K 1 nparam) (r : Nat) : Var (ssig (k.foldSig r)).params .int :=
  .there (.there (Var.inr _ .here))

/-- A real parameter, as the bodies of `maxN k r` see it. -/
def foldReal (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (nparam + k.nlits) Ty.real) .real) :
    Var (ssig (k.foldSig r)).params .real :=
  .there (.there (Var.inr _ (.there v)))

/-- The real parameter `j` of `maxN k r` (`0` beyond them). -/
def foldPar (k : MapExpr K 1 nparam) (r : Nat) (j : Nat) {Γ : List Ty} : Expr (ssig (k.foldSig r)) Γ .real :=
  if h : j < nparam + k.nlits then .param (k.foldReal r (rvar _ j h)) else .litNat 0

/-- **The tree at the entry at the row-major position `e` of the layout.** -/
def foldEntry (k : MapExpr K 1 nparam) (r : Nat) {Γ : List Ty} (e : Expr (ssig (k.foldSig r)) Γ .int) :
    Expr (ssig (k.foldSig r)) Γ .real :=
  k.toIR (fun _ => .load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) (k.foldInt r) e))
    (fun j => k.foldPar r j) 0

/-! ### The fold of the maximum: the kernel `maxN` and its family -/

/-- **The left fold of `ROps.max` over the tree at the entries of a layout, by one work item**, stored at the entry
`0` of the output. -/
def maxN (k : MapExpr K 1 nparam) (r : Nat) : StoreKernel where
  sig := k.foldSig r
  count := .ret (.litInt 1)
  dest := .ret (.litInt 0)
  val := .letMut (k.foldEntry r (.litInt 0)) <|
    .seq (.forRange (.litInt 1) (.param (k.foldCount r))
      (.assign (.there .here) (.rbin .max (.var (.there .here)) (k.foldEntry r (.var .here))))) <|
    .ret (.var .here)

/-- The kernels `(maxN k r).toKernel` of a tree, a family indexed by the number of axes. -/
def maxFam (k : MapExpr K 1 nparam) (r : Nat) : Kernel := (k.maxN r).toKernel

/-- The kernels `maxFam k 0, …, maxFam k 4`, each built when it is first read. -/
def maxFamTable (k : MapExpr K 1 nparam) : Array (Thunk Kernel) :=
  LazyCached.table 5 k.maxFam

/-- `maxFam k r` from its table. -/
@[inline] def maxFamCached (k : MapExpr K 1 nparam) (r : Nat) : Kernel := LazyCached.get k.maxFamTable k.maxFam r

/-! ### The fold of the maximum by segments: the parameters of `maxSegN`

The signature of the kernel `maxSegN` below and how its bodies reach its parameters. -/

/-- The signature of `maxSegN k r`: the integers of the layout, the count of the entries and the length of a
segment, the parameters and the literals of the tree. -/
@[reducible] def segSig (k : MapExpr K 1 nparam) (r : Nat) : Sig :=
  { params := List.replicate (3 * r + 1) Ty.int ++ (Ty.int :: Ty.int :: List.replicate (nparam + k.nlits) Ty.real),
    bufs := [.real] }

/-- An integer of the layout, as the bodies of `maxSegN k r` see it. -/
def segInt (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (3 * r + 1) Ty.int) .int) :
    Var (ssig (k.segSig r)).params .int :=
  .there (.there (Var.inl v))

/-- The count of the entries, as the bodies of `maxSegN k r` see it. -/
def segCount (k : MapExpr K 1 nparam) (r : Nat) : Var (ssig (k.segSig r)).params .int :=
  .there (.there (Var.inr _ .here))

/-- The length of a segment, as the bodies of `maxSegN k r` see it. -/
def segLen (k : MapExpr K 1 nparam) (r : Nat) : Var (ssig (k.segSig r)).params .int :=
  .there (.there (Var.inr _ (.there .here)))

/-- A real parameter, as the bodies of `maxSegN k r` see it. -/
def segReal (k : MapExpr K 1 nparam) (r : Nat) (v : Var (List.replicate (nparam + k.nlits) Ty.real) .real) :
    Var (ssig (k.segSig r)).params .real :=
  .there (.there (Var.inr _ (.there (.there v))))

/-- The real parameter `j` of `maxSegN k r` (`0` beyond them). -/
def segPar (k : MapExpr K 1 nparam) (r : Nat) (j : Nat) {Γ : List Ty} : Expr (ssig (k.segSig r)) Γ .real :=
  if h : j < nparam + k.nlits then .param (k.segReal r (rvar _ j h)) else .litNat 0

/-- The first entry of the segment of the work item: `gid * C`. -/
def segBase {S : Sig} {Γ : List Ty} (len : Expr S Γ .int) : Expr S Γ .int := .ibin .mul .gid len

/-- **The tree at the entry at the row-major position `base + e` of the layout**, `base` the first entry of the
segment of the work item. -/
def segEntry (k : MapExpr K 1 nparam) (r : Nat) {Γ : List Ty} (e : Expr (ssig (k.segSig r)) Γ .int) :
    Expr (ssig (k.segSig r)) Γ .real :=
  k.toIR (fun _ => .load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) (k.segInt r)
    (.ibin .add (segBase (.param (k.segLen r))) e))) (fun j => k.segPar r j) 0

/-! ### The fold of the maximum by segments: the kernel `maxSegN` and its family -/

/-- **The left fold of `ROps.max` over the segments of a layout, one work item a segment**: the work item `g` folds
the tree at the entries `g C, …, min (g C + C, n) - 1` from the first one and stores the result at the entry `g`. A
launch over `⌈n / C⌉` work items computes the maxima of the segments; their left fold is the left fold of all the
entries when `ROps.max` is associative (`Ops.mapMaxSeg`). -/
def maxSegN (k : MapExpr K 1 nparam) (r : Nat) : StoreKernel where
  sig := k.segSig r
  count := .ret (.litInt 1)
  dest := .ret .gid
  val := .letMut (k.segEntry r (.litInt 0)) <|
    .seq (.forRange (.litInt 1) (.ibin .min (.param (k.segLen r))
        (.ibin .sub (.param (k.segCount r)) (segBase (.param (k.segLen r)))))
      (.assign (.there .here) (.rbin .max (.var (.there .here)) (k.segEntry r (.var .here))))) <|
    .ret (.var .here)

/-- The kernels `(maxSegN k r).toKernel` of a tree, a family indexed by the number of axes. -/
def maxSegFam (k : MapExpr K 1 nparam) (r : Nat) : Kernel := (k.maxSegN r).toKernel

/-- The kernels `maxSegFam k 0, …, maxSegFam k 4`, each built when it is first read. -/
def maxSegFamTable (k : MapExpr K 1 nparam) : Array (Thunk Kernel) := LazyCached.table 5 k.maxSegFam

/-- `maxSegFam k r` from its table. -/
@[inline] def maxSegFamCached (k : MapExpr K 1 nparam) (r : Nat) : Kernel :=
  LazyCached.get k.maxSegFamTable k.maxSegFam r

variable {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt]

/-! ### The values of the parameters -/

/-- The parameters of `maxN k r`: the integers `f` of the layout, the count, the parameters of the tree. -/
def foldParams [Zero R] (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count : Int) (params : Fin nparam → R) :
    Env R (k.foldSig r).params :=
  Env.append (Env.ints f (3 * r + 1)) (count, k.kernelParams params)

/-- The parameters of `maxSegN k r`: the integers `f` of the layout, the count, the length of a segment, the
parameters of the tree. -/
def segParams [Zero R] (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count len : Int)
    (params : Fin nparam → R) : Env R (k.segSig r).params :=
  Env.append (Env.ints f (3 * r + 1)) (count, len, k.kernelParams params)

end NumLean.MapExpr
