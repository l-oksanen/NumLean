/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prim

/-!
# The kernel IR: expressions, statements and per-element kernels

The trees of the language, over the types and signatures of `IR/Ty.lean` and the primitives of `IR/Prim.lean`.
Their meaning is in `IR/Eval.lean`.

* `Expr S Γ τ`: an expression of type `τ` over the signature `S` (the scalar parameters and the input buffers)
  and the local variables `Γ`. Expressions have no effects. The operations are `RUn`, `RBin`, `IBin`, `Cmp`.
* `Stmt S Γ`: a statement over the mutable locals `Γ`: assignment, a scoped declaration, `if`, a `for` loop over
  an integer range whose bounds are evaluated once, and a store to an output buffer.
* `Body S Γ τ`: a statement list that ends in the returned expression.
* `ElemKernel out`: a signature and a body that computes the output element of the work item `gid`. The general
  form of a kernel, the program of a work item of a work-group, is `Kernel` (`IR/Prog.lean`).
* Derived forms: `Expr.ulit` and `Expr.izero` (an unsigned literal and the zero array of integers, as primitives
  without arguments), `Stmt.seqOf` (the statements of a Lean list, for staged loops), `Stmt.groupFor` (a loop
  shared by the work items of a group).

There are no theorems about the trees themselves; the ones about their semantics are in `IR/EvalLemmas.lean`.
What a tree reads and calls (`dimUses`, `userPrims`, `axisRanks`, `loadBufs`, `storesTo`) is in `IR/Uses.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- Unary real operations; `npow n` is the power `x ^ n` (a literal `n`: the code is the products for `n ≤ 3`, as
`Float64.powNat` and `Float32.powNat`). -/
inductive RUn where
  | neg | abs | sqrt | exp | log | sin | cos
  | npow (n : Nat)
  deriving DecidableEq, Repr

/-- Binary real operations; `min` and `max` are the model's (`ROps.min`, `ROps.max`: NaN-propagating on floats). -/
inductive RBin where
  | add | sub | mul | div | min | max
  deriving DecidableEq, Repr

/-- Binary integer operations. `div` and `mod` are `Int.tdiv` and `Int.tmod`: the quotient rounds toward zero and
the remainder has the sign of the dividend, as in C; moreover `a / 0 = 0` and `a % 0 = a`. -/
inductive IBin where
  | add | sub | mul | div | mod | min | max
  deriving DecidableEq, Repr

/-- Comparisons (`>` and `≥` are written by swapping the operands). -/
inductive Cmp where
  | lt | le | eq | ne
  deriving DecidableEq, Repr

/-- Expressions of type `τ` over the signature `S` and the locals `Γ`. -/
inductive Expr (S : Sig) (Γ : List Ty) : Ty → Type 2 where
  /-- A local variable. -/
  | var {τ : Ty} (v : Var Γ τ) : Expr S Γ τ
  /-- A scalar parameter of the kernel. -/
  | param {τ : Ty} (v : Var S.params τ) : Expr S Γ τ
  /-- The row-major position in the launch of the group of the work item (`Ctx.gid`). In an `ElemKernel` every
  group is one work item, so it is the index of the work item, which is the index of the output element it
  computes. In a step of a `Kernel` (`IR/Prog.lean`) it is the index of the work-group; the position of the work
  item in its group is the local index, the first parameter of `stepSig`. -/
  | gid : Expr S Γ .int
  /-- The number of elements of the input buffer `b`. -/
  | len {τ : Ty} (b : Var S.bufs τ) : Expr S Γ .int
  /-- The extent of axis `k` of the tensor behind the input buffer `b` (`1` for an axis it does not have). -/
  | dim {τ : Ty} (b : Var S.bufs τ) (k : Nat) : Expr S Γ .int
  /-- The extent of axis `k` of the launch: of the index type of the output tensor (`1` for an axis it does not
  have). -/
  | odim (k : Nat) : Expr S Γ .int
  /-- **A vector load**: the `n` consecutive elements `b[n i], …, b[n i + n - 1]` of a buffer of reals, as a
  vector. The index counts vectors, so the position of the first element is a multiple of `n`: a device reads the
  vector with one aligned load. An element outside the buffer is zero, as for `load`. -/
  | loadv (b : Var S.bufs .real) (n : Nat) (i : Expr S Γ .int) : Expr S Γ (.vec n)
  /-- Index `k` of the work item of a launch with `r` axes (`gid` is its row-major position, the last axis runs
  fastest). A device launched over `r` dimensions reads it from the launch; elsewhere it is computed from `gid`
  and the extents of the launch. -/
  | gaxis (r k : Nat) : Expr S Γ .int
  /-- Element `i` of the input buffer `b`; zero when `i` is out of bounds. -/
  | load {τ : Ty} (b : Var S.bufs τ) (i : Expr S Γ .int) : Expr S Γ τ
  /-- An integer literal. -/
  | litInt (n : Int) : Expr S Γ .int
  /-- A natural literal as a real: the model's `(n : R)`. -/
  | litNat (n : Nat) : Expr S Γ .real
  /-- A decimal literal as a real: the model's `OfScientific.ofScientific m s e`. -/
  | litSci (m : Nat) (s : Bool) (e : Nat) : Expr S Γ .real
  | litBool (b : Bool) : Expr S Γ .bool
  | runa (op : RUn) (a : Expr S Γ .real) : Expr S Γ .real
  | rbin (op : RBin) (a b : Expr S Γ .real) : Expr S Γ .real
  | ineg (a : Expr S Γ .int) : Expr S Γ .int
  | ibin (op : IBin) (a b : Expr S Γ .int) : Expr S Γ .int
  | rcmp (op : Cmp) (a b : Expr S Γ .real) : Expr S Γ .bool
  | icmp (op : Cmp) (a b : Expr S Γ .int) : Expr S Γ .bool
  | not (a : Expr S Γ .bool) : Expr S Γ .bool
  | and (a b : Expr S Γ .bool) : Expr S Γ .bool
  | or (a b : Expr S Γ .bool) : Expr S Γ .bool
  /-- `a` if `c`, else `b`; both are evaluated (expressions have no effects). -/
  | select {τ : Ty} (c : Expr S Γ .bool) (a b : Expr S Γ τ) : Expr S Γ τ
  /-- The integer as a real: the model's `((a : Int) : R)`. -/
  | toReal (a : Expr S Γ .int) : Expr S Γ .real
  /-- The small array with the given components, in row-major order. -/
  | vofFn {r : Rank} {s : Shape r} (f : Fin s.numel → Expr S Γ .real) : Expr S Γ (.arr s)
  /-- The small array with every component `a`. -/
  | vconst {r : Rank} {s : Shape r} (a : Expr S Γ .real) : Expr S Γ (.arr s)
  /-- A unary operation on every component. -/
  | vuna {r : Rank} {s : Shape r} (op : RUn) (a : Expr S Γ (.arr s)) : Expr S Γ (.arr s)
  /-- A binary operation component by component. -/
  | vbin {r : Rank} {s : Shape r} (op : RBin) (a b : Expr S Γ (.arr s)) : Expr S Γ (.arr s)
  /-- Component `k` of `a` in row-major order; `0` when `k` is out of bounds. -/
  | comp {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) (k : Expr S Γ .int) : Expr S Γ .real
  /-- A call of a primitive: its value is `f.spec` of the values of the arguments, and the backend prints it (by
  `f.tag`). -/
  | call {args : List Ty} {ret : Ty} (f : Prim args ret) (xs : (i : Fin args.length) → Expr S Γ (args.get i)) :
      Expr S Γ ret
  /-- The sum of the products of the components, in row-major order: NumLean's `unrolledSum` (`x₀ y₀ + x₁ y₁ + …`,
  left-associated). On vectors this is `SmallTensor.dot`. -/
  | dot {r : Rank} {s : Shape r} (a b : Expr S Γ (.arr s)) : Expr S Γ .real

/-- An unsigned literal: `n` modulo the width. It is a primitive without arguments whose tag is the C literal. -/
def Expr.ulit {S : Sig} {Γ : List Ty} : (b : Bool) → Nat → Expr S Γ (.uint b)
  | false, n =>
    .call (args := []) { name := "u32", spec := fun _ => UInt32.ofNat n, lib := some (.ulit false n) }
      (fun i => i.elim0)
  | true, n =>
    .call (args := []) { name := "u64", spec := fun _ => UInt64.ofNat n, lib := some (.ulit true n) }
      (fun i => i.elim0)

/-- The small array of integers with every component `0`: a primitive without arguments (its range is `[0, 0]`). -/
def Expr.izero {S : Sig} {Γ : List Ty} {r : Rank} {s : Shape r} : Expr S Γ (.iarr s) :=
  .call (args := [])
    { name := "izero", spec := fun _ => (0 : SmallTensor Int s), lib := some (.izero s)
      range := fun _ => some ⟨0, 0⟩
      range_sound := by
        intro R _ Rt _ v rs _ _ k
        have h : SmallTensor.getFlat (0 : SmallTensor Int s) k = 0 := by simp [SmallTensor.getFlat]
        show (0 : Int) ≤ SmallTensor.getFlat (0 : SmallTensor Int s) k ∧ SmallTensor.getFlat (0 : SmallTensor Int s) k ≤ 0
        rw [h]
        exact ⟨Int.le_refl _, Int.le_refl _⟩ }
    (fun i => i.elim0)

/-- Statements over the mutable locals `Γ`. -/
inductive Stmt (S : Sig) : List Ty → Type 2 where
  | skip {Γ : List Ty} : Stmt S Γ
  | seq {Γ : List Ty} (a b : Stmt S Γ) : Stmt S Γ
  | assign {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (e : Expr S Γ τ) : Stmt S Γ
  /-- `v[k] := e` for a small array local (`k` in row-major order); nothing when `k` is out of bounds. -/
  | setComp {Γ : List Ty} {r : Rank} {s : Shape r} (v : Var Γ (.arr s)) (k : Expr S Γ .int) (e : Expr S Γ .real) : Stmt S Γ
  /-- `let mut x := e`, in scope in `rest` only. -/
  | letMut {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (rest : Stmt S (τ :: Γ)) : Stmt S Γ
  | ite {Γ : List Ty} (c : Expr S Γ .bool) (t e : Stmt S Γ) : Stmt S Γ
  /-- `for i in [lo:hi] do body`: `lo` and `hi` are evaluated once, and `i` takes the values `lo, lo + 1, …,
  hi - 1` (none when `hi ≤ lo`). The loop variable is the innermost local of `body`; it is set at the start of
  every iteration. -/
  | forRange {Γ : List Ty} (lo hi : Expr S Γ .int) (body : Stmt S (.int :: Γ)) : Stmt S Γ
  /-- `b[i] := e` for a buffer the kernel may store to: **the store is issued, not done**. It does not change
  what the statement computes next (`Stmt.eval` ignores it); the stores a statement issues are `Stmt.writes`, and
  the kernel shape says when they take effect. Nothing when `i` is outside the buffer. -/
  | store {Γ : List Ty} {τ : Ty} (b : Var S.outs τ) (i : Expr S Γ .int) (e : Expr S Γ τ) : Stmt S Γ

/-- The statements of a list in order. The list is an ordinary Lean value: a **staged loop** is
`Stmt.seqOf (List.ofFn fun a : Fin d => …)`, unrolled when the kernel is built, with `d` any Lean number. -/
def Stmt.seqOf {S : Sig} {Γ : List Ty} : List (Stmt S Γ) → Stmt S Γ
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.seqOf ss)

/-- **A loop shared by the work items of a group**: the iterations `p = 0, …, n - 1` of `body`, each run by one
work item of a group of `L`: the work item with the local index `lid` runs the `p` that are `lid` modulo `L`
(`p = lid + q L`), so every `p` below `n` is run exactly once in the group, for every `n` and `L`. It is the staged
statement of `⌈n / L⌉` guarded iterations, an ordinary statement: `lid` is the expression of the local index. -/
def Stmt.groupFor {S : Sig} {Γ : List Ty} (lid : Expr S Γ .int) (L n : Nat) (body : Stmt S (.int :: Γ)) : Stmt S Γ :=
  Stmt.seqOf (List.ofFn fun q : Fin ((n + L - 1) / L) =>
    .letMut (.ibin .add lid (.litInt ((q.val * L : Nat) : Int)))
      (.ite (.icmp .lt (.var .here) (.litInt (n : Int))) body .skip))

/-- A statement list that ends in the returned expression of type `τ`. -/
inductive Body (S : Sig) : List Ty → Ty → Type 2 where
  | ret {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Body S Γ τ
  | letMut {Γ : List Ty} {σ τ : Ty} (e : Expr S Γ σ) (rest : Body S (σ :: Γ) τ) : Body S Γ τ
  | seq {Γ : List Ty} {τ : Ty} (s : Stmt S Γ) (rest : Body S Γ τ) : Body S Γ τ

/-- A per-element kernel with output elements of type `out` (`real` or `vec n`): the work item `gid` computes the
output element `gid` from the parameters and the input buffers. Every work item writes only its own element, so
there is no race by construction. -/
structure ElemKernel (out : Ty) where
  sig : Sig
  body : Body sig [] out

end NumLean.KernelLang
