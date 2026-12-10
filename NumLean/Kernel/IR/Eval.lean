/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Uses

/-!
# The semantics, polymorphic in the model

`Expr.eval`, `Stmt.eval`, `Body.eval` and `ElemKernel.evalAt` need only `[ROps R]`: the same tree is a function over
`ℝ` and over the floats. `ElemKernel.evalAt` is the output element of one work item; the kernel on whole tensors is
`ElemKernel.runFlat` (`Run/ElemKernel.lean`).

Conventions that a backend must print:

* `int` is `Int`: integer arithmetic never overflows; `/` and `%` round toward zero (`Int.tdiv`, `Int.tmod`), with
  `a / 0 = 0` and `a % 0 = a`. A backend may use machine integers only for a launch in which every integer fits
  (the bound of a kernel, `Kernel/Machine/`);
* a load out of bounds gives zero, and so does a component of a small array out of bounds;
* a small array `real[n]`, `real[m, n]` is NumLean's `SmallTensor R s`, its components in row-major order;
* the dot product is NumLean's: `a₀ b₀ + a₁ b₁ + …`, left-associated, with no leading `0 +`;
* `min`/`max` on reals are `ROps.min`/`ROps.max`; `==` on reals is the model's `BEq` (IEEE on floats);
* `a * b + c` is a product and a sum: nothing is fused.

Two environments and two tuples of buffers one after the other: `Env.append`, `Bufs.append`; `Var.castTo?` reads
a value through a variable when it is the same variable.

The theorems are in `IR/EvalLemmas.lean`, in the namespaces `KernelLang.Lemmas`, `Stmt.Lemmas`, `BufView.Lemmas`,
`Var.Lemmas`, `Env.Lemmas` and `Bufs.Lemmas`.

**Stores.** A statement of a kernel with writable buffers (`Sig.outs`) may issue stores (`Stmt.store`). A store
does not change the environment: `Stmt.eval` is the environment after the statement, and `Stmt.writes` is the list
of stores it issues, in the order of the program. The kernel shape says when they take effect
(`IR/Prog.lean`). A kernel without writable buffers issues none (`Stmt.Lemmas.writes_eq_nil`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Env

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The value of a variable in an environment. -/
def get : {Γ : List Ty} → {τ : Ty} → Var Γ τ → Env R Γ → τ.denote R
  | _, _, .here, ρ => ρ.1
  | _, _, .there v, ρ => get v ρ.2

/-- The environment with the value of a variable replaced. -/
def set : {Γ : List Ty} → {τ : Ty} → Var Γ τ → τ.denote R → Env R Γ → Env R Γ
  | _, _, .here, x, ρ => (x, ρ.2)
  | _, _, .there v, x, ρ => (ρ.1, set v x ρ.2)

end Env

section Append

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- Two environments, one after the other. -/
def Env.append : {Γ Δ : List Ty} → Env R Γ → Env R Δ → Env R (Γ ++ Δ)
  | [], _, _, d => d
  | _ :: _, _, g, d => (g.1, Env.append g.2 d)

end Append

/-- The zero of a type: what a load out of bounds gives. -/
def Ty.zero {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [Zero R] : (τ : Ty) → τ.denote R
  | .real => (0 : R)
  | .int => (0 : Int)
  | .bool => false
  | .arr s => (0 : SmallTensor R s)
  | .uint false => (0 : UInt32)
  | .uint true => (0 : UInt64)
  | .iarr s => (0 : SmallTensor Int s)

/-- A read-only view of an input buffer with elements of type `τ`: its size and its elements. -/
structure BufView (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (τ : Ty) where
  size : Nat
  get : Nat → τ.denote R
  /-- The extents of the axes of the tensor behind the buffer (their product is `size`); one axis by default. -/
  dims : List Nat := [size]

/-- Element `i` of the view, zero out of bounds. -/
@[nospecialize] def BufView.read {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [Zero R] {τ : Ty} (b : BufView R τ) (i : Int) : τ.denote R :=
  if 0 ≤ i ∧ i.toNat < b.size then b.get i.toNat else τ.zero

/-- The views of the input buffers of a signature: a nested tuple, as `Env`. -/
@[reducible] def Bufs (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : List Ty → Type
  | [] => Unit
  | τ :: Γ => BufView R τ × Bufs R Γ

/-- The view of a buffer among the views of the buffers of a signature. -/
def Bufs.get {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : {Γ : List Ty} → {τ : Ty} → Var Γ τ → Bufs R Γ → BufView R τ
  | _, _, .here, ρ => ρ.1
  | _, _, .there v, ρ => Bufs.get v ρ.2

section Append

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- Two lists of buffer views, one after the other. -/
def Bufs.append : {Γ Δ : List Ty} → Bufs R Γ → Bufs R Δ → Bufs R (Γ ++ Δ)
  | [], _, _, d => d
  | _ :: _, _, g, d => (g.1, Bufs.append g.2 d)

/-- The value `x` of the type of the variable `u`, as a value of the type of the variable `v` when they are the
same variable. -/
def Var.castTo? : {Γ : List Ty} → {σ τ : Ty} → Var Γ σ → Var Γ τ → σ.denote R → Option (τ.denote R)
  | _, _, _, .here, .here, x => some x
  | _, _, _, .there u, .there v, x => Var.castTo? u v x
  | _, _, _, _, _, _ => none

end Append

/-- What a work item sees: the parameters, the input buffers and its index. -/
structure Ctx (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (S : Sig) where
  params : Env R S.params
  bufs : Bufs R S.bufs
  gid : Nat
  /-- The extents of the axes of the launch (`gid` is the row-major position of the work item in them). -/
  odims : List Nat := []

section Ops

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The value of a unary real operation in the model: the operation of `ROps`. -/
def RUn.eval : RUn → R → R
  | .neg, a => -a
  | .abs, a => ROps.abs a
  | .sqrt, a => ROps.sqrt a
  | .exp, a => ROps.exp a
  | .log, a => ROps.log a
  | .sin, a => ROps.sin a
  | .cos, a => ROps.cos a
  | .npow n, a => a ^ n

/-- The value of a binary real operation in the model; `min` and `max` are `ROps.min` and `ROps.max`. -/
def RBin.eval : RBin → R → R → R
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .min, a, b => ROps.min a b
  | .max, a, b => ROps.max a b

/-- The value of a binary integer operation on `Int`: `div` and `mod` are `Int.tdiv` and `Int.tmod` (toward zero,
`a / 0 = 0`, `a % 0 = a`). -/
def IBin.eval : IBin → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.tdiv b
  | .mod, a, b => a.tmod b
  | .min, a, b => if b < a then b else a
  | .max, a, b => if a < b then b else a

/-- The result of a comparison of two reals in the model; `eq` and `ne` are the model's `BEq`. -/
def Cmp.evalReal : Cmp → R → R → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => a == b
  | .ne, a, b => !(a == b)

/-- The result of a comparison of two integers. -/
def Cmp.evalInt : Cmp → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => a == b
  | .ne, a, b => a != b

/-- The decimal literal in the model. -/
def litSciVal (m : Nat) (s : Bool) (e : Nat) : R := OfScientific.ofScientific m s e

/-- The integer `a` in the model. -/
def intToReal (a : Int) : R := (a : R)

/-- Component `k` of `v` in row-major order, `0` out of bounds. -/
@[nospecialize] def vcomp {r : Rank} {s : Shape r} (v : SmallTensor R s) (k : Int) : R :=
  if h : 0 ≤ k ∧ k.toNat < s.numel then v.getFlat ⟨k.toNat, h.2⟩ else 0

/-- `v` with component `k` (row-major) replaced by `x`; `v` when `k` is out of bounds. -/
@[nospecialize] def vset {r : Rank} {s : Shape r} (v : SmallTensor R s) (k : Int) (x : R) : SmallTensor R s :=
  if 0 ≤ k ∧ k.toNat < s.numel then
    SmallTensor.ofFlat fun j => if j.val = k.toNat then x else v.getFlat j
  else v

/-- `f 0 + f 1 + … + f n`, left-associated. -/
def sumUnr : (n : Nat) → (Fin (n + 1) → R) → R
  | 0, f => f 0
  | n + 1, f => sumUnr n (fun i => f i.castSucc) + f (Fin.last _)

/-- The sum of `f` over `Fin n` in the order of NumLean's `SmallTensor.unrolledSum` (`Lemmas.sumFn_eq_unrolledSum`):
left-associated, with no leading `0 +` up to 16 terms and a fold from `0` beyond. It is a plain recursion: the
interpreter does not need the unrolled code that `unrolledSum` compiles to. -/
def sumFn : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => if n + 1 ≤ 16 then sumUnr n f else Fin.foldl (n + 1) (fun acc i => acc + f i) 0

/-- The sum of the products of the components in row-major order, `a₀ b₀ + a₁ b₁ + …`, left-associated: on
vectors this is NumLean's `SmallTensor.dot` (`vdot_eq_dot`). -/
@[nospecialize] def vdot {r : Rank} {s : Shape r} (a b : SmallTensor R s) : R :=
  sumFn s.numel fun k => a.getFlat k * b.getFlat k

/-- A function on every component. -/
@[nospecialize] def vmap {r : Rank} {s : Shape r} (f : R → R) (a : SmallTensor R s) : SmallTensor R s :=
  SmallTensor.ofFlat fun k => f (a.getFlat k)

/-- A function on every pair of components. -/
@[nospecialize] def vzip {r : Rank} {s : Shape r} (f : R → R → R) (a b : SmallTensor R s) : SmallTensor R s :=
  SmallTensor.ofFlat fun k => f (a.getFlat k) (b.getFlat k)

/-- The product of the extents of the axes `k + 1, …, r - 1` of a launch: the number of work items in one step
along axis `k`. -/
def axisStride (odims : List Nat) (r k : Nat) : Nat :=
  (List.range' (k + 1) (r - (k + 1))).foldl (fun acc l => acc * odims.getD l 1) 1

/-- Index `k` of the work item at the row-major position `gid` of a launch with `r` axes of extents `odims`. -/
def axisIndex (odims : List Nat) (gid r k : Nat) : Nat :=
  if k = 0 then gid / axisStride odims r k else gid / axisStride odims r k % odims.getD k 1

variable {S : Sig} {Γ : List Ty}

/-- The value of an expression for the work item of the context `c`, with the locals `ρ`. It is total: a load or a
component out of bounds is zero, and a call is the `spec` of its primitive. -/
@[nospecialize] def Expr.eval (c : Ctx R S) (ρ : Env R Γ) : {τ : Ty} → Expr S Γ τ → τ.denote R
  | _, .var v => ρ.get v
  | _, .param v => c.params.get v
  | _, .gid => (c.gid : Int)
  | _, .len b => ((c.bufs.get b).size : Int)
  | _, .dim b k => (((c.bufs.get b).dims.getD k 1 : Nat) : Int)
  | _, .odim k => ((c.odims.getD k 1 : Nat) : Int)
  | _, .gaxis r k => ((axisIndex c.odims c.gid r k : Nat) : Int)
  | _, .load b i => (c.bufs.get b).read (i.eval c ρ)
  | _, .loadv b n i => SmallTensor.ofFlat fun k => (c.bufs.get b).read ((n : Int) * i.eval c ρ + (k.val : Int))
  | _, .litInt n => n
  | _, .litNat n => litNatVal n
  | _, .litSci m s e => litSciVal m s e
  | _, .litBool b => b
  | _, .runa op a => op.eval (a.eval c ρ)
  | _, .rbin op a b => op.eval (a.eval c ρ) (b.eval c ρ)
  | _, .ineg a => -(a.eval c ρ)
  | _, .ibin op a b => op.eval (a.eval c ρ) (b.eval c ρ)
  | _, .rcmp op a b => op.evalReal (a.eval c ρ) (b.eval c ρ)
  | _, .icmp op a b => op.evalInt (a.eval c ρ) (b.eval c ρ)
  | _, .not a => !(a.eval c ρ)
  | _, .and a b => (a.eval c ρ) && (b.eval c ρ)
  | _, .or a b => (a.eval c ρ) || (b.eval c ρ)
  | _, .select k a b => bif k.eval c ρ then a.eval c ρ else b.eval c ρ
  | _, .toReal a => intToReal (a.eval c ρ)
  | _, .vofFn f => SmallTensor.ofFlat fun j => (f j).eval c ρ
  | _, .vconst a => SmallTensor.const (a.eval c ρ)
  | _, .vuna op a => vmap op.eval (a.eval c ρ)
  | _, .vbin op a b => vzip op.eval (a.eval c ρ) (b.eval c ρ)
  | _, .comp a k => vcomp (a.eval c ρ) (k.eval c ρ)
  | _, .dot a b => vdot (a.eval c ρ) (b.eval c ρ)
  | _, .call f xs => f.spec (Env.ofFn _ fun i => (xs i).eval c ρ)

/-- The iterations `k, k + 1, …, k + count - 1` of `forLoop`. -/
def forLoop.go {α : Type} (lo : Int) (step : Int → α → α) : (k count : Nat) → α → α
  | _, 0, a => a
  | k, n + 1, a => go lo step (k + 1) n (step (lo + k) a)

/-- `count` iterations of `step`, with the loop index `lo, lo + 1, …` (`Lemmas.forLoop_zero`, `Lemmas.forLoop_succ`). -/
def forLoop {α : Type} (lo : Int) (count : Nat) (step : Int → α → α) (init : α) : α :=
  forLoop.go lo step 0 count init

/-- The value of an integer expression that is made of literals only (the indices of staged loops are literals):
known when the kernel is built. A printer may print the value in place of the expression. -/
def Expr.constInt? {S : Sig} {Γ : List Ty} : Expr S Γ .int → Option Int
  | .litInt n => some n
  | .ineg a => a.constInt?.map (- ·)
  | .ibin op a b => do
    let x ← a.constInt?
    let y ← b.constInt?
    pure (op.eval x y)
  | _ => none

/-- The value of a condition that its literals decide: made of literals only, or a conjunction with a side that
is `false` (a disjunction with a side that is `true`), whatever the other side is
(`Expr.Lemmas.eval_of_constBool?`). -/
def Expr.constBool? {S : Sig} {Γ : List Ty} : Expr S Γ .bool → Option Bool
  | .litBool b => some b
  | .icmp op a b => do
    let x ← a.constInt?
    let y ← b.constInt?
    pure (op.evalInt x y)
  | .not a => a.constBool?.map (! ·)
  | .and a b =>
    match a.constBool?, b.constBool? with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or a b =>
    match a.constBool?, b.constBool? with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | _ => none

/-- The locals after a statement that starts from the locals `ρ`. A store does not change them: the stores a
statement issues are `Stmt.writes`. -/
@[nospecialize] def Stmt.eval (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → Env R Γ
  | _, .skip, ρ => ρ
  | _, .seq a b, ρ => b.eval c (a.eval c ρ)
  | _, .assign v e, ρ => ρ.set v (e.eval c ρ)
  | _, .setComp v k e, ρ => ρ.set v (vset (ρ.get v) (k.eval c ρ) (e.eval c ρ))
  | _, .letMut e rest, ρ => (rest.eval c (e.eval c ρ, ρ)).2
  | _, .ite k t e, ρ => bif k.eval c ρ then t.eval c ρ else e.eval c ρ
  | _, .forRange lo hi body, ρ =>
    let l : Int := lo.eval c ρ
    let h : Int := hi.eval c ρ
    forLoop l (h - l).toNat (fun i ρ => (body.eval c (i, ρ)).2) ρ
  | _, .store _ _ _, ρ => ρ

/-- A store that a statement issues: the buffer, the index and the value. -/
structure Write (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (outs : List Ty) where
  {τ : Ty}
  target : Var outs τ
  idx : Int
  val : τ.denote R

/-- **The stores a statement issues**, in the order of the program. Together with `Stmt.eval` (the environment
after the statement) this is the meaning of a statement; a statement of a kernel without writable buffers issues
none. -/
@[nospecialize] def Stmt.writes (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → List (Write R S.outs)
  | _, .skip, _ => []
  | _, .seq a b, ρ => a.writes c ρ ++ b.writes c (a.eval c ρ)
  | _, .assign _ _, _ => []
  | _, .setComp _ _ _, _ => []
  | _, .letMut e rest, ρ => rest.writes c (e.eval c ρ, ρ)
  | _, .ite k t e, ρ => bif k.eval c ρ then t.writes c ρ else e.writes c ρ
  | _, .forRange lo hi body, ρ =>
    let l : Int := lo.eval c ρ
    let h : Int := hi.eval c ρ
    (forLoop l (h - l).toNat
      (fun i (st : Env R _ × List (Write R S.outs)) => ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1)))
      (ρ, [])).2
  | _, .store b i e, ρ => [{ target := b, idx := i.eval c ρ, val := e.eval c ρ }]

/-- The value a body returns from the locals `ρ`: its statements run in order, then the returned expression is
evaluated. -/
@[nospecialize] def Body.eval (c : Ctx R S) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → τ.denote R
  | _, _, .ret e, ρ => e.eval c ρ
  | _, _, .letMut e rest, ρ => rest.eval c (e.eval c ρ, ρ)
  | _, _, .seq s rest, ρ => rest.eval c (s.eval c ρ)

/-- **The stores the statements of a body issue**, in the order of the program (the returned expression issues
none). -/
@[nospecialize] def Body.writes (c : Ctx R S) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → List (Write R S.outs)
  | _, _, .ret _, _ => []
  | _, _, .letMut e rest, ρ => rest.writes c (e.eval c ρ, ρ)
  | _, _, .seq s rest, ρ => s.writes c ρ ++ rest.writes c (s.eval c ρ)

/-- The output element `i` of the kernel. -/
@[nospecialize] def ElemKernel.evalAt {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (i : Nat)
    (odims : List Nat := []) : out.denote R :=
  k.body.eval { params := params, bufs := bufs, gid := i, odims := odims } ()

end Ops

end NumLean.KernelLang
