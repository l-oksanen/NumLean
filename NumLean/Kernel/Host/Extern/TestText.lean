/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Test

/-!
# The test of a launch as straight-line code: its text

`Host.Plan.test` interprets a plan: it walks the lists of the polynomials and of the conditions at every launch.
For a compiled kernel the plan is known when the kernel is compiled, so `@[kernel_extern]` (`Host/Extern/Attr.lean`)
writes **the test of the launches of one kernel as straight-line Lean code** and lets the kernel of Lean check
that this code is `Host.Plan.test` of the plan (a proof by reflexivity: `Host.Plan.test` of a literal plan unfolds
to that code). Here is the text the attribute elaborates:

* `Host.planText p`: the plan as a Lean term (its `Repr`);
* `Host.testText p K`: the Lean term `fun params ins gdims m proved => …` that is
  `Host.Plan.test p K params ins gdims 0 m proved` for the kernel constant named `K`: every number of the launch
  is read once (a `let`; a parameter by projection of the tuple, `params.2.2.1`, not by a walk over the signature),
  every product of numbers is computed once, and the polynomials are sums of these;
* `Host.testTextP p isInt nbufs rank`: the same test **on the operands themselves**
  (`fun p0 … n0 … g0 … m proved => …`: the parameters, the numbers of scalars of the buffers, the extents of the
  grid, the flag `proved`), for a kernel whose parameters are reals and `int`s and whose buffers are tensors of
  reals over one axis: the test of the launches that build no tuple (`X.launch<p>`, `Host/Extern/Attr.lean`).

Both are functions of a plan, evaluated when the attribute runs (`Host.Plan.of` of the kernel), like the C text
of the kernel. Nothing here is trusted: a text that were not the test would not pass the check.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The plan as a Lean term.** -/
def planText (p : Plan) : String := (repr p).pretty 1000000

namespace TestText

/-- What has been written: the `let`s so far, and the names of the numbers and of the products that have one.
The flag of an entry says for which elements of the output it was computed (rounded up: the bound; rounded down:
the conditions). -/
structure St where
  /-- The `let`s, each `let x := e;`. -/
  lets : Array String := #[]
  /-- The number of names given. -/
  count : Nat := 0
  /-- The numbers that have a name. -/
  atoms : List ((Bound.Atom × Bool) × String) := []
  /-- The products that have a name. -/
  monos : List ((Bound.Mono × Bool) × String) := []

/-- The writer. -/
abbrev M := StateM St

/-- A new name for the expression `rhs`. -/
def bind (rhs : String) : M String := do
  let s ← get
  let nm := s!"x{s.count}"
  set { s with lets := s.lets.push s!"let {nm} := {rhs};", count := s.count + 1 }
  pure nm

/-- The atom depends on the number of elements of the output `0`. -/
def usesOut : Bound.Atom → Bool
  | .osize 0 => true
  | .mul a b => usesOut a || usesOut b
  | .cdiv a c => usesOut a || usesOut c
  | _ => false

/-- **How the text of a test reads the numbers of a launch**: the text of each number that is read from the
operands, the parameters or the grid. `named`: the number is given a name by a `let` (a call that is to be
evaluated once); otherwise the text is used where the number is needed (a variable). -/
structure Acc where
  /-- The numbers get a name by a `let`. -/
  named : Bool
  /-- The extent of the axis `j` of the grid. -/
  gdim : Nat → String
  /-- `Host.gaxis0 gdims ng r`. -/
  gaxis0 : Nat → String
  /-- The number of elements of the input buffer `b`. -/
  size : Nat → String
  /-- The extent of the axis `a` of the input buffer `b`. -/
  dim : Nat → Nat → String
  /-- The magnitude of the `int` parameter `j`. -/
  param : Nat → String
  /-- The magnitude that bounds the elements of the input buffer `b`. -/
  erange : Nat → String
  /-- The `int` parameter `j` is not negative. -/
  paramNonneg : Nat → String
  /-- The elements of the input buffer `b` are not negative. -/
  elemsNonneg : Nat → String

/-- The parameter `j` of the tuple `params`, by projection: `params.2.2.1` for `j = 2`. It is `Env.intAt params j`
for an `int` parameter (`Host.paramMag`, `Host.paramNonneg` unfold to it), without the walk over the signature at
every launch. The atoms of the bound and the conditions name only `int` parameters (`paramBounds`); a text that
named another one would not elaborate. -/
def paramProj (j : Nat) : String :=
  "params" ++ String.join (List.replicate j ".2") ++ ".1"

/-- The numbers of a launch read from the tuples `params`, `ins` and the list `gdims` of a launch of the kernel
constant `K`: `Host.atom` unfolded once; a parameter by projection (`paramProj`). -/
def Acc.generic (K : String) : Acc where
  named := true
  gdim j := s!"List.getD gdims {j} 1"
  gaxis0 r := s!"NumLean.KernelLang.Host.gaxis0 gdims ng {r}"
  size b := s!"NumLean.KernelLang.Host.insSize (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"
  dim b a := s!"NumLean.KernelLang.Host.insDim (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b} {a}"
  param j := s!"(Int.natAbs {paramProj j})"
  erange b := s!"NumLean.KernelLang.Host.insMag (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"
  paramNonneg j := s!"(decide ((0 : Int) ≤ {paramProj j}))"
  elemsNonneg b := s!"NumLean.KernelLang.Host.insNonneg (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"

/-- The product of the extents of the axes `1, …, r - 1` of a grid whose extents are the variables `g0, g1, …`
(`1` for an axis the grid has not): `axisStride [g0, …] r 0`, unfolded. -/
def strideText (rank r : Nat) : String :=
  (List.range' 1 (r - 1)).foldl (fun acc l => s!"({acc}) * {if l < rank then s!"g{l}" else "1"}") "1"

/-- **The numbers of a launch read from the operands themselves**: the launch has the parameters `p0, p1, …`
(`isInt[j]`: the parameter `j` is an `int`; the others are reals), buffers of reals that are tensors of
`n0, n1, …` scalars over one axis, and a grid of `rank` axes with the extents `g0, g1, …`. Each text is what the
text of `Acc.generic` is for the tuples and the list of such a launch, by definition (the kernel of Lean checks
it when `@[kernel_extern]` declares the test). -/
def Acc.plain (isInt : List Bool) (rank : Nat) : Acc where
  named := false
  gdim j := if j < rank then s!"g{j}" else "1"
  gaxis0 r := s!"((ng - 1) / ({strideText rank r}) + 1)"
  size b := s!"n{b}"
  dim b a := if a = 0 then s!"n{b}" else "1"
  param j := if isInt.getD j false then s!"(Int.natAbs p{j})" else "0"
  erange _ := "0"
  paramNonneg j := if isInt.getD j false then s!"(decide ((0 : Int) ≤ p{j}))" else "true"
  elemsNonneg _ := "false"

/-- The name of a number of the launch, read as `A` says; `up`: the elements of the output are rounded
up. The expression is `Host.atom` unfolded once. -/
def atom (A : Acc) (up : Bool) (a : Bound.Atom) : M String := do
  let key := (a, up && usesOut a)
  if let some nm := (← get).atoms.lookup key then return nm
  let named (rhs : String) : M String := do
    let nm ← bind rhs
    modify fun s => { s with atoms := (key, nm) :: s.atoms }
    pure nm
  let read (rhs : String) : M String := if A.named then named rhs else pure rhs
  match a with
  | .groups => pure "ng"
  | .gdim j => read (A.gdim j)
  | .gaxis0 r => named (A.gaxis0 r)
  | .size b => read (A.size b)
  | .dim b a => read (A.dim b a)
  | .osize j => pure (if j = 0 then (if up then "nU" else "nD") else "0")
  | .param j => named (A.param j)
  | .erange b => read (A.erange b)
  | .loc _ => pure "0"
  | .gix _ _ => pure "0"
  | .mul x y => do
    let x ← atom A up x
    let y ← atom A up y
    named s!"{x} * {y}"
  | .cdiv x y => do
    let x ← atom A up x
    let y ← atom A up y
    named s!"NumLean.KernelLang.Host.cdiv {x} {y}"

/-- The product of the names `xs`, as `Host.monoVal` associates it. -/
def prodText : List String → String
  | [] => "1"
  | [x] => x
  | x :: xs => s!"{x} * ({prodText xs})"

/-- The name of the value of a monomial with at least two atoms; the text of the others. -/
def mono (A : Acc) (up : Bool) (m : Bound.Mono) : M String := do
  match m with
  | [] => pure "1"
  | [a] => atom A up a
  | _ =>
    let key := (m, up && m.any usesOut)
    if let some nm := (← get).monos.lookup key then return nm
    let xs ← m.mapM (atom A up)
    let nm ← bind (prodText xs)
    modify fun s => { s with monos := (key, nm) :: s.monos }
    pure nm

/-- The text of a term, as `Host.termVal` computes it. -/
def term (A : Acc) (up : Bool) (t : Bound.Mono × Nat) : M String := do
  match t.1 with
  | [] => pure s!"{t.2}"
  | m =>
    let x ← mono A up m
    pure (if t.2 = 1 then x else s!"{t.2} * {x}")

/-- The texts `xs` joined by the operator `op`, associated to the right, as `Host.polyVal`, `Host.anyNonneg` and
`Host.condsOK` associate; `unit` for none. Every partial result gets a name, so that the text has no deep
nesting (a `let` is nothing for the check by reflexivity). -/
def chain (op unit : String) : List String → M String
  | [] => pure unit
  | [x] => pure x
  | x :: xs => do
    let r ← chain op unit xs
    bind s!"({x}) {op} {r}"

/-- The text of the value of a polynomial. -/
def poly (A : Acc) (up : Bool) (ts : List (Bound.Mono × Nat)) : M String := do
  chain "+" "0" (← ts.mapM (term A up))

/-- The text of a condition, as `Host.condOK` computes it. -/
def cond (A : Acc) (c : InBounds.Cond) : M String := do
  match c with
  | .any alts =>
    let xs ← alts.mapM fun p => do
      let neg ← poly A false p.neg.terms
      let pos ← poly A false p.pos.terms
      bind s!"Nat.ble ({neg}) ({pos})"
    chain "||" "false" xs
  | .param j => pure (A.paramNonneg j)
  | .elems b => pure (A.elemsNonneg b)

/-- The `let`s written since the count `from`, one per line. -/
def letsFrom (s : St) (start : Nat) : String :=
  String.join ((s.lets.toList.drop start).map fun l => s!"      {l}\n")

end TestText

open TestText in
/-- The text of the test after its head: the bound, the conditions, the verdict. `head` opens the test and
`fallback` closes it (the test of the grid and of the storage of the buffers, when the text has it). -/
def testBody (p : Plan) (A : Acc) (ng head fallback : String) : String :=
  let wd := p.owidths.getD 0 1
  let nU := if wd = 1 then "m" else s!"NumLean.KernelLang.Host.elemsUp m {wd}"
  let nD := if wd = 1 then "m" else s!"NumLean.KernelLang.Host.elemsDown m {wd}"
  match p.bound with
  | none => head ++ "    NumLean.KernelLang.Host.Verdict.semantics\n" ++ fallback
  | some q =>
    let (b, s1) := (poly A true q.terms).run {}
    let (allIn, s2) := (match p.conds with
      | none => (pure "false" : M String)
      | some cs => do chain "&&" "true" (← cs.mapM (cond A))).run s1
    head ++
      s!"      let ng := {ng};\n      let nU := {nU};\n      let nD := {nD};\n" ++
      letsFrom s1 0 ++
      s!"      let b := {b};\n" ++
      "      if NumLean.KernelLang.Host.below b 63 && NumLean.KernelLang.Host.below m 63 then\n" ++
      letsFrom s2 s1.lets.size ++
      s!"      let allIn := {allIn};\n" ++
      "      if NumLean.KernelLang.Host.below b 31 && NumLean.KernelLang.Host.below m 31 then\n" ++
      "        (if allIn then NumLean.KernelLang.Host.Verdict.i32In else NumLean.KernelLang.Host.Verdict.i32)\n" ++
      "      else (if allIn then NumLean.KernelLang.Host.Verdict.i64In else NumLean.KernelLang.Host.Verdict.i64)\n" ++
      "      else NumLean.KernelLang.Host.Verdict.semantics\n" ++ fallback

/-- The first test of `Plan.test`, for a kernel with a call of a primitive with a precondition: the semantics
unless the launch has a proof of `Kernel.CallsPre` (`proved`). Nothing for another kernel (`false && !proved`
is `false`). -/
def gateText (p : Plan) : String :=
  if p.pre then "  if !proved then NumLean.KernelLang.Host.Verdict.semantics else\n" else ""

/-- **The test of the launches of the kernel constant `K` with the plan `p`, to the output `0`, as straight-line
Lean code**: the term `fun params ins gdims m proved => …`, which is `Host.Plan.test p K params ins gdims 0 m proved`
unfolded (see the module documentation). -/
def testText (p : Plan) (K : String) : String :=
  let grid := match p.grid with
    | none => "none"
    | some r => s!"(some {r})"
  let head := s!"fun params ins gdims m proved =>\n" ++ gateText p ++
    s!"  if NumLean.KernelLang.Host.gridOK {grid} gdims && " ++
    s!"NumLean.KernelLang.Host.storesOK (NumLean.KernelLang.Kernel.sig {K}).bufs ins then\n"
  testBody p (TestText.Acc.generic K) "NumLean.KernelLang.axesSize gdims" head
    "  else NumLean.KernelLang.Host.Verdict.semantics"

/-- The product of the extents `g0, …` of a grid of `rank` axes, as `axesSize [g0, …]` unfolds. -/
def groupsText : Nat → String
  | 0 => "1"
  | rank + 1 =>
    let rec go : Nat → Nat → String
      | i, 0 => s!"g{i}"
      | i, k + 1 => s!"g{i} * ({go (i + 1) k})"
    go 0 rank

/-- **The test of the launches on the operands themselves, as straight-line Lean code**: for a kernel with the
plan `p` whose parameters are reals and `int`s (`isInt`), whose `nbufs` buffers are tensors of reals over one
axis, launched over a grid of `rank` axes, the term `fun p0 … n0 … g0 … m proved => …` of the parameters, of the
numbers of scalars of the buffers, of the extents of the grid, of the number of scalars of the output and of the
flag `proved`. It is `Host.Plan.test p K (p0, …) (AnyBuf.ofTensor x0, …) [g0, …] 0 m proved` for tensors
`x0 : R^[n0], …`, unfolded: the test of the grid and of the storage of the buffers holds by evaluation and is not
in the text. -/
def testTextP (p : Plan) (isInt : List Bool) (nbufs rank : Nat) : String :=
  let ps := String.join ((List.range isInt.length).map fun j => s!" p{j}")
  let ns := String.join ((List.range nbufs).map fun j => s!" n{j}")
  let gs := String.join ((List.range rank).map fun j => s!" g{j}")
  let head := s!"fun{ps}{ns}{gs} m proved =>\n" ++ gateText p
  testBody p (TestText.Acc.plain isInt rank) (groupsText rank) head ""

end NumLean.KernelLang.Host
