module

public import NumLean.Kernel.Host.Test

/-!
# The test of a launch as straight-line code: its text

`Host.Plan.test` interprets a plan: it walks the lists of the polynomials and of the conditions at every launch.
For a compiled kernel the plan is known when the kernel is compiled, so `@[kernel_extern]` (`Host/Attr.lean`)
writes **the test of the launches of one kernel as straight-line Lean code** and lets the kernel of Lean check
that this code is `Host.Plan.test` of the plan (a proof by reflexivity: `Host.Plan.test` of a literal plan unfolds
to that code). Here is the text the attribute elaborates:

* `Host.planText p`: the plan as a Lean term (its `Repr`);
* `Host.testText p K`: the Lean term `fun params ins gdims m => …` that is `Host.Plan.test p K params ins gdims 0 m`
  for the kernel constant named `K`: every number of the launch is read once (a `let`), every product of numbers
  is computed once, and the polynomials are sums of these.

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

/-- The name of a number of the launch, for the kernel constant `K`; `up`: the elements of the output are rounded
up. The expression is `Host.atom` unfolded once. -/
def atom (K : String) (up : Bool) (a : Bound.Atom) : M String := do
  let key := (a, up && usesOut a)
  if let some nm := (← get).atoms.lookup key then return nm
  let named (rhs : String) : M String := do
    let nm ← bind rhs
    modify fun s => { s with atoms := (key, nm) :: s.atoms }
    pure nm
  match a with
  | .groups => pure "ng"
  | .gdim j => named s!"List.getD gdims {j} 1"
  | .gaxis0 r => named s!"NumLean.KernelLang.Host.gaxis0 gdims ng {r}"
  | .size b => named s!"NumLean.KernelLang.Host.insSize (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"
  | .dim b a => named s!"NumLean.KernelLang.Host.insDim (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b} {a}"
  | .osize j => pure (if j = 0 then (if up then "nU" else "nD") else "0")
  | .param j => named s!"NumLean.KernelLang.Host.paramMag (NumLean.KernelLang.Kernel.sig {K}).params params {j}"
  | .erange b => named s!"NumLean.KernelLang.Host.insMag (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"
  | .loc _ => pure "0"
  | .gix _ _ => pure "0"
  | .mul x y => do
    let x ← atom K up x
    let y ← atom K up y
    named s!"{x} * {y}"
  | .cdiv x y => do
    let x ← atom K up x
    let y ← atom K up y
    named s!"NumLean.KernelLang.Host.cdiv {x} {y}"

/-- The product of the names `xs`, as `Host.monoVal` associates it. -/
def prodText : List String → String
  | [] => "1"
  | [x] => x
  | x :: xs => s!"{x} * ({prodText xs})"

/-- The name of the value of a monomial with at least two atoms; the text of the others. -/
def mono (K : String) (up : Bool) (m : Bound.Mono) : M String := do
  match m with
  | [] => pure "1"
  | [a] => atom K up a
  | _ =>
    let key := (m, up && m.any usesOut)
    if let some nm := (← get).monos.lookup key then return nm
    let xs ← m.mapM (atom K up)
    let nm ← bind (prodText xs)
    modify fun s => { s with monos := (key, nm) :: s.monos }
    pure nm

/-- The text of a term, as `Host.termVal` computes it. -/
def term (K : String) (up : Bool) (t : Bound.Mono × Nat) : M String := do
  match t.1 with
  | [] => pure s!"{t.2}"
  | m =>
    let x ← mono K up m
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
def poly (K : String) (up : Bool) (ts : List (Bound.Mono × Nat)) : M String := do
  chain "+" "0" (← ts.mapM (term K up))

/-- The text of a condition, as `Host.condOK` computes it. -/
def cond (K : String) (c : SBound.Cond) : M String := do
  match c with
  | .any alts =>
    let xs ← alts.mapM fun p => do
      let neg ← poly K false p.neg.terms
      let pos ← poly K false p.pos.terms
      bind s!"Nat.ble ({neg}) ({pos})"
    chain "||" "false" xs
  | .param j => pure s!"NumLean.KernelLang.Host.paramNonneg (NumLean.KernelLang.Kernel.sig {K}).params params {j}"
  | .elems b => pure s!"NumLean.KernelLang.Host.insNonneg (NumLean.KernelLang.Kernel.sig {K}).bufs ins {b}"

/-- The `let`s written since the count `from`, one per line. -/
def letsFrom (s : St) (start : Nat) : String :=
  String.join ((s.lets.toList.drop start).map fun l => s!"      {l}\n")

end TestText

open TestText in
/-- **The test of the launches of the kernel constant `K` with the plan `p`, to the output `0`, as straight-line
Lean code**: the term `fun params ins gdims m => …`, which is `Host.Plan.test p K params ins gdims 0 m` unfolded
(see the module documentation). -/
def testText (p : Plan) (K : String) : String :=
  let wd := p.owidths.getD 0 1
  let nU := if wd = 1 then "m" else s!"NumLean.KernelLang.Host.elemsUp m {wd}"
  let nD := if wd = 1 then "m" else s!"NumLean.KernelLang.Host.elemsDown m {wd}"
  let grid := match p.grid with
    | none => "none"
    | some r => s!"(some {r})"
  let head := s!"fun params ins gdims m =>\n  if NumLean.KernelLang.Host.gridOK {grid} gdims && " ++
    s!"NumLean.KernelLang.Host.storesOK (NumLean.KernelLang.Kernel.sig {K}).bufs ins then\n"
  let fallback := "  else NumLean.KernelLang.Host.Verdict.semantics"
  match p.bound with
  | none => head ++ "    NumLean.KernelLang.Host.Verdict.semantics\n" ++ fallback
  | some q =>
    let (b, s1) := (poly K true q.terms).run {}
    let (allIn, s2) := (match p.conds with
      | none => (pure "false" : M String)
      | some cs => do chain "&&" "true" (← cs.mapM (cond K))).run s1
    head ++
      s!"      let ng := NumLean.KernelLang.axesSize gdims;\n      let nU := {nU};\n      let nD := {nD};\n" ++
      letsFrom s1 0 ++
      s!"      let b := {b};\n" ++
      "      if NumLean.KernelLang.Host.below b 63 && NumLean.KernelLang.Host.below m 63 then\n" ++
      letsFrom s2 s1.lets.size ++
      s!"      let allIn := {allIn};\n" ++
      "      if NumLean.KernelLang.Host.below b 31 && NumLean.KernelLang.Host.below m 31 then\n" ++
      "        (if allIn then NumLean.KernelLang.Host.Verdict.i32In else NumLean.KernelLang.Host.Verdict.i32)\n" ++
      "      else (if allIn then NumLean.KernelLang.Host.Verdict.i64In else NumLean.KernelLang.Host.Verdict.i64)\n" ++
      "      else NumLean.KernelLang.Host.Verdict.semantics\n" ++ fallback

end NumLean.KernelLang.Host
