module

public import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.IR.Loads

/-!
# Loads and stores in bounds: conditions on the numbers of a launch, found once

A load outside its buffer is zero and a store outside its output is dropped, so generated code tests every load
and every store. Here the question "is every load and every store of this launch inside its buffer?" is answered
**once per kernel**, with the numbers of a launch as symbols: `Kernel.boundsWhen k` is a list of conditions on
these numbers (`SBound.Cond`), and in every launch in which all of them hold, every load of every work item is
inside its buffer and every store is inside its output or its shared array. A launch evaluates a few polynomials
(`Kernel.inBounds`) and then runs the code without the tests.

## The analysis

* The abstract value of an integer (`SBound.SV`) is a set of **lower bounds** and a set of **upper bounds**, each a
  polynomial with integer coefficients (`SBound.SPoly`, a difference of two `Bound.Poly`) in the numbers of a
  launch (`Bound.Atom`): the value is at least every lower bound and at most every upper bound. Several bounds
  are kept because a minimum has two upper bounds and neither is the smaller for every launch.
* `+`, `-` and the product with a literal are exact on the bounds. A product of two values needs both to be
  non-negative; what is needed and is not evident from the bounds becomes a **condition of the launch**
  (`St.need`): "one of these polynomials is non-negative". A quotient or a remainder of non-negative integers is
  between `0` and the dividend; by a positive literal, a literal bound is divided, and a remainder is below the
  literal.
* **A quotient by `c`**, a literal or a polynomial (a parameter, a product of parameters), also keeps that `c`
  times it is at most the dividend (`SV.qhi`), through sums, products and the variable of a loop that it bounds:
  the vector load at `i * (K / c) + k / c` is inside a buffer of `I * K` scalars, and for `j < a / P` the product
  `j * P` is at most `a - P`. The quotient itself, of an integer below `a` by `c` when `a` and `c` are products of
  numbers of the launch, is below **the quotient of these numbers rounded up**, which is a number of the launch
  (`Bound.Atom.cdiv`, `SPoly.quotBound`): the index `e / cols` of the entry `e < rows * cols` is below `rows`.
  **A remainder by a polynomial `c`** in the numbers of the launch is below `c`, with the condition `c ≥ 1`.
* **A bound may mention the value of a local and the index of the running group**, as symbolic atoms
  (`Bound.Atom.loc`, `Bound.Atom.gix`): a local that is evidently non-negative has, besides its bounds, itself as
  a lower and an upper bound (`symVar`), and so has `Expr.gaxis r k`. The lane `p` reads `x[p + j * P]` for
  `j < (n - p + P - 1) / P`: the bound `n - p - 1` of `j * P` and the bound `p` of `p` add to `n - 1`. Such a
  bound holds for the work item that is running with the values its locals have, so the bounds that mention a
  local are dropped when it is assigned and when it goes out of scope (`SV.restrict`), the bounds of the variable
  of a loop mention only locals that the body does not assign, and no symbolic bound is kept from one step of a
  group to the next. A condition of the launch has no symbolic atom (`SPoly.launch`).
* The position of the group (`Expr.gid`) is in `[0, groups)`, its index along the axis `k` of the grid
  (`Expr.gaxis r k`) in `[0, gdim k)` and along the first axis in `[0, gaxis0 r)`; `Expr.odim k` is `gdim k`; the
  local index `lid` is in `[0, lsize)` and the local indices along the axes of a work-group below the extents
  (literals); the counter of a loop of the group and a loop variable are within the bounds of the loop.
* An `int` parameter is taken as non-negative, which is a condition of the launch (`Cond.param`); its value is
  then its magnitude, the atom `param j`. An element loaded from a buffer of integers is taken as non-negative
  (`Cond.elems`) and is then at most the proved magnitude of the elements of that buffer (the atom `erange b`).
* A load at the index `i` of the buffer `b` adds the conditions `0 ≤ i` and `i < size b`; a store at the index
  `i` of the output `j` the conditions `0 ≤ i` and `i < osize j`. The sizes of the shared arrays are literals of
  the kernel, so a load or a store of a shared array is decided when the kernel is built, or becomes a condition
  on the other numbers.
* **Conditions of the kernel are used** (`SBound.Facts`): under `if c` a comparison of `c` between two integer
  expressions bounds each of them by the bounds of the other, for the branch in which it holds; the fact is
  attached to the expression itself (`SBound.IKey`, a syntactic key), so `if i * K + j < n then … x[i * K + j]`
  is in bounds, and so is a variable compared with a bound (the staged loop of a group, `Stmt.groupFor`). Facts
  follow the statements of the branch as long as none assigns a local, and are dropped in the body of a loop.
* With `lz := true` the analysis is for code that **evaluates a `select`, `&&` and `||` lazily** (as the code
  generator's C does): the selected side of `select(c, a, b)` and the second operand of `&&` and `||` use the
  condition, and a load there is asked to be in bounds only when it is performed (`Expr.GLoads true`). With
  `lz := false` both sides of a selection count, as in `Expr.Loads`.
* What the analysis does not follow gives no bounds, and a load or a store whose index has none makes the answer
  `none` ("not known": the launch keeps its tests).

## What this file offers

* `SBound.SPoly`, `SBound.SV`, `SBound.Cond`, `SBound.St`: signed polynomials, abstract values, conditions, the
  state of the analysis; `SBound.exprSV`, `SBound.stmtSV`, `SBound.progSV`: the walk over expressions, statements
  and programs; `SBound.prune`: the conditions without the ones another implies; `SBound.maxima`: the
  alternatives of a condition without the ones another makes superfluous;
* **`Kernel.boundsWhen : Kernel → (lz : Bool := false) → Option (List SBound.Cond)`**;
* `SBound.Cond.holds`, **`Kernel.inBounds`**: the test of a launch, on its numbers `Kernel.atoms`;
  `Kernel.launchInBounds`: the test with the numbers read from the inputs of a launch on tensors;
* the specification: `Expr.GLoads`, `Stmt.GLoads` (the loads that are performed, with lazy guards or not),
  `Prog.LoadsInBounds`, `Prog.GuardedLoadsInBounds`, `Prog.StoresInBounds` (every load and every store of every
  work item in every step of a group).

The soundness theorems are in `Machine/InBoundsLemmas.lean` (`Kernel.Lemmas.loadsInBounds_of_boundsWhen`,
`guardedLoadsInBounds_of_boundsWhen`, `storesInBounds_of_boundsWhen`); the proofs are in
`Machine/Internal/InBounds*.lean`.

## What the analysis does not follow

* an `int` variable assigned in a loop or in a branch of an `if` (it has no bounds in the loop and after it); a
  private `int` variable assigned in a loop of the group;
* a small array of integers, the result of an integer primitive, an element of a **shared** array of integers;
* a negative `int` parameter or a buffer of integers with a negative element: the conditions fail; a remainder
  by a parameter that is zero (an axis without indices): the condition `c ≥ 1` fails;
* relations between two integers other than the ones above: a local enters a bound only as itself (not a local
  that may be negative, not a real relation between two locals that are both assigned in a loop), and at most
  three symbolic and three other bounds of a value are kept (`cap`);
* the quotient of an integer by a polynomial `c` is bounded by a number of the launch only when the dividend is
  below a product of numbers of the launch and `c` is such a product (`SPoly.quotBound`); in a launch in which
  that product is not a multiple of `c` the bound is the quotient rounded up;
* a condition is used only as bounds of the two sides of a comparison (and of the side without an added
  literal); equalities such as `K % v == 0` say nothing about `K / v`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

deriving instance DecidableEq for Bound.Poly

namespace SBound

open NumLean.KernelLang.Bound (Atom Mono Poly)

/-! ### Signed polynomials -/

/-- The terms of two sorted lists with the common part of every monomial removed from both. -/
def cancelTerms : List (Mono × Nat) → List (Mono × Nat) → List (Mono × Nat) × List (Mono × Nat)
  | [], q => ([], q)
  | p, [] => (p, [])
  | (m, c) :: p, (m', c') :: q =>
    if m = m' then
      let r := cancelTerms p q
      (if c' < c then (m, c - c') :: r.1 else r.1, if c < c' then (m, c' - c) :: r.2 else r.2)
    else if compare m m' = .lt then
      let r := cancelTerms p ((m', c') :: q)
      ((m, c) :: r.1, r.2)
    else
      let r := cancelTerms ((m, c) :: p) q
      (r.1, (m', c') :: r.2)

/-- A polynomial with integer coefficients in the numbers of a launch: `pos - neg`, kept with no monomial in
both. -/
structure SPoly where
  pos : Poly := ⟨[]⟩
  neg : Poly := ⟨[]⟩
  deriving Repr, DecidableEq

namespace SPoly

/-- The same polynomial with no monomial in both parts. -/
def norm (p : SPoly) : SPoly :=
  let r := cancelTerms p.pos.terms p.neg.terms
  ⟨⟨r.1⟩, ⟨r.2⟩⟩

/-- The constant polynomial. -/
def const (c : Int) : SPoly := if 0 ≤ c then ⟨.const c.toNat, ⟨[]⟩⟩ else ⟨⟨[]⟩, .const (-c).toNat⟩

/-- The polynomial of one atom. -/
def atom (a : Atom) : SPoly := ⟨.atom a, ⟨[]⟩⟩

/-- The sum. -/
def add (p q : SPoly) : SPoly := norm ⟨p.pos.add q.pos, p.neg.add q.neg⟩

/-- The negation. -/
def neg' (p : SPoly) : SPoly := ⟨p.neg, p.pos⟩

/-- The difference. -/
def sub (p q : SPoly) : SPoly := p.add q.neg'

/-- The product. -/
def mul (p q : SPoly) : SPoly :=
  norm ⟨(p.pos.mul q.pos).add (p.neg.mul q.neg), (p.pos.mul q.neg).add (p.neg.mul q.pos)⟩

/-- The value for the numbers `ν` of a launch. -/
def eval (ν : Atom → Nat) (p : SPoly) : Int := (p.pos.eval ν : Int) - (p.neg.eval ν : Int)

/-- Evidently non-negative: no term is subtracted (the numbers of a launch are natural). -/
def nonneg (p : SPoly) : Bool := p.neg.terms.isEmpty

/-- The same lists of terms. -/
def beq (p q : SPoly) : Bool := p.pos.terms == q.pos.terms && p.neg.terms == q.neg.terms

/-- `p ≤ q` evidently: `q - p` has no subtracted term. -/
def le (p q : SPoly) : Bool := (q.sub p).nonneg

/-- The integer the polynomial is, when it has no atom. -/
def lit? (p : SPoly) : Option Int :=
  match p.pos.terms, p.neg.terms with
  | [], [] => some 0
  | [([], c)], [] => some c
  | [], [([], c)] => some (-(c : Int))
  | _, _ => none

/-- An upper bound of the quotient by the literal `c` of a non-negative integer that is at most `p`: a literal
bound is divided (toward zero), another bound is kept. -/
def divLit (c : Int) (p : SPoly) : SPoly :=
  match p.lit? with
  | some m => if 0 < c then const (m.tdiv c) else p
  | none => p

/-- Whether every atom of the polynomial satisfies `f`. -/
def allAtoms (f : Atom → Bool) (p : SPoly) : Bool :=
  p.pos.terms.all (fun t => t.1.all f) && p.neg.terms.all (fun t => t.1.all f)

/-- **A polynomial in the numbers of a launch**: it has no symbolic atom (the value of a local, the index of the
running group). Only such a polynomial is a condition of a launch. -/
def launch (p : SPoly) : Bool := p.allAtoms fun a => !a.isSym

/-- The atoms `a :: m` when the polynomial is their product, with the coefficient one, and none is symbolic. -/
def mono? (p : SPoly) : Option (Atom × Mono) :=
  match p.pos.terms, p.neg.terms with
  | [(a :: m, 1)], [] => if (a :: m).all (fun a => !a.isSym) then some (a, m) else none
  | _, _ => none

/-- The product of the atoms `a :: m` as one atom. -/
def prodAtom : Atom → Mono → Atom
  | a, [] => a
  | a, b :: m => .mul a (prodAtom b m)

/-- **An upper bound of the quotient by `d` of a non-negative integer that is at most `h`**, when `h + 1` and
`d` are products of numbers of the launch: the quotient of these two numbers rounded up (`Atom.cdiv`), less one.
An index below `rows * cols` divided by `cols` is below `rows`. -/
def quotBound (h d : SPoly) : Option SPoly :=
  match (h.add (const 1)).mono?, d.mono? with
  | some (a, m), some (c, m') => some ((atom (.cdiv (prodAtom a m) (prodAtom c m'))).sub (const 1))
  | _, _ => none

end SPoly

/-! ### Abstract values, conditions and the state -/

/-- The different polynomials of a list, in order. -/
def uniq (l : List SPoly) : List SPoly :=
  l.foldl (fun acc p => if acc.any (·.beq p) then acc else acc ++ [p]) []

/-- At most three of the elements of a list that do not satisfy `f`, then at most three of those that do. -/
def capBy {α : Type} (f : α → Bool) (l : List α) : List α :=
  (l.filter fun x => !f x).take 3 ++ (l.filter f).take 3

/-- At most three different symbolic polynomials of a list, then at most three different polynomials in the
numbers of the launch. -/
def cap (l : List SPoly) : List SPoly := capBy SPoly.launch (uniq l)

/-- What is known of an integer: it is at least every polynomial of `lo` and at most every polynomial of `hi`;
and for every `(c, h)` of `qhi`, the polynomial `c` is non-negative and `c` times the integer is at most `h` (the
integer is a quotient by `c`, or a sum or a product with one: `c * (a / c) ≤ a`, which the bounds of `a / c` alone
do not say). A polynomial may have symbolic atoms: the bound then holds for the work item that is running, with
the values its locals have. -/
structure SV where
  lo : List SPoly
  hi : List SPoly
  qhi : List (SPoly × SPoly) := []
  deriving DecidableEq, Repr

/-- At most three symbolic quotient bounds of a list, then at most three in the numbers of the launch. -/
def capQ (l : List (SPoly × SPoly)) : List (SPoly × SPoly) := capBy (fun p => p.1.launch && p.2.launch) l

/-- The polynomial the value is, when its bounds are one polynomial. -/
def SV.point? (v : SV) : Option SPoly :=
  match v.lo, v.hi with
  | [l], [h] => if l = h then some l else none
  | _, _ => none

/-- The bounds of a value that have only atoms that satisfy `f`. -/
def SV.restrict (f : Atom → Bool) (v : SV) : SV :=
  { lo := v.lo.filter (·.allAtoms f), hi := v.hi.filter (·.allAtoms f),
    qhi := v.qhi.filter fun p => p.1.allAtoms f && p.2.allAtoms f }

/-- The value that is the polynomial `p`. -/
def SV.point (p : SPoly) : SV := { lo := [p], hi := [p] }

/-- The literal the value is, when its bounds are one literal. -/
def SV.lit? (v : SV) : Option Int :=
  match v.lo, v.hi with
  | [l], [h] => match l.lit?, h.lit? with
    | some a, some b => if a = b then some a else none
    | _, _ => none
  | _, _ => none

/-- The bounds of a value plus the literal `c`. -/
def SV.shift (c : Int) (v : SV) : SV :=
  { lo := v.lo.map (·.add (SPoly.const c)), hi := v.hi.map (·.add (SPoly.const c)) }

/-- A condition of a launch. -/
inductive Cond where
  /-- One of these polynomials in the numbers of the launch is non-negative. -/
  | any (alts : List SPoly)
  /-- The `int` parameter `j` is non-negative. -/
  | param (j : Nat)
  /-- Every element of the input buffer of integers `b` is non-negative. -/
  | elems (b : Nat)
  deriving Repr, DecidableEq

/-- The condition holds for the numbers `ν` of a launch whose `int` parameter `j` is non-negative when `pos j`
and whose buffer of integers `b` has no negative element when `epos b`. Only a polynomial in the numbers of the
launch counts (`SPoly.launch`; the analysis asks no other). -/
def Cond.holds (ν : Atom → Nat) (pos epos : Nat → Bool) : Cond → Bool
  | .any alts => alts.any fun p => p.launch && decide (0 ≤ p.eval ν)
  | .param j => pos j
  | .elems b => epos b

/-- `c` holds evidently whenever `d` does: for every polynomial of `d` there is one of `c`, in the numbers of the
launch, that is at least it. -/
def Cond.impliedBy (c d : Cond) : Bool :=
  match c, d with
  | .any cs, .any ds => !ds.isEmpty && ds.all fun q => cs.any fun p => p.launch && q.le p
  | .param i, .param j => i == j
  | .elems i, .elems j => i == j
  | _, _ => false

/-- The analysis so far: whether every load and store had bounds, and the conditions of the launch. -/
structure St where
  ok : Bool := true
  conds : List Cond := []

/-- The polynomials of a list without the ones that another polynomial of the list is evidently at least. -/
def maxima (l : List SPoly) : List SPoly :=
  l.foldl (fun kept q => if kept.any (q.le ·) then kept else kept.filter (fun p => !p.le q) ++ [q]) []

/-- One of the polynomials `alts` must be non-negative: nothing to ask when one evidently is; otherwise a
condition of the launch, on the ones in the numbers of the launch (without those that another one is evidently at
least: it is non-negative when they are); with no such polynomial, nothing is known. -/
def St.need (s : St) (alts : List SPoly) : St :=
  if alts.any (·.nonneg) then s
  else
    let l := maxima (alts.filter (·.launch))
    if l.isEmpty then { s with ok := false } else { s with conds := .any l :: s.conds }

/-- Something had no bounds. -/
def St.fail (s : St) : St := { s with ok := false }

/-- The state with the condition `c` asked, unless a condition asked before evidently implies it. -/
def St.ask (s : St) (c : Cond) : St :=
  if s.conds.any (fun d => c.impliedBy d) then s else { s with conds := c :: s.conds }

/-! ### The operations on abstract values -/

/-- The lower bounds of `a` and `b` that are evidently lower bounds of both; without one, `0`, with the
conditions that both are non-negative. -/
def lowerOfBoth (a b : List SPoly) (s : St) : List SPoly × St :=
  let c := (a.filter fun x => b.any fun y => x.le y) ++ (b.filter fun y => a.any fun x => y.le x)
  if c.isEmpty then ([SPoly.const 0], (s.need a).need b) else (cap c, s)

/-- The upper bounds of `a` and `b` that are evidently upper bounds of both; without one, the coefficient-wise
maximum of two bounds without subtracted terms; `none` when there are none. -/
def upperOfBoth (a b : List SPoly) : Option (List SPoly) :=
  let c := (a.filter fun x => b.any fun y => y.le x) ++ (b.filter fun y => a.any fun x => x.le y)
  if !c.isEmpty then some (cap c)
  else match a.find? (·.nonneg), b.find? (·.nonneg) with
    | some x, some y => some [⟨x.pos.cmax y.pos, ⟨[]⟩⟩]
    | _, _ => none

/-- The value times the literal `c`. A quotient bound by `c` itself is an upper bound of the product. -/
def SV.scale (c : Int) (v : SV) : SV :=
  let k := SPoly.const c
  if 0 ≤ c then
    { lo := v.lo.map (k.mul ·), hi := (v.qhi.filter (·.1 == k)).map (·.2) ++ v.hi.map (k.mul ·),
      qhi := v.qhi.map fun p => (p.1, k.mul p.2) }
  else { lo := v.hi.map (k.mul ·), hi := v.lo.map (k.mul ·) }

/-- All sums (products, …) of a polynomial of `a` and one of `b`. -/
def pairs (f : SPoly → SPoly → SPoly) (a b : List SPoly) : List SPoly :=
  cap (a.flatMap fun x => b.map fun y => f x y)

/-- The quotient bounds of a sum: of two quotients by the same `c`, and of a quotient by `c` and a value with an
upper bound. -/
def addQ (a b : SV) : List (SPoly × SPoly) :=
  capQ ((a.qhi.flatMap fun p => (b.qhi.filter (·.1 == p.1)).map fun q => (p.1, p.2.add q.2)) ++
    (a.qhi.flatMap fun p => b.hi.map fun h => (p.1, p.2.add (p.1.mul h))) ++
    (b.qhi.flatMap fun p => a.hi.map fun h => (p.1, (p.1.mul h).add p.2)))

/-- The quotient bounds of a product of non-negative values: an upper bound of one times a quotient bound of the
other. -/
def mulQ (a b : SV) : List (SPoly × SPoly) :=
  capQ ((b.qhi.flatMap fun p => a.hi.map fun h => (p.1, h.mul p.2)) ++
    (a.qhi.flatMap fun p => b.hi.map fun h => (p.1, p.2.mul h)))

/-- The quotient bounds of `a` by the polynomial that `b` is: upper bounds of the product of the two values. -/
def mulFront (a b : SV) : List SPoly :=
  match b.point? with
  | some d => (a.qhi.filter (·.1 == d)).map (·.2)
  | none => []

/-- The bounds of a binary integer operation from the bounds of its operands, with the conditions it needs. -/
def ibin (op : IBin) (a b : SV) (s : St) : Option SV × St :=
  match op with
  | .add => (some { lo := pairs SPoly.add a.lo b.lo, hi := pairs SPoly.add a.hi b.hi, qhi := addQ a b }, s)
  | .sub => (some { lo := pairs SPoly.sub a.lo b.hi, hi := pairs SPoly.sub a.hi b.lo }, s)
  | .mul =>
    match a.lit?, b.lit? with
    | some c, _ => (some (b.scale c), s)
    | _, some c => (some (a.scale c), s)
    | none, none =>
      -- both non-negative: the product is between the products of the bounds
      let s := (s.need a.lo).need b.lo
      let los := pairs SPoly.mul (a.lo.filter (·.nonneg)) (b.lo.filter (·.nonneg))
      -- a quotient by the other operand, times it, is at most the dividend
      (some { lo := if los.isEmpty then [SPoly.const 0] else los,
              hi := cap (mulFront a b ++ mulFront b a ++ a.hi.flatMap fun x => b.hi.map fun y => x.mul y),
              qhi := mulQ a b }, s)
  -- a quotient or a remainder of non-negative integers (rounding toward zero; by zero: `0` and the dividend) is
  -- between `0` and the dividend; by a positive literal `c` a literal bound is divided, `c` times the quotient is
  -- at most the dividend, and a remainder is below `c`
  | .div =>
    match b.lit? with
    | some c =>
      if 0 ≤ c then
        (some { lo := [SPoly.const 0], hi := a.hi.map (SPoly.divLit c), qhi := a.hi.map fun h => (SPoly.const c, h) },
          s.need a.lo)
      else (none, s)
    | none =>
      -- by a polynomial `d` (a parameter, a product of parameters): `d` times the quotient is at most the
      -- dividend, and the quotient is below the quotient of the numbers of the launch (`SPoly.quotBound`)
      match b.point? with
      | some d =>
        (some { lo := [SPoly.const 0], hi := cap (a.hi.filterMap (SPoly.quotBound · d) ++ a.hi),
                qhi := capQ (a.hi.map fun h => (d, h)) }, (s.need a.lo).need b.lo)
      | none => (some { lo := [SPoly.const 0], hi := a.hi }, (s.need a.lo).need b.lo)
  | .mod =>
    match b.lit? with
    | some c =>
      if 0 < c then (some { lo := [SPoly.const 0], hi := cap (SPoly.const (c - 1) :: a.hi) }, s.need a.lo)
      else if c = 0 then (some a, s) else (none, s)
    | none =>
      -- by a polynomial `d` in the numbers of the launch: below `d`, with the condition that `d` is positive
      match b.point? with
      | some d =>
        if d.launch then
          (some { lo := [SPoly.const 0], hi := cap (d.sub (SPoly.const 1) :: a.hi) },
            ((s.need a.lo).need b.lo).need [d.sub (SPoly.const 1)])
        else (some { lo := [SPoly.const 0], hi := a.hi }, (s.need a.lo).need b.lo)
      | none => (some { lo := [SPoly.const 0], hi := a.hi }, (s.need a.lo).need b.lo)
  | .min =>
    let r := lowerOfBoth a.lo b.lo s
    (some { lo := r.1, hi := cap (a.hi ++ b.hi) }, r.2)
  | .max =>
    match upperOfBoth a.hi b.hi with
    | some h => (some { lo := cap (a.lo ++ b.lo), hi := h }, s)
    | none => (none, s)

/-- The bounds of the `int` variables in scope, innermost first. -/
abbrev AEnv := List (Option SV)

/-! ### Facts: what a condition of the kernel says about an integer expression -/

/-- **The syntactic key of an integer expression** made of locals, parameters, literals, the numbers of the
launch and arithmetic: two expressions with the same key have the same value. A local and a parameter are named
by their positions. -/
inductive IKey where
  | var (i : Nat)
  | param (i : Nat)
  | gid
  | lit (n : Int)
  | neg (a : IKey)
  | bin (op : IBin) (a b : IKey)
  | gaxis (r k : Nat)
  | odim (k : Nat)
  | len (b : Nat)
  | dim (b k : Nat)
  deriving DecidableEq, Repr

/-- The key under one more local in front: every local moves by one. -/
def IKey.shift : IKey → IKey
  | .var i => .var (i + 1)
  | .neg a => .neg a.shift
  | .bin op a b => .bin op a.shift b.shift
  | k => k

/-- `some (k', c)` when the key is `k' + c` for a literal `c` (written `k' + c`, `c + k'` or `k' - c`). -/
def IKey.peel : IKey → Option (IKey × Int)
  | .bin .add a (.lit c) => some (a, c)
  | .bin .add (.lit c) a => some (a, c)
  | .bin .sub a (.lit c) => some (a, -c)
  | _ => none

/-- Facts: bounds of the values of the expressions with the given keys, valid where the facts are used. -/
abbrev Facts := List (IKey × SV)

/-- The facts under one more local in front. -/
def shiftFacts (F : Facts) : Facts := F.map fun p => (p.1.shift, p.2)

/-- The bounds `v` of the expression with the key `k`, as facts: of the key itself, and of the key without an
added literal. -/
def factsOf (k : Option IKey) (v : SV) : Facts :=
  match k with
  | none => []
  | some k =>
    (k, v) :: match k.peel with
      | some (k', c) => [(k', v.shift (-c))]
      | none => []

/-- The facts of `a + δ ≤ b`, for expressions with the keys `ka`, `kb` and the bounds `va`, `vb`: `a` is at most
every upper bound of `b` less `δ`, and `b` at least every lower bound of `a` plus `δ`. -/
def leFacts (δ : Int) (ka kb : Option IKey) (va vb : Option SV) : Facts :=
  (match vb with
    | some y => if y.hi.isEmpty then [] else factsOf ka { lo := [], hi := y.hi.map (·.sub (SPoly.const δ)) }
    | none => []) ++
  (match va with
    | some x => if x.lo.isEmpty then [] else factsOf kb { lo := x.lo.map (·.add (SPoly.const δ)), hi := [] }
    | none => [])

/-- The facts of the comparison `a op b` having the truth value `pol`. -/
def cmpFacts (op : Cmp) (pol : Bool) (ka kb : Option IKey) (va vb : Option SV) : Facts :=
  match op, pol with
  | .lt, true => leFacts 1 ka kb va vb
  | .lt, false => leFacts 0 kb ka vb va
  | .le, true => leFacts 0 ka kb va vb
  | .le, false => leFacts 1 kb ka vb va
  | .eq, true => leFacts 0 ka kb va vb ++ leFacts 0 kb ka vb va
  | .ne, false => leFacts 0 ka kb va vb ++ leFacts 0 kb ka vb va
  | _, _ => []

/-- The bounds `r` of the expression with the key `k`, with the bounds that the facts give it in front. -/
def tighten (F : Facts) (k : Option IKey) (r : Option SV) : Option SV :=
  match k with
  | none => r
  | some k =>
    let fs := F.filter fun p => p.1 == k
    if fs.isEmpty then r
    else
      let lo := fs.flatMap (·.2.lo)
      let hi := fs.flatMap (·.2.hi)
      some (match r with
        | some v => { lo := lo ++ v.lo, hi := hi ++ v.hi, qhi := v.qhi }
        | none => { lo := lo, hi := hi })

variable {S : Sig}

/-- The key of an expression, when it is an integer expression made of locals, parameters, literals, the numbers
of the launch and arithmetic. -/
def _root_.NumLean.KernelLang.Expr.key? {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option IKey
  | .int, .var v => some (.var v.idx)
  | .int, .param v => some (.param v.idx)
  | _, .gid => some .gid
  | _, .litInt n => some (.lit n)
  | _, .ineg a => a.key?.map .neg
  | _, .ibin op a b =>
    match a.key?, b.key? with
    | some x, some y => some (.bin op x y)
    | _, _ => none
  | _, .gaxis r k => some (.gaxis r k)
  | _, .odim k => some (.odim k)
  | _, .len b => some (.len b.idx)
  | _, .dim b k => some (.dim b.idx k)
  | _, _ => none

/-- What the walk knows of the value of an expression: bounds of an integer, or, for a condition, the facts that
hold when it is true and the facts that hold when it is false. -/
inductive AV where
  | none
  | int (v : SV)
  | bool (tt ff : Facts)

/-- The bounds of an integer. -/
def AV.sv? : AV → Option SV
  | .int v => some v
  | _ => Option.none

/-- The facts of a condition that is true. -/
def AV.tt : AV → Facts
  | .bool t _ => t
  | _ => []

/-- The facts of a condition that is false. -/
def AV.ff : AV → Facts
  | .bool _ f => f
  | _ => []

/-- Bounds, if any, as the value of an expression. -/
def AV.ofSV : Option SV → AV
  | some v => .int v
  | Option.none => .none

/-! ### The walk over expressions -/

/-- What a piece of code sees, for the walk: the bounds `pe` of its first `int` parameters, which are not
parameters of the launch (the local index and the counters of the loops of the group; the parameter number
`pe.length + j` is the parameter `j` of the launch); the number `ns` of shared arrays in front of its buffers and
of its outputs, with their sizes `ssize`; and whether a `select`, `&&` and `||` are evaluated lazily (`lz`). -/
structure Cx where
  pe : List (Option SV) := []
  ns : Nat := 0
  ssize : List Nat := []
  lz : Bool := false

/-- The number of elements of the readable buffer at a position: a literal for a shared array, else the atom. -/
def Cx.size (cx : Cx) (b : Nat) : SPoly :=
  if b < cx.ns then .const (cx.ssize.getD b 0 : Nat) else .atom (.size (b - cx.ns))

/-- The extent of an axis of the readable buffer at a position (a shared array has one axis). -/
def Cx.dim (cx : Cx) (b a : Nat) : SPoly :=
  if b < cx.ns then (if a = 0 then .const (cx.ssize.getD b 0 : Nat) else .const 1) else .atom (.dim (b - cx.ns) a)

/-- The number of elements of the writable buffer at a position: a literal for a shared array, else the atom. -/
def Cx.osize (cx : Cx) (j : Nat) : SPoly :=
  if j < cx.ns then .const (cx.ssize.getD j 0 : Nat) else .atom (.osize (j - cx.ns))

/-- The facts that the second part of a guarded expression may use: with lazy evaluation the facts `G` of its
guard too. -/
def Cx.guard (cx : Cx) (G F : Facts) : Facts := if cx.lz then G ++ F else F

/-- A load of `n` consecutive scalars from the position `n i` of a buffer of `size` elements, the index `i` with
the bounds `r`: the conditions that it is inside the buffer. The last scalar is at `n i + n - 1`, and `n i` is at
most `n` times an upper bound of `i`, or a bound of `n` times `i` (a quotient by `n`). -/
def checkLoad (size : SPoly) (n : Nat) (r : Option SV) (s : St) : St :=
  match r with
  | none => s.fail
  | some v =>
    (s.need v.lo).need (uniq
      (((v.qhi.filter (·.1 == SPoly.const n)).map fun p => (size.sub p.2).sub (SPoly.const n)) ++
        (v.hi.map fun h => (size.sub ((SPoly.const n).mul h)).sub (SPoly.const n))))

/-- A store at an index with the bounds `r` to a buffer of `size` elements: the conditions that it is inside. -/
def checkStore (size : SPoly) (r : Option SV) (s : St) : St :=
  match r with
  | none => s.fail
  | some v => (s.need v.lo).need (v.hi.map fun h => (size.sub h).sub (SPoly.const 1))

/-- The bounds of an expression with the facts about it, when there are facts. -/
def tightenE {Γ : List Ty} {τ : Ty} (F : Facts) (e : Expr S Γ τ) (r : Option SV) : Option SV :=
  if F.isEmpty then r else tighten F e.key? r

/-- The bounds of a local at the level `l` with its own value in front, as the symbolic atom `Atom.loc l`, when
the local is evidently non-negative (an atom is a natural number). -/
def symVar (l : Nat) : Option SV → Option SV
  | some v =>
    if v.lo.any (·.nonneg) then
      some { lo := SPoly.atom (.loc l) :: v.lo, hi := SPoly.atom (.loc l) :: v.hi, qhi := v.qhi }
    else some v
  | none => none

/-- The value of an expression (`AV`: bounds for an `int`, facts for a condition), and the state after the loads
of the expression. `ρ` are the bounds of the locals and `F` the facts that hold where the expression is
evaluated. -/
def exprSV (cx : Cx) {Γ : List Ty} (ρ : AEnv) : {τ : Ty} → Expr S Γ τ → Facts → St → AV × St
  | .int, .var v, F, s =>
    (.ofSV (tightenE F (Expr.var (S := S) v) (symVar (Γ.length - 1 - v.idx) (ρ.getD v.idx none))), s)
  | _, .var _, _, s => (.none, s)
  | .int, .param v, _, s =>
    if v.idx < cx.pe.length then (.ofSV (cx.pe.getD v.idx none), s)
    else (.int (.point (.atom (.param (v.idx - cx.pe.length)))), s.ask (.param (v.idx - cx.pe.length)))
  | _, .param _, _, s => (.none, s)
  | _, .gid, _, s => (.int { lo := [SPoly.const 0], hi := [(SPoly.atom .groups).sub (SPoly.const 1)] }, s)
  | _, .len b, _, s => (.int (.point (cx.size b.idx)), s)
  | _, .dim b k, _, s => (.int (.point (cx.dim b.idx k)), s)
  | _, .odim k, _, s => (.int (.point (.atom (.gdim k))), s)
  | _, .gaxis r k, _, s =>
    (.int { lo := [SPoly.atom (.gix r k), SPoly.const 0],
            hi := [SPoly.atom (.gix r k), (SPoly.atom (if k = 0 then .gaxis0 r else .gdim k)).sub (SPoly.const 1)] },
      s)
  | .int, .load b i, F, s =>
    let r := exprSV cx ρ i F s
    let s' := checkLoad (cx.size b.idx) 1 r.1.sv? r.2
    -- an element of a buffer of integers of the launch: non-negative (a condition), at most its proved magnitude
    if cx.ns ≤ b.idx then
      (.int { lo := [SPoly.const 0], hi := [SPoly.atom (.erange (b.idx - cx.ns))] },
        s'.ask (.elems (b.idx - cx.ns)))
    else (.none, s')
  | _, .load b i, F, s =>
    let r := exprSV cx ρ i F s
    (.none, checkLoad (cx.size b.idx) 1 r.1.sv? r.2)
  | _, .loadv b n i, F, s =>
    let r := exprSV cx ρ i F s
    (.none, checkLoad (cx.size b.idx) n r.1.sv? r.2)
  | _, .litInt n, _, s => (.int (.point (.const n)), s)
  | _, .litNat _, _, s => (.none, s)
  | _, .litSci _ _ _, _, s => (.none, s)
  | _, .litBool _, _, s => (.none, s)
  | _, .runa _ a, F, s => (.none, (exprSV cx ρ a F s).2)
  | _, .rbin _ a b, F, s => (.none, (exprSV cx ρ b F (exprSV cx ρ a F s).2).2)
  | _, .ineg a, F, s =>
    let r := exprSV cx ρ a F s
    (.ofSV (r.1.sv?.map fun v => { lo := v.hi.map SPoly.neg', hi := v.lo.map SPoly.neg' }), r.2)
  | _, .ibin op a b, F, s =>
    let ra := exprSV cx ρ a F s
    let rb := exprSV cx ρ b F ra.2
    match ra.1.sv?, rb.1.sv? with
    | some x, some y =>
      let r := ibin op x y rb.2
      (.ofSV (tightenE F (Expr.ibin op a b) r.1), r.2)
    | _, _ => (.ofSV (tightenE F (Expr.ibin op a b) none), rb.2)
  | _, .rcmp _ a b, F, s => (.none, (exprSV cx ρ b F (exprSV cx ρ a F s).2).2)
  | _, .icmp op a b, F, s =>
    let ra := exprSV cx ρ a F s
    let rb := exprSV cx ρ b F ra.2
    (.bool (cmpFacts op true a.key? b.key? ra.1.sv? rb.1.sv?) (cmpFacts op false a.key? b.key? ra.1.sv? rb.1.sv?),
      rb.2)
  | _, .not a, F, s =>
    let r := exprSV cx ρ a F s
    (.bool r.1.ff r.1.tt, r.2)
  | _, .and a b, F, s =>
    let ra := exprSV cx ρ a F s
    let rb := exprSV cx ρ b (cx.guard ra.1.tt F) ra.2
    (.bool (ra.1.tt ++ rb.1.tt) [], rb.2)
  | _, .or a b, F, s =>
    let ra := exprSV cx ρ a F s
    let rb := exprSV cx ρ b (cx.guard ra.1.ff F) ra.2
    (.bool [] (ra.1.ff ++ rb.1.ff), rb.2)
  | .int, .select k a b, F, s =>
    let rk := exprSV cx ρ k F s
    let ra := exprSV cx ρ a (cx.guard rk.1.tt F) rk.2
    let rb := exprSV cx ρ b (cx.guard rk.1.ff F) ra.2
    match ra.1.sv?, rb.1.sv? with
    | some x, some y =>
      let l := lowerOfBoth x.lo y.lo rb.2
      match upperOfBoth x.hi y.hi with
      | some h => (.int { lo := l.1, hi := h }, l.2)
      | none => (.none, rb.2)
    | _, _ => (.none, rb.2)
  | _, .select k a b, F, s =>
    let rk := exprSV cx ρ k F s
    let ra := exprSV cx ρ a (cx.guard rk.1.tt F) rk.2
    (.none, (exprSV cx ρ b (cx.guard rk.1.ff F) ra.2).2)
  | _, .toReal a, F, s => (.none, (exprSV cx ρ a F s).2)
  | _, .vofFn f, F, s => (.none, (List.finRange _).foldl (fun s j => (exprSV cx ρ (f j) F s).2) s)
  | _, .call _ xs, F, s => (.none, (List.finRange _).foldl (fun s j => (exprSV cx ρ (xs j) F s).2) s)
  | _, .vconst a, F, s => (.none, (exprSV cx ρ a F s).2)
  | _, .vuna _ a, F, s => (.none, (exprSV cx ρ a F s).2)
  | _, .vbin _ a b, F, s => (.none, (exprSV cx ρ b F (exprSV cx ρ a F s).2).2)
  | _, .comp a k, F, s => (.none, (exprSV cx ρ k F (exprSV cx ρ a F s).2).2)
  | _, .dot a b, F, s => (.none, (exprSV cx ρ b F (exprSV cx ρ a F s).2).2)

/-! ### The walk over statements -/

/-- The environment with the variables `js` unknown. -/
def forget (ρ : AEnv) (js : List Nat) : AEnv := js.foldl (fun ρ j => ρ.set j none) ρ

/-- The bounds of the variable of a loop from `lo` to `hi`: from the lower bounds of `lo` to the upper bounds of
`hi`, less one. -/
def loopVar : Option SV → Option SV → Option SV
  | some l, some h =>
    some { lo := l.lo, hi := h.hi.map (·.sub (SPoly.const 1)), qhi := h.qhi.map fun p => (p.1, p.2.sub p.1) }
  | _, _ => none

/-- Every bound of `o` is a bound of `n`. -/
def SV.within (o n : SV) : Bool :=
  o.lo.all (n.lo.contains ·) && o.hi.all (n.hi.contains ·) && o.qhi.all (n.qhi.contains ·)

/-- `new` keeps every bound of `old`: at a position where `old` has bounds, `new` has them all. -/
def keeps : AEnv → AEnv → Bool
  | _, [] => true
  | [], o :: os => o.isNone && keeps [] os
  | n :: ns, o :: os =>
    (match o, n with
      | none, _ => true
      | some o, some n => o.within n
      | some _, none => false) && keeps ns os

/-- The atoms other than the values of the locals at the levels `ls`. -/
def notLocIn (ls : List Nat) : Atom → Bool
  | .loc l => !ls.contains l
  | _ => true

/-- The environment with the bounds that have only atoms that satisfy `f`. -/
def restrictEnv (f : Atom → Bool) (ρ : AEnv) : AEnv := ρ.map (Option.map (SV.restrict f))

/-- The facts with the bounds that have only atoms that satisfy `f`. -/
def restrictFacts (f : Atom → Bool) (F : Facts) : Facts := F.map fun p => (p.1, p.2.restrict f)

/-- The levels of the locals at the positions `js` among `n` locals. -/
def levels (n : Nat) (js : List Nat) : List Nat := js.map fun j => n - 1 - j

/-- The bounds of the variables after the statement, and the state after its loads and stores. `F` are the facts
that hold where the statement starts. A variable assigned in a branch or in the body of a loop is unknown after
it (and in the loop). That the other variables keep their bounds through the branches and the body is **checked**
(`keeps`), not assumed. The facts of the condition of an `if` hold in its branches; facts pass a statement that
assigns no local (`Stmt.noAssign`), and none enters the body of a loop.

A bound may mention the value of a local (`Bound.Atom.loc`, by its level: its position from the outermost local,
which no declaration inside changes). Such a bound is dropped where the local changes: at an assignment the
bounds of every variable that mention it, at a declaration and at its end the bounds that mention the level of
the new local, and for a loop and an `if` the bounds that mention a local assigned inside. The bounds of the
variable of a loop keep the atoms of the locals that the body does not assign. -/
def stmtSV (cx : Cx) : {Γ : List Ty} → Stmt S Γ → AEnv → Facts → St → AEnv × St
  | _, .skip, ρ, _, s => (ρ, s)
  | _, .seq a b, ρ, F, s =>
    let ra := stmtSV cx a ρ F s
    stmtSV cx b ra.1 (if a.noAssign then F else []) ra.2
  | Γ, .assign v e, ρ, F, s =>
    let r := exprSV cx ρ e F s
    -- the bounds that mention the old value of the variable are dropped
    (restrictEnv (notLocIn [Γ.length - 1 - v.idx]) (ρ.set v.idx r.1.sv?), r.2)
  | _, .setComp _ k e, ρ, F, s => (ρ, (exprSV cx ρ e F (exprSV cx ρ k F s).2).2)
  | Γ, .letMut e rest, ρ, F, s =>
    let r := exprSV cx ρ e F s
    let f := notLocIn [Γ.length]
    let rr := stmtSV cx rest (r.1.sv?.map (SV.restrict f) :: restrictEnv f ρ) (restrictFacts f (shiftFacts F)) r.2
    (restrictEnv f rr.1.tail, rr.2)
  | Γ, .ite k t e, ρ, F, s =>
    let rk := exprSV cx ρ k F s
    let rt := stmtSV cx t ρ (rk.1.tt ++ F) rk.2
    let re := stmtSV cx e ρ (rk.1.ff ++ F) rt.2
    let A := Bound.assigned t ++ Bound.assigned e
    let ρ' := restrictEnv (notLocIn (levels Γ.length A)) (forget ρ A)
    (ρ', if keeps rt.1 ρ' && keeps re.1 ρ' then re.2 else re.2.fail)
  | Γ, .forRange lo hi body, ρ, F, s =>
    let rl := exprSV cx ρ lo F s
    let rh := exprSV cx ρ hi F rl.2
    let A := (Bound.assigned body).filterMap fun j => if j = 0 then none else some (j - 1)
    -- the bounds of the loop variable may mention the locals that the body does not assign
    let f := notLocIn (Γ.length :: levels Γ.length A)
    let iv := (loopVar rl.1.sv? rh.1.sv?).map (SV.restrict f)
    let ρh := restrictEnv f (forget ρ A)
    let rb := stmtSV cx body (iv :: ρh) [] rh.2
    (ρh, if keeps rb.1.tail ρh then rb.2 else rb.2.fail)
  | _, .store b i e, ρ, F, s =>
    let ri := exprSV cx ρ i F s
    let re := exprSV cx ρ e F ri.2
    (ρ, checkStore (cx.osize b.idx) ri.1.sv? re.2)

/-! ### The walk over programs -/

/-- What the code of a work item sees (`wsig`), inside the loops of the group whose counters have the bounds
`ctr`: the local index, which is in `[0, lsize)`, before the counters and the parameters, and the shared arrays
before the buffers and the outputs. -/
def wcx (shared : List Ty) (ssize : List Nat) (lsize : Nat) (lz : Bool) (ctr : List (Option SV)) : Cx where
  pe := some { lo := [SPoly.const 0], hi := [SPoly.const ((lsize : Int) - 1)] } :: ctr
  ns := shared.length
  ssize := ssize
  lz := lz

/-- What a uniform expression sees (`usig`): the counters before the parameters, and no shared array. -/
def ucx (lz : Bool) (ctr : List (Option SV)) : Cx where
  pe := ctr
  lz := lz

/-- **The bounds of the private variables after a program, and the state after its loads and stores**, for the
bounds `ctr` of the counters of the enclosing loops and the bounds `ρ` of the private variables. A private
variable that a loop of the group assigns has no bounds in the loop and after it; that the others keep theirs
through the body is checked (`keeps`). The bounds kept after a step and the bounds of the initial value of a
private variable have no atom of a local (`Bound.Atom.loc`): they hold for every work item of the group. -/
def progSV {shared : List Ty} (ssize : List Nat) (lsize : Nat) (lz : Bool) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List (Option SV) → AEnv → St → AEnv × St
  | _, _, .skip, _, ρ, s => (ρ, s)
  | _, _, .seq a b, ctr, ρ, s =>
    let ra := progSV ssize lsize lz a ctr ρ s
    progSV ssize lsize lz b ctr ra.1 ra.2
  | _, _, .step st, ctr, ρ, s =>
    let r := stmtSV (wcx shared ssize lsize lz ctr) st ρ [] s
    (restrictEnv (fun a => !a.isLoc) r.1, r.2)
  | _, _, .letMut e rest, ctr, ρ, s =>
    let r := exprSV (wcx shared ssize lsize lz ctr) ρ e [] s
    let rr := progSV ssize lsize lz rest ctr (r.1.sv?.map (SV.restrict fun a => !a.isLoc) :: ρ) r.2
    (rr.1.tail, rr.2)
  | _, _, .forRange lo hi body, ctr, ρ, s =>
    let rl := exprSV (ucx lz ctr) [] lo [] s
    let rh := exprSV (ucx lz ctr) [] hi [] rl.2
    let iv := loopVar rl.1.sv? rh.1.sv?
    let ρh := forget ρ body.assigned
    let rb := progSV ssize lsize lz body (iv :: ctr) ρh rh.2
    (ρh, if keeps rb.1 ρh then rb.2 else rb.2.fail)

/-! ### The conditions that are kept -/

/-- The conditions in order, without the ones that a condition kept before them evidently implies. -/
def pruneFwd (cs : List Cond) : List Cond :=
  (cs.foldl (fun kept c => if kept.any (fun d => c.impliedBy d) then kept else c :: kept) []).reverse

/-- The conditions without the ones that another condition of the list evidently implies: a condition is dropped
only for one that is kept (in either direction of the list), so the kept ones imply all of them
(`SBound.Lemmas.prune_sound`). -/
def prune (cs : List Cond) : List Cond := (pruneFwd (pruneFwd cs).reverse).reverse

end SBound

/-! ### What the conditions are for

"Every load that is performed is inside its buffer", as a proposition about the run of an expression, a statement
and a program: the specification of `Kernel.boundsWhen`. `Expr.GLoads lz P` and `Stmt.GLoads lz P` say that every
load that is performed satisfies `P`, where

* with `lz = false` every load of the expression is performed: this is `Expr.Loads`, `Stmt.Loads`
  (`Expr.Lemmas.gLoads_false`, `Stmt.Lemmas.gLoads_false`);
* with `lz = true` the loads of the side of `select(c, a, b)` that is not selected, of `b` in `a && b` when `a` is
  false and of `b` in `a || b` when `a` is true are not performed: what code does that evaluates these lazily. -/

section Spec

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Every load performed by the evaluation of `e` satisfies `P`**, with lazy guards (`lz = true`: of a
selection only the selected side is evaluated, and the second operand of `&&` and `||` only when the first does
not decide) or without (`lz = false`: every load, `Expr.Loads`). -/
def Expr.GLoads (lz : Bool) (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) :
    {τ : Ty} → Expr S Γ τ → Prop
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => True
  | _, .load b i => i.GLoads lz P c ρ ∧ P b (i.eval c ρ)
  | _, .loadv b n i => i.GLoads lz P c ρ ∧ ∀ k : Fin n, P b ((n : Int) * i.eval c ρ + (k.val : Int))
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.GLoads lz P c ρ
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b
  | _, .vbin _ a b | _, .dot a b => a.GLoads lz P c ρ ∧ b.GLoads lz P c ρ
  | _, .and a b => a.GLoads lz P c ρ ∧ ((lz = true → a.eval c ρ = true) → b.GLoads lz P c ρ)
  | _, .or a b => a.GLoads lz P c ρ ∧ ((lz = true → a.eval c ρ = false) → b.GLoads lz P c ρ)
  | _, .comp a k => a.GLoads lz P c ρ ∧ k.GLoads lz P c ρ
  | _, .select k a b =>
    k.GLoads lz P c ρ ∧ ((lz = true → k.eval c ρ = true) → a.GLoads lz P c ρ) ∧
      ((lz = true → k.eval c ρ = false) → b.GLoads lz P c ρ)
  | _, .vofFn f => ∀ j, (f j).GLoads lz P c ρ
  | _, .call _ xs => ∀ j, (xs j).GLoads lz P c ρ

/-- **Every load performed by the run of the statement from `ρ` satisfies `P`**, with lazy guards in its
expressions or without (`Expr.GLoads`); `ws` are the stores issued before the statement, as in `Stmt.Loads`. -/
def Stmt.GLoads (lz : Bool) (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) :
    {Γ : List Ty} → Stmt S Γ → Env R Γ → List (Write R S.outs) → Prop
  | _, .skip, _, _ => True
  | _, .seq a b, ρ, ws => a.GLoads lz P c ρ ws ∧ b.GLoads lz P c (a.eval c ρ) (ws ++ a.writes c ρ)
  | _, .assign _ e, ρ, ws => e.GLoads lz (P ws) c ρ
  | _, .setComp _ k e, ρ, ws => k.GLoads lz (P ws) c ρ ∧ e.GLoads lz (P ws) c ρ
  | _, .letMut e rest, ρ, ws => e.GLoads lz (P ws) c ρ ∧ rest.GLoads lz P c (e.eval c ρ, ρ) ws
  | _, .ite k t e, ρ, ws =>
    k.GLoads lz (P ws) c ρ ∧ (bif k.eval c ρ then t.GLoads lz P c ρ ws else e.GLoads lz P c ρ ws)
  | _, .forRange lo hi body, ρ, ws =>
    lo.GLoads lz (P ws) c ρ ∧ hi.GLoads lz (P ws) c ρ ∧
      ∀ j : Nat, j < (hi.eval c ρ - lo.eval c ρ).toNat →
        let st := forLoop (lo.eval c ρ) j
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])
        body.GLoads lz P c (lo.eval c ρ + j, st.1) (ws ++ st.2)
  | _, .store _ i e, ρ, ws => i.GLoads lz (P ws) c ρ ∧ e.GLoads lz (P ws) c ρ

/-- Every load performed by `e.eval c ρ` under lazy guards has its index inside its buffer. -/
def Expr.GuardedInBounds (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : Prop :=
  e.GLoads true (fun {_} b i => c.InBuf b i) c ρ

/-- Every load performed by the run of the statement from `ρ` under lazy guards is inside its buffer. -/
def Stmt.GuardedInBounds (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) : Prop :=
  s.GLoads true (fun _ {_} b i => c.InBuf b i) c ρ []

variable {shared : List Ty}

/-- **Every load performed by the run of a program is inside its buffer**, with lazy guards or without: in every
step, for every work item of the group; in the initialiser of a private variable; in the bounds of a loop of the
group. The shared arrays are buffers of a step (`wctx`), so this includes the loads of the shared arrays. -/
def Prog.GLoadsInBounds (lz : Bool) (lsize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.GLoadsInBounds lz lsize gdims params bufs g δ st ∧
      b.GLoadsInBounds lz lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize,
      s.GLoads lz (fun _ {_} b i => (wctx gdims params bufs g δ st.sh lid.val).InBuf b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize,
      e.GLoads lz (fun {_} b i => (wctx gdims params bufs g δ st.sh lid.val).InBuf b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.GLoadsInBounds lz lsize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.GLoads lz (fun {_} b i => (uctx gdims params bufs g δ).InBuf b i) (uctx gdims params bufs g δ) () ∧
    hi.GLoads lz (fun {_} b i => (uctx gdims params bufs g δ).InBuf b i) (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.GLoadsInBounds lz lsize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **Every load evaluated by the run of a program is inside its buffer** (`Stmt.InBounds`, `Expr.InBounds`: both
sides of a selection count): in every step, for every work item of the group; in the initialiser of a private
variable; in the bounds of a loop of the group. -/
def Prog.LoadsInBounds (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.LoadsInBounds lsize gdims params bufs g δ st ∧
      b.LoadsInBounds lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize, s.InBounds (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize, e.InBounds (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.LoadsInBounds lsize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.InBounds (uctx gdims params bufs g δ) () ∧ hi.InBounds (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.LoadsInBounds lsize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- The loads that the run of a program performs under lazy guards (`select`, `&&`, `||`) are inside their
buffers: `Prog.GLoadsInBounds true`. -/
abbrev Prog.GuardedLoadsInBounds (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) (δ : Env R (counters d))
    (st : GroupState R shared S.outs lsize Γ) : Prop :=
  w.GLoadsInBounds true lsize gdims params bufs g δ st

/-- The number of elements of the buffer that the code of a work item stores to at a position: a shared array of
the sizes `ssize`, then the outputs of the sizes `osizes`. -/
def storeSize (shared : List Ty) (ssize osizes : List Nat) (j : Nat) : Nat :=
  if j < shared.length then ssize.getD j 0 else osizes.getD (j - shared.length) 0

/-- **Every store issued by the run of a program is inside its buffer**: in every step, every store of every work
item has its index inside the shared array (of the sizes `ssize`) or the output (of the sizes `osizes`) it goes
to. -/
def Prog.StoresInBounds (ssize osizes : List Nat) (lsize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.StoresInBounds ssize osizes lsize gdims params bufs g δ st ∧
      b.StoresInBounds ssize osizes lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize, ∀ w ∈ s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid],
      0 ≤ w.idx ∧ w.idx < (storeSize shared ssize osizes w.target.idx : Nat)
  | _, _, .letMut e rest, δ, st =>
    rest.StoresInBounds ssize osizes lsize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    ∀ k : Nat, k < (h - l).toNat →
      body.StoresInBounds ssize osizes lsize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

end Spec

/-! ### The conditions of a kernel and the test of a launch -/

/-- **The conditions on the numbers of a launch under which every load of the kernel is inside its buffer and
every store inside its output or its shared array**, found once per kernel; `none` when some load or store has no
bounds (the launch keeps its tests). With `lz := true` the loads are the ones performed by code that evaluates
`select`, `&&` and `||` lazily (`Prog.GuardedLoadsInBounds`); with `lz := false` every load of the semantics
(`Prog.LoadsInBounds`). -/
def Kernel.boundsWhen (k : Kernel) (lz : Bool := false) : Option (List SBound.Cond) :=
  -- the local indices of a work item along the axes of its group: its first private variables
  let lranges : SBound.AEnv := (List.range k.laxes.length).map fun j =>
    some { lo := [SBound.SPoly.const 0], hi := [SBound.SPoly.const ((k.laxes.getD j 1 : Nat) - 1)] }
  let s := (SBound.progSV k.ssize k.lsize lz k.body [] lranges {}).2
  if s.ok then some (SBound.prune s.conds.reverse) else none

section Atoms

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- Whether the conditions `cs` hold for a launch of the kernel: for its numbers (`Kernel.atoms`), its `int`
parameters, and the buffers of integers that `enonneg` says have no negative element. -/
def Kernel.condsHold (k : Kernel) (cs : List SBound.Cond) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (enonneg : List Bool := []) : Bool :=
  cs.all fun c => c.holds (k.atoms params bufs gdims osizes eranges) (fun j => decide (0 ≤ params.intAt j))
    (fun b => enonneg.getD b false)

/-- **The test of a launch**: whether every load and every store of the launch is inside its buffer, by the
conditions of the kernel at the numbers of the launch (the arguments of `Kernel.width`, and for every buffer of
integers whether it is known to have no negative element; by default none is). `false` also when the kernel has
no conditions (`Kernel.boundsWhen = none`). A backend computes `Kernel.boundsWhen` once and evaluates
`Kernel.condsHold` at a launch. -/
def Kernel.inBounds (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (enonneg : List Bool := []) (lz : Bool := false) : Bool :=
  match k.boundsWhen lz with
  | none => false
  | some cs => k.condsHold cs params bufs gdims osizes eranges enonneg

end Atoms

section Ins

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- For every buffer of `int`: whether its proved range has no negative number (`false` for a buffer of another
type). -/
def Ins.enonneg (Γ : List Ty) (ins : Ins R Γ) : List Bool :=
  (Ins.eranges Γ ins).map fun o => (o.map fun r => decide (0 ≤ r.lo)).getD false

/-- **The test of a launch on tensors**: `Kernel.inBounds` with the numbers read from the inputs `ins`, for a grid
of `gdims` groups and outputs of `osizes` elements. -/
def Kernel.launchInBounds (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims osizes : List Nat) (lz : Bool := false) : Bool :=
  k.inBounds params (Ins.views k.sig.bufs ins) gdims osizes (Ins.emags k.sig.bufs ins) (Ins.enonneg k.sig.bufs ins) lz

end Ins

end NumLean.KernelLang
