/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.C
public import Std.Data.HashMap

/-!
# Sharing of common subexpressions, on the tree

The kernel IR has no `let` in expressions, so a derived form repeats an operand once per use (the determinant
inside `inv`, the arguments of `matmul`, a vector load once per component). `C.share` gives a subexpression that
occurs more than once in the expressions of one statement a temporary that is computed once, before the
statement:

```lean
C.share es : StateM Nat (List C.Stmt × List C.Expr)
```

returns the declarations `const ty t<n> = …;` in the order in which they must be made, and the expressions with
the temporaries in place. The state is the number of the next temporary.

**Why this is the same computation.** Expressions have no effects and every operation of the tree is total,
except a read of a buffer without a bounds test (`Expr.partial`). So:

* an expression that is not `partial` may be computed ahead of its use, whether or not the use is reached;
* a `partial` expression gets a temporary when some occurrence of it is **strict**: evaluated whenever the
  statement is, that is, not inside a side of a conditional `c ? a : b` nor in the right operand of `&&` or `||`.
  Then computing it ahead reads nothing that the statement would not read;
* a `partial` expression all of whose occurrences are under **the same guard** (the same side of conditionals
  with the same condition `c`, themselves in strict positions) gets a temporary under that guard,
  `const ty t = c ? e : 0;`: it is read exactly when the statement would read it. This is the vector load of a
  guarded tile, `select(inside, vload(…), …)`, whose components would otherwise each load the vector;
* any other `partial` expression is left where it is: a read that the kernel guards stays under its guard.

A value of the unsigned type gets no temporary: it is the middle of a wrapping integer operation, and the
operation as a whole gets one.

The pass works on hash-consed nodes (`C.Node`: an operator and the numbers of its operands), so its cost is
linear in the size of the expressions. There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.C

/-- An expression with its operands replaced by their numbers: the key by which equal subexpressions are
found. -/
inductive Node where
  | atom (a : Atom)
  | un (op : UnOp) (a : Nat)
  | bin (op : BinOp) (a b : Nat)
  | call (f : Helper) (ty : Ty) (args : List Nat)
  | cond (c a b : Nat)
  | index (a i : Nat) (ty : Ty)
  | load (a i : Nat) (ty : Ty)
  | cast (ty : Ty) (a : Nat)
  | tmpl (ty : Ty) (texts : List String) (args : List Nat)
  | vload (space : Space) (buf : Nat) (n : Nat) (pos : Nat)
  | comp (a : Nat) (j : Nat)
  deriving BEq, Hashable

/-- Where an occurrence of a subexpression stands in the expressions of a statement. -/
inductive Pos where
  /-- Evaluated whenever the statement is. -/
  | strict
  /-- Evaluated exactly when the condition number `c` (itself in a strict position) has the value `side`. -/
  | guarded (c : Nat) (side : Bool)
  /-- Evaluated under some other conditions. -/
  | lazy
  deriving DecidableEq

/-- The position of the sides of a conditional with the condition number `c` that stands at `p`. -/
def Pos.side (p : Pos) (c : Nat) (side : Bool) : Pos :=
  match p with
  | .strict => .guarded c side
  | _ => .lazy

/-- The position of the right operand of `&&` or `||` that stands at `p`. -/
def Pos.right (_ : Pos) : Pos := .lazy

/-- What the pass knows about a subexpression: how often it occurs, how often in a strict position, a measure of
its size (a temporary is not worth it for a small one), whether it is `partial`, the guard of its first
occurrence and whether every occurrence is under that guard. -/
structure Use where
  count : Nat := 0
  strict : Nat := 0
  weight : Nat := 0
  part : Bool := false
  guard : Option (Nat × Bool) := none
  sameGuard : Bool := false
  deriving Inhabited

/-- The subexpressions seen so far, numbered. -/
structure Table where
  ids : Std.HashMap Node Nat := {}
  uses : Array Use := #[]

namespace Table

/-- The number of a node, new if it was not seen; one more occurrence of it, at the position `pos`. -/
def visit (node : Node) (weight : Nat) (part : Bool) (pos : Pos) : StateM Table Nat := fun t =>
  let g : Option (Nat × Bool) := match pos with
    | .guarded c side => some (c, side)
    | _ => none
  let st : Nat := if pos = .strict then 1 else 0
  match t.ids[node]? with
  | some id =>
    (id, { t with uses := t.uses.modify id fun u =>
      { u with count := u.count + 1, strict := u.strict + st, sameGuard := u.sameGuard && g.isSome && u.guard == g } })
  | none =>
    let id := t.uses.size
    (id, { ids := t.ids.insert node id
           uses := t.uses.push
             { count := 1, strict := st, weight := weight, part := part, guard := g, sameGuard := g.isSome } })

/-- The measure of the subexpression number `id`. -/
def weight (t : Table) (id : Nat) : Nat := (t.uses.getD id {}).weight

/-- The subexpression number `id` is `partial`. -/
def part (t : Table) (id : Nat) : Bool := (t.uses.getD id {}).part

/-- The guard under which the temporary of the subexpression is computed: for a `partial` subexpression without
a strict occurrence, the one guard of all its occurrences. -/
def guardOf (t : Table) (id : Nat) : Option (Nat × Bool) :=
  let u := t.uses.getD id {}
  if u.part && u.strict == 0 && u.sameGuard then u.guard else none

/-- **The subexpression gets a temporary**: it occurs more than once, it is not small, and it may be computed
ahead of its uses (it is not `partial`, or one of its occurrences is strict, or all are under one guard). -/
def shared (t : Table) (id : Nat) : Bool :=
  let u := t.uses.getD id {}
  u.count ≥ 2 && u.weight ≥ 2 && (!u.part || u.strict ≥ 1 || (u.sameGuard && u.guard.isSome))

end Table

mutual

/-- The first pass: number the subexpressions of `e` and count their occurrences. `pos`: where `e` stands. -/
def Expr.count (pos : Pos) : Expr → StateM Table Nat
  | .atom a => Table.visit (.atom a) 0 false pos
  | .un op a => do
    let ia ← a.count pos
    let t ← get
    Table.visit (.un op ia) (t.weight ia + 1) (t.part ia) pos
  | .bin op a b => do
    let ia ← a.count pos
    -- the right operand of `&&` and `||` is evaluated only when the left one does not decide
    let ib ← b.count (if op == .and || op == .or then pos.right else pos)
    let t ← get
    Table.visit (.bin op ia ib) (t.weight ia + t.weight ib + 1) (t.part ia || t.part ib) pos
  | .call f ty args => do
    let is ← countList pos args
    let t ← get
    Table.visit (.call f ty is) (is.foldl (fun w i => w + t.weight i) 2) (is.any t.part) pos
  | .cond c a b => do
    let ic ← c.count pos
    let ia ← a.count (pos.side ic true)
    let ib ← b.count (pos.side ic false)
    let t ← get
    Table.visit (.cond ic ia ib) (t.weight ic + t.weight ia + t.weight ib + 1)
      (t.part ic || t.part ia || t.part ib) pos
  | .index a i ty => do
    let ia ← a.count pos
    let ii ← i.count pos
    let t ← get
    Table.visit (.index ia ii ty) (t.weight ia + t.weight ii) (t.part ia || t.part ii) pos
  | .load a i ty => do
    let ia ← a.count pos
    let ii ← i.count pos
    let t ← get
    Table.visit (.load ia ii ty) (t.weight ia + t.weight ii + 1) true pos
  | .cast ty a => do
    let ia ← a.count pos
    let t ← get
    Table.visit (.cast ty ia) (t.weight ia) (t.part ia) pos
  | .tmpl ty texts args => do
    let is ← countList pos args
    let t ← get
    -- a text without arguments is a constant
    Table.visit (.tmpl ty texts is) (is.foldl (fun w i => w + t.weight i) (if is.isEmpty then 0 else 2))
      (is.any t.part) pos
  | .vload space buf n at_ => do
    let ib ← buf.count pos
    let ip ← at_.count pos
    let t ← get
    Table.visit (.vload space ib n ip) (t.weight ib + t.weight ip + 2) true pos
  | .comp a j => do
    let ia ← a.count pos
    let t ← get
    Table.visit (.comp ia j) (t.weight ia) (t.part ia) pos

/-- The first pass on the expressions of a list. -/
def countList (pos : Pos) : List Expr → StateM Table (List Nat)
  | [] => pure []
  | e :: es => do
    let i ← e.count pos
    let is ← countList pos es
    pure (i :: is)

end

/-- The state of the second pass: the number of the next temporary, the temporaries made so far (by the number of
their subexpression), the conditions of the conditionals placed so far (by their number) and the declarations in
order. -/
structure Shared where
  next : Nat
  names : Std.HashMap Nat Expr := {}
  conds : Std.HashMap Nat Expr := {}
  decls : Array Stmt := #[]

/-- The zero of a type: the value of a guarded temporary when its guard does not hold. -/
def zeroOf : Ty → Expr
  | .bool => .atom (.litBool false)
  | ty => .atom (.litInt 0 ty)

/-- The expression `e` (already built from the temporaries of its operands) of the node `node`: its temporary if
it gets one (declared now if it was not), else `e`. -/
def Table.place (t : Table) (node : Node) (e : Expr) : StateM Shared (Expr × Nat) := fun s =>
  let id := t.ids.getD node t.uses.size
  if t.shared id && e.ty != .uns then
    match s.names[id]? with
    | some v => ((v, id), s)
    | none =>
      -- the value: `e`, or `e` under the guard of all its occurrences
      let init : Option Expr := match t.guardOf id with
        | none => some e
        | some (c, side) => (s.conds[c]?).map fun c' => if side then .cond c' e (zeroOf e.ty) else .cond c' (zeroOf e.ty) e
      match init with
      | none => ((e, id), s)
      | some init =>
        let v := Expr.var s!"t{s.next}" e.ty
        ((v, id), { s with next := s.next + 1, names := s.names.insert id v
                           decls := s.decls.push (.decl true .priv e.ty s!"t{s.next}" [] (.expr init)) })
  else ((e, id), s)

/-- The condition number `c` of a conditional is the expression `e`. -/
def noteCond (c : Nat) (e : Expr) : StateM Shared Unit :=
  modify fun s => { s with conds := s.conds.insert c e }

mutual

/-- The second pass: the expression with the temporaries in place, and its number. -/
def Expr.place (t : Table) : Expr → StateM Shared (Expr × Nat)
  | .atom a => t.place (.atom a) (.atom a)
  | .un op a => do
    let (a, ia) ← a.place t
    t.place (.un op ia) (.un op a)
  | .bin op a b => do
    let (a, ia) ← a.place t
    let (b, ib) ← b.place t
    t.place (.bin op ia ib) (.bin op a b)
  | .call f ty args => do
    let (args, is) ← placeList t args
    t.place (.call f ty is) (.call f ty args)
  | .cond c a b => do
    let (c, ic) ← c.place t
    noteCond ic c
    let (a, ia) ← a.place t
    let (b, ib) ← b.place t
    t.place (.cond ic ia ib) (.cond c a b)
  | .index a i ty => do
    let (a, ia) ← a.place t
    let (i, ii) ← i.place t
    t.place (.index ia ii ty) (.index a i ty)
  | .load a i ty => do
    let (a, ia) ← a.place t
    let (i, ii) ← i.place t
    t.place (.load ia ii ty) (.load a i ty)
  | .cast ty a => do
    let (a, ia) ← a.place t
    t.place (.cast ty ia) (.cast ty a)
  | .tmpl ty texts args => do
    let (args, is) ← placeList t args
    t.place (.tmpl ty texts is) (.tmpl ty texts args)
  | .vload space buf n pos => do
    let (buf, ib) ← buf.place t
    let (pos, ip) ← pos.place t
    t.place (.vload space ib n ip) (.vload space buf n pos)
  | .comp a j => do
    let (a, ia) ← a.place t
    t.place (.comp ia j) (.comp a j)

/-- The second pass on the expressions of a list. -/
def placeList (t : Table) : List Expr → StateM Shared (List Expr × List Nat)
  | [] => pure ([], [])
  | e :: es => do
    let (e, i) ← e.place t
    let (es, is) ← placeList t es
    pure (e :: es, i :: is)

end

/-- **The expressions of one statement with their common subexpressions shared**: the declarations of the
temporaries (`const ty t<n> = …;`, to be made before the statement, in this order) and the expressions that use
them. The state is the number of the next temporary. -/
def share (es : List Expr) : StateM Nat (List Stmt × List Expr) := fun next =>
  let t := ((countList .strict es).run {}).2
  let (r, s) := (placeList t es).run { next := next }
  ((s.decls.toList, r.1), s.next)

end NumLean.KernelLang.C
