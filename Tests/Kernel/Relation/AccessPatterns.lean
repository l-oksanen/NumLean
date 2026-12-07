/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Access patterns: the index maps of a relation as expressions

Two kernels that are **assembled from an access pattern** (`AccessPattern`, `Relation/AccessPattern.lean`), for
any pattern:

* `gatherN p x`: the work item of the item `i` adds `x[fwd(i, k)]` over its slots;
* `gatherTK p w`: the work item of the source `j` adds the entries `w[bwd(j, k')]` of a slot buffer over its
  backward slots: the transposed gather (the second launch of a pullback).

`gatherK_evalAt`, `gatherTK_evalAt`: in every model, for every pattern that computes a relation `r`
(`AccessPattern.Computes`), they compute the sums of the forward and of the backward terms of `r`, in the order
of the slots. The proofs use the pattern through its lemmas only (`Computes.read_fwd`, `read_bwd`,
`eval_fcount`, `eval_bcount`).

`run` evaluates the two kernels by the interpreter on host tensors, for the grid shift with two axes, the grid
shift with three axes and a table built by `Table.transpose`, against the fields of the relations computed in
plain Lean (`Rel.shift2`, `Rel.shiftN`, `Table.rel`); and the identity pattern.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.AccessPatterns

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- The gather through a pattern: `∑ k < fcount(gid), x[fwd(gid, k)]`. -/
def gatherN {S : Sig} (p : AccessPattern S) (x : Var S.bufs .real) : ElemKernel .real where
  sig := S
  body :=
    .letMut (.litNat 0)
      (.seq
        (.forRange (.litInt 0) (p.fcount .gid)
          (.assign (.there .here) (.rbin .add (.var (.there .here)) (.load x (p.fwd .gid (.var .here))))))
        (.ret (.var .here)))

/-- The transposed gather through a pattern: `∑ k' < bcount(gid), w[bwd(gid, k')]`, over a slot buffer `w`. -/
def gatherTK {S : Sig} (p : AccessPattern S) (w : Var S.bufs .real) : ElemKernel .real where
  sig := S
  body :=
    .letMut (.litNat 0)
      (.seq
        (.forRange (.litInt 0) (p.bcount .gid)
          (.assign (.there .here) (.rbin .add (.var (.there .here)) (.load w (p.bwd .gid (.var .here))))))
        (.ret (.var .here)))

section Theorems

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {I J : Type}

/-- A loop that adds a term that depends on the counter (through any expression of the locals) accumulates the
terms in order. -/
theorem forLoop_accum {β : Type} (n : Nat) (step : Int → R × β → R × β) (f : Nat → R) (b : β)
    (h : ∀ (k : Nat) (a : R), k < n → step (0 + (k : Nat)) (a, b) = (a + f k, b)) (a : R) :
    forLoop 0 n step (a, b) = (accSum a f n, b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lemmas.forLoop_succ, ih fun k a hk => h k a (Nat.lt_succ_of_lt hk), h n _ (Nat.lt_succ_self n),
      Lemmas.accSum_succ]

/-- **What the gather through a pattern computes, in every model**: the sum of the forward terms of the
relation that the pattern computes, in the order of the slots. -/
theorem gatherK_evalAt (p : AccessPattern S) (x : Var S.bufs .real) (r : KernelLang.Rel I J) (encI : I → Nat) (encJ : J → Nat)
    (params : Env R S.params) (bufs : Bufs R S.bufs) (od : List Nat) (i : I)
    (h : p.Computes r encI encJ { params := params, bufs := bufs, gid := encI i, odims := od }) :
    (gatherN p x).evalAt params bufs (encI i) od
      = accSum 0 (r.fterm (fun _ _ j => (bufs.get x).read (encJ j : Int)) i) (r.fcount i) := by
  simp only [gatherN, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Int.sub_zero, RBin.eval]
  rw [h.eval_fcount _ Expr.gid i rfl, Int.toNat_natCast,
    forLoop_accum (r.fcount i) _ (r.fterm (fun _ _ j => (bufs.get x).read (encJ j : Int)) i) () fun k a hk => ?_]
  · rfl
  · exact congrArg (fun v => (a + v, ())) (AccessPattern.Lemmas.Computes.read_fwd h (bufs.get x) _ Expr.gid
      (.var .here) i k rfl (Int.zero_add _) hk)

/-- **What the transposed gather computes, in every model**: the sum of the backward terms of the relation, in
the order of the backward slots: the entries of the slot buffer of the pairs that read the source. -/
theorem gatherTK_evalAt (p : AccessPattern S) (w : Var S.bufs .real) (r : KernelLang.Rel I J) (encI : I → Nat) (encJ : J → Nat)
    (params : Env R S.params) (bufs : Bufs R S.bufs) (od : List Nat) (j : J)
    (h : p.Computes r encI encJ { params := params, bufs := bufs, gid := encJ j, odims := od }) :
    (gatherTK p w).evalAt params bufs (encJ j) od
      = accSum 0 (r.bterm (fun i k _ => (bufs.get w).read ((encI i * p.slots + k : Nat) : Int)) j) (r.bcount j) := by
  simp only [gatherTK, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Int.sub_zero, RBin.eval]
  rw [h.eval_bcount _ Expr.gid j rfl, Int.toNat_natCast,
    forLoop_accum (r.bcount j) _
      (r.bterm (fun i k _ => (bufs.get w).read ((encI i * p.slots + k : Nat) : Int)) j) () fun k a hk => ?_]
  · rfl
  · exact congrArg (fun v => (a + v, ())) (AccessPattern.Lemmas.Computes.read_bwd h (bufs.get w) _ Expr.gid
      (.var .here) j k rfl (Int.zero_add _) hk)

end Theorems

/--
info: 'NumLean.Tests.KernelLang.AccessPatterns.gatherTK_evalAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gatherTK_evalAt

/-! ### On host tensors, against the relations in plain Lean -/

/-- The signature of the tests: one buffer of reals and three buffers of integers. -/
abbrev tsig : Sig := { params := [], bufs := [.real, .int, .int, .int] }

/-- A literal as an expression that is valid among any locals. -/
def lit (v : Int) : IntExpr tsig := fun {_} => .litInt v

/-- The sum of the forward terms of a relation, in plain Lean. -/
def refFwd {I J : Type} (r : KernelLang.Rel I J) (encJ : J → Nat) (x : Array Float64) (i : I) : Float64 :=
  (List.range (r.fcount i)).foldl (fun acc k =>
    acc + match r.fwd i k with
      | some j => x[encJ j]!
      | none => 0) 0

/-- The sum of the backward terms of a relation over a slot buffer, in plain Lean. -/
def refBwd {I J : Type} (r : KernelLang.Rel I J) (encI : I → Nat) (s : Nat) (w : Array Float64) (j : J) : Float64 :=
  (List.range (r.bcount j)).foldl (fun acc k' =>
    acc + match r.bwd j k' with
      | some (i, k) => w[encI i * s + k]!
      | none => 0) 0

def run : IO Unit := do
  let noInt : AnyBuf Float64 .int := AnyBuf.ofInt32 (Tensor.ofFn fun _ : Fin 1 => (0 : Int32))
  -- the grid shift, two axes: a five-point stencil between grids of different extents
  let ny : Nat := 5
  let nx : Nat := 6
  let my : Nat := 4
  let mx : Nat := 7
  let offs : Array (Int × Int) := #[(0, 0), (-1, 0), (1, 0), (0, -1), (0, 2)]
  let s := offs.size
  let p2 : AccessPattern tsig := AccessPattern.shift2 (lit (ny : Nat)) (lit (nx : Nat)) (lit (my : Nat)) (lit (mx : Nat)) s
    (fun k => lit (offs[k.val]!).1) (fun k => lit (offs[k.val]!).2)
  let r2 := Rel.shift2 ny nx my mx s fun k => offs[k]!
  let x : Float64^[my * mx] := Tensor.ofFn fun i => Util.g64 3 i.val
  let w : Float64^[ny * nx * s] := Tensor.ofFn fun i => Util.g64 5 i.val
  let insX : Ins Float64 tsig.bufs := (AnyBuf.ofTensor x, noInt, noInt, noInt, ())
  let insW : Ins Float64 tsig.bufs := (AnyBuf.ofTensor w, noInt, noInt, noInt, ())
  for iy in List.finRange ny do
    for ix in List.finRange nx do
      let i := (iy, ix)
      let got := (gatherN p2 .here).evalAt () (Ins.views tsig.bufs insX) (Rel.encPt nx i)
      let ref := refFwd r2 (Rel.encPt mx) x.data.toArray i
      check (got.toBits == ref.toBits) s!"AccessPatterns: shift2 forward at {iy}, {ix}: {got} and {ref}"
  for jy in List.finRange my do
    for jx in List.finRange mx do
      let j := (jy, jx)
      let got := (gatherTK p2 .here).evalAt () (Ins.views tsig.bufs insW) (Rel.encPt mx j)
      let ref := refBwd r2 (Rel.encPt nx) s w.data.toArray j
      check (got.toBits == ref.toBits) s!"AccessPatterns: shift2 backward at {jy}, {jx}: {got} and {ref}"
  -- the grid shift, three axes
  let n3 : Fin 3 → Nat := fun a => #[3, 4, 2][a.val]!
  let m3 : Fin 3 → Nat := fun a => #[2, 5, 3][a.val]!
  let offs3 : Array (Array Int) := #[#[0, 0, 0], #[1, -1, 0], #[-1, 2, 1], #[0, 1, -1]]
  let s3 := offs3.size
  let p3 : AccessPattern tsig := AccessPattern.shiftN (fun a => lit (n3 a)) (fun a => lit (m3 a)) s3
    (fun k a => lit ((offs3[k.val]!)[a.val]!))
  let r3 := Rel.shiftN n3 m3 s3 fun k a => (offs3[k]!)[a.val]!
  let x3 : Float64^[2 * 5 * 3] := Tensor.ofFn fun i => Util.g64 7 i.val
  let w3 : Float64^[3 * 4 * 2 * s3] := Tensor.ofFn fun i => Util.g64 11 i.val
  let insX3 : Ins Float64 tsig.bufs := (AnyBuf.ofTensor x3, noInt, noInt, noInt, ())
  let insW3 : Ins Float64 tsig.bufs := (AnyBuf.ofTensor w3, noInt, noInt, noInt, ())
  -- a multi-index of a grid from its row-major position
  let idx (e : Fin 3 → Nat) (g : Nat) (h : ∀ a, 0 < e a) : (a : Fin 3) → Fin (e a) := fun a =>
    ⟨(if a.val = 0 then g / (e 1 * e 2) else if a.val = 1 then g / e 2 else g) % e a, Nat.mod_lt _ (h a)⟩
  if h3 : (∀ a, 0 < n3 a) ∧ ∀ a, 0 < m3 a then
    for g in [0 : 3 * 4 * 2] do
      let i := idx n3 g h3.1
      check (Rel.encN n3 i == g) s!"AccessPatterns: the row-major position of the multi-index of {g}"
      let got := (gatherN p3 .here).evalAt () (Ins.views tsig.bufs insX3) g
      let ref := refFwd r3 (Rel.encN m3) x3.data.toArray i
      check (got.toBits == ref.toBits) s!"AccessPatterns: shiftN forward at {g}: {got} and {ref}"
    for g in [0 : 2 * 5 * 3] do
      let j := idx m3 g h3.2
      let got := (gatherTK p3 .here).evalAt () (Ins.views tsig.bufs insW3) g
      let ref := refBwd r3 (Rel.encN n3) s3 w3.data.toArray j
      check (got.toBits == ref.toBits) s!"AccessPatterns: shiftN backward at {g}: {got} and {ref}"
  else throw (IO.userError "AccessPatterns: an extent is zero")
  -- a table: `m` rows of `st` slots with entries in `[0, n)` or `-1`, and its transpose by the builder
  let m : Nat := 11
  let st : Nat := 3
  let n : Nat := 8
  let conn : Array Int32 := Array.ofFn fun p : Fin (m * st) =>
    if p.val % 5 == 4 then -1 else Int32.ofNat ((p.val * 7 + p.val / st) % n)
  let T := Table.transpose m st n conn
  check T.check "AccessPatterns: the table does not pass its check"
  let some connB := T.connBuf? (R := Float64) | throw (IO.userError "the connectivity is out of range")
  let some ptrB := T.ptrBuf? (R := Float64) | throw (IO.userError "the pointer is out of range")
  let some itemsB := T.itemsBuf? (R := Float64) | throw (IO.userError "the items are out of range")
  let pt : AccessPattern tsig := AccessPattern.table st (lit m) (lit n) (.there .here) (.there (.there .here))
    (.there (.there (.there .here)))
  let xt : Float64^[n] := Tensor.ofFn fun i => Util.g64 13 i.val
  let wt : Float64^[m * st] := Tensor.ofFn fun i => Util.g64 17 i.val
  let insXt : Ins Float64 tsig.bufs := (AnyBuf.ofTensor xt, connB, ptrB, itemsB, ())
  let insWt : Ins Float64 tsig.bufs := (AnyBuf.ofTensor wt, connB, ptrB, itemsB, ())
  for i in List.finRange T.m do
    let got := (gatherN pt .here).evalAt () (Ins.views tsig.bufs insXt) i.val
    let ref := refFwd T.rel Fin.val xt.data.toArray i
    check (got.toBits == ref.toBits) s!"AccessPatterns: table forward at {i}: {got} and {ref}"
  for j in List.finRange T.n do
    let got := (gatherTK pt .here).evalAt () (Ins.views tsig.bufs insWt) j.val
    let ref := refBwd T.rel Fin.val st wt.data.toArray j
    check (got.toBits == ref.toBits) s!"AccessPatterns: table backward at {j}: {got} and {ref}"
  -- the identity: one slot, the item itself
  for i in [0 : n] do
    let got := (gatherN (AccessPattern.identity tsig) .here).evalAt () (Ins.views tsig.bufs insXt) i
    check (got.toBits == (0 + xt.data.toArray[i]!).toBits) s!"AccessPatterns: identity forward at {i}"
    let got' := (gatherTK (AccessPattern.identity tsig) .here).evalAt () (Ins.views tsig.bufs insXt) i
    check (got'.toBits == (0 + xt.data.toArray[i]!).toBits) s!"AccessPatterns: identity backward at {i}"

#eval run

end NumLean.Tests.KernelLang.AccessPatterns
