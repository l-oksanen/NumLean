/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.Sig
public import NumLean.Kernel.Host.Extern.Args
public import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Machine.CallsPre

/-!
# The test of a launch of a compiled kernel

Before the C of a kernel runs, a launch decides (`Host.Plan.test`, a `Host.Verdict`):

* whether the C may run at all, and with which integers. It may when
  * the kernel calls no primitive with a precondition (`Kernel.hasPre`, `Machine/CallsPre.lean`), or the caller
    of the launch gives a proof that every call satisfies its precondition (`Kernel.CallsPre`; the flag `proved`
    of the test): the analyses below and the texts of the library operations are sound only under the
    preconditions of the calls;
  * the grid of the launch has no more axes than the nested loops of the host code serve
    (`LaunchSig.hostGrid`);
  * every buffer of integers is stored on the host as the text reads it: an `int` buffer as 32-bit signed
    integers, a `u32`/`u64` buffer as such (`Host.storesOK`);
  * the integers of the launch fit: `Kernel.launchWidth` gives a width, `i32` or `i64` (the polynomial bound of
    `Machine/Bound.lean` at the numbers of the launch), and the number of scalars of the output fits the
    integers of the C (64-bit ones when `launchWidth` gives `i32` and the scalars of the output need more).

  Otherwise the verdict is `Verdict.semantics`: the launch runs the semantics instead;
* whether the code without bounds tests may run (the flag `all_in`): `Kernel.launchInBounds … (lz := true)`,
  the conditions of `Machine/InBounds.lean` at the numbers of the launch, with the lazy guards that the generated
  code has.

`Host.Plan` is what a kernel contributes to the test, computed once per kernel: whether it calls a primitive with
a precondition, its bound, its conditions, the rank of its host grid, the numbers of scalars of the elements of its outputs. `Host.Plan.of k` is the plan of
`k`; `@[kernel_extern]` keeps it behind a function, so that the analyses run at the first launch of a kernel and
never for a kernel that is not launched.

**The shape of the evaluation.** `Host.Plan.test` is written so that, for a plan that is a literal, it unfolds to
straight-line arithmetic: a sum of the terms of a polynomial without a leading `0`, a product of the atoms of a
monomial without a leading `1` (`Host.monoVal`, `termVal`, `polyVal`), the conjunction of the conditions without
a trailing `true` (`Host.condsOK`), a limit tested by a shift (`Host.below`), the elements of an output whose
elements are one scalar without a division (`Host.elemsUp`, `elemsDown`). `@[kernel_extern]` writes that
straight-line code per kernel (`Host/Extern/TestText.lean`) and the kernel of Lean checks that it is this test.

**The sizes of the output.** The launch stores to the output number `o`, a tensor of `m` scalars; the other
outputs are empty. `Kernel.launchWidth` is asked with `⌈m / w⌉` elements (`w` the scalars of an element), so
that its bound covers the `m` scalars; `Kernel.launchInBounds` with `⌊m / w⌋` elements, so that an element
inside has all its scalars inside (`Host.osizes`).

The theorems are in `Host/TestLemmas.lean`: a verdict other than `semantics` means what the list above says
(`Host.Lemmas.test_sound`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

/-- **What a launch of a compiled kernel does**: run the semantics, or run the C with 32-bit or 64-bit integers,
with its bounds tests or without them (`In`). -/
inductive Verdict where
  /-- The semantics runs: the C may not. -/
  | semantics
  /-- The C with 32-bit integers and bounds tests. -/
  | i32
  /-- The C with 32-bit integers, without bounds tests. -/
  | i32In
  /-- The C with 64-bit integers and bounds tests. -/
  | i64
  /-- The C with 64-bit integers, without bounds tests. -/
  | i64In
  deriving DecidableEq, Repr, Inhabited

/-- The verdict "run the C with the integers `w`", without bounds tests when `allIn`. -/
def Verdict.ofWidth (w : IntW) (allIn : Bool) : Verdict :=
  match w, allIn with
  | .i32, false => .i32
  | .i32, true => .i32In
  | .i64, false => .i64
  | .i64, true => .i64In

/-- The integers of the C that the verdict runs. -/
def Verdict.width? : Verdict → Option IntW
  | .semantics => none
  | .i32 | .i32In => some .i32
  | .i64 | .i64In => some .i64

/-- The verdict runs the C without bounds tests. -/
def Verdict.allIn : Verdict → Bool
  | .i32In | .i64In => true
  | _ => false

/-- **What a kernel contributes to the test of its launches**, computed once (see the module documentation). -/
structure Plan where
  /-- `Kernel.hasPre`: the kernel calls a primitive with a precondition. -/
  pre : Bool
  /-- `Kernel.bound`. -/
  bound : Option Bound.Poly
  /-- `Kernel.boundsWhen` with lazy guards, each condition without the alternatives that are no polynomials in
  the numbers of a launch (`Host.condLaunch`). -/
  conds : Option (List InBounds.Cond)
  /-- `LaunchSig.hostGrid`. -/
  grid : Option Nat
  /-- The numbers of scalars of the elements of the outputs. -/
  owidths : List Nat
  deriving DecidableEq, Repr

/-- Two plans are the same. A function of its own, so that a statement about it is no statement about a
decision procedure that the elaborator would unfold. -/
def Plan.same (p q : Plan) : Bool := decide (p = q)

/-- A condition without the alternatives that are no polynomials in the numbers of a launch
(`InBounds.SPoly.launch`): `InBounds.Cond.holds` does not count them, and the test of a launch then need not look. -/
def condLaunch : InBounds.Cond → InBounds.Cond
  | .any alts => .any (alts.filter InBounds.SPoly.launch)
  | c => c

/-- **The plan of a kernel.** -/
def Plan.of (k : Kernel) : Plan where
  pre := k.hasPre
  bound := k.bound
  conds := (k.boundsWhen true).map (List.map condLaunch)
  grid := Codegen.gridRank k
  owidths := k.sig.outs.map Ty.width

/-- The buffer is stored on the host as the text of a compiled kernel reads it: reals as they are, `int` as
32-bit signed integers, `u32` and `u64` as such. -/
def storeOK : {τ : Ty} → AnyBuf R τ → Bool
  | _, .scalar _ _ => true
  | _, .array _ _ => true
  | _, .ints (.host (.i32 _)) _ _ _ _ => true
  | _, .u32s (.host (.u32 _)) _ _ => true
  | _, .u64s (.host (.u64 _)) _ _ => true
  | _, _ => false

/-- **Every input is stored on the host as the text of a compiled kernel reads it.** -/
def storesOK : (Γ : List Ty) → Ins R Γ → Bool
  | [], _ => true
  | _ :: Γ, ins => storeOK ins.1 && storesOK Γ ins.2

/-- The grid of the launch has no more axes than the host code serves (`grid`, `LaunchSig.hostGrid`). -/
def gridOK (grid : Option Nat) (gdims : List Nat) : Bool :=
  match grid with
  | some r => decide (gdims.length ≤ r)
  | none => true

/-- The sizes of the outputs of a launch that stores to the output `o` alone, of `n` elements. -/
def osizes (o n : Nat) : List Nat := List.replicate o 0 ++ [n]

/-! ### The numbers of a launch, read without building anything

`Kernel.launchWidth` and `Kernel.launchInBounds` are stated with the views of the inputs and with lists of the
numbers of a launch. The test of a launch computes the same values (`Host.Lemmas.atom_eq`, `polyVal_eq`,
`condsOK_eq`, `Host/TestLemmas.lean`) from the inputs themselves, in loops that allocate nothing. -/

/-- The magnitude that bounds the elements of a buffer of `int`, from its proved range (`0` for a buffer of
another type): an entry of `Ins.emags`. -/
def bufMag : {τ : Ty} → AnyBuf R τ → Nat
  | _, .ints _ _ r _ _ => r.mag
  | _, _ => 0

/-- The proved range of a buffer of `int` has no negative number (`false` for a buffer of another type): an
entry of `Ins.enonneg`. -/
def bufNonneg : {τ : Ty} → AnyBuf R τ → Bool
  | _, .ints _ _ r _ _ => decide (0 ≤ r.lo)
  | _, _ => false

/-- The number of elements of the input buffer `b` (`0` when there is none). -/
def insSize : (Γ : List Ty) → Ins R Γ → Nat → Nat
  | [], _, _ => 0
  | _ :: _, ins, 0 => ins.1.size
  | _ :: Γ, ins, b + 1 => insSize Γ ins.2 b

/-- The extent of the axis `a` of the input buffer `b` (`1` for an axis or a buffer that is not there). -/
def insDim : (Γ : List Ty) → Ins R Γ → Nat → Nat → Nat
  | [], _, _, _ => 1
  | _ :: _, ins, 0, a => ins.1.dims.getD a 1
  | _ :: Γ, ins, b + 1, a => insDim Γ ins.2 b a

/-- The magnitude that bounds the elements of the input buffer `b` (`0` when it is no buffer of `int`). -/
def insMag : (Γ : List Ty) → Ins R Γ → Nat → Nat
  | [], _, _ => 0
  | _ :: _, ins, 0 => bufMag ins.1
  | _ :: Γ, ins, b + 1 => insMag Γ ins.2 b

/-- The input buffer `b` is a buffer of `int` whose proved range has no negative number. -/
def insNonneg : (Γ : List Ty) → Ins R Γ → Nat → Bool
  | [], _, _ => false
  | _ :: _, ins, 0 => bufNonneg ins.1
  | _ :: Γ, ins, b + 1 => insNonneg Γ ins.2 b

/-- The magnitude of the `int` parameter `j` (`0` for a parameter of another type). -/
@[inline] def paramMag (ps : List Ty) (params : Env R ps) (j : Nat) : Nat := (params.intAt j).natAbs

/-- The `int` parameter `j` is not negative. -/
@[inline] def paramNonneg (ps : List Ty) (params : Env R ps) (j : Nat) : Bool := decide (0 ≤ params.intAt j)

/-- The number of indices along the first of `r` axes that the `ng` groups of a launch over the grid `gdims`
have: `Bound.Atom.gaxis0 r`. -/
@[inline] def gaxis0 (gdims : List Nat) (ng r : Nat) : Nat := (ng - 1) / axisStride gdims r 0 + 1

/-- The quotient of two numbers of a launch, rounded up: `Bound.Atom.cdiv`. -/
@[inline] def cdiv (a c : Nat) : Nat := (a - 1) / c + 1

/-- **A number of a launch** of the kernel `k` that stores to the output `o` alone, of `n` elements, over a
grid of `ng = axesSize gdims` groups: `Kernel.atoms` of that launch (`Host.Lemmas.atom_eq`). -/
def atom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (ng o n : Nat) :
    Bound.Atom → Nat
  | .groups => ng
  | .gdim j => gdims.getD j 1
  | .gaxis0 r => gaxis0 gdims ng r
  | .size b => insSize k.sig.bufs ins b
  | .dim b a => insDim k.sig.bufs ins b a
  | .osize j => if j = o then n else 0
  | .param j => paramMag k.sig.params params j
  | .erange b => insMag k.sig.bufs ins b
  | .loc _ => 0
  | .gix _ _ => 0
  | .mul a b => atom k params ins gdims ng o n a * atom k params ins gdims ng o n b
  | .cdiv a c => cdiv (atom k params ins gdims ng o n a) (atom k params ins gdims ng o n c)

/-- The value of a monomial for the numbers `ν`: the product of its atoms, without a leading `1`
(`Bound.Poly.mval`, `Host.Lemmas.monoVal_eq`). -/
@[specialize] def monoVal (ν : Bound.Atom → Nat) : Bound.Mono → Nat
  | [] => 1
  | [a] => ν a
  | a :: m => ν a * monoVal ν m

/-- The value of a term for the numbers `ν`: the coefficient times the monomial, without a factor `1`. -/
@[specialize] def termVal (ν : Bound.Atom → Nat) (t : Bound.Mono × Nat) : Nat :=
  match t.1 with
  | [] => t.2
  | m => if t.2 = 1 then monoVal ν m else t.2 * monoVal ν m

/-- The value of the terms of a polynomial for the numbers `ν`, without a leading `0`: `Bound.Poly.eval`
(`Host.Lemmas.polyVal_eq`). -/
@[specialize] def polyVal (ν : Bound.Atom → Nat) : List (Bound.Mono × Nat) → Nat
  | [] => 0
  | [t] => termVal ν t
  | t :: ts => termVal ν t + polyVal ν ts

/-- One of the signed polynomials is non-negative for the numbers `ν`. -/
@[specialize] def anyNonneg (ν : Bound.Atom → Nat) : List InBounds.SPoly → Bool
  | [] => false
  | [p] => Nat.ble (polyVal ν p.neg.terms) (polyVal ν p.pos.terms)
  | p :: ps => Nat.ble (polyVal ν p.neg.terms) (polyVal ν p.pos.terms) || anyNonneg ν ps

/-- A condition holds for the numbers `ν` of a launch with the parameters `params` and the inputs `ins`. -/
@[specialize] def condOK (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ) :
    InBounds.Cond → Bool
  | .any alts => anyNonneg ν alts
  | .param j => paramNonneg ps params j
  | .elems b => insNonneg Γ ins b

/-- **Every condition holds** for the numbers `ν` of a launch with the parameters `params` and the inputs
`ins`. For the conditions of a plan (`Host.condLaunch` of the conditions of the kernel) this is
`Kernel.condsHold` (`Host.Lemmas.condsOK_eq`). -/
@[specialize] def condsOK (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ) :
    List InBounds.Cond → Bool
  | [] => true
  | [c] => condOK ν ps params Γ ins c
  | c :: cs => condOK ν ps params Γ ins c && condsOK ν ps params Γ ins cs

/-- `b < 2 ^ s`, by a shift: no number beyond a machine word is formed for a `b` that is one
(`Host.Lemmas.below_iff`). -/
@[inline] def below (b s : Nat) : Bool := b >>> s == 0

/-- The elements of an output of `m` scalars, `wd` scalars each, rounded up: `(m + wd - 1) / wd`, and `m` for
`wd = 1` without a division (`Host.Lemmas.elemsUp_eq`). -/
@[inline] def elemsUp (m wd : Nat) : Nat := if wd = 1 then m else (m + wd - 1) / wd

/-- The elements of an output of `m` scalars, `wd` scalars each, rounded down: `m / wd`, and `m` for `wd = 1`
without a division (`Host.Lemmas.elemsDown_eq`). -/
@[inline] def elemsDown (m wd : Nat) : Nat := if wd = 1 then m else m / wd

/-- **The test of a launch** of the kernel `k` with the plan `p` (`Plan.of k`) that stores to the output number
`o`, a tensor of `m` scalars (see the module documentation). `proved`: the caller of the launch gives a proof of
`Kernel.CallsPre` (the launches `runAtPre`, `runPre`, `runInPlacePre`, `runAtIn` of `Host/Compiled.lean`); without
it a kernel that calls a primitive with a precondition runs the semantics. -/
def Plan.test (p : Plan) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) (proved : Bool := false) : Verdict :=
  if p.pre && !proved then .semantics else
  if gridOK p.grid gdims && storesOK k.sig.bufs ins then
    match p.bound with
    | none => .semantics
    | some q =>
      let wd := p.owidths.getD o 1
      let ng := axesSize gdims
      -- the bound of the integers, with the elements of the output rounded up
      let b := polyVal (atom k params ins gdims ng o (elemsUp m wd)) q.terms
      if below b 63 && below m 63 then
        -- the conditions of the code without bounds tests, with the elements of the output rounded down
        let allIn := match p.conds with
          | none => false
          | some cs => condsOK (atom k params ins gdims ng o (elemsDown m wd)) k.sig.params params k.sig.bufs ins cs
        if below b 31 && below m 31 then (if allIn then .i32In else .i32) else (if allIn then .i64In else .i64)
      else .semantics
  else .semantics

/-- The number of the first input that is not stored as the text of a compiled kernel reads it (`storeOK`). -/
@[nospecialize] def firstBadStore : (Γ : List Ty) → Ins R Γ → Nat → Option Nat
  | [], _, _ => none
  | _ :: Γ, ins, i => if storeOK ins.1 then firstBadStore Γ ins.2 (i + 1) else some i

/-- **Why `Plan.test` gives `semantics`**, in words, for the message of the stop (`Host.Compiled.slowAt`). The
conditions are those of `Plan.test`, in its order. The last reason is not one of `Plan.test`: the test in C
(`Host.Jit.entryPiece`) computes the bound in 64 bits and also refuses a launch whose bound fits and some number on
the way to it does not (the product `2 ^ 40 * 0 * 2 ^ 40` with its factors in another order). -/
@[nospecialize] def Plan.whySemantics (p : Plan) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool := false) : String :=
  if p.pre && !proved then
    "the kernel calls primitives with preconditions (" ++ ", ".intercalate k.body.prePrims.eraseDups ++
      "), whose calls the test of a launch does not check: launch it with a proof of `Kernel.CallsPre` " ++
      "(`runAtPre`, `runPre`, `runInPlacePre`, or `runAtIn` with the proofs of the bounds too)"
  else if !gridOK p.grid gdims then
    s!"the grid of the launch has {gdims.length} axes and the compiled code serves {p.grid.getD 0}"
  else match firstBadStore k.sig.bufs ins 0 with
  | some i => s!"the input buffer {i} is integers not stored as the compiled code reads them (on the host: `int` " ++
      "as 32-bit signed integers, `u32` and `u64` as such)"
  | none =>
    match p.bound with
    | none => "the kernel has no polynomial bound of its integers (`Kernel.bound` is `none`)"
    | some q =>
      let wd := p.owidths.getD o 1
      let b := polyVal (atom k params ins gdims (axesSize gdims) o (elemsUp m wd)) q.terms
      if !below m 63 then s!"the output has {m} scalars, not below 2^63"
      else if !below b 63 then s!"the integers of this launch are bounded by {b}, not below 2^63 (no integer width fits)"
      else s!"the integers of this launch are bounded by {b}, but a number from which the compiled code computes that " ++
        "bound does not fit 64 bits"

end Host

end NumLean.KernelLang
