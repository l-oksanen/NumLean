module

public import NumLean.Kernel.Codegen.Sig
public import NumLean.Kernel.Host.Args
public import NumLean.Kernel.Machine.InBounds

/-!
# The test of a launch of a compiled kernel

Before the C of a kernel runs, a launch decides (`Host.Plan.test`, a `Host.Verdict`):

* whether the C may run at all, and with which integers. It may when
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

`Host.Plan` is what a kernel contributes to the test, computed once per kernel: its bound, its conditions, the
rank of its host grid, the numbers of scalars of the elements of its outputs. `Host.Plan.of k` is the plan of
`k`; `@[kernel_extern]` keeps it behind a function, so that the analyses run at the first launch of a kernel and
never for a kernel that is not launched.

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
  /-- `Kernel.bound`. -/
  bound : Option Bound.Poly
  /-- `Kernel.boundsWhen` with lazy guards, each condition without the alternatives that are no polynomials in
  the numbers of a launch (`Host.condLaunch`). -/
  conds : Option (List SBound.Cond)
  /-- `LaunchSig.hostGrid`. -/
  grid : Option Nat
  /-- The numbers of scalars of the elements of the outputs. -/
  owidths : List Nat

/-- A condition without the alternatives that are no polynomials in the numbers of a launch
(`SBound.SPoly.launch`): `SBound.Cond.holds` does not count them, and the test of a launch then need not look. -/
def condLaunch : SBound.Cond → SBound.Cond
  | .any alts => .any (alts.filter SBound.SPoly.launch)
  | c => c

/-- **The plan of a kernel.** -/
def Plan.of (k : Kernel) : Plan where
  bound := k.bound
  conds := (k.boundsWhen true).map (List.map condLaunch)
  grid := Codegen.gridRank k
  owidths := k.sig.outs.map Ty.width

/-- The buffer is stored on the host as the text of a compiled kernel reads it: reals as they are, `int` as
32-bit signed integers, `u32` and `u64` as such. -/
def storeOK : {τ : Ty} → AnyBuf R τ → Bool
  | _, .scalar _ _ => true
  | _, .array _ _ => true
  | _, .ints _ _ _ (.i32 _) _ _ _ => true
  | _, .u32s _ _ _ (.u32 _) => true
  | _, .u64s _ _ _ (.u64 _) => true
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
  | _, .ints _ _ _ _ r _ _ => r.mag
  | _, _ => 0

/-- The proved range of a buffer of `int` has no negative number (`false` for a buffer of another type): an
entry of `Ins.enonneg`. -/
def bufNonneg : {τ : Ty} → AnyBuf R τ → Bool
  | _, .ints _ _ _ _ r _ _ => decide (0 ≤ r.lo)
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

/-- **A number of a launch** of the kernel `k` that stores to the output `o` alone, of `n` elements, over a
grid of `ng = axesSize gdims` groups: `Kernel.atoms` of that launch (`Host.Lemmas.atom_eq`). -/
def atom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (ng o n : Nat) :
    Bound.Atom → Nat
  | .groups => ng
  | .gdim j => gdims.getD j 1
  | .gaxis0 r => (ng - 1) / axisStride gdims r 0 + 1
  | .size b => insSize k.sig.bufs ins b
  | .dim b a => insDim k.sig.bufs ins b a
  | .osize j => if j = o then n else 0
  | .param j => (params.intAt j).natAbs
  | .erange b => insMag k.sig.bufs ins b
  | .loc _ => 0
  | .gix _ _ => 0
  | .mul a b => atom k params ins gdims ng o n a * atom k params ins gdims ng o n b
  | .cdiv a c => (atom k params ins gdims ng o n a - 1) / atom k params ins gdims ng o n c + 1

/-- `acc` times the value of a monomial for the numbers `ν`. -/
@[specialize] def monoVal (ν : Bound.Atom → Nat) : Bound.Mono → Nat → Nat
  | [], acc => acc
  | a :: m, acc => monoVal ν m (acc * ν a)

/-- `acc` plus the value of the terms of a polynomial for the numbers `ν`: `Bound.Poly.eval`
(`Host.Lemmas.polyVal_eq`), in one pass. -/
@[specialize] def polyVal (ν : Bound.Atom → Nat) : List (Bound.Mono × Nat) → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => polyVal ν ts (acc + monoVal ν t.1 t.2)

/-- One of the signed polynomials is non-negative for the numbers `ν`. -/
@[specialize] def anyNonneg (ν : Bound.Atom → Nat) : List SBound.SPoly → Bool
  | [] => false
  | p :: ps => Nat.ble (polyVal ν p.neg.terms 0) (polyVal ν p.pos.terms 0) || anyNonneg ν ps

/-- **Every condition holds** for the numbers `ν` of a launch with the parameters `params` and the inputs
`ins`. For the conditions of a plan (`Host.condLaunch` of the conditions of the kernel) this is
`Kernel.condsHold` (`Host.Lemmas.condsOK_eq`). -/
@[specialize] def condsOK (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ) :
    List SBound.Cond → Bool
  | [] => true
  | .any alts :: cs => anyNonneg ν alts && condsOK ν ps params Γ ins cs
  | .param j :: cs => decide (0 ≤ params.intAt j) && condsOK ν ps params Γ ins cs
  | .elems b :: cs => insNonneg Γ ins b && condsOK ν ps params Γ ins cs

/-- **The test of a launch** of the kernel `k` with the plan `p` (`Plan.of k`) that stores to the output number
`o`, a tensor of `m` scalars (see the module documentation). -/
def Plan.test (p : Plan) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) : Verdict :=
  if gridOK p.grid gdims && storesOK k.sig.bufs ins then
    match p.bound with
    | none => .semantics
    | some q =>
      let wd := p.owidths.getD o 1
      let ng := axesSize gdims
      -- the bound of the integers, with the elements of the output rounded up
      let b := polyVal (atom k params ins gdims ng o ((m + wd - 1) / wd)) q.terms 0
      if b < 2 ^ 63 && m < 2 ^ 63 then
        -- the conditions of the code without bounds tests, with the elements of the output rounded down
        let allIn := match p.conds with
          | none => false
          | some cs => condsOK (atom k params ins gdims ng o (m / wd)) k.sig.params params k.sig.bufs ins cs
        if b < 2 ^ 31 && m < 2 ^ 31 then (if allIn then .i32In else .i32) else (if allIn then .i64In else .i64)
      else .semantics
  else .semantics

end Host

end NumLean.KernelLang
