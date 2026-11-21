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
    `Machine/Bound.lean` at the numbers of the launch), and the number of scalars of the output fits it.

  Otherwise the verdict is `Verdict.semantics`: the launch runs the semantics instead;
* whether the code without bounds tests may run (the flag `all_in`): `Kernel.launchInBounds … (lz := true)`,
  the conditions of `Machine/InBounds.lean` at the numbers of the launch, with the lazy guards that the generated
  code has.

`Host.Plan` is what a kernel contributes to the test, computed once per kernel: its bound, its conditions, the
rank of its host grid, the numbers of scalars of the elements of its outputs. `Host.Plan.of k` is the plan of
`k`; `@[kernel_extern]` keeps it in a `Thunk`, so that the analyses run at the first launch of a kernel and never
for a kernel that is not launched.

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
  | semantics
  | i32
  | i32In
  | i64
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
  /-- `Kernel.boundsWhen` with lazy guards. -/
  conds : Option (List SBound.Cond)
  /-- `LaunchSig.hostGrid`. -/
  grid : Option Nat
  /-- The numbers of scalars of the elements of the outputs. -/
  owidths : List Nat

/-- **The plan of a kernel.** -/
def Plan.of (k : Kernel) : Plan where
  bound := k.bound
  conds := k.boundsWhen true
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

/-- **The test of a launch** of the kernel `k` with the plan `p` (`Plan.of k`) that stores to the output number
`o`, a tensor of `m` scalars (see the module documentation). -/
def Plan.test (p : Plan) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) : Verdict :=
  if gridOK p.grid gdims && storesOK k.sig.bufs ins then
    let wd := p.owidths.getD o 1
    let width := p.bound.bind fun q =>
      Bound.width q (k.atoms params (Ins.views k.sig.bufs ins) gdims (osizes o ((m + wd - 1) / wd))
        (Ins.emags k.sig.bufs ins))
    match width with
    | none => .semantics
    | some w =>
      if m < w.limit then
        .ofWidth w (match p.conds with
          | none => false
          | some cs =>
            k.condsHold cs params (Ins.views k.sig.bufs ins) gdims (osizes o (m / wd)) (Ins.emags k.sig.bufs ins)
              (Ins.enonneg k.sig.bufs ins))
      else .semantics
  else .semantics

end Host

end NumLean.KernelLang
