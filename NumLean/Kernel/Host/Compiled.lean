module

public import NumLean.Kernel.Host.TestLemmas
public import NumLean.Kernel.Run.Tensor
public import NumLean.Storage.Uninit

/-!
# Launches of a kernel compiled to C

`Host.Compiled R` is **a kernel with its compiled code** for the host tensors of the scalar `R` (`Float32` or
`Float64`): the kernel `k`, its plan (`Host.Plan`, computed at the first launch), and the calls of the C that
`@[kernel_extern]` (`Host/Extern/Attr.lean`) generated from `Kernel.toHostC k`: with 32-bit and with 64-bit integers,
and optionally the same two texts compiled a second time for a CPU with wider vectors (`Host.Wide`), chosen when
the CPU that runs has them.

The launches of a compiled kernel `c`, each **logically the reference semantics** of `c.k`:

* `c.run params ins gdims init h`: `Kernel.run`. The output starts as `init`; the C stores into the buffer of
  `init` when nothing else holds it, and into a copy otherwise;
* `c.runInPlace params ins gdims j h hs`: `Kernel.runInPlace`. The input buffer `j` is the output; when nothing
  else holds it (the tuple `ins` and the tensor in it are not used after the launch), the C reads and stores
  into the one buffer and nothing is copied;
* `c.runAt … o init`: the output number `o` alone (`Kernel.evalTensorAt`; the other outputs are empty in that pass,
  and their stores are dropped). A kernel with several outputs is launched once per output;
* `c.runAtPre`, `c.runPre`, `c.runInPlacePre`: the same with a proof of the launch obligation (`Kernel.CallsPre`,
  every call satisfies its precondition), for a kernel that calls a primitive with a precondition: without the
  proof its launches run the semantics; `c.runAtIn`: with the proofs of the bounds of every load and store too,
  in the place of the conditions that `Kernel.boundsWhen` finds.

All of them except `runAtIn` are `c.launch`, one launch whose type carries the in-place condition, the proof of the
launch obligation and the team word (`run`, `runInPlace`, `runPre`, `runInPlacePre` take one: the groups may run
on the pool of threads, `Host/Extern/Par.lean`, never changing the result).

**Every launch runs the C with 64-bit integers** when the C may run (`Host.Verdict.to64` of the verdict of the
test: a launch whose integers fit 32 bits fits 64). Measured on the kernels of the library at both precisions
(`ai/notes/kernel_host_benchmarks.md`): the text with 32-bit integers computes an index as
`(int32_t)((uint32_t)a + (uint32_t)b)`, a wrap that hides from the C compiler that the entries of a block are
consecutive, and the reductions over consecutive memory are 4 to 11 times slower with it; the updates are equal
or up to 20 % slower. The text with 32-bit integers is still compiled and tested (`Host.Compiled.trustedCallOfLaunch`).

Every launch first asks `Host.Compiled.test`, which is `Host.Plan.test` of the plan of the kernel
(`Host.Compiled.Lemmas.test_eq`): for the output `0` it is the straight-line code that `@[kernel_extern]` wrote
for the kernel (`Host/Extern/TestText.lean`; the fields `lit`, `litOK`, `test0`). Its verdict chooses the C with 32-bit or 64-bit integers, with or
without bounds tests; or the semantics (`Host.semantics`: the interpreter; the program stops with a message that
names the kernel and the reason, unless `NUMLEAN_ALLOW_SEMANTICS=1`, `Kernel/Run/Semantics.lean`),
when the grid has more axes than the host code serves, when a buffer of integers is not stored as the text reads
it, or when the integers of the launch may not fit 64 bits.

## What is trusted

**One declaration**: `Host.Compiled.trustedCall`, whose logical definition is the reference `Kernel.evalTensorAt` and
whose compiled code (`@[implemented_by Host.Compiled.trustedCallImpl]`) is one call of the C (the call is an argument,
with the proof that it is the call of the C of the kernel on the launch: `Host.Compiled.trustedCallOfLaunch` reads it from
the tuples of the launch, `Host.Compiled.runOnOperands` takes it written on the operands). No axiom. The assumption,
shaped as a theorem, is in its docstring. Everything else in this file is ordinary Lean that the compiler
compiles as written: the test of a launch, the choice of the code, the fallback. That the launches compute the
semantics (`Host.Compiled.Lemmas.run_eq`, …, `Host/CompiledLemmas.lean`) is then proved, from the definition of
`trustedCall`; and that the C runs only for a launch that passed the tests is `Host.Lemmas.test_sound`
(`Host/TestLemmas.lean`) with the law `plan_eq` of a compiled kernel.

A value of `Host.Compiled R` is made by `@[kernel_extern]`: the fields `call32`, `call64` and `wide` are opaque
functions for the logic, and the assumption is about the ones the attribute generates. **No other value can be
made in safe Lean**: the field `cert` is a `Host.Cert k R call32 call64 wide`, an opaque type without a
constructor, indexed by the kernel and the calls, of which only an `@[extern]`, `@[implemented_by]` or `unsafe`
declaration has a value; the attribute declares one such `extern` per compiled kernel, for its calls, and records
it (`Host.Attr.issuedCerts`). The belief that remains: **every `Host.Cert` is made by `@[kernel_extern]`**. It is
checked, not assumed, for the code a program writes: `#check_host_certificates` (`Host.Attr.foreignCertificates`)
fails on every trusted constant (`@[extern]`, `@[implemented_by]`, `unsafe`, `opaque`, an initializer, a
definition whose module hides its body) whose type mentions `Host.Cert` and that the attribute did not issue
(NumLeanNativeFalse `forged/compiled-with-own-certificate`; `Tests/Kernel/Host/Forged.lean`, and the library
itself in `Tests/Kernel/Host/Axioms.lean`); in the library, `scripts/check_trusted.py` also rejects a trusted
declaration that mentions `Host.Cert` outside this file and `Host/Extern/Attr.lean`. What no check sees: trusted code of
the program's own that returns a value of any type (`(α : Type) → α`), and a metaprogram that declares constants
or entries of `issuedCerts` itself; such code proves `False` by `native_decide` without NumLean. And the kernel
the attribute certifies is the kernel the C was printed from: the attribute computes the kernel with the
interpreter, so it refuses a kernel whose definition reaches run-time code whose compiled value is not its
logical value (`Host.Attr.runtimeHazards`).

Proof obligation kept here: `Host.Compiled.Lemmas.zeroT_eq_zeroFill` (`@[csimp]`: the tensor of zeros of a
fresh output is one fill).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

/-- **The call of the compiled code of the kernel `k`**: the buffer of the output (owned; the result is this
buffer, or a copy of it when something else holds it, after the stores of the launch), its number of scalars, the
number of the output it is, the number of the input buffer whose storage it is (a number that is no input when it
is none), the flag `all_in`, the launch (parameters, inputs, grid), and the **team word** of the launch: at most
`1`, the groups run on the calling thread; more, they may run on that many threads of the pool (`Host/Extern/Par.lean`;
the word is `Host.Tuning.ParMax.word`). `@[kernel_extern]` writes such a function per kernel, precision and
integer width: the arguments of the `extern` read from the launch (`Host/Extern/Args.lean`), and the call of the `extern`
whose C is `Host.externText k p w`; for a kernel tagged `parallel := true` the `extern` is `Host.driverText k p w`,
which takes the team word as its last argument, and for any other kernel the team word is not passed. -/
abbrev Call (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Type :=
  (out : Rs) → (osize which inp : Nat) → (flag : UInt8) → Env R k.sig.params → Ins R k.sig.bufs →
    (gdims : List Nat) → (team : Nat) → Rs

/-- **The compiled code of a kernel for a CPU with wider vectors**: the two texts of the kernel compiled with a
target attribute of the C compiler (`Host.pushTarget`), and whether the CPU that runs has that target
(`Host.cpuSupports`; logically an unspecified constant, and the two builds compute the same). -/
structure Wide (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The CPU that runs has the target. -/
  supported : Bool
  /-- The C with 32-bit integers, compiled for the target. -/
  call32 : Call k R
  /-- The C with 64-bit integers, compiled for the target. -/
  call64 : Call k R

/-- **The certificate that calls are compiled code**: an opaque type, indexed by the kernel `k` and by the calls
`call32`, `call64` and `wide` themselves. It has no constructor and no function of NumLean returns one, so safe Lean
code has no value of it: a value exists only where trusted code makes one, an `@[extern]`, `@[implemented_by]` or
`unsafe` declaration. `@[kernel_extern]` makes one per compiled kernel (`B.cert<p>`, an `extern` whose C returns a
scalar), for the calls it generates from `k`. Because the type is indexed by the calls and the kernel, a
certificate for one kernel's C is no certificate for other functions or another kernel. -/
opaque CertPointed (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (call32 call64 : Call k R) (wide : Option (Wide k R)) : NonemptyType

/-- The certificate that `call32`, `call64` and `wide` are the compiled code of the kernel `k` (see
`Host.CertPointed`). -/
def Cert (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (call32 call64 : Call k R) (wide : Option (Wide k R)) : Type :=
  (CertPointed k R call32 call64 wide).type

instance (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (call32 call64 : Call k R) (wide : Option (Wide k R)) :
    Nonempty (Cert k R call32 call64 wide) :=
  (CertPointed k R call32 call64 wide).property

/-- **A kernel with its compiled code** for the host tensors of the scalar `R` (see the module documentation).
Made by `@[kernel_extern]`: `Host.Compiled.trustedCall` trusts the calls to be the ones the attribute generates for
`k`, and the field `cert` (a `Host.Cert`, which safe Lean cannot make) is what keeps any other value out. -/
structure Compiled (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The kernel. -/
  k : Kernel
  /-- What the kernel contributes to the test of its launches. A function, so that the plan is computed at the
  first launch and not when the program starts (the compiler keeps the closed term `Plan.of k` of its body in a
  cell that is filled once, and whose value the program holds for good). -/
  plan : Unit → Plan
  /-- The plan is the plan of the kernel. -/
  plan_eq : plan () = Plan.of k
  /-- The plan as `@[kernel_extern]` computed it when the kernel was compiled: a literal. -/
  lit : Plan
  /-- The literal is the plan of the kernel. A function, so that the comparison runs once, at the first launch
  (it is true unless the analyses of the plan give another result in the program than in the compiler). -/
  litOK : Unit → Bool
  /-- `litOK` is that comparison. -/
  litOK_eq : litOK () = lit.same (Plan.of k)
  /-- **The test of a launch to the output `0`, as straight-line code** written from the literal
  (`Host.testText`, `Host/Extern/TestText.lean`); the last argument is the flag `proved` of `Host.Plan.test`. -/
  test0 : Env R k.sig.params → Ins R k.sig.bufs → List Nat → Nat → Bool → Verdict
  /-- The straight-line code is the test of the literal: checked by the kernel of Lean, by reflexivity. -/
  test0_eq : ∀ (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (m : Nat) (proved : Bool),
    test0 params ins gdims m proved = lit.test k params ins gdims 0 m proved
  /-- The C with 32-bit integers. -/
  call32 : Call k R
  /-- The C with 64-bit integers. -/
  call64 : Call k R
  /-- The same C compiled for a CPU with wider vectors, when the attribute was asked for it. -/
  wide : Option (Wide k R) := none
  /-- The certificate that the calls are the compiled code of `k`, made by `@[kernel_extern]`. -/
  cert : Cert k R call32 call64 wide
  /-- The name of the declaration that `@[kernel_extern]` compiled: the message of a launch that does not run the C
  names it (`Host.Compiled.slowAt`). -/
  name : String := "(a compiled kernel)"
  /-- The storage of the scalars gives memory that is not initialised (`UninitStorage`): a launch into a fresh
  output that it stores entirely runs on such memory (`Host.Code.runNew`, `Host/Compiled/Fresh.lean`). `@[kernel_extern]`
  gives the instance of `Buffer`, the default. -/
  uninit : UninitStorage Rs R := by infer_instance

/-- **The launch that does not run the C**: the semantics `f ()` (`runSemantics`, `Kernel/Run/Semantics.lean`):
logically `f ()`; at run time the program stops with a message that names the launch (`what`) and the reason
(`why`), unless `NUMLEAN_ALLOW_SEMANTICS=1` is given. A function of its own, not inlined, so that the code of a
launch that runs the C does not contain the interpreter. -/
@[noinline] def semantics {α : Type} (what why : Unit → String) (f : Unit → α) : α := runSemantics what why f

namespace Compiled

/-- A number that is no input buffer of the kernel: the launch stores into a buffer it does not read. -/
def noAlias (c : Compiled R) : Nat := c.k.sig.bufs.length

/-- The call of the C for a verdict: with 64-bit integers for `i64`, `i64In`, with 32-bit integers otherwise;
the build for wider vectors when there is one and the CPU that runs has them. -/
@[specialize] def callOf (c : Compiled R) (v : Verdict) : Call c.k R :=
  let wide64 := match v with
    | .i64 | .i64In => true
    | _ => false
  match c.wide with
  | some wd =>
    if wd.supported then (if wide64 then wd.call64 else wd.call32)
    else (if wide64 then c.call64 else c.call32)
  | none => if wide64 then c.call64 else c.call32

/-- The flag `all_in` of the generated code for a verdict: `1` when the code without bounds tests runs. -/
@[inline] def _root_.NumLean.KernelLang.Host.Verdict.flag (v : Verdict) : UInt8 := if v.allIn then 1 else 0

/-- The verdict with the C that has 64-bit integers in the place of the one with 32-bit integers: a launch whose
integers fit 32 bits also fits 64, and the flag `all_in` is the same. -/
@[inline] def _root_.NumLean.KernelLang.Host.Verdict.to64 : Verdict → Verdict
  | .i32 => .i64
  | .i32In => .i64In
  | v => v

/-- One of the four compiled texts of a kernel: with 32-bit or 64-bit integers, of the package's build or of the
build for wider vectors. -/
inductive Which where
  /-- 32-bit integers. -/
  | c32
  /-- 64-bit integers. -/
  | c64
  /-- 32-bit integers, the build for wider vectors. -/
  | w32
  /-- 64-bit integers, the build for wider vectors. -/
  | w64
  deriving DecidableEq, Repr, Inhabited

/-- **Which text runs for a verdict**: with 64-bit integers for `i64`, `i64In`, with 32-bit integers otherwise;
the build for wider vectors when there is one and the CPU that runs has them. The choice of `callOf`
(`Lemmas.callOf_eq_callAt`). -/
@[inline] def which (c : Compiled R) (v : Verdict) : Which :=
  let wide64 := match v with
    | .i64 | .i64In => true
    | _ => false
  match c.wide with
  | some wd =>
    if wd.supported then (if wide64 then .w64 else .w32)
    else (if wide64 then .c64 else .c32)
  | none => if wide64 then .c64 else .c32

/-- The call of one of the four texts (the texts of the package's build for a kernel without a second build). -/
def callAt (c : Compiled R) : Which → Call c.k R
  | .c32 => c.call32
  | .c64 => c.call64
  | .w32 =>
    match c.wide with
    | some wd => wd.call32
    | none => c.call32
  | .w64 =>
    match c.wide with
    | some wd => wd.call64
    | none => c.call64

/-- **The call of the C for a verdict, from the four calls written on the operands of a launch**: `f32`, `f64`,
`fw32`, `fw64` take the flag `all_in` and the output buffer, and each is the call of one text on the launch
(`Lemmas.plain_eq`: then this is `c.callOf v` on that launch, with the team word `1`). Inlined: with the four given
as functions written in place, nothing is built. -/
@[inline] def plain (c : Compiled R) (v : Verdict) (f32 f64 fw32 fw64 : UInt8 → Rs → Rs) (out : Rs) : Rs :=
  match c.which v with
  | .c32 => f32 v.flag out
  | .c64 => f64 v.flag out
  | .w32 => fw32 v.flag out
  | .w64 => fw64 v.flag out

/-- **The test of a launch of the compiled kernel** that stores to the output number `o`, a tensor of `m`
scalars: `Host.Plan.test` of the plan of the kernel (`Lemmas.test_eq`), with the flag `proved` (the launch has a
proof of `Kernel.CallsPre`). For the output `0` it runs the straight-line code of the kernel, when the literal it
was written from is the plan (one comparison, at the first launch); otherwise it interprets the plan. -/
@[specialize] def test (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat)
    (o m : Nat) (proved : Bool := false) : Verdict :=
  match o with
  | 0 => if c.litOK () then c.test0 params ins gdims m proved else (c.plan ()).test c.k params ins gdims 0 m proved
  | o + 1 => (c.plan ()).test c.k params ins gdims (o + 1) m proved

omit [ROps R] in
/-- **The test of a launch of a compiled kernel is `Host.Plan.test` of the plan of its kernel**: the
straight-line code of the output `0` is the test of the literal (`test0_eq`, checked by the kernel of Lean), and
it runs only when the literal is the plan (`litOK_eq`). -/
theorem Lemmas.test_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool) :
    c.test params ins gdims o m proved = (Plan.of c.k).test c.k params ins gdims o m proved := by
  unfold test
  cases o with
  | zero =>
    show (if c.litOK () = true then _ else _) = _
    split
    · next h =>
      rw [c.litOK_eq, Plan.same, decide_eq_true_eq] at h
      rw [c.test0_eq, h]
    · rw [c.plan_eq]
  | succ o => rw [c.plan_eq]

/-- The verdict with the code without bounds tests in the place of the code with them, at the same integers:
what `runAtIn` runs, whose caller proves that every load and store of the launch is inside its buffer. -/
@[inline] def _root_.NumLean.KernelLang.Host.Verdict.withIn : Verdict → Verdict
  | .i32 => .i32In
  | .i64 => .i64In
  | v => v

/-- **A launch without a proof runs the C only when every call satisfies its precondition**: the verdict of the
test without `proved` (with 64-bit integers in the place of 32-bit ones) is not `semantics` only when
`Kernel.CallsPre` holds (`Host.Lemmas.test_sound`). What the launches of this file give `trustedCall` (its hypothesis
`_hp`). -/
theorem Lemmas.callsPre_of_test (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (h : ¬(c.test params ins gdims o m).to64 = .semantics) :
    c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims := by
  rw [Lemmas.test_eq] at h
  obtain ⟨w, hw⟩ : ∃ w, ((Plan.of c.k).test c.k params ins gdims o m false).width? = some w := by
    revert h
    generalize (Plan.of c.k).test c.k params ins gdims o m false = v
    cases v <;> simp [Verdict.to64, Verdict.width?]
  exact (Host.Lemmas.test_sound c.k params ins gdims o m false w hw).1 rfl

/-- **The launch obligation of a launch that runs the C**: from the caller's proof when it tests with `proved`,
from the verdict of the test otherwise (`Lemmas.callsPre_of_test`). What `launch` gives `trustedCall`. -/
theorem Lemmas.callsPre_of_test' (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool)
    (hp : proved = true → c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims)
    (h : ¬(c.test params ins gdims o m proved).to64 = .semantics) :
    c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims := by
  cases proved
  · exact Lemmas.callsPre_of_test c params ins gdims o m h
  · exact hp rfl

/-- The tensor of zeros that a launch into a fresh output starts from, by one fill (`Tensor.replicate`: an
allocation and one bulk fill, not a loop of stores). -/
def zeroFill {m : Nat} : Tensor R (Fin m) := Tensor.replicate 0

/-- **The tensor of zeros that a launch into a fresh output starts from.** Its compiled code is one bulk fill
(`Lemmas.zeroT_eq_zeroFill`, `@[csimp]`). -/
def zeroT {m : Nat} : Tensor R (Fin m) := Tensor.ofFn fun _ => 0

/-- The compiled `zeroT` is one fill. (Proof obligation of the compiled code, `@[csimp]`.) -/
@[csimp] theorem Lemmas.zeroT_eq_zeroFill : @zeroT = @zeroFill := by
  funext R Rs _ _ _ m
  ext i
  rw [zeroT, zeroFill, Tensor.Lemmas.getElem_ofFn, Tensor.Lemmas.getElem_replicate]

/-- The result of a call of the C that has not the size of the output it was given. It has: the C returns the
buffer it was given, or a copy. A function of its own, not inlined, so that a launch builds nothing for this
case. -/
@[noinline] def badSize {m : Nat} (_ : Unit) : Tensor R (Fin m) := Tensor.ofFn fun _ => 0

/-- The compiled code of `Host.Compiled.trustedCall`: the call `run` of the C on the buffer of `init`. The result is
checked to have the size of `init` (it has: the C returns the buffer it was given, or a copy), so no proof is
forged; `init` is not used after the call, so that the C holds its buffer alone when the caller did. Nothing else
of the launch is used: the tuples `params`, `ins` and the list `gdims` are the specification of the call, and a
caller that gives `run` as code on the operands themselves builds none of them. -/
@[inline] def trustedCallImpl (c : Compiled R) (v : Verdict) (o inp : Nat) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (team : Nat) (run : Rs → Rs)
    (_hrun : run = fun out => c.callOf v out m o inp v.flag params ins gdims team)
    (_hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) : Tensor R (Fin m) :=
  let n := ArrayType.size init.data
  have hn := init.size_data
  let res := run init.data
  if h : ArrayType.size res = n then ⟨res, h.trans hn⟩ else badSize ()

/-- **The compiled kernel stores into the output number `o`** of a launch, a tensor of `m` scalars that starts
as `init`. `inp` is the number of the input buffer whose storage `init` is (an update in place), or
`c.noAlias`. Logically it is the reference: that output after the stores of the launch, in the sequential order
of the semantics.

**This is the trusted declaration of the host backend.** Its compiled code is `trustedCallImpl`: one call of `run` on
the buffer of `init`, and **`run` is the call of the C of the kernel for the verdict `v` on the arguments of this
launch** (the hypothesis `_hrun`: `run` is `c.callOf v` applied to the launch, that is `c.call32`, `c.call64` or
one of their builds for wider vectors, the `extern`s whose C is `Host.externText c.k p w`, `Kernel.toHostC c.k p w`
after the binding of its arguments, `Host/Extern/Text.lean`, on the arguments read from the launch, `Host/Extern/Args.lean`).
`run` is an argument so that a caller may give the same call as code on the operands themselves, without the
tuples of the launch (the launches `X.launch<p>` that `@[kernel_extern]` writes, `Host/Extern/Attr.lean`); that it is the
same call is proved there, not assumed. `Host.Compiled.trustedCallOfLaunch` is the form without the argument.
**The assumption** that makes this sound, for a value `c` that `@[kernel_extern]` made and a verdict `v` that is
not `Verdict.semantics`:

> the C text of `Kernel.toHostC c.k p w` (`p` the precision of `R`, `w` the integers of `v`), compiled with
> contraction of floating-point expressions off and run on the buffers of the tensors of `ins`, on `params`, on
> the grid `gdims`, with the output number `o` on the buffer of `init` and every other output empty, with the
> flag `all_in` set when `v.allIn`, leaves in that buffer `c.k.evalTensorAt params ins gdims o init`,
>
> whenever (1) `c.k.launchWidth params ins gdims (Host.osizes o ⌈m / wd⌉) = some w'` with `w'` at most `w`, and
> `m` is below the limit of `w` (the integers of the launch fit); (2) the grid has at most the axes of
> `LaunchSig.hostGrid`, and every buffer of integers is stored as the text reads it (`Host.storesOK`); (3) if
> `v.allIn`, every load that the code performs (with its lazy guards) and every store of every group of the launch
> is inside its buffer (`Prog.GuardedLoadsInBounds`, `Prog.StoresInBounds` with the outputs of
> `Host.osizes o ⌊m / wd⌋` elements; `c.k.launchInBounds params ins gdims (Host.osizes o ⌊m / wd⌋) (lz := true)`
> implies it, `Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds`, `storesInBounds_of_launchInBounds`; the
> stores of the groups to the outputs, `∀ w ∈ c.k.evalGroup …, w.idx < …`, follow from `Prog.StoresInBounds` by
> `Kernel.Lemmas.outStores_of_storesInBounds`, so the propositions alone justify the unchecked stores of
> `runAtIn`); (4) if `inp` is an
> input buffer, `init` is the tensor of that input and the launch may store into it
> (`Kernel.InPlaceAt … o wd inp m`: then reading the buffer while the launch stores into it gives what reading
> its contents before the launch gives); (5) the launch is independent for that output when the kernel has
> work-groups whose steps a sequential run could tell apart (`Kernel.Independent`; the host code runs the groups
> and the work items in the order of the semantics, so for the kernels that `Kernel.codegenIssues` accepts this
> is not needed); (6) every call of a primitive with a precondition satisfies it
> (`c.k.CallsPre params (Ins.views _ ins) gdims`, `Machine/CallsPre.lean`): **the hypothesis `_hp`**, so that no
> launch reaches the C without a proof of it; (7) if `team` is more than `1`, the launch is independent for that
> output (`Kernel.Independent`).

**The team word** `team` is passed to the C of a kernel tagged `@[kernel_extern (parallel := true)]` (the driver,
`Host.driverText`) and ignored by every other kernel. With a word above `1` the driver hands the groups to the pool
of threads (`c/numlean_par.c`, `Host/Extern/Par.lean`), and what is assumed of it is: **every group runs exactly once, by
one thread, with its steps in order on that thread** (the body of a range, `Host.bodyText`, runs the code of a
group that `Kernel.toHostC` runs, the same text), **on a thread in the default floating-point environment**
(the workers start in it; the calling thread is in it by the assumption of the text, `Dialect.hostGuards`), the
groups in any order and on any of the threads, **and every group happens-before the return of the call**. Then
the stores of the launch are those of the sequential run in another order of the groups, which is the same result
because the launch is independent (`Kernel.Independent`, (7); `Stores.Lemmas.run_perm`). So the logical definition
below does not mention `team`, and neither does anything proved from it: **the team never changes a bit**. The
launches of this file pass a word other than `1` only through `launch`, whose hypothesis `_hteam` is (7) (`run`,
`runInPlace`, `runPre`, `runInPlacePre` give it from their hypothesis `_h`); `runAt`, `runAtPre`, `runAtIn`,
`trustedCallOfLaunch` by default and `runOnOperands` pass `1`.

Here `wd` is the number of scalars of an element of the output `o`. The launches of this file call `trustedCall` with
the verdict of `Host.Compiled.test` only (or that verdict with 64-bit integers in the place of 32-bit ones,
`Verdict.to64`: then `w'` is 32 bits and `w` 64; `runAtIn`: or without bounds tests, `Verdict.withIn`), which is
the verdict of `Host.Plan.test` (`Lemmas.test_eq`) and gives (1) to (3) (`Host.Lemmas.test_sound`,
`Lemmas.test_sound'`). (6) comes from the same verdict for a launch without a proof (`Lemmas.callsPre_of_test`: a
kernel that calls a primitive with a precondition gets `Verdict.semantics`, `Plan.pre`) and from the caller for
`runAtPre`, `runPre`, `runInPlacePre`, `runAtIn` (which test with `proved := true`); (3) for `runAtIn` is its
caller's proofs; (4) is the hypothesis `_hinp` of `launch` and `_hs` of the updates in place; (7) is the hypothesis `_hteam` of
`launch`.
What stands behind the assumption is tested, not proved: the code generator (`Codegen/Lower.lean`, its trusted
base is listed there), the C compiler, the binding of the arguments, the pool of threads (`Tests/Kernel/Host/Par/`,
`Tests/Kernel/Host/Concurrent.lean`).

**`trustedCall` is public** (the launches on the operands that `@[kernel_extern]` writes reach it through `runOnOperands`, in other
modules), so its type does not enforce (1) to (5) and (7): only `_hrun` and `_hp` are in its type. **A call of
`trustedCall` outside this file is a trusted call site**: it must give a verdict for which (1) to (5) hold and a team word
for which (7) holds, as the launches here do; no such call exists in NumLean (the generated launches call `runOnOperands`, which takes the verdict of the test). -/
@[implemented_by trustedCallImpl]
def trustedCall (c : Compiled R) (v : Verdict) (o inp : Nat) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (team : Nat) (run : Rs → Rs)
    (_hrun : run = fun out => c.callOf v out m o inp v.flag params ins gdims team)
    (_hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) : Tensor R (Fin m) :=
  c.k.evalTensorAt params ins gdims o init

/-- **`Host.Compiled.trustedCall` with the call read from the launch**: the C of the verdict `v` on the arguments that
`Host/Extern/Args.lean` reads from the tuples `params` and `ins` and from the list `gdims`, with the team word `team`. Not
trusted: an ordinary definition over `trustedCall`. -/
@[specialize] def trustedCallOfLaunch (c : Compiled R) (v : Verdict) (o inp : Nat) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) (team : Nat := 1) : Tensor R (Fin m) :=
  c.trustedCall v o inp params ins gdims init team (fun out => c.callOf v out m o inp v.flag params ins gdims team) rfl hp

/-- **The launch that does not run the C**: the reference for the output number `o`, with the message of
`Host.semantics`. A function of its own, not inlined: a launch that runs the C then builds nothing for this
path (no closure that would hold the inputs of the launch). -/
@[noinline, nospecialize] def slowAt (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) (proved : Bool := false) : Tensor R (Fin m) :=
  semantics (fun _ => s!"the compiled kernel `{c.name}` (output {o})")
    (fun _ => (c.plan ()).whySemantics c.k params ins gdims o m proved)
    fun _ => c.k.evalTensorAt params ins gdims o init

/-- **The launch to the output number `o` of the compiled kernel**, from its contents `init` (`inp` the number of the
input whose storage `init` is, or `c.noAlias`): the C when the test of the launch allows it, the semantics
otherwise (`Lemmas.launch_eq`). Every launch below is this one, and its type carries what `trustedCall` assumes beyond
the verdict of the test: `_hinp` is (4) (an update in place stores into an input the launch may store into),
`hp` with the test gives (6), `_hteam` is (7). `proved`: the caller proves the launch obligation
(`hp`, `Kernel.CallsPre`) and the test is asked with `proved := true`; without it, the verdict of the test gives
the obligation (`Lemmas.callsPre_of_test'`). `team`: the team word (`Host.Call`), which the dispatch that calls it
decides from the shape of the call and the tuning table (`Host.Tuning.Sched`); above `1` the launch must be
independent (`_hteam`, (7) of `trustedCall`), and it changes which threads run the groups, never the result. -/
@[specialize] def launch (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (_hinp : inp ≠ c.noAlias → ∃ j : Var c.k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims inp m)
    (proved : Bool) (hp : proved = true → c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) (team : Nat)
    (_hteam : 1 < team → c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  let v := (c.test params ins gdims o m proved).to64
  if h : v = .semantics then c.slowAt params ins gdims o init proved
  else c.trustedCallOfLaunch v o inp params ins gdims init (Lemmas.callsPre_of_test' c params ins gdims o m proved hp h) team

/-- **The output number `o` of a launch of the compiled kernel**, from its contents `init`: the C when the test
of the launch allows it, the semantics otherwise (`Lemmas.runAt_eq`). -/
@[specialize] def runAt (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (o : Nat)
    {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  c.launch params ins gdims o c.noAlias init (absurd rfl ·) false nofun 1 (absurd · (Nat.lt_irrefl 1))

/-- **The launch of the compiled kernel**: `Kernel.run` of `c.k` (`Lemmas.run_eq`, `Lemmas.run_eq_run`).
`team`: the team word of the launch (`launch`); the result does not depend on it. -/
@[specialize] def run (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat}
    (init : Tensor R (Fin m)) (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) (team : Nat := 1) :
    Tensor R (Fin m) :=
  c.launch params ins gdims 0 c.noAlias init (absurd rfl ·) false nofun team fun _ => h

/-- **The update in place of the compiled kernel**: `Kernel.runInPlace` of `c.k` (`Lemmas.runInPlace_eq`,
`Lemmas.runInPlace_eq_runInPlace`). The input buffer `j` is the output. `team`: as for `run`. -/
@[specialize] def runInPlace (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat)
    (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (_hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size) (team : Nat := 1) :
    Tensor R (Fin (ins.get j).size) :=
  c.launch params ins gdims 0 j.idx (ins.get j).tensor (fun _ => ⟨j, rfl, .rfl, _hs⟩) false nofun team fun _ => h

/-- **A launch of the compiled kernel on operands given as code**: the output number `o` from its contents `init`
(`Kernel.evalTensorAt`; `Lemmas.runOnOperands_eq`), `inp` the number of the input whose storage `init` is or `c.noAlias`.
The caller gives

* `t`, the verdict of the test of the launch (`ht`: it is `Host.Compiled.test` of this launch), computed however
  the caller likes (the straight-line test on the operands themselves, `X.testP<p>` of `@[kernel_extern]`);
* `run v`, the call of the C for the verdict `v` (`hrun`: it is `c.callOf v` on this launch, with the team word
  `1`: a launch on the operands runs on the calling thread);
* `slow`, the launch that runs the semantics (`hslow`: it is `c.slowAt` of this launch).

The function is inlined, and so is the compiled code of `trustedCall`: with `t`, `run` and `slow` written on the
operands, **the launch builds no tuple, no list and no closure**: the tuples `params`, `ins` and the list `gdims`
are the specification of the launch (they appear in the hypotheses and in the logical definition of `trustedCall`) and
nothing of the compiled code reads them. `run v` is best one call of a function of its own with every argument
(`X.callV<p>` of `@[kernel_extern]`): the calls of the four texts given as functions (`Host.Compiled.plain`)
become closures where the compiler shares the code of a launch between branches. -/
@[inline] def runOnOperands (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs) (gdims : List Nat)
    (o inp : Nat) {m : Nat} (init : Tensor R (Fin m)) (t : Verdict) (ht : t = c.test params ins gdims o m)
    (run : Verdict → Rs → Rs)
    (hrun : ∀ v, run v = fun out => c.callOf v out m o inp v.flag params ins gdims 1)
    (slow : Unit → Tensor R (Fin m)) (_hslow : slow () = c.slowAt params ins gdims o init) : Tensor R (Fin m) :=
  let v := t.to64
  if h : v = .semantics then slow ()
  else c.trustedCall v o inp params ins gdims init 1 (run v) (hrun v)
    (Lemmas.callsPre_of_test c params ins gdims o m (by rw [← ht]; exact h))

/-! ### Launches with a proof of the launch obligation

A kernel that calls a primitive with a precondition (`Kernel.hasPre`) runs the C only for a launch whose caller
proves that every call satisfies its precondition (`Kernel.CallsPre`): the launches above run the semantics for it
(with the reason, `Host.Plan.whySemantics`), these take the proof `hp` and ask the test with `proved := true`.
`runAtIn` takes in addition the proofs that every load and store of the launch is inside its buffer, in the place
of the conditions that `Kernel.boundsWhen` finds (for a launch whose loads the analysis cannot bound). -/

/-- **The output number `o` of a launch of the compiled kernel, with a proof of the launch obligation**
(`Kernel.CallsPre`): `runAt` for a kernel whose calls have preconditions (`Lemmas.runAtPre_eq`). -/
@[specialize] def runAtPre (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) : Tensor R (Fin m) :=
  c.launch params ins gdims o c.noAlias init (absurd rfl ·) true (fun _ => hp) 1 (absurd · (Nat.lt_irrefl 1))

/-- **The launch of the compiled kernel, with a proof of the launch obligation**: `Kernel.run` of `c.k`
(`Lemmas.runPre_eq`). `team`: as for `run`. -/
@[specialize] def runPre (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m)
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) (team : Nat := 1) : Tensor R (Fin m) :=
  c.launch params ins gdims 0 c.noAlias init (absurd rfl ·) true (fun _ => hp) team fun _ => h

/-- **The update in place of the compiled kernel, with a proof of the launch obligation**: `Kernel.runInPlace` of
`c.k` (`Lemmas.runInPlacePre_eq`). The input buffer `j` is the output. `team`: as for `run`. -/
@[specialize] def runInPlacePre (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (_hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) (team : Nat := 1) :
    Tensor R (Fin (ins.get j).size) :=
  c.launch params ins gdims 0 j.idx (ins.get j).tensor (fun _ => ⟨j, rfl, .rfl, _hs⟩) true (fun _ => hp) team
    fun _ => h

/-- **The output number `o` of a launch of the compiled kernel whose caller proves the bounds**: every call
satisfies its precondition (`hp`), every load that the code performs (with the lazy guards of the code) is inside
its buffer (`hl`), and every store of every group is inside its output or shared array (`hs`, with the outputs of
`Host.osizes o ⌊m / wd⌋` elements, `wd` the scalars of an element of the output `o`). The C runs without bounds
tests whenever its integers fit (`Lemmas.runAtIn_eq`): the proofs take the place of the conditions of
`Kernel.boundsWhen`, for a launch whose loads the analysis cannot bound (table-driven kernels, gap 21 of
SciLeanAMR). -/
@[specialize] def runAtIn (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims)
    (_hl : ∀ g < axesSize gdims,
      c.k.body.GuardedLoadsInBounds c.k.lsize gdims params (Ins.views c.k.sig.bufs ins) g () c.k.initState)
    (_hs : ∀ g < axesSize gdims,
      c.k.body.StoresInBounds c.k.ssize (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) c.k.lsize gdims
        params (Ins.views c.k.sig.bufs ins) g () c.k.initState) : Tensor R (Fin m) :=
  let v := (c.test params ins gdims o m true).to64
  if v = .semantics then c.slowAt params ins gdims o init true
  else c.trustedCallOfLaunch v.withIn o c.noAlias params ins gdims init hp

end Compiled

end Host

end NumLean.KernelLang
