/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.System
public import NumLean.Storage.HostScalar
public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Extern.Args

/-!
# The launch of a kernel compiled at run time

**A prepared kernel** `Host.Jit.Prepared k`: the kernel with its plan (`Host.Plan`, the test of a launch, computed
at the first launch), the plan of the slots of its context array, the leaves of its C test, a name for the
messages, and a cell (`Host.Jit.Cell`): the body of each precision, resolved at the first launch of that precision
from the text of the kernel (`Host.Jit.resolve`, `Jit/System.lean`) and read with one load afterwards. Every field
is computed from the kernel or proved to be: the cell is `Cell.new name k` (`Prepared.cell_eq`), so a prepared
kernel of `k` cannot hold the cell of another kernel, and its body is the body of the text of `k`.
`Prepared.ofKernelMemo k` is the prepared kernel of the kernel object `k`, made once per object (by the memo of the
runtime, `memoForImpl`): what a launch of a kernel made at run time uses (`Kernel/Host/Jit/KernelOps.lean`).

**The scalar.** A launch takes the certificate of its host scalar, `hs : HostScalar R Rs` (`Storage/HostScalar.lean`):
its precision chooses the text, and its certificate is what clause (2) of `trustedRun` rests on. Safe Lean has no
value of it but NumLean's at `Float32` and `Float64`.

**The uniform launch** (`Host.Jit.Prepared.launch`, `runAt`, `runInPlace`): the arguments of a launch as the tuples
`Env`, `Ins` of its signature, written into the context array of the body (`fillSlots`), the inputs of the C test
after them (`fillLeaves`), the C test (`runTestAt`), and the body on the calling thread or on the pool. Logically
`Kernel.evalTensorAt`; the semantics (`Host.semantics`) when the test says so or when there is no body
(`NUMLEAN_JIT=off`, no compiler, a failed compilation). Its fixed cost is the walk of the tuples, about a
microsecond (`docs/design/host-jit.md`); a call site known at elaboration takes the typed launch instead
(`@[kernel_extern (jit := …)]`, `Host/Extern/Attr.lean`), which costs what a precompiled launch costs.

**What is trusted**: `Host.Jit.Prepared.trustedRun`, `Prepared.test` and `Prepared.launch` (their docstrings), and
the `extern`s of this file and of `Jit/System.lean`. **Safe code reaches none of them but through the launches**:
the `extern`s that store a code address or a value of any type (`Cell.set`, `Host.Jit.add`, `Host.Jit.resolve`,
`memoForImpl`) are `unsafe`, so a program cannot put a body that is not the body of a kernel's text into a cell or
into the table of the process (`Tests/Kernel/Host/JitAttacks.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open NumLean.Tensor

/-! ### The C side (`c/numlean_jit.c`) -/

/-- Run the C test `test` on the 64-bit words `off, …, off + cnt - 1` of the context `vals` (the leaves and the flags
that `Prepared.launchImpl` writes after the slots), `m` and `o` saturated (`sat64`): `0` the semantics, `1`
`Verdict.i64`, `2` `Verdict.i64In`. -/
@[extern "numlean_jit_run_test_at"] unsafe opaque runTestAt (test : USize) (vals : @& ByteArray) (off cnt : USize)
  (m o : UInt64) : UInt8

/-- The type of the cells. -/
opaque CellPointed : NonemptyType

/-- **A cell**: the bodies of a kernel by precision, `0` until resolved (an external object of `c/numlean_jit.c`):
slots `0`, `1` the bodies of `f32`, `f64`; `2`, `3` their C tests; `4`, `5` the mark `noBody` of a precision whose
resolution found no body. A prepared kernel holds the cell `Cell.new name k` of its kernel (`Prepared.cell_eq`). -/
def Cell : Type := CellPointed.type

instance : Nonempty Cell := CellPointed.property

/-- A new cell for the kernel `k`, named `tag` (for the messages). The kernel is an argument so that the cell is a
function of it: the compiler makes a closed term of `Cell.new tag k` into one constant, which two cells of different
kernels with the same name (two kernels made at run time) would share otherwise; two equal kernels may share a
cell, which holds the body of their (one) text. -/
@[extern "numlean_jit_cell_new"] opaque Cell.new (tag : @& String) (k : @& Kernel) : Cell

/-- The body of the precision slot `i`, `0` when not resolved: one load. -/
@[extern "numlean_jit_cell_peek"] unsafe opaque Cell.peek (c : @& Cell) (i : USize) : USize

/-- Set the slot `i` of a cell. `unsafe`: a body that is not the body of the text of the kernel of the cell would be
run by its launches; only `Prepared.resolveCell` sets a slot. -/
@[extern "numlean_jit_cell_set"] unsafe opaque Cell.set (c : @& Cell) (i body : USize) : BaseIO Unit

universe u v

/-- **What is computed once per object**: `make ()`, computed once per object `key` and tag, while the entry stays in
a table of the runtime (`numlean_jit_memo`, `c/numlean_jit.c`, the memo of NumLeanOpenCL: by the address of the
object, or else by its structure, a hash and a comparison of the object graphs). `unsafe`: the value kept is
returned at the type of the caller, so two callers with one key and tag and two types would confuse them. Its only
caller is `Prepared.ofKernelMemoImpl`, at one type and one tag. -/
@[extern "numlean_jit_memo"] unsafe def memoForImpl {α : Type u} {β : Type v} (_key : @& α) (_tag : UInt64)
    (make : Unit → β) : β :=
  make ()

/-- **The call of a body**: the output `out` (owned) of `osize` scalars, the number `which` of the output it is, the
number `alias` of the input whose storage it is, the flag `all_in`, the storages of the inputs, the slots of the
context array (values and kinds, `slots`), the number of groups and the team word. -/
@[extern "numlean_jit_call"] unsafe opaque callBody (body : USize) (out : ByteArray) (osize which aliasIdx : USize)
    (flag : UInt8) (bufs : @& Array ByteArray) (vals : @& ByteArray) (kinds : @& ByteArray) (ng team : USize) :
    ByteArray

/-! ### Prepared kernels -/

/-- The kinds of the slots of the context array (`c/numlean_jit.c`). -/
def slotValue : UInt8 := 0
/-- An input buffer. -/
def slotInput : UInt8 := 1
/-- An output buffer. -/
def slotOutput : UInt8 := 2
/-- The size of an output. -/
def slotOutSize : UInt8 := 3
/-- The flag `all_in`. -/
def slotFlag : UInt8 := 4

/-- **The plan of the slots of a launch**: per argument of `Kernel.launchSig k`, its kind, its index (a buffer, an
output) and what a value slot reads (`Host.argOf`). Computed once per prepared kernel (`Prepared.slotPlan`). -/
def slotPlan (k : Kernel) : Array (UInt8 × UInt64 × Option Arg) :=
  k.launchSig.args.toArray.map fun a => match a.role with
    | .input i => (slotInput, i.toUInt64, none)
    | .output j => (slotOutput, j.toUInt64, none)
    | .outputSize j => (slotOutSize, j.toUInt64, none)
    | .inBounds => (slotFlag, 0, none)
    | _ => (slotValue, 0, argOf k a)

/-- The kinds of the slots of a plan of slots, one byte each (the argument `kinds` of `numlean_jit_call`). -/
def kindsOf (plan : Array (UInt8 × UInt64 × Option Arg)) : ByteArray :=
  plan.foldl (fun b (kd, _, _) => b.push kd) (ByteArray.emptyWithCapacity plan.size)

/-- **A kernel prepared for the JIT** (see the module documentation). -/
structure Prepared (k : Kernel) where
  /-- The plan of the test of a launch, computed at the first launch and kept (a `Thunk`: a function `Unit → Plan`
  would compute it again at every launch, about 80 µs for `updN .axpy 1`). -/
  plan : Thunk Plan
  /-- It is the plan of the kernel. -/
  plan_eq : plan.get = Plan.of k
  /-- The plan of the slots of the context array (`Host.Jit.slotPlan k`), computed at the first launch and kept. -/
  slotPlan : Thunk (Array (UInt8 × UInt64 × Option Arg))
  /-- It is the plan of the slots of the kernel. -/
  slotPlan_eq : slotPlan.get = Host.Jit.slotPlan k
  /-- The leaves and the flag conditions of the C test (`Host.Jit.leaves`, `Host.Jit.flagConds` of the plan),
  computed at the first launch and kept. -/
  testLeaves : Thunk (Array Bound.Atom × Array InBounds.Cond)
  /-- They are those of the plan of the kernel. -/
  testLeaves_eq : testLeaves.get = (leaves (Plan.of k), flagConds (Plan.of k))
  /-- The kernel itself, kept: the code of a launch reads its signature from here, never from `k` (the caller of a
  launch may compute `k` again at each launch, as `(updN .axpy r).toKernel` from `r`). -/
  kern : Kernel
  /-- It is the kernel. -/
  kern_eq : kern = k
  /-- The kinds of the slots of the context array (`Host.Jit.kindsOf (slotPlan k)`), computed once. -/
  kinds : Thunk ByteArray
  /-- They are those of the plan of the slots. -/
  kinds_eq : kinds.get = kindsOf (Host.Jit.slotPlan k)
  /-- The name of the kernel, for the messages. -/
  name : String
  /-- The bodies by precision. -/
  cell : Cell
  /-- **It is the cell of the kernel**: the only cell a prepared kernel of `k` can hold is `Cell.new name k` (`Cell.new`
  is opaque, so no other cell is provably equal to it), and its bodies are resolved from the text of `kern`, which
  is `k`. -/
  cell_eq : cell = Cell.new name k

/-- **The kernel prepared at run time**: the plans computed at its first launch, the bodies at the first launch of
each precision. -/
@[inline] def Prepared.ofKernel (k : Kernel) (name : String) : Prepared k where
  plan := Thunk.mk fun _ => Plan.of k
  plan_eq := rfl
  slotPlan := Thunk.mk fun _ => Host.Jit.slotPlan k
  slotPlan_eq := rfl
  testLeaves := Thunk.mk fun _ => (leaves (Plan.of k), flagConds (Plan.of k))
  testLeaves_eq := rfl
  kern := k
  kern_eq := rfl
  kinds := Thunk.mk fun _ => kindsOf (Host.Jit.slotPlan k)
  kinds_eq := rfl
  name := name
  cell := Cell.new name k
  cell_eq := rfl

/-- The run-time body of `Host.Jit.Prepared.ofKernelMemo`: `Prepared.ofKernel` kept in the memo of the runtime under
the object `k` and the tag `0` (no other caller of `memoForImpl`). -/
@[inline] unsafe def Prepared.ofKernelMemoImpl (k : Kernel) : Prepared k :=
  memoForImpl k 0 fun _ => Prepared.ofKernel k "(a kernel made at run time)"

/-- **The prepared kernel of the kernel object `k`**: logically `Prepared.ofKernel k`; at run time made once per
object (`ofKernelMemoImpl`): the plans and the cell are computed at the first launch of the object, or of an object
of the same structure, and kept. Trusted: an object of the same structure as `k` is a kernel equal to `k` (the memo
compares the object graphs), so the value kept is `Prepared.ofKernel` of an equal kernel. -/
@[implemented_by Prepared.ofKernelMemoImpl]
def Prepared.ofKernelMemo (k : Kernel) : Prepared k :=
  Prepared.ofKernel k "(a kernel made at run time)"

/-- The precision of the text of a host scalar. -/
def precOf : HostPrec → Prec
  | .f32 => .f32
  | .f64 => .f64

/-- The run-time body of `theTarget`. -/
unsafe def theTargetImpl : Unit → String := fun _ => unsafeBaseIO cpuTarget

/-- The target of the CPU of this process (`cpuTarget`): a name that only chooses the build of a body (the wide one
or the portable one), whose values are the same bits either way. -/
@[implemented_by theTargetImpl] opaque theTarget : Unit → String

/-- The word kept in the slot of the mark of a precision of a cell (`precSlot p + 4`) whose resolution found no body:
the cell is not resolved again (a failing compiler is not run at every launch). A slot of its own, apart from the
body and the C test: a resolution that fails beside one that succeeds (two threads) leaves a body with its own C
test, and the mark is read only where the body is `0`. -/
def noBody : USize := 1

/-- **Resolve the body of the precision `p` of a prepared kernel** and keep it, with its C test, in its cell:
`Host.Jit.resolve` of the text of the kernel at the target of the CPU, under the key of that text. `0` when there is
none (`NUMLEAN_JIT=off`, no compiler, a failed compilation, a kernel that calls a primitive of a user); that is kept
too (`noBody` in the slot of the mark), and reported once under `NUMLEAN_JIT=warn`. `unsafe`: it sets the slots of
the cell (`Cell.set`). -/
unsafe def Prepared.resolveCell {k : Kernel} (c : Prepared k) (p : Prec) : BaseIO USize := do
  let t := theTarget ()
  let txt := text c.kern p t
  -- a kernel that calls a primitive of a user (not of the library) has no C: the interpreter runs it
  let b ← if (txt.splitOn "numlean_not_a_library_primitive").length > 1 then pure 0 else do
    let r ← (resolve c.name p t txt).toBaseIO
    pure (match r with
      | .ok b => b
      | .error _ => 0)
  if b != 0 then
    let t ← testOf b
    if t != 0 then c.cell.set (precSlot p + 2) t
    c.cell.set (precSlot p) b
  else
    c.cell.set (precSlot p + 4) noBody
    note s!"NumLean JIT: no compiled code for `{c.name}` at {precName p}: its launches run without the JIT"
  return b

/-- **The body of the precision `p` of a prepared kernel**: one load once resolved (`Prepared.resolveCell` at the
first call). `0` when there is none: two loads once the resolution found none (`noBody`). -/
@[inline] unsafe def Prepared.body {k : Kernel} (c : Prepared k) (p : Prec) : USize :=
  let b := c.cell.peek (precSlot p)
  if b != 0 then b else
  if c.cell.peek (precSlot p + 4) == noBody then 0 else unsafeBaseIO (c.resolveCell p)

/-- The run-time body of `Host.Jit.withBody`: `fast ()` when the cell of `c` has a body at `p` (resolved here at the
first call), `slow ()` otherwise. -/
@[inline] unsafe def withBodyImpl {α : Type u} {k : Kernel} (c : Prepared k) (p : Prec) (fast slow : Unit → α)
    (_h : fast () = slow ()) : α :=
  if c.body p != 0 then fast () else slow ()

/-- **A launch that needs the body of a call site**: logically `fast ()`, which is `slow ()` (`_h`); at run time
`fast ()` when the cell of `c` has a body at the precision `p` (resolved at the first call: the JIT compiles or
loads it), `slow ()` otherwise (`NUMLEAN_JIT=off`, no compiler, a failed compilation). The typed launches of
`@[kernel_extern (jit := …)]` are `withBody` of the launch on the operands (whose C runs the body of the cell,
`Host.Jit.trampText`) and of the launch that runs the semantics. Sound because the two values are equal: the
implementation returns one of them. -/
@[implemented_by withBodyImpl]
def withBody {α : Type u} {k : Kernel} (_c : Prepared k) (_p : Prec) (fast slow : Unit → α)
    (_h : fast () = slow ()) : α :=
  fast ()

/-- The work of `kernelServedImpl`: whether the prepared kernel of the object `k` has a body at the precision `p`.
Not inlined, and without instance arguments (not specialized). -/
@[noinline] unsafe def kernelServedCore (p : Prec) (k : Kernel) : Bool :=
  (Prepared.ofKernelMemo k).body p != 0

/-- The run-time body of `Host.Jit.kernelServed`: whether the prepared kernel of the object `k`
(`Prepared.ofKernelMemo`, the one its launches use) has a body at the precision of `hs` (resolved here at the first
call: the JIT compiles or loads it). The work is in `kernelServedCore`, which has no instance argument, so the
compiler does not specialize it into a caller: a caller keeps no closure of the resolution on its path. -/
@[inline] unsafe def kernelServedImpl {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
    (hs : HostScalar R Rs) (k : Kernel) : Bool :=
  kernelServedCore (match hs.prec with | .f32 => .f32 | .f64 => .f64) k

/-- **Whether the JIT has compiled code for the kernel object `k` at the host scalar `hs`**: no logical value (an
`opaque` `Bool`); its compiled code is `kernelServedImpl`. For a caller that has two launches of equal values and
takes the one of the JIT only when the JIT can serve it (`Host.Jit.mapBImpl`: else the loop of `f`), as `withBody`,
but without a closure on the caller's path. **Trusted:** nothing about the values of a program, which a caller
makes independent of the answer (both of its branches are proved equal); only that `kernelServedImpl` is a total
function of its arguments into `Bool`. The answer may change between calls (a memo entry of the runtime that is
evicted gives a new prepared kernel, resolved again; a compiler that fails once and then succeeds), which changes
no value, since both branches of a caller are proved equal. -/
@[implemented_by kernelServedImpl]
opaque kernelServed {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] (hs : HostScalar R Rs)
  (k : Kernel) : Bool

/-- The cell of a prepared kernel, as the typed launch passes it to its C (`Host.Jit.trampText`, borrowed). -/
@[inline] def Prepared.cellOf {k : Kernel} (c : Prepared k) : Cell := c.cell

/-! ### The launch -/

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The bits of a scalar** of a host scalar, zero-extended to 64 bits: what a `real` parameter of a kernel reads
from its slot of the context array. Reads the value of `R` as the float of the precision of the certificate
(`unsafeCast`), which is what the certificate says it is. -/
@[inline] unsafe def hostBits (hs : HostScalar R Rs) (x : R) : UInt64 :=
  match hs.prec with
  | .f64 => (unsafeCast x : Float).toBits
  | .f32 => (unsafeCast x : Float32).toBits.toUInt64

/-- Eight bytes of `x`, little-endian, after `b`. Its compiled code is `numlean_jit_push64` (`c/numlean_jit.c`: the
eight bytes written at once, in place when `b` is not shared; a little-endian host). -/
@[extern "numlean_jit_push64"]
def push64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (x >>> (8 * i).toUInt64).toUInt8) b

/-- `n` as a 64-bit word, `2 ^ 64 - 1` (the unknown of the C test, `HK_SAT`) from `2 ^ 64 - 1` on. -/
@[inline] def sat64 (n : Nat) : UInt64 := if n < 18446744073709551615 then n.toUInt64 else 18446744073709551615

/-- **The values of the slots** of a launch after `vals`, eight bytes each, from the plan of the slots (its kinds are
`kindsOf plan`); `bits` the bits of a scalar (`hostBits`). -/
def fillSlots (bits : R → UInt64) (k : Kernel) (plan : Array (UInt8 × UInt64 × Option Arg))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (vals : ByteArray) : ByteArray :=
  plan.foldl (fun vals (kd, idx, arg) =>
    push64 vals <| if kd != slotValue then idx else match arg with
      | some (.size i) => (Host.bufSize k.sig.bufs ins i).toUInt64
      | some (.dim i a) => (Host.bufDim k.sig.bufs ins i a).toUInt64
      | some .groups => (axesSize gdims).toUInt64
      | some (.gdim a) => (gdims.getD a 1).toUInt64
      | some (.real i c) => bits (Host.paramReal k.sig.params params i c)
      | some (.int i c) => (Host.paramInt k.sig.params params i c).toUInt64
      | some (.u32 i) => (Host.paramU32 k.sig.params params i).toUInt64
      | some (.u64 i) => Host.paramU64 k.sig.params params i
      | some (.bool i) => (Host.paramBool k.sig.params params i).toUInt64
      | _ => 0) vals

/-- **The inputs of the C test after `vals`**: the leaves `lv` (`Host.atom`, saturated: `sat64`) and the flags of
the conditions `fc` (`Host.condOK`: `1` or `0`), the words that `Host.Jit.testInputs` lists. -/
def fillLeaves (lv : Array Bound.Atom) (fc : Array InBounds.Cond) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o : Nat) (vals : ByteArray) : ByteArray :=
  let ng := axesSize gdims
  let vals := lv.foldl (fun b a => push64 b (sat64 (atom k params ins gdims ng o 0 a))) vals
  fc.foldl (fun b c => push64 b (if condOK (fun _ => 0) k.sig.params params k.sig.bufs ins c then 1 else 0)) vals

/-- **The storages of the input buffers** of a launch, as byte arrays (their representation at run time), with an
empty one for the input `inp` (the storage of the output: an update in place, which the launch must not hold
twice). -/
unsafe def inputs (k : Kernel) (ins : Ins R k.sig.bufs) (inp : Nat) : Array ByteArray :=
  let rec go (tys : List Ty) (i : Nat) (acc : Array ByteArray) : Array ByteArray :=
    match tys with
    | [] => acc
    | ty :: tys => go tys (i + 1) <| acc.push (match ty with
      | .int => unsafeCast (Host.bufI32 k.sig.bufs ins i)
      | .uint false => unsafeCast (Host.bufU32 k.sig.bufs ins i)
      | .uint true => unsafeCast (Host.bufU64 k.sig.bufs ins i)
      | _ => unsafeCast (Host.bufReal (unsafeCast ByteArray.empty : Rs) k.sig.bufs ins i (i == inp)))
  go k.sig.bufs 0 (Array.emptyWithCapacity k.sig.bufs.length)

/-- **The trusted call of a kernel compiled at run time**, the meaning of the launch of `Prepared.launch` once its
test passed: logically the reference semantics, the output number `o` of the launch from `init`
(`Kernel.evalTensorAt`). It has no code of its own: `Prepared.launch` is implemented by `Prepared.launchImpl`, which
calls the body of `c` at the precision of `hs` on the arguments of the launch bound into the context array.

**The assumption** (trusted), for a verdict `v` that is not `Verdict.semantics`: the conditions (1) to (7) of
`Host.Compiled.trustedCall` (`Host/Compiled.lean`), read for the text `Host.Jit.text k p t` (`p` the precision of
`hs`, `t` the target of the CPU, `Host.Jit.cpuTarget`) in the place of the precompiled texts. That text is
`Host.bodyText k p .i64` of the same kernel, run over the groups `0, …, ng - 1` (on the calling thread, or on the
pool when `team` is more than `1`, as the driver of a parallel kernel does), so it is the statement already trusted
for the precompiled kernels, about the same code of a group. What this declaration adds:

1. **The body is the text of the kernel.** The body that the cell of `c` holds (the cell `Cell.new c.name k`,
   `Prepared.cell_eq`, which only `Prepared.resolveCell` sets) was compiled from `Host.Jit.text k p t`: the
   resolution computes that text from the kernel itself; the table of the process keeps the text of each body and
   returns a body only for the same text (`Host.Jit.find`, compared byte for byte); and a body is taken only from a
   library whose own copy of its text (`numlean_jit_text`, compiled into it with the text, `Host.Jit.textSymbol`)
   is the text of the kernel, compared on the library that is open (`Host.Jit.loadChecked`), whether it was just
   compiled (opened at a path of its own, then renamed into the cache) or found in the cache (a file replaced after
   the open, or a library that `dlopen` gives back for a path the process loaded before, is compared as it is).
   So two texts with one key (a collision of the hash) each get the body of their own text
   (`Tests/Kernel/Host/JitCore.lean`, `caseCollision`). What is believed: a library of the private cache whose
   `numlean_jit_text` is a text was compiled from that text (the cache is the user's, written only by the
   compiler of clause (3)); the memo of `Prepared.ofKernelMemo` returns a prepared kernel of an equal kernel.
2. **The storage of `R` is what the text reads**: the certificate `hs` (`HostScalar`, `Storage/HostScalar.lean`),
   which safe Lean cannot make.
3. **The C compiler** found at run time (`Host.Jit.findCompiler`) compiles the text as the compiler of the package
   compiles the precompiled texts (IEEE arithmetic, no contraction: the guards of the text refuse the flags that
   change it, `Dialect.hostGuards`), with the flags `Host.Jit.flags`, at any target (`Host.Jit.text`).
4. **The functions of the process** the text calls through its table (`c/numlean_jit.c`) are the panic of the Lean
   runtime and the functions of the C library that the precompiled kernels call.

Only `_hp` is in the type (clause (6)); the others are the caller's, as for `trustedCall`: `Prepared.launch` gives
(1) to (3) and (6) from the verdict of the test, (4) from its hypothesis `_hinp`, (7) from `_hteam`. -/
def Prepared.trustedRun (_hs : HostScalar R Rs) {k : Kernel} (_c : Prepared k) (_v : Verdict) (o _inp : Nat)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (_team : Nat) (_hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Tensor R (Fin m) :=
  k.evalTensorAt params ins gdims o init

/-- **The test of a launch of a prepared kernel**: `Plan.test` of its plan (as 64-bit verdicts). `Prepared.launch`
runs it as C (`Prepared.launchImpl`): the arithmetic of the test (the bound, the conditions that are polynomials)
by the C test printed with the text of the kernel (`Host.Jit.testText`, `Host/Jit/Test.lean`), the rest as
`Plan.test`; `Plan.test` itself, interpreted, for a body without a C test (a library without `numlean_jit_test`).

**The assumption** (trusted): for a body loaded with its text, the C test `numlean_jit_test` of the text of `k`
returns `0`, `1`, `2` where `Plan.test` of `Plan.of k`, after `Verdict.to64`, is `semantics`, `i64`, `i64In`, or
a verdict that is safer (`semantics` for `i64` or `i64In`, `i64` for `i64In`), on the leaves that `testInputs`
reads with the functions of `Plan.test` (`Host.atom`, `Host.condOK`). The C computes in 128-bit integers that
saturate; a saturated bound gives `0`, a saturated comparison of a condition is false. The proofs that a launch
uses from the verdict (`Host.Lemmas.test_sound`, `Lemmas.callsPre_of_test`) are about this logical definition. -/
def Prepared.test {k : Kernel} (c : Prepared k) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool) : Verdict :=
  (c.plan.get.test k params ins gdims o m proved).to64

/-- The launch obligation of a launch that passed the test (`Host.Lemmas.test_sound`). -/
theorem Lemmas.callsPre_of_test {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o m : Nat) (proved : Bool)
    (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims)
    (h : ¬(c.plan.get.test k params ins gdims o m proved).to64 = .semantics) :
    k.CallsPre params (Ins.views k.sig.bufs ins) gdims := by
  cases proved
  · rw [c.plan_eq] at h
    obtain ⟨w, hw⟩ : ∃ w, ((Plan.of k).test k params ins gdims o m false).width? = some w := by
      revert h
      generalize (Plan.of k).test k params ins gdims o m false = v
      cases v <;> simp [Verdict.to64, Verdict.width?]
    exact (Host.Lemmas.test_sound k params ins gdims o m false w hw).1 rfl
  · exact hp rfl

/-- The semantics of a launch, with the message of `Host.semantics` (the slow path of `Prepared.launchImpl`). -/
@[noinline] def Prepared.slowLaunch (k : Kernel) (name : String) (why : Unit → String)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (o : Nat) {m : Nat}
    (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  Host.semantics (fun _ => s!"the kernel `{name}` (output {o}, host JIT)") why
    (fun _ => k.evalTensorAt params ins gdims o init)

/-- The slow path of `Prepared.launchCore`: `Prepared.slowLaunch` (the semantics, with the reason `why`) on the
storage `data` of the output, read as a tensor of `msz` scalars. Trusted as `launchCore`: `data` is the storage of
a tensor of scalars, so it holds `msz` of them. -/
@[noinline] unsafe def Prepared.slowCore {k : Kernel} (c : Prepared k) (why : Unit → String)
    (params : Env R c.kern.sig.params) (ins : Ins R c.kern.sig.bufs) (gdims : List Nat) (o msz : Nat) (data : Rs) :
    Rs :=
  let init : Tensor R (Fin msz) := unsafeCast data
  unsafeCast (Prepared.slowLaunch c.kern c.name why params ins gdims o init)

/-- The body of `Prepared.launchImpl` on the storage of the output, the signature read from `c.kern` only. `slow why`:
the launch without the compiled code (the storage of its result), `why` the reason. -/
@[noinline, nospecialize] unsafe def Prepared.launchCore (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k)
    (params : Env R c.kern.sig.params) (ins : Ins R c.kern.sig.bufs) (gdims : List Nat) (o inp : Nat) (data : Rs)
    (proved : Bool) (team : Nat) (slow : (Unit → String) → Rs) : Rs :=
  let kk := c.kern
  let msz : Nat := ArrayType.size (K := R) data
  let p := c.plan.get
  let why := fun _ => p.whySemantics kk params ins gdims o msz proved
  if p.pre && !proved then slow why else
  let pr := precOf hs.prec
  let b := c.body pr
  if b == 0 then
    slow (fun _ => "it has no compiled code: NUMLEAN_JIT=off, no C compiler, or its compilation failed")
  else
  let t := c.cell.peek (precSlot pr + 2)
  let plan := c.slotPlan.get
  if t == 0 then
    -- a body without a C test (a library without `numlean_jit_test`): the test of the plan
    let v := (p.test kk params ins gdims o msz proved).to64
    if v == .semantics then slow why else
    let vals := fillSlots (hostBits hs) kk plan params ins gdims (ByteArray.emptyWithCapacity 256)
    unsafeCast <| callBody b (unsafeCast data) msz.toUSize o.toUSize inp.toUSize v.flag (inputs kk ins inp) vals
      c.kinds.get (axesSize gdims).toUSize team.toUSize
  else if !(gridOK p.grid gdims && storesOK kk.sig.bufs ins) then slow why else
  let (lv, fc) := c.testLeaves.get
  let vals := fillSlots (hostBits hs) kk plan params ins gdims (ByteArray.emptyWithCapacity 256)
  let vals := fillLeaves lv fc kk params ins gdims o vals
  match runTestAt t vals plan.size.toUSize (lv.size + fc.size).toUSize (sat64 msz) (sat64 o) with
  | 0 => slow why
  | r =>
    let flag := if r == 2 then Verdict.i64In.flag else Verdict.i64.flag
    unsafeCast <| callBody b (unsafeCast data) msz.toUSize o.toUSize inp.toUSize flag (inputs kk ins inp) vals
      c.kinds.get (axesSize gdims).toUSize team.toUSize

/-- The run-time body of `Host.Jit.Prepared.launch`: `launchCore` on the storage of `init`, which never reads `k`
(the kernel, its plans and the kinds of its slots are those kept in `c`) nor `m` (the size of the storage of
`init`: a tensor of scalars holds `m` of them), so that no caller computes them. After the gate of the plan
(`Plan.pre`, the grid, the stores) it writes the slots of the launch (`fillSlots`) and after them the inputs of
the C test (`fillLeaves`) into one buffer, runs the C test on the words after the slots (`runTestAt`), and calls
the body on the slots (`callBody`, which reads as many slots as there are kinds) with the flag of the verdict;
the semantics when the verdict is `0`. A body without a C test: `Plan.test`, then the call. -/
@[inline] unsafe def Prepared.launchImpl (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat}
    (init : Tensor R (Fin m))
    (_hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat)
    (_hteam : 1 < team → k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  -- `launchCore` at the kernel `c.kern` (a field), not `k`: a caller that computes `k` again at each launch (as
  -- `(updN .axpy r).toKernel`) would otherwise evaluate it to pass it
  let c' : Prepared c.kern := unsafeCast c
  let msz : Nat := ArrayType.size (K := R) init.data
  unsafeCast (c'.launchCore hs (unsafeCast params) (unsafeCast ins) gdims o inp init.data proved team
    fun why => c'.slowCore why (unsafeCast params) (unsafeCast ins) gdims o msz init.data)

/-- **The launch of a prepared kernel** at the host scalar `hs`, to the output number `o`, from its contents `init`
(`inp`: the number of the input whose storage `init` is, or a number that is no input): the semantics when the
test of the launch says so, else the compiled code (`trustedRun`). Logically `Kernel.evalTensorAt` either way. The
hypotheses are those of `Host.Compiled.launch`.

Its compiled code is `launchImpl` (trusted): the composition of `Prepared.test` and of the call of `trustedRun` in
one pass, which writes the slots and the inputs of the C test into one buffer. **What it adds to the assumptions of
`Prepared.test` and `trustedRun`:** that `launchImpl` is that composition: the words that the C test reads after
the slots are those of `fillLeaves`, the words that the body reads are the first `kindsOf (slotPlan k)` slots of
`fillSlots`, the flag is that of the verdict, and the kernel, the plans and the kinds kept in `c` are those of `k`
(the fields `kern_eq`, `plan_eq`, `slotPlan_eq`, `testLeaves_eq`, `kinds_eq`). -/
@[implemented_by Prepared.launchImpl]
def Prepared.launch (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (_hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat)
    (_hteam : 1 < team → k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  let v := c.test params ins gdims o m proved
  if h : v = .semantics then
    Host.semantics (fun _ => s!"the kernel `{c.name}` (output {o}, host JIT)")
      (fun _ => c.plan.get.whySemantics k params ins gdims o m proved)
      (fun _ => k.evalTensorAt params ins gdims o init)
  else Prepared.trustedRun hs c v o inp params ins gdims init team
    (Lemmas.callsPre_of_test c params ins gdims o m proved hp h)

/-- **The launch of a prepared kernel is the reference semantics** (`Kernel.evalTensorAt`). -/
theorem Lemmas.launch_eq (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat)
    (hteam : 1 < team → k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    c.launch hs params ins gdims o inp init hinp proved hp team hteam = k.evalTensorAt params ins gdims o init := by
  unfold Prepared.launch
  dsimp only
  split
  · simp only [Host.semantics, runSemantics]
  · rfl

/-- The run-time body of `Host.Jit.Prepared.launchOr`: `launchCore` with `slow ()` as the launch without the
compiled code. -/
@[inline] unsafe def Prepared.launchOrImpl (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat}
    (init : Tensor R (Fin m))
    (_hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat)
    (_hteam : 1 < team → k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (slow : Unit → Tensor R (Fin m)) (_hslow : slow () = k.evalTensorAt params ins gdims o init) :
    Tensor R (Fin m) :=
  let c' : Prepared c.kern := unsafeCast c
  unsafeCast (c'.launchCore hs (unsafeCast params) (unsafeCast ins) gdims o inp init.data proved team
    fun _ => (slow ()).data)

/-- **The launch of a prepared kernel with a launch of its own for when there is no compiled code**: `slow ()`
(`_hslow`: it is the reference), which runs when the test of the launch says `semantics` or the cell has no body
at the precision of `hs` (`NUMLEAN_JIT=off`, no compiler, a failed compilation), in the place of the message and
stop of `Host.semantics` that `Prepared.launch` runs. The launch of a backend whose launch without compiled code is
something else (the interpreter of `instKernelOpsDefault`, which runs a small launch silently). Logically
`slow ()`. Its compiled code is `launchOrImpl`, which is `launchImpl` with `slow` in the place of the semantics:
what is assumed is what `Prepared.launch` assumes. -/
@[implemented_by Prepared.launchOrImpl]
def Prepared.launchOr (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (_hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (_team : Nat)
    (_hteam : 1 < _team → k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (slow : Unit → Tensor R (Fin m)) (_hslow : slow () = k.evalTensorAt params ins gdims o init) :
    Tensor R (Fin m) :=
  slow ()

/-- **The launch of a prepared kernel with a launch of its own is the reference.** -/
theorem Lemmas.launchOr_eq (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hinp : inp ≠ k.sig.bufs.length → ∃ j : Var k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      k.InPlace params (Ins.views k.sig.bufs ins) gdims inp m)
    (proved : Bool) (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) (team : Nat)
    (hteam : 1 < team → k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (slow : Unit → Tensor R (Fin m)) (hslow : slow () = k.evalTensorAt params ins gdims o init) :
    c.launchOr hs params ins gdims o inp init hinp proved hp team hteam slow hslow =
      k.evalTensorAt params ins gdims o init :=
  hslow

/-- **The output number `o` of a launch of a prepared kernel**, into an output of its own (`Kernel.evalTensorAt`). -/
@[inline] def Prepared.runAt (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  c.launch hs params ins gdims o c.kern.sig.bufs.length init (fun h => absurd (by rw [c.kern_eq]) h) false nofun 1
    (absurd · (Nat.lt_irrefl 1))

/-- The tensor of the input `j`, read along the signature of `k'` (a kernel equal to `k`). -/
@[inline] def inputTensorAlong {k : Kernel} (k' : Kernel) (h : k' = k) (ins : Ins R k.sig.bufs)
    (j : Var k.sig.bufs .real) : Tensor R (Fin (ins.get j).size) :=
  let ins' : Ins R k'.sig.bufs := cast (by rw [h]) ins
  let j' : Var k'.sig.bufs .real := cast (by rw [h]) j
  cast (by subst h; rfl) (ins'.get j').tensor

/-- **The tensor of the input `j` of a launch**, `(ins.get j).tensor`, read along the signature of the kernel kept in
`c` (`Prepared.kern`): the caller of a launch need not compute `k`. -/
@[inline] def Prepared.inputTensor {k : Kernel} (c : Prepared k) (ins : Ins R k.sig.bufs)
    (j : Var k.sig.bufs .real) : Tensor R (Fin (ins.get j).size) :=
  inputTensorAlong c.kern c.kern_eq ins j

/-- **The update in place of a prepared kernel** on its input buffer `j` (`Kernel.runInPlace`). -/
@[inline] def Prepared.runInPlace (hs : HostScalar R Rs) {k : Kernel} (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs' : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) (team : Nat := 1) :
    Tensor R (Fin (ins.get j).size) :=
  c.launch hs params ins gdims 0 j.idx (c.inputTensor ins j) (fun _ => ⟨j, rfl, by
    show HEq (ins.get j).tensor (inputTensorAlong c.kern c.kern_eq ins j)
    rcases c with ⟨_, _, _, _, _, _, kern, kern_eq, _⟩
    subst kern_eq
    exact .rfl, hs'⟩) false nofun team fun _ => h

/-- **The launch of a typed call site into the JIT that does not run compiled code**: the interpreter as a backend
(`runSemanticsLarge`): silent up to `semanticsSmall` work items, as the default `KernelOps` is (a generic
`Tensor.ofFnK` at a host float without the JIT runs as it does on `main`), the stop of `runSemantics` above, with
the reason of a JIT site (the JIT has no code: `NUMLEAN_JIT=off`, no C compiler, a failed compilation; or the test
of the launch refused it). Not the stop of `Compiled.slowAt`, whose reason is the plan of the precompiled members,
of which a JIT site has none. A function of its own, not inlined (no closure on the path of the launch). -/
@[noinline, nospecialize] def slowLarge (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  runSemanticsLarge (axesSize gdims * c.k.groupSize) (fun _ => s!"the kernel `{c.name}` (output {o}, host JIT)")
    (fun _ => s!"the JIT has no compiled code for it (NUMLEAN_JIT=off, no C compiler, or a failed compilation), " ++
      s!"or the test of the launch refused the compiled code (integers not bounded below 2^63, or a primitive with a " ++
      s!"precondition), and the launch has {axesSize gdims * c.k.groupSize} work items, more than {semanticsSmall} " ++
      "(`semanticsSmall`), which the interpreter runs silently")
    fun _ => c.k.evalTensorAt params ins gdims o init

/-- `slowLarge` is the launch of `Compiled.slowAt` (both are the reference): the hypothesis of
`Compiled.runOnOperands` for the typed call sites into the JIT. -/
theorem Lemmas.slowLarge_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    slowLarge c params ins gdims o init = c.slowAt params ins gdims o init := by
  unfold slowLarge Compiled.slowAt
  simp only [runSemanticsLarge, Host.semantics, runSemantics, ite_self]

/-- **The launch on the operands is its launch that runs the semantics** (both are the reference): the hypothesis of
`Host.Jit.withBody` in the typed launches of `@[kernel_extern (jit := …)]`. -/
theorem Lemmas.runOnOperands_eq_slow (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m)) (t : Verdict)
    (ht : t = c.test params ins gdims o m) (run : Verdict → Rs → Rs)
    (hrun : ∀ v, run v = fun out => c.callOf v out m o inp v.flag params ins gdims 1)
    (slow : Unit → Tensor R (Fin m)) (hslow : slow () = c.slowAt params ins gdims o init) :
    c.runOnOperands params ins gdims o inp init t ht run hrun slow hslow = slow () := by
  rw [Compiled.Lemmas.runOnOperands_eq, hslow]
  unfold Compiled.slowAt
  simp only [Host.semantics, runSemantics]

end NumLean.KernelLang.Host.Jit
