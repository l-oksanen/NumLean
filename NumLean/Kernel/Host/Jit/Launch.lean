/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.System
public import NumLean.Storage.HostScalar
public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Extern.Args
public import NumLean.Kernel.Host.Team
public import NumLean.Kernel.Machine.OpCount
public import NumLean.Kernel.Run.Memo

/-!
# The launch of a kernel through its entry

**A prepared kernel** `Host.Jit.Prepared k`: the kernel, what a launch must know of it (`Facts`, computed at the
first launch), a name for the messages, and a cell (`Host.Jit.Cell`): the entry of each precision (`Host/Jit/Entry.lean`),
found at the first launch of that precision by the text of the kernel and read with one load afterwards. Every field
is computed from the kernel or proved to be: the cell is `Cell.new name k` (`Prepared.cell_eq`), so a prepared
kernel of `k` cannot hold the cell of another kernel. `Prepared.ofKernelMemo k` is the prepared kernel of the kernel
object `k`, made once per object (by the memo of the runtime, `memoForImpl`).

**Where an entry comes from** (`Prepared.resolveCell`): the table of the process under the text for each target that the
CPU runs (`cpuTargets`), the best first (a kernel that a module registered, `Host/Jit/Register.lean`: found before the
disk and the compiler, also with `NUMLEAN_JIT=off`), then the JIT (`Host.Jit.resolve`).

**The scalar.** A launch takes the certificate of its host scalar, `hs : HostScalar R Rs` (`Storage/HostScalar.lean`):
its precision chooses the text, and the entry reads the storages `Rs` and the values `R` as the certificate says. Safe
Lean has no value of it but NumLean's at `Float32` and `Float64`.

**The launch**: `launchWith` (outputs as declared) and `launchNewWith` (fresh outputs), the launches of `KernelOps` at
an optional host scalar. Logically both are the interpreter (`dfltLaunch`, `dfltLaunchNew`). They are the only safe
functions here that run compiled code, and they ask for every proof that the code relies on: the independence of the
stores (a team runs the groups in any order), the updates in place, the coverage of outputs without contents, and the
preconditions of the primitives. What is trusted is said at `launchWith`.

**The typed launches** of `@[kernel_extern (jit := …)]` (`Host/Extern/Attr.lean`) bind the operands of a call site
themselves (`Host.Jit.trampText`) and take only the body from the cell; `withBody` runs them when there is one.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open NumLean.Tensor

/-! ### Cells -/

/-- The type of the cells. -/
opaque CellPointed : NonemptyType

/-- **A cell**: the code of a kernel by precision, `0` until resolved (an external object of `c/numlean_jit.c`):
slots `0`, `1` the entries of `f32`, `f64`; `2`, `3` their bodies; `4`, `5` the mark `noBody` of a precision whose
resolution found no code; `6` to `9` what a launch reads of the facts of the kernel (`Prepared.flags`). A prepared
kernel holds the cell `Cell.new name k` of its kernel (`Prepared.cell_eq`). -/
def Cell : Type := CellPointed.type

instance : Nonempty Cell := CellPointed.property

/-- A new cell for the kernel `k`, named `tag` (for the messages). The kernel is an argument so that the cell is a
function of it: the compiler makes a closed term of `Cell.new tag k` into one constant, which two cells of different
kernels with the same name (two kernels made at run time) would share otherwise; two equal kernels may share a
cell, which holds the code of their (one) text. -/
@[extern "numlean_jit_cell_new"] opaque Cell.new (tag : @& String) (k : @& Kernel) : Cell

/-- The slot `i`, `0` when not resolved: one load. -/
@[extern "numlean_jit_cell_peek"] unsafe opaque Cell.peek (c : @& Cell) (i : USize) : USize

/-- Set the slot `i` of a cell. `unsafe`: code that is not the code of the text of the kernel of the cell would be
run by its launches; only `Prepared.resolveCell` sets a slot. -/
@[extern "numlean_jit_cell_set"] unsafe opaque Cell.set (c : @& Cell) (i code : USize) : BaseIO Unit

/-! ### Prepared kernels -/

/-- **What a launch must know of a kernel**, besides its code. -/
structure Facts where
  /-- The kernel calls a primitive with a precondition (`Kernel.hasPre`). -/
  pre : Bool
  /-- The words of the context of a launch (`Host.Jit.ctxWords`). -/
  words : USize
  /-- The components of the parameters that are small arrays (`Host.Jit.smallSlots`). -/
  small : List (Bool × Nat × Nat)
  /-- The operations of a group (`Kernel.opCount`). -/
  ops : Nat

/-- The facts of a kernel. -/
def Facts.of (k : Kernel) : Facts where
  pre := k.hasPre
  words := (ctxWords k).toUSize
  small := smallSlots k
  ops := k.opCount

/-- **A kernel prepared for the JIT** (see the module documentation). -/
structure Prepared (k : Kernel) where
  /-- The kernel itself, kept: the code of a launch reads it from here, never from `k` (the caller of a launch may
  compute `k` again at each launch, as `(updN .axpy r).toKernel` from `r`). -/
  kern : Kernel
  /-- It is the kernel. -/
  kern_eq : kern = k
  /-- The facts of the kernel, computed at the first launch and kept. -/
  facts : Thunk Facts
  /-- They are those of the kernel. -/
  facts_eq : facts.get = Facts.of k
  /-- The name of the kernel, for the messages; `""` for a kernel object that a launch was given (`describe`). -/
  name : String
  /-- The code by precision. -/
  cell : Cell
  /-- **It is the cell of the kernel**: the only cell a prepared kernel of `k` can hold is `Cell.new name k` (`Cell.new`
  is opaque, so no other cell is provably equal to it), and its code is resolved from the text of `kern`, which
  is `k`. -/
  cell_eq : cell = Cell.new name k

/-- **The kernel prepared at run time**: nothing is computed before its first launch. -/
@[inline] def Prepared.ofKernel (k : Kernel) (name : String) : Prepared k where
  kern := k
  kern_eq := rfl
  facts := Thunk.mk fun _ => Facts.of k
  facts_eq := rfl
  name := name
  cell := Cell.new name k
  cell_eq := rfl

/-- The run-time body of `Host.Jit.Prepared.ofKernelMemo`: `Prepared.ofKernel` kept in the memo of the runtime under
the object `k` and the tag `0` (no other caller of `memoForImpl` has it). The maker captures nothing, so a launch allocates no
closure. -/
@[inline] unsafe def Prepared.ofKernelMemoImpl (k : Kernel) : Prepared k :=
  memoForImpl k 0 fun k' => unsafeCast (Prepared.ofKernel k' "")

/-- **The prepared kernel of the kernel object `k`**: logically `Prepared.ofKernel k`; at run time made once per
object (`ofKernelMemoImpl`): the facts and the cell are made at the first launch of the object, or of an object
of the same structure, and kept. Trusted: an object of the same structure as `k` is a kernel equal to `k` (the memo
compares the object graphs), so the value kept is `Prepared.ofKernel` of an equal kernel. -/
@[implemented_by Prepared.ofKernelMemoImpl]
def Prepared.ofKernelMemo (k : Kernel) : Prepared k :=
  Prepared.ofKernel k ""

/-- The precision of the text of a host scalar. -/
def precOf : HostPrec → Prec
  | .f32 => .f32
  | .f64 => .f64

/-- The word kept in the slot of the mark of a precision of a cell (`precSlot p + 4`) whose resolution found no code:
the cell is not resolved again (a failing compiler is not run at every launch). A slot of its own, apart from the code:
a resolution that fails beside one that succeeds (two threads) leaves the code, and the mark is read only where the
entry is `0`. -/
def noBody : USize := 1

/-- The address of the body of an entry (phase `2` of `Host.Jit.entryPiece`). `unsafe`: it calls the address. -/
@[extern "numlean_jit_body_of"] unsafe opaque bodyOf (entry : USize) : USize

/-- The name of the kernel `k` in the program: `name`, or the one of `Kernel.memo`; `""` when nothing names it. `unsafe` as
`Kernel.memoNameOf`. -/
@[inline] unsafe def givenName (k : Kernel) (name : String) : String := if name.isEmpty then k.memoNameOf else name

/-- **The entry that the table of the process holds for a kernel** under its text for the first of the targets `ts` that has
one, `0` when none has; `body`, `entry` the pieces of the text with their holes bound. -/
def findAt (body entry : String) : (ts : List String) → BaseIO USize
  | [] => return 0
  | t :: ts => do
    let txt := textOfBound body entry t
    let e ← find (tableKey (hashText txt) t) txt
    if e != 0 then return e else findAt body entry ts

/-- **The entry of the kernel `k` at the precision `p`**, `ts` the targets of the CPU, the widest first (`cpuTargets`): the
one in the table of the process for the widest target that has one, so that code which a module registered for any of them is
used before the compiler is asked; else that of the JIT for the first target (compiled, or loaded from the disk). `0` when
there is none: `NUMLEAN_JIT=off`, no compiler, a failed compilation, a kernel that calls a primitive of a user. -/
unsafe def findEntry (k : Kernel) (name : String) (p : Prec) (ts : List String) : BaseIO USize := do
  -- the pieces are the same for all targets
  let body := bindHoles (bodyText k p .i64)
  let entry := bindHoles (entryPiece k (Plan.of k) p bodyName)
  let e ← findAt body entry ts
  if e != 0 then return e
  -- a primitive of a user (not of the library) has no C: the interpreter runs the kernel
  if (body.splitOn "numlean_not_a_library_primitive").length > 1 then return 0
  let t := ts.headD ""
  match ← (resolve name p t (textOfBound body entry t)).toBaseIO with
  | .ok e => return e
  | .error _ => return 0

/-- **Resolve the code of the precision `p` of a prepared kernel** and keep it in its cell: the entry (`findEntry` of
the kernel) and its body. That there is none is kept too (`noBody` in the slot of the mark), and reported once under
`NUMLEAN_JIT=warn`. `unsafe`: it sets the slots of the cell (`Cell.set`). -/
@[noinline] unsafe def Prepared.resolveCell {k : Kernel} (c : Prepared k) (p : Prec) : BaseIO USize := do
  let given := givenName c.kern c.name
  let name := if given.isEmpty then "(a kernel without a name)" else given
  let e ← findEntry c.kern name p (← cpuTargets)
  if e != 0 then
    -- the entry last: who sees it sees the body
    c.cell.set (precSlot p + 2) (bodyOf e)
    c.cell.set (precSlot p) e
  else
    c.cell.set (precSlot p + 4) noBody
    note s!"NumLean JIT: no compiled code for `{name}` at {precName p}: its launches run without the JIT"
  return e

/-- **The entry of the precision `p` of a prepared kernel**: one load once resolved (`Prepared.resolveCell` at the
first call). `0` when there is none: two loads once the resolution found none (`noBody`). -/
@[inline] unsafe def Prepared.entry {k : Kernel} (c : Prepared k) (p : Prec) : USize :=
  let e := c.cell.peek (precSlot p)
  if e != 0 then e else
  if c.cell.peek (precSlot p + 4) == noBody then 0 else unsafeBaseIO (c.resolveCell p)

/-- The run-time body of `Host.Jit.withBody`: `fast ()` when the cell of `c` has a body at `p` (resolved here at the
first call), `slow ()` otherwise. -/
@[inline] unsafe def withBodyImpl {α : Type u} {k : Kernel} (c : Prepared k) (p : Prec) (fast slow : Unit → α)
    (_h : fast () = slow ()) : α :=
  if c.entry p != 0 then fast () else slow ()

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
  (Prepared.ofKernelMemo k).entry p != 0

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

/-! ### The team -/

/-- The operations that `Kernel.opCount` counts for an entry of `y := a x + y`, in which the schedule of the element-wise
launches is measured: two loads, two operations, a store. -/
def axpyOps : Nat := 5

/-- **The team word of a launch** of `groups` groups of `ops` operations: that of an element-wise launch with as many
operations (`Host.elemTeam64`, `elemTeam32`: the tuning table, and the threads of this process, `NUMLEAN_THREADS`). The
launch has the proof that its groups are independent, so every team gives the same result; this decides the speed
only. A loop whose length is known at the launch only counts once in `ops`, so a kernel with long rows and few groups
runs on fewer threads than it could use. -/
def launchTeam (p : HostPrec) (ops groups : Nat) : Nat :=
  let work := groups * ops / axpyOps
  match p with
  | .f32 => elemTeam32 work
  | .f64 => elemTeam64 work

/-- The least number of groups for which `launchTeam` may be more than `1`: that with twice the work of a thread
(`Host.teamPer`); the greatest word when there is none. -/
def teamFloor (p : HostPrec) (ops : Nat) : USize :=
  let per := match p with
    | .f32 => (Tuning.current.f32.schedOf .axpy .fast).memory.floor
    | .f64 => (Tuning.current.f64.schedOf .axpy .fast).memory.floor
  let g := (2 * per * axpyOps + ops - 1) / ops
  if per == 0 || ops == 0 || USize.size ≤ g then (0 : USize) - 1 else g.toUSize

/-! ### The facts of a kernel, as words

A launch reads them from the cell. The prepared kernel is shared between the threads, so each object that a launch takes out
of it costs two atomic operations (about 10 ns); a word of the cell costs a load. -/

/-- The flags of a kernel (`Prepared.flags`): the kernel calls a primitive with a precondition. -/
def flagPre : USize := 1

/-- The flags of a kernel: a parameter is a small array. -/
def flagSmall : USize := 2

/-- The flags of a kernel: they are set. -/
def flagSet : USize := 4

/-- Put the facts of the kernel of `c` into its cell: the words of a context (slot `6`), `teamFloor` by precision (`8`, `9`)
and the flags (`7`, the last, so that who sees them sees the others). `unsafe` as `Cell.set`. -/
@[noinline] unsafe def Prepared.setFacts {k : Kernel} (c : Prepared k) : BaseIO USize := do
  let f := c.facts.get
  c.cell.set 6 f.words
  c.cell.set 8 (teamFloor .f32 f.ops)
  c.cell.set 9 (teamFloor .f64 f.ops)
  let fl := flagSet ||| (if f.pre then flagPre else 0) ||| (if f.small.isEmpty then 0 else flagSmall)
  c.cell.set 7 fl
  return fl

/-- **The flags of a prepared kernel**, from its cell; computed at the first call, with the other facts. -/
@[inline] unsafe def Prepared.flags {k : Kernel} (c : Prepared k) : USize :=
  let fl := c.cell.peek 7
  if fl != 0 then fl else unsafeBaseIO c.setFacts

/-- `launchTeam` of a prepared kernel, for a launch of `teamFloor` groups or more. -/
@[noinline] def Prepared.teamAbove {k : Kernel} (c : Prepared k) (p : HostPrec) (groups : USize) : USize :=
  (launchTeam p c.facts.get.ops groups.toNat).toUSize

/-- `launchTeam` of a prepared kernel: the calling thread alone, without any object, below `teamFloor` groups. -/
@[inline] unsafe def Prepared.team {k : Kernel} (c : Prepared k) (p : HostPrec) (groups : USize) : USize :=
  if groups < c.cell.peek (precSlot (precOf p) + 8) then 1 else c.teamAbove p groups

/-! ### The calls of an entry (`c/numlean_jit.c`) -/

/-- **The context of a launch**, `words` words: the entry `entry` reads the parameters, the inputs, the grid and the
sizes of the outputs, tests the launch, and writes the arguments of the body (phase `0` of `Host.Jit.entryPiece`).
`small`: the words of the small arrays among the parameters (`smallWords`). Only the context is written. -/
@[extern "numlean_jit_prepare"] unsafe opaque prepare {α β γ : Type} (entry words : USize) (params : @& α)
  (ins : @& β) (gdims : @& List Nat) (outs : @& γ) (small : @& ByteArray) : ByteArray

/-- A word of the head of a context: `0` the number of groups, `1` the verdict (`0`: the launch is not run by this
code). -/
@[extern "numlean_jit_ctx_word"] unsafe opaque ctxWord (ctx : @& ByteArray) (i : USize) : USize

/-- **The run of a launch** whose verdict is not `0`, on `team` threads: the outputs `outs`, whose storages hold their
initial contents, each the storage of the input `shared[j] - 1` or its own (`shared[j] = 0`). The result is `outs`; a
storage that someone else holds is copied first. -/
@[extern "numlean_jit_finish"] unsafe def finish {β γ : Type} (_ctx : @& ByteArray) (_ins : β) (outs : γ)
    (_shared : @& List Nat) (_team : USize) : γ := outs

/-- An array of `n` bytes without contents. -/
@[extern "numlean_jit_new_bytes"] unsafe opaque newBytes (n : USize) : ByteArray

/-- The context of a launch without code: the verdict `0`. -/
unsafe def noCtx : ByteArray := ByteArray.mk (Array.replicate (8 * Entry.ctxHead) 0)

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

/-- **The components of the small arrays among the parameters** (`slots`, `Host.Jit.smallSlots`), eight bytes each; `bits`
the bits of a scalar (`hostBits`). How a small array is stored is the choice of the scalar's `SmallTensor`, so Lean
reads it; the entry reads every other parameter itself. -/
def smallWords (bits : R → UInt64) (ps : List Ty) (slots : List (Bool × Nat × Nat)) (params : Env R ps) : ByteArray :=
  slots.foldl (fun b (real, i, c) =>
    push64 b (if real then bits (Host.paramReal ps params i c) else (Host.paramInt ps params i c).toUInt64))
    (ByteArray.emptyWithCapacity (8 * slots.length))

-- the interpreter, which the JIT falls back to
set_option linter.numlean.jitSites false in
/-- The launch of the interpreter (`instKernelOpsDefault`). -/
@[reducible] def dfltLaunch (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  KernelOps.launch (self := instKernelOpsDefault) k params ins gdims ds inits h hs

-- the interpreter, which the JIT falls back to
set_option linter.numlean.jitSites false in
/-- The launch into fresh outputs of the interpreter (`instKernelOpsDefault`). -/
@[reducible] def dfltLaunchNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  KernelOps.launchNew (self := instKernelOpsDefault) k params ins gdims ms covered h hc

/-- Why a launch at a host scalar does not run compiled code; `coded`: the kernel has an entry. -/
@[noinline, nospecialize] def whyRefused (k : Kernel) (coded : Bool) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims ms : List Nat) (proved : Bool) : String :=
  (if !coded then "it has no compiled code: no module of the program registered it, and NUMLEAN_JIT=off, no C " ++
      "compiler, or its compilation failed"
    else if ms.length == 1 then (Plan.of k).whySemantics k params ins gdims 0 (ms.headD 0) proved
    else "the test of the launch refused it: an integer that is not below 2^63, a grid with more axes than the " ++
      "kernel, integers that are not stored as the code reads them, or a primitive with a precondition and no proof") ++
  s!"; and the launch has {axesSize gdims * k.groupSize} work items, more than {semanticsSmall} (`semanticsSmall`), " ++
    "which the interpreter runs silently"

/-- **The kernel `k` in a message**: the name it has in the program (`name`, or the one of `Kernel.memo`), or else, for a
kernel object that nothing names, the end of its C, where the formula and the stores are. `unsafe`: it reads
`Kernel.memoNameOf`. -/
@[noinline, nospecialize] unsafe def describe (k : Kernel) (name : String) : String :=
  let given := givenName k name
  if !given.isEmpty then s!"`{given}`"
  else
    let words := ((k.toHostCRange .f64 .i64 []).split Char.isWhitespace).toStringList.filter (!·.isEmpty)
    let c := " ".intercalate words
    s!"with {k.sig.bufs.length} buffers, {k.sig.params.length} parameters and the C `" ++
      (if c.length > 400 then "… " else "") ++ s!"{c.takeEnd 400}`"

/-- **The launch that does not run compiled code**, from the contents `outs` of the outputs: the interpreter, which
stops the program above `semanticsSmall` work items (`runSemanticsLarge`), naming the kernel and the reason. -/
@[noinline, nospecialize] unsafe def Prepared.refused {k : Kernel} (c : Prepared k) (hs : HostScalar R Rs)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {ms : List Nat}
    (outs : Outs R ms) (proved : Bool) : Outs R ms :=
  let params : Env R c.kern.sig.params := unsafeCast params
  let ins : Ins R c.kern.sig.bufs := unsafeCast ins
  runSemanticsLarge (axesSize gdims * c.kern.groupSize) (fun _ => s!"the kernel {describe c.kern c.name} (host)")
    (fun _ => whyRefused c.kern (c.entry (precOf hs.prec) != 0) params ins gdims ms proved)
    fun _ => c.kern.evalAll params ins gdims outs

/-- `Prepared.begin_`, with the words of the small arrays. It borrows everything and has no instance arguments. -/
@[noinline, nospecialize] unsafe def Prepared.beginWith {k : Kernel} {α β γ : Type} (c : @& Prepared k) (p : Prec)
    (proved : Bool) (params : @& α) (ins : @& β) (gdims : @& List Nat) (outs : @& γ) (small : @& ByteArray) : ByteArray :=
  if c.flags &&& flagPre != 0 && !proved then noCtx else
  let e := c.entry p
  if e == 0 then noCtx else prepare e (c.cell.peek 6) params ins gdims outs small

/-- The words of the small arrays among the parameters of a launch. Not specialized: `hostBits` reads a value of `R` as an
object. -/
@[noinline, nospecialize] unsafe def Prepared.smallOf {k : Kernel} (c : Prepared k) (hs : HostScalar R Rs)
    (params : Env R c.kern.sig.params) : ByteArray :=
  smallWords (hostBits hs) c.kern.sig.params c.facts.get.small params

/-- **The test of a launch**: the context that the entry filled, or `noCtx`. -/
@[inline] unsafe def Prepared.begin_ {k : Kernel} (c : Prepared k) (hs : HostScalar R Rs)
    (params : Env R c.kern.sig.params) (ins : Ins R c.kern.sig.bufs) (gdims : List Nat) {γ : Type}
    (outs : γ) (proved : Bool) : ByteArray :=
  c.beginWith (precOf hs.prec) proved params ins gdims outs
    (if c.flags &&& flagSmall == 0 then ByteArray.empty else c.smallOf hs params)

/-- **A launch through the entry of the kernel** from the contents `outs` of the outputs (`finish`), `refused` when it
has none or the test refuses the launch. `unsafe`: nothing here asks for what the code relies on (`launchWith`).
Every use of the kernel is of the one kept in `c`, so that a caller that computes `k` at each launch does not; and
nothing is taken out of `c`, which is shared between the threads, on the path of the compiled code. -/
@[inline] unsafe def Prepared.launchOuts {k : Kernel} (c : Prepared k) (hs : HostScalar R Rs)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {ms : List Nat} (outs : Outs R ms)
    (shared : List Nat) (proved : Bool) : Outs R ms :=
  let ctx := c.begin_ hs (unsafeCast params) (unsafeCast ins) gdims outs proved
  if ctxWord ctx 1 == 0 then c.refused hs params ins gdims outs proved
  else finish ctx ins outs shared (c.team hs.prec (ctxWord ctx 0))

/-- Per declared output, the number of the input whose storage it is plus one, or `0` (`finish`). -/
def aliases {Γ : List Ty} : List (OutDecl Γ) → List Nat
  | [] => []
  | .fresh _ :: ds => 0 :: aliases ds
  | .buf v :: ds => (v.idx + 1) :: aliases ds
  | .bufArr v :: ds => (v.idx + 1) :: aliases ds

/-- Outputs of `ms[j]` scalars of `bytes` bytes without contents. -/
unsafe def uninit (bytes : USize) : (ms : List Nat) → Outs R ms
  | [] => ()
  | m :: ms => (unsafeCast (newBytes (m.toUSize * bytes)), uninit bytes ms)

/-- The run-time body of `launchWith`: `Prepared.launchOuts` of the kernel object at a host scalar. -/
@[inline] unsafe def launchWithImpl (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R (OutDecl.sizes ins ds) :=
  match o with
  | none => dfltLaunch k params ins gdims ds inits h hs
  | some hsc => (Prepared.ofKernelMemo k).launchOuts hsc params ins gdims (OutDecl.outs ins ds inits) (aliases ds) proved

/-- **The launch at an optional host scalar**: one launch that returns every output, each stored as declared.
Logically the launch of the interpreter (`instKernelOpsDefault`), so `Kernel.evalAll`. Its compiled code
(`launchWithImpl`) runs, at a host scalar, the entry and the body of the kernel (`Prepared.launchOuts`), and the
interpreter when there is none or the test of the launch refuses it; above `semanticsSmall` work items the interpreter
stops the program with the reason (`Prepared.refused`).

**The assumption** (trusted): for a launch whose verdict is not `0`, the groups of the body leave in the storages of
the outputs the bits of `Kernel.evalAll`. It rests on the conditions (1) to (7) of `Host.Compiled.trustedCall`
(`Host/Compiled.lean`), read for the text `Host.Jit.text k p t` (`p` the precision of the certificate, `t` the target of
the CPU or the default one) in the place of the precompiled texts, whose body is the code already trusted for the
precompiled kernels (`Host.bodyText`). What is particular here:

1. **The entry is the entry of the text of the kernel.** The cell holds the entry that the table of the process or the
   JIT gave for the text computed from the kernel itself. The table compares the whole text at every lookup
   (`Host.Jit.find`); a library that is loaded holds its own text, compared on the open library
   (`Host.Jit.loadChecked`); and a module registers an address with the text it was compiled from
   (`Host/Jit/Register.lean`). So two texts with one key (a collision of the hash) each get their own code
   (`Tests/Kernel/Host/JitCore.lean`, `caseCollision`). What is believed: a library of the private cache whose
   `numlean_jit_text` is a text was compiled from that text; the memo of `Prepared.ofKernelMemo` returns a prepared
   kernel of an equal kernel.
2. **The entry reads the objects of the launch**: the tuples, the lists, `AnyBuf`, `IntStore`, `Range.Itv` and the
   numbers by their layout in the runtime of Lean (`Host/Jit/Entry.lean`; pinned by `Tests/Kernel/Host/JitLayout.lean`),
   the values of `R` and the storages `Rs` as the certificate of the host scalar says (`HostScalar`, which safe Lean
   cannot make).
3. **The verdict of the entry is `Host.Jit.verdict` of the launch or safer** (`0` for `1` or `2`, `1` for `2`).
4. **The C compiler** found at run time (`Host.Jit.findCompiler`), or that of the build of a module that registers,
   compiles the text as the compiler of the package compiles the precompiled texts (IEEE arithmetic, no contraction:
   the guards of the text refuse the flags that change it, `Dialect.hostGuards`).
5. **The functions of the process** that the text calls through its table (`c/numlean_jit.c`) are the panic of the Lean
   runtime and the functions of the C library that the precompiled kernels call.

The hypotheses are what the code needs and the test does not decide: `_h` (the groups run in any order, by a team), `_hs`
(an output that is the storage of an input), `_hp` (the preconditions of the primitives). -/
@[implemented_by launchWithImpl]
def launchWith (_o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R (OutDecl.sizes ins ds) :=
  dfltLaunch k params ins gdims ds inits h hs

/-! ### One fresh output that the launch stores entirely

The launch of a per-element kernel (`ElemKernel.run`, `Tensor.ofFnK`). When its kernel is a constant of the program, it is one
call of C: no lock, no object but the output. Under `#eval` the constants that the interpreter of Lean made are not kept, so a
time measured there is that of the general way. -/

/-- The type of `Maybe`. -/
opaque MaybePointed : NonemptyType

/-- **An object of the runtime, or nothing** (`Maybe.isNone`): what `keptPrepared` and `launchOne` give. -/
def Maybe : Type := MaybePointed.type

instance : Nonempty Maybe := MaybePointed.property

/-- There is no object. -/
@[extern c inline "lean_is_scalar(#1)"] unsafe opaque Maybe.isNone (x : @& Maybe) : Bool

/-- **The prepared kernel kept for the kernel object `k`** (`keep`), or nothing: a `Prepared k`. -/
@[extern "numlean_jit_kept"] unsafe opaque keptPrepared (k : @& Kernel) : Maybe

/-- Keep the prepared kernel `c`, whose cell is `cell`, for the object `k`, for as long as the process runs, when `k` lives as
long (a constant of the program). The result is the one that is kept: that of another thread when it was first, `c` when none
is. `unsafe`: `cell` must be the cell of `c`. -/
@[extern "numlean_jit_keep"] unsafe def keep (k : @& Kernel) (c : Prepared k) (_cell : @& Cell) : Prepared k := c

/-- **The prepared kernel that the launches of the object `k` share**: the kept one, kept here at the first launch of a constant;
`Prepared.ofKernelMemo k` for another object. A launch that `launchOne` gives back fills the cell of *this* one, which is the one
that `launchOne` reads, so the next launch finds it complete, whatever the memo holds. -/
@[noinline, nospecialize] unsafe def Prepared.ofKernelKept (k : Kernel) : Prepared k :=
  let x := keptPrepared k
  if x.isNone then
    let c := Prepared.ofKernelMemo k
    keep k c c.cell
  else unsafeCast x

/-- **The launch into one fresh output of `m` scalars**, which the launch stores entirely, on the calling thread, by the
prepared kernel kept for the object `k` and its entry of the slot `slot` (`precSlot`): the storage of the output. The phases
and the verdict of the entry are those of `prepare` and `finish`. Nothing when the launch is for `Prepared.launchOuts`
(`c/numlean_jit.c` has the cases), which then decides. `unsafe`, and trusted as `launchWith`, with two more beliefs: the
address of a kept object is never that of another one (only objects that the program does not free are kept), and the tuple of
the output on the stack is read as an object of Lean (a `_Static_assert` beside it; the launches of
`Tests/Kernel/Host/JitOne.lean`). -/
@[extern "numlean_jit_launch_one"] unsafe opaque launchOne {α β : Type} (k : @& Kernel) (slot : USize) (proved : Bool)
  (params : @& α) (ins : @& β) (gdims : @& List Nat) (m : @& Nat) : Maybe

/-- The launch into fresh outputs through the prepared kernel `c` (`Prepared.launchOuts`): from outputs of zeros, or from outputs
without contents when the launch stores everywhere (`covered`). An output whose number of bytes would not fit a machine
word is refused. -/
@[inline] unsafe def launchNewOuts (hsc : HostScalar R Rs) (k : Kernel) (c : Prepared k) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool) : Outs R ms :=
  if ms.any (0x1000000000000000 ≤ ·) then dfltLaunchNew k params ins gdims ms covered h hc else
  let outs : Outs R ms :=
    if covered then uninit (match hsc.prec with | .f32 => 4 | .f64 => 8) ms else Outs.zeros ms
  c.launchOuts hsc params ins gdims outs [] proved

/-- The run-time body of `launchNewWith`: `launchOne` for one output that the launch stores entirely, else, and where that
gives nothing, `launchNewOuts`. -/
@[inline] unsafe def launchNewWithImpl (o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R ms :=
  match o with
  | none => dfltLaunchNew k params ins gdims ms covered h hc
  | some hsc =>
    match ms, h, hc with
    | [m], h, hc =>
      if covered then
        let x := launchOne k (precSlot (precOf hsc.prec)) proved params ins gdims m
        if x.isNone then launchNewOuts hsc k (.ofKernelKept k) params ins gdims [m] covered h hc proved else (unsafeCast x, ())
      else launchNewOuts hsc k (.ofKernelMemo k) params ins gdims [m] covered h hc proved
    | ms, h, hc => launchNewOuts hsc k (.ofKernelMemo k) params ins gdims ms covered h hc proved

/-- **The launch into fresh outputs at an optional host scalar.** Logically that of the interpreter. Trusted as
`launchWith`; with `covered` the outputs have no contents before the launch, which stores to all of them (`_hc`). One such
output of a kernel that is a constant of the program is launched by one call of C (`launchOne`). -/
@[implemented_by launchNewWithImpl]
def launchNewWith (_o : Option (HostScalar R Rs)) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat) (covered : Bool)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) (proved : Bool)
    (_hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) : Outs R ms :=
  dfltLaunchNew k params ins gdims ms covered h hc

/-! ### The typed call sites without compiled code -/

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
