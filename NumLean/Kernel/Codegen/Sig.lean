/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.C

/-!
# The arguments of a launch

`Kernel.launchSig k istore` is **the argument list of the generated code of a kernel**, as data: one definition
for every backend. A driver builds the call from it, the lowering (`Codegen/Lower.lean`) declares the function
from it, and the names of the arguments are the names the generated code uses.

The arguments, in order (`LaunchSig.args`; each has a name, a type and a role):

| arguments | name | type | role |
|---|---|---|---|
| the buffers the kernel reads, in the order of `Sig.bufs` | `b<i>` | pointer to `const` scalars | `input i` |
| the buffers it stores to, in the order of `Sig.outs` | `w<j>` | pointer to reals | `output j` |
| the numbers of **elements** of the inputs | `n<i>` | `I` | `inputSize i` |
| the numbers of **scalars** of the outputs | `wn<j>` | `I` | `outputSize j` |
| the axis extents of inputs that the kernel reads (`Expr.dim`), each once | `d<i>_<a>` | `I` | `inputDim i a` |
| the number of groups of the launch, `axesSize gdims` | `ng` | `I` | `groups` |
| the extents of the grid that the kernel reads (`Expr.odim`, `Expr.gaxis`), by axis | `gd<a>` | `I` | `gridDim a` |
| the parameters, in the order of `Sig.params`, each split into machine values | `q<i>`, `q<i>_`, `q<i>_<c>` | see below | `param i c` |
| the flag "every load and every store of this launch is inside its buffer" | `all_in` | C `int` | `inBounds` |

* `I` is the integer of the launch (`C.Ty.int`): 32 or 64 bits, chosen when the text is printed. Every size and
  extent is passed at this type, so it must fit.
* A buffer of reals or of small arrays of reals is a pointer to reals (an element of `n` components is `n`
  consecutive scalars, row-major). A buffer of `int` is a pointer to its storage type, `istore[i]` (the width in
  bytes and the signedness, `Ins.istore`; 32-bit signed by default). A buffer of `u32`/`u64` is a pointer to
  these.
* An output is the flat storage of a tensor of reals: `wn<j>` counts scalars, and a store of a small array is
  the stores of its components (`Write.scalarsAt`).
* The flag may be set for a launch that `Kernel.inBounds … (lz := true)` accepts (`Machine/InBounds.lean`),
  asked with the sizes of the outputs in elements (`wn<j>` divided by the number of scalars of an element).
* A parameter: a `real` is one real `q<i>`; an `int` one `I`; a `u32`/`u64` one such; a `bool` one C `int`
  `q<i>_` (non-zero is true); a small array one value per component, `q<i>_<c>`, reals or `I`.
* A missing extent is `1`: `gd<a>` is `gdims.getD a 1`, `d<i>_<a>` is `dims.getD a 1`.

**The grid.** `LaunchSig.hostGrid = some r` (the kernel reads its position on `r ≥ 2` axes, `Expr.gaxis r _`, and
on no other number of axes): the host code is `r` nested loops over `gd0`, …, and computes the launches whose
grid has at most `r` axes; a launch with more runs the semantics. `none`: one loop over `ng`, every launch.

**The entry points of a device.** The OpenCL text of a kernel without shared arrays has one kernel, `name`
(`kmain`), with both copies of the code under the flag. The text of a kernel **with shared arrays** (the kernels
with barriers) has two kernels with the same arguments: `name` (`kmain`), with a bounds test at every load and
store, and `deviceNameIn = some "kmain_in"`, without any; neither reads the flag. A driver launches
`LaunchSig.deviceEntry allIn`: the kernel without tests exactly for the launches for which it would set the flag.
(Two regions with barriers under one run-time condition are valid OpenCL C, and some compilers get them wrong.)
The host code has the one function `name` in every case.

**The device.** `LaunchSig.deviceRank` is the number of dimensions of the device launch and `LaunchSig.wgSize` the
work-group it must have, by axis (empty: any). The axis `a` is the device dimension `deviceRank - 1 - a`: the last
axis runs fastest.

* `deviceGrid = true`: the device launches the grid of the launch: `gd<a>` groups along the axis `a` (missing
  axes `1`). For a kernel without work-groups (`wgSize = []`) the global size may be rounded up along any
  dimension: the work items beyond the grid do nothing.
* `deviceGrid = false`: the kernel reads its position from the row-major position of its group alone. The device
  launches `ng` groups in any arrangement of its dimensions (for `wgSize = []`: at least `ng` work items along
  its one dimension).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Codegen

/-! ### The names of the generated code -/

/-- The name of the generated function. -/
def fnName : String := "kmain"
/-- The name of the second kernel of a device text with two entry points: the code without bounds tests. -/
def fnNameIn : String := "kmain_in"
/-- The pointer of the input buffer `i`. -/
def bufName (i : Nat) : String := s!"b{i}"
/-- The number of elements of the input buffer `i`. -/
def sizeName (i : Nat) : String := s!"n{i}"
/-- The pointer of the output `j`. -/
def outName (j : Nat) : String := s!"w{j}"
/-- The number of scalars of the output `j`. -/
def outSizeName (j : Nat) : String := s!"wn{j}"
/-- The extent of the axis `a` of the input buffer `i`. -/
def dimName (i a : Nat) : String := s!"d{i}_{a}"
/-- The number of groups of the launch. -/
def groupsName : String := "ng"
/-- The extent of the axis `a` of the grid of groups. -/
def gdimName (a : Nat) : String := s!"gd{a}"
/-- The parameter `i` of the kernel. -/
def paramName (i : Nat) : String := s!"q{i}"
/-- The machine value number `c` of a parameter that is not passed as it is. -/
def paramArgName (i : Nat) (c : Option Nat) : String :=
  match c with
  | none => s!"q{i}_"
  | some c => s!"q{i}_{c}"
/-- The flag "every load and store of the launch is inside its buffer". -/
def flagName : String := "all_in"

/-! ### What a kernel reads of a launch -/

variable {S : Sig} {shared : List Ty}

/-- The axis extents a program reads: `(some b, a)` for the axis `a` of the readable buffer `b` as the steps
number them (the shared arrays first, `stepSig`), `(none, a)` for the axis `a` of the grid. -/
def _root_.NumLean.KernelLang.Prog.dimUses : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List (Option Nat × Nat)
  | _, _, .skip => []
  | _, _, .seq a b => a.dimUses ++ b.dimUses
  | _, _, .step s => s.dimUses
  | _, _, .letMut e rest => e.dimUses ++ rest.dimUses
  | _, _, .forRange lo hi body =>
    ((lo.dimUses ++ hi.dimUses).map fun (b, a) => (b.map (· + shared.length), a)) ++ body.dimUses

/-- The numbers of axes `r` of the positions `Expr.gaxis r _` that a program reads. -/
def _root_.NumLean.KernelLang.Prog.axisRanks : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List Nat
  | _, _, .skip => []
  | _, _, .seq a b => a.axisRanks ++ b.axisRanks
  | _, _, .step s => s.axisRanks
  | _, _, .letMut e rest => e.axisRanks ++ rest.axisRanks
  | _, _, .forRange lo hi body => lo.axisRanks ++ hi.axisRanks ++ body.axisRanks

/-- The names of the primitives that a program calls and that are not of NumLean's library (`Prim.isLib`). -/
def _root_.NumLean.KernelLang.Prog.userPrims : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List String
  | _, _, .skip => []
  | _, _, .seq a b => a.userPrims ++ b.userPrims
  | _, _, .step s => s.userPrims
  | _, _, .letMut e rest => e.userPrims ++ rest.userPrims
  | _, _, .forRange lo hi body => lo.userPrims ++ hi.userPrims ++ body.userPrims

/-- The axis extents of the input buffers that the kernel reads, `(input buffer, axis)`, each once. -/
def dimArgs (k : Kernel) : List (Nat × Nat) :=
  ((k.body.dimUses).filterMap fun
    | (some b, a) => if k.shared.length ≤ b then some (b - k.shared.length, a) else none
    | (none, _) => none).eraseDups

/-- The axes of the grid whose extents the kernel reads, in increasing order. -/
def gdimArgs (k : Kernel) : List Nat :=
  ((k.body.dimUses).filterMap fun
    | (none, a) => some a
    | _ => none).eraseDups.mergeSort (· ≤ ·)

/-- `some r` when the kernel reads its position on `r ≥ 2` axes of the grid (`Expr.gaxis r _`) and on no other
number of axes: its position along these axes can be handed to it (the counters of `r` nested loops, the indices
of a device launch over `r` dimensions) instead of being recovered from `gid` by divisions. -/
def gridRank (k : Kernel) : Option Nat :=
  match (k.body.axisRanks).eraseDups with
  | [r] => if 2 ≤ r then some r else none
  | _ => none

/-- The kernel has no work-groups: one work item per group and no shared array. Its work items are independent
of each other, and a device may arrange them in work-groups of any size. -/
def elementwise (k : Kernel) : Bool := k.groupAxes.isEmpty && k.shared.isEmpty

/-- The device text of the kernel has **two entry points**, one per copy of the code, instead of one kernel with
both copies under the flag: when the kernel has a shared array, that is, when its code has barriers. -/
def twoEntries (k : Kernel) : Bool := !k.shared.isEmpty

/-- The number of dimensions of the device launch of the kernel: the number of axes of its work-group; for a
kernel without work-groups, the number of axes it reads its position on when that is 2 or 3, else 1. -/
def deviceRank (k : Kernel) : Nat :=
  if elementwise k then
    match gridRank k with
    | some r => if r ≤ 3 then r else 1
    | none => 1
  else max k.groupAxes.length 1

/-- The device hands the kernel its position along the axes of the grid: the device launches the grid itself. -/
def deviceGrid (k : Kernel) : Bool := gridRank k == some (deviceRank k)

/-- The storage type of the scalars of a buffer with elements of the type `τ`; for integers, from the width in
bytes and the signedness `st` of their storage. -/
def bufElem (st : Nat × Bool) : Ty → C.Ty
  | .real | .arr _ => .real
  | .int | .iarr _ =>
    match st with
    | (4, true) => .sint false
    | (4, false) => .uint false
    | (_, true) => .sint true
    | (_, false) => .uint true
  | .uint b => .uint b
  | .bool => .bool

end Codegen

/-- What an argument of the generated code is. -/
inductive ArgRole where
  /-- The buffer number `i` of `Sig.bufs`. -/
  | input (i : Nat)
  /-- The buffer number `j` of `Sig.outs`. -/
  | output (j : Nat)
  /-- The number of elements of the input `i`. -/
  | inputSize (i : Nat)
  /-- The number of scalars of the output `j`. -/
  | outputSize (j : Nat)
  /-- The extent of the axis `a` of the input `i` (`1` for an axis it does not have). -/
  | inputDim (i a : Nat)
  /-- The number of groups of the launch. -/
  | groups
  /-- The extent of the axis `a` of the grid of groups (`1` for an axis it does not have). -/
  | gridDim (a : Nat)
  /-- The machine value number `c` of the parameter `i`: the parameter itself, or its component `c`. -/
  | param (i c : Nat)
  /-- Non-zero: every load and every store of the launch is inside its buffer. -/
  | inBounds
  deriving DecidableEq, Repr

/-- An argument of the generated code. -/
structure LaunchArg where
  name : String
  ty : C.Ty
  role : ArgRole
  deriving Repr

/-- **The arguments of the generated code of a kernel**, in order, and what a driver must know about the launch
(see the module documentation). -/
structure LaunchSig where
  /-- The name of the function. -/
  name : String
  args : List LaunchArg
  /-- `some r`: the host code is `r` nested loops, for launches over at most `r` axes. -/
  hostGrid : Option Nat
  /-- The number of dimensions of the device launch. -/
  deviceRank : Nat
  /-- The device launches the grid of the launch (else: `ng` groups in any arrangement). -/
  deviceGrid : Bool
  /-- The extents of the work-group the device must use, by axis; empty: any. -/
  wgSize : List Nat
  /-- `some n`: the device text has two kernels with these arguments, `name` with bounds tests and `n` without
  (neither reads the flag); `none`: the one kernel `name`, which reads the flag. See `LaunchSig.deviceEntry`. -/
  deviceNameIn : Option String := none
  deriving Repr

/-- **The kernel of the device text to launch**: `allIn` is what the launch passes for the flag (every load and
every store of the launch is inside its buffer). The flag is passed in every case. -/
def LaunchSig.deviceEntry (s : LaunchSig) (allIn : Bool) : String :=
  if allIn then s.deviceNameIn.getD s.name else s.name

/-- The machine values of a parameter of the type `τ`: their names and types. -/
def Codegen.paramArgs (i : Nat) : Ty → List (String × C.Ty)
  | .real => [(Codegen.paramName i, .real)]
  | .int => [(Codegen.paramName i, .int)]
  | .bool => [(Codegen.paramArgName i none, .cint)]
  | .uint b => [(Codegen.paramName i, .uint b)]
  | .arr s => (List.range s.numel).map fun c => (Codegen.paramArgName i (some c), .real)
  | .iarr s => (List.range s.numel).map fun c => (Codegen.paramArgName i (some c), .int)

/-- **The arguments of the generated code of the kernel**, in order (see the module documentation). `istore`: for every
input buffer of integers, the width in bytes and the signedness of its storage (`Ins.istore`). -/
def Kernel.launchArgs (k : Kernel) (istore : List (Nat × Bool) := []) : List LaunchArg :=
  (k.sig.bufs.zipIdx.map fun (τ, i) =>
    { name := Codegen.bufName i, ty := .ptr .global true (Codegen.bufElem (istore.getD i (4, true)) τ)
      role := .input i }) ++
  (k.sig.outs.zipIdx.map fun (_, j) =>
    { name := Codegen.outName j, ty := .ptr .global false .real, role := .output j }) ++
  (k.sig.bufs.zipIdx.map fun (_, i) => { name := Codegen.sizeName i, ty := .int, role := .inputSize i }) ++
  (k.sig.outs.zipIdx.map fun (_, j) => { name := Codegen.outSizeName j, ty := .int, role := .outputSize j }) ++
  ((Codegen.dimArgs k).map fun (i, a) => { name := Codegen.dimName i a, ty := .int, role := .inputDim i a }) ++
  [{ name := Codegen.groupsName, ty := .int, role := .groups }] ++
  ((Codegen.gdimArgs k).map fun a => { name := Codegen.gdimName a, ty := .int, role := .gridDim a }) ++
  (k.sig.params.zipIdx.flatMap fun (τ, i) =>
    (Codegen.paramArgs i τ).zipIdx.map fun ((name, ty), c) => { name := name, ty := ty, role := .param i c }) ++
  [{ name := Codegen.flagName, ty := .cint, role := .inBounds }]

/-- **The signature of the generated code of the kernel**: its arguments (`Kernel.launchArgs`; who needs only them takes them
from there, the other fields walk the program) and how it is launched. -/
def Kernel.launchSig (k : Kernel) (istore : List (Nat × Bool) := []) : LaunchSig where
  name := Codegen.fnName
  args := k.launchArgs istore
  hostGrid := Codegen.gridRank k
  deviceRank := Codegen.deviceRank k
  deviceGrid := Codegen.deviceGrid k
  wgSize := if Codegen.elementwise k then [] else if k.groupAxes.isEmpty then [1] else k.groupAxes
  deviceNameIn := if Codegen.twoEntries k then some Codegen.fnNameIn else none

end NumLean.KernelLang
