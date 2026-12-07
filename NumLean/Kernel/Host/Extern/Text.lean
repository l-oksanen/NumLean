/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.Print

/-!
# The text of the inline `extern` of a kernel on the host

A kernel is compiled into the C that Lean generates for a module: `@[kernel_extern]` (`Host/Extern/Attr.lean`) declares,
per kernel, precision and integer width, an `extern` whose C is the text `Host.externText k p w`, a GNU C
statement expression

```
({ <the output, made exclusive> <one C variable per argument of `Kernel.launchSig k`> <`Kernel.toHostC k p w`> <the output>; })
```

in which `#1`, `#2`, … are the arguments of the Lean declaration (the placeholders of an inline `extern`).

**The arguments of the Lean declaration** are `Host.headArgs` followed by `Host.args k`:

| argument | Lean type | what it is |
|---|---|---|
| `#1` | the storage of a tensor of reals, **owned** | the buffer that the launch stores to; the result of the call |
| `#2` | `USize` | its number of scalars |
| `#3` | `USize` | `o`: the number of the output of the kernel that this buffer is. Every other output has no scalar, so its stores are dropped |
| `#4` | `USize` | `a`: the number of the input buffer whose storage this buffer is (an update in place), or a number that is no input |
| `#5` | `UInt8` | the flag `all_in` of the generated code |
| `#6` | `Host.Release`: the tuple of the inputs of the launch, or nothing, **owned** | released at once (see below) |
| `Arg.bufReal i` … | storage, **borrowed** | the input buffer `i`: reals, `Int32`, `UInt32` or `UInt64` |
| `Arg.size i`, `Arg.dim i a`, `Arg.groups`, `Arg.gdim a` | `USize` | the numbers of the launch, as `Kernel.launchSig` names them |
| `Arg.real i c` | the scalar | a `real` parameter, or the component `c` of a small array |
| `Arg.int i c` | `Int64` | an `int` parameter, or the component `c` of a small array of integers |
| `Arg.u32 i`, `Arg.u64 i`, `Arg.bool i` | `UInt32`, `UInt64`, `UInt8` | the other parameters |

**What the text does before the code of the kernel.** The tuple of the inputs is released (`lean_dec`; a call
that built no tuple passes `Host.Release.none`, a scalar, which `lean_dec` leaves alone): the
caller has read every other argument from it, and holds the buffers it passes itself. Were the tuple alive
during the call, the buffer of an update in place would be held twice (by the tuple and as the output), and the
C would have to copy it. The output is then made exclusive
(`lean_sarray_ensure_exclusive`: the buffer itself when nothing else holds it, a copy otherwise). The pointer of
the output `o` is its data, with the size `#2`; the pointers of the other outputs are null, with the size `0`.
The pointer of an input buffer is the data of its argument, except for the input `a`, whose pointer is the data
of the output: an update in place reads the buffer it stores to. Sizes, extents and `int` parameters are converted
to the integer type of the text; the caller has checked that they fit (`Host/Test.lean`).

The text contains no `#` but the placeholders (`Host.textIssues`): the one preprocessor test of the generated
code of `Codegen/` (that the text is not compiled with `-ffast-math` or `-ffinite-math-only`,
`Dialect.hostGuards`) is spelled with the digraph `%:`. A buffer of `int` is read as 32-bit signed integers (`Kernel.toHostC` with its default
storage).

**A parallel kernel** (`@[kernel_extern (parallel := true)]`): the text of the inline `extern` is the driver
`Host.driverText` instead, whose last argument is the team word: the same prologue, then the values of the C
variables of the launch copied into a context array and the groups handed to the pool of threads
(`Host.parLaunchText`, `c/numlean_par.c`), by calls of a second function per text, the body
(`Host.bodyText`): the inline `extern` of a Lean function `USize → USize → USize → UInt8` (the context, the first
and the end of a range of groups), which copies the variables back from the context and runs the groups of the
range (`Kernel.toHostCRange`). A C function cannot be defined inside the statement expression of another, so the
body is a function that Lean emits, exported under a C name of its own (`Host.Attr.bodySymbol`), and the driver
takes its address.

**A second build for wider vectors.** `Host.pushTarget t` and `Host.popTarget` are the texts of two expressions
that switch a target attribute of the C compiler on and off for the functions defined between them
(`#pragma clang attribute push/pop`, spelled `_Pragma(…)`: an inline `extern` cannot contain `#`).
`Host.cpuSupports t` asks the CPU that runs.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- An argument of the `extern` of a kernel, after the six of `Host.headArgs` (see the module documentation). -/
inductive Arg where
  /-- The input buffer `i`, of reals or of small arrays of reals. -/
  | bufReal (i : Nat)
  /-- The input buffer `i`, of `int`, stored as 32-bit signed integers. -/
  | bufI32 (i : Nat)
  /-- The input buffer `i`, of `u32`. -/
  | bufU32 (i : Nat)
  /-- The input buffer `i`, of `u64`. -/
  | bufU64 (i : Nat)
  /-- The number of elements of the input buffer `i`. -/
  | size (i : Nat)
  /-- The extent of the axis `a` of the input buffer `i`. -/
  | dim (i a : Nat)
  /-- The number of groups of the launch. -/
  | groups
  /-- The extent of the axis `a` of the grid. -/
  | gdim (a : Nat)
  /-- The `real` parameter `i`, or the component `c` of the small array of reals that the parameter `i` is. -/
  | real (i c : Nat)
  /-- The `int` parameter `i`, or the component `c` of the small array of integers that the parameter `i` is. -/
  | int (i c : Nat)
  /-- The `u32` parameter `i`. -/
  | u32 (i : Nat)
  /-- The `u64` parameter `i`. -/
  | u64 (i : Nat)
  /-- The `bool` parameter `i`. -/
  | bool (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The number of arguments before those of `Host.args`: the output, its number of scalars, the number of the
output, the number of the input it is the storage of, the flag, the tuple of the inputs. -/
def headArgs : Nat := 6

/-- The argument of the `extern` for an argument of the launch; `none` for the outputs, their sizes and the flag,
which the head arguments give. -/
def argOf (k : Kernel) (a : LaunchArg) : Option Arg :=
  match a.role with
  | .input i =>
    some (match k.sig.bufs.getD i .real with
      | .int => .bufI32 i
      | .uint false => .bufU32 i
      | .uint true => .bufU64 i
      | _ => .bufReal i)
  | .output _ | .outputSize _ | .inBounds => none
  | .inputSize i => some (.size i)
  | .inputDim i a => some (.dim i a)
  | .groups => some .groups
  | .gridDim a => some (.gdim a)
  | .param i c =>
    some (match a.ty with
      | .real => .real i c
      | .uint false => .u32 i
      | .uint true => .u64 i
      | .cint => .bool i
      | _ => .int i c)

/-- **The arguments of the `extern` of the kernel** after the head arguments, in the order of
`Kernel.launchSig k`. -/
def args (k : Kernel) : List Arg := k.launchSig.args.filterMap (argOf k)

/-- **The kernel can be launched on its operands themselves** (`X.launch<p>`, `Host/Extern/Attr.lean`): every parameter
is a `real` or an `int`, every buffer is a buffer of reals, its first output is of reals or of small arrays of
reals (whose storage is a buffer of reals, `w` scalars per element), and the grid of its
launches has at most three axes (`Codegen.gridRank`, one axis for a kernel that reads no index of the grid). The
result is empty for a kernel that cannot; otherwise the number of buffers, the number of axes of the grid, and
`"int"` or `"real"` per parameter. A list of strings: `@[kernel_extern]` evaluates it. -/
def plainSig (k : Kernel) : List String :=
  let rank := (Codegen.gridRank k).getD 1
  let isReal : Ty → Bool
    | .real => true
    | _ => false
  let isInt : Ty → Bool
    | .int => true
    | _ => false
  let okP := k.sig.params.all fun t => isReal t || isInt t
  let okB := k.sig.bufs.all isReal
  let okO := match k.sig.outs with
    | .real :: _ | .arr _ :: _ => true
    | _ => false
  if okP && okB && okO && decide (rank ≤ 3) then
    toString k.sig.bufs.length :: toString rank :: k.sig.params.map fun t => if isInt t then "int" else "real"
  else []

/-- The placeholder of the argument number `n` (from `1`) of an inline `extern`. -/
def hole (n : Nat) : String := s!"#{n}"

/-- The C variables of the arguments of the launch, from the arguments of the `extern`: one declaration per
argument of the launch (`rest`), `n` being the number of the next argument of the `extern`. -/
def bindings (x : PrintCfg) : (rest : List LaunchArg) → (n : Nat) → List String
  | [], _ => []
  | a :: rest, n =>
    let ty := x.ty true a.ty
    let decl := C.Param.print x { ty := a.ty, name := a.name }
    match a.role with
    | .input i =>
      s!"{decl} = ({ty})lean_sarray_cptr({hole n}); if (hk_alias == {i}) {a.name} = ({ty})lean_sarray_cptr(hk_o);" ::
        bindings x rest (n + 1)
    | .output j =>
      s!"{decl} = (hk_which == {j}) ? ({ty})lean_sarray_cptr(hk_o) : ({ty})0;" :: bindings x rest n
    | .outputSize j => s!"{decl} = (hk_which == {j}) ? ({ty})hk_n : ({ty})0;" :: bindings x rest n
    | .inBounds => s!"{decl} = hk_flag;" :: bindings x rest n
    | _ => s!"{decl} = ({ty}){hole n};" :: bindings x rest (n + 1)

/-- **The text of the inline `extern` of the kernel** at the precision `p` with the integers `w` (see the module
documentation): a statement expression whose value is the output buffer. -/
def externText (k : Kernel) (p : Prec) (w : IntW) : String :=
  let x : PrintCfg := { d := .hostC, prec := p, w := w }
  "({\n" ++
  s!"lean_dec({hole 6}); " ++
  s!"lean_object* hk_o = lean_sarray_ensure_exclusive({hole 1}); size_t hk_n = {hole 2}; size_t hk_which = {hole 3}; " ++
  s!"size_t hk_alias = {hole 4}; int hk_flag = {hole 5};\n" ++
  String.join ((bindings x k.launchSig.args (headArgs + 1)).map (· ++ "\n")) ++
  k.toHostC p w ++ "hk_o;\n})"

/-- The C declaration of the pool's entry point (`c/numlean_par.h`), in the block that calls it: an inline
`extern` cannot `#include` the header. -/
def parForDecl : String :=
  "extern void numlean_par_for(size_t, uint8_t (*)(size_t, size_t, size_t), size_t, size_t);"

/-- **The launch of a parallel kernel on the pool**, after the C variables of the arguments of the launch are
declared (`Kernel.launchSig k`): their values copied into a context array on the stack, one `uint64_t` each
(`__builtin_memcpy`, the bits of a pointer, an integer or a scalar), then `body(ctx, 0, ng)` when the team word
`team` (a C expression) is at most `1`, else `numlean_par_for(ng, body, ctx, team)` (`c/numlean_par.c`), which runs
the groups `0, …, ng - 1` by calls of `body` (a C function of the type `numlean_par_body`, `Host.bodyText`) on ranges
of them and returns when all have run. -/
def parLaunchText (k : Kernel) (body team : String) : String :=
  let sig := k.launchSig.args
  s!"uint64_t hk_ctx[{sig.length}];\n" ++
  String.join (sig.zipIdx.map fun (a, i) => s!"__builtin_memcpy(&hk_ctx[{i}], &{a.name}, sizeof {a.name});\n") ++
  s!"\{ {parForDecl} extern uint8_t {body}(size_t, size_t, size_t); size_t hk_team = (size_t){team};\n" ++
  s!"  if (hk_team <= 1) {body}((size_t)hk_ctx, 0, (size_t){Codegen.groupsName});\n" ++
  s!"  else numlean_par_for((size_t){Codegen.groupsName}, &{body}, (size_t)hk_ctx, hk_team); }\n"

/-- **The text of the inline `extern` of a parallel kernel** (`@[kernel_extern (parallel := true)]`): the
driver. The same arguments as `Host.externText` and one more after them, the team word (`#n`, `n` the number of
the arguments of `externText` plus one); the same prologue (the tuple of the inputs released, the output made
exclusive, one C variable per argument of the launch); then `Host.parLaunchText` with the function `body` (the C
name of the compiled body, `Host.bodyText`): the groups on the pool, or on the calling thread for a team word of at
most `1`. The value is the output buffer. -/
def driverText (k : Kernel) (p : Prec) (w : IntW) (body : String) : String :=
  let x : PrintCfg := { d := .hostC, prec := p, w := w }
  "({\n" ++
  s!"lean_dec({hole 6}); " ++
  s!"lean_object* hk_o = lean_sarray_ensure_exclusive({hole 1}); size_t hk_n = {hole 2}; size_t hk_which = {hole 3}; " ++
  s!"size_t hk_alias = {hole 4}; int hk_flag = {hole 5};\n" ++
  String.join ((bindings x k.launchSig.args (headArgs + 1)).map (· ++ "\n")) ++
  parLaunchText k body (hole (headArgs + (args k).length + 1)) ++
  "hk_o;\n})"

/-- **The text of the body of a parallel kernel**: the inline `extern` of the function that runs the groups `lo,
…, hi - 1` of a launch (`Kernel.toHostCRange`), whose three arguments are the address of the driver's context
array (`#1`), `lo` (`#2`) and `hi` (`#3`). It declares one C variable per argument of the launch, as the driver
does, and copies its value back from the context; its value is `0` (an `UInt8`). `istore`: the storage of the
buffers of integers (`Ins.istore`; the default of the library's texts). -/
def bodyText (k : Kernel) (p : Prec) (w : IntW) (istore : List (Nat × Bool) := []) : String :=
  let x : PrintCfg := { d := .hostC, prec := p, w := w }
  let sig := (k.launchSig istore).args
  "({\n" ++
  s!"const uint64_t* hk_ctx = (const uint64_t*){hole 1}; size_t {Codegen.rangeLoName} = {hole 2}; " ++
  s!"size_t {Codegen.rangeHiName} = {hole 3};\n" ++
  String.join (sig.zipIdx.map fun (a, i) =>
    s!"{C.Param.print x { ty := a.ty, name := a.name }}; __builtin_memcpy(&{a.name}, &hk_ctx[{i}], sizeof {a.name});\n") ++
  k.toHostCRange p w istore ++ "(uint8_t)0;\n})"

/-- The number of occurrences of `#` in a text. -/
def holes (s : String) : Nat := (s.toList.filter (· == '#')).length

/-- **Why the text of the kernel cannot be an inline `extern`** (empty: it can): the code generator does not
print the kernel (`Kernel.codegenIssues`), or its text contains the character `#`, which is the placeholder of
an inline `extern`. -/
def textIssues (k : Kernel) : List String :=
  k.codegenIssues ++
    (if holes (k.toHostC .f64 .i64) == 0 && holes (k.toHostC .f32 .i32) == 0 then []
     else ["a text with the character `#` (the placeholder of an inline `extern`)"])

/-- The text of an expression that makes the C compiler compile the functions defined after it for the target
`t` (`avx512f`, `avx2,fma`, …: the string of the attribute `target` of GNU C). -/
def pushTarget (t : String) : String :=
  "({ _Pragma(\"clang attribute push(__attribute__((target(\\\"" ++ t ++ "\\\"))), apply_to=function)\") (uint8_t)1; })"

/-- The text of an expression that ends the effect of `Host.pushTarget`. -/
def popTarget : String := "({ _Pragma(\"clang attribute pop\") (uint8_t)1; })"

/-- The text of an expression that is `1` when the CPU that runs has every feature of the comma-separated list
`t`, and `0` otherwise. -/
def cpuSupports (t : String) : String :=
  let fs := ((t.splitOn ",").map fun f => String.ofList (f.toList.filter (· != ' '))).filter (· ≠ "")
  "((uint8_t)(" ++ " && ".intercalate ("1" :: fs.map fun f => s!"__builtin_cpu_supports(\"{f}\")") ++ "))"

end NumLean.KernelLang.Host
