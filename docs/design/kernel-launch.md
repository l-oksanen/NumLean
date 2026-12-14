# One kernel launch: design and measurements

The design of the kernel launch that the stages `launch-table`, `jit-precompile`, `thin-ofFnK`, `thin-map` and
`ops-once` build, decided on a prototype (2026-12-14). The prototype is `Benchmarks/Kernel/Host/LaunchProto/` (the entry
of a kernel, the launch, the precompiler), `Benchmarks/Kernel/Host/LaunchProtoUse/` (three launches that use it) and the
program `hostLaunchProtoBench`. Nothing in `NumLean/` uses it.

## The design in short

* `KernelOps.launch*` is the only way to run a kernel.
* The C text of a kernel has two functions: the **body** (a range of work groups) and the **entry**, which reads the
  Lean objects of a launch (parameters, buffers, grid), runs the test of the launch and fills the arguments of the body.
  The launch in Lean passes pointers and builds nothing.
* The host finds the entry in the table of the JIT, by the text. The table is filled by the C compiler at run time, or
  by the initializer of a module that was compiled with the same text.
* `@[jit_precompile …]` collects the kernels that a declaration launches and compiles them into its module. The
  declaration is not changed.

## Answers

| question | answer | budget |
|---|---|---|
| (a) several texts in one module, registered at its initialization | works; `NUMLEAN_JIT=off` finds them | |
| (a) elaboration per kernel and scalar | 9–52 ms, and about 90 ms once per module | ≤ 50 ms: met, except 52 ms for the largest kernel |
| (b) launch at `n = 1` with the marshalling in the text | 371–445 ns; `ElemKernel.run` at a concrete scalar 673 ns | ≤ 1.3×: met (0.55–0.66×) |
| (b) the same against "about 200 ns" | a typed `ofFnK` site takes 186 ns | missed (2.0–2.4×), see "Typed sites" |
| first launch of a registered kernel | 1.1, 2.5, 5.1 ms | ≤ 2 ms: missed for large kernels, see "First launch" |
| (c) 32-bit integer bodies | no gain | |
| (d) collecting by unfolding | works on the three declarations, 1–13 ms each | |

The machine is an i7-1280P (20 hardware threads, no AVX-512), each run pinned to one performance core. The launch
table ran at load 4; elaboration and C compile times at load 7–20, so those are indicative.

### The three launches

* `bz`: a generic `Tensor.ofFnK` over a grid of two axes, 3 buffers and 4 parameters (a kernel of Lanyon's form).
* `upd`: `Ops.update`, in place, through a layout; its kernel `updN op r` depends on a rank computed at run time.
* `value`: a per-element kernel `pointValue d B` with static arguments, 10 buffers and a precondition (the form of
  SciLeanAMR's `valueLaunch`).

### (b) Cost of a launch

One run, `hostLaunchProtoBench launch 10`; every row returned the bits of the first row of its kernel. *Operands* is
`X.launch64`, *extern* is `ElemKernel.run` with `@[kernel_extern]` code on tuples, *JIT* is the generic launch on `main`.

| | operands | typed site | typed, generic | extern | JIT | entry | entry, covered |
|---|---|---|---|---|---|---|---|
| `bz`, 1 | 68 ns | 186 ns | 216 ns | 673 ns | 2.01 µs | 445 ns | 371 ns |
| `bz`, 1000 | 1.77 µs | 1.85 µs | 1.92 µs | 2.24 µs | 5.82 µs | 2.24 µs | 1.95 µs |
| `bz`, 10⁶ | 1.89 ms | 2.16 ms | 2.22 ms | 1.74 ms | 4.46 ms | 2.17 ms | 1.76 ms |
| `upd`, 1 | 46 ns | | | 1.00 µs | 2.00 µs | 912 ns | |
| `upd`, 1000 | 205 ns | | | 232 ns | 1.96 µs | 550 ns | |
| `upd`, 10⁶ | 734 µs | | | 768 µs | 645 µs | 630 µs | |
| `value`, 1 | | | | 1.36 µs | 2.82 µs | 198 ns | |
| `value`, 1000 | | | | 22.3 µs | 21.4 µs | 18.4 µs | |
| `value`, 10⁶ | | | | 23.8 ms | 21.6 ms | 22.9 ms | |

* With tuples that exist already, the launch of `bz` takes 235 ns, close to the typed site. Building the tuples at the
  call site takes the rest (about 250 ns measured alone).
* `value` is cheap because its tuples are given by the caller.
* Most of `upd` at `n = 1` is the normalization of the layouts in `Ops.update`, not the launch.
* *Covered* passes the proof `ElemKernel.Lemmas.covers_toKernel`, so the output is not filled with zeros first. On
  `main`, `ElemKernel.runFlatNew` calls `Kernel.runNew`, which says `covered := false`.

### (a) Precompiled texts in a module

Elaboration (µs rounded to ms; the text, then the declarations) and clang (the object of a module with the kernel
minus the object without it, best of 3):

| kernel | text | elaboration per scalar | clang |
|---|---|---|---|
| `updN .axpy 1` | 16 KB | 16 ms | 0.31 s |
| `bz` | 20 KB | 39 ms | 0.16 s |
| `pointValue 2` | 48 KB | 29 ms | 0.56 s |
| `pointValue 3` | 82 KB | 49–52 ms | 0.55 s |

For comparison, `@[kernel_extern]` on the same three kernels took 1.2–1.5 s of elaboration and 2.0–3.7 s of clang for
two scalars. The first kernel of a module took about 90 ms more (127 ms for `bz`).

Printing the text is most of the elaboration. `String.replace` costs about 100 ns per byte; binding the names in one
pass made the printing of a text 4–6 times faster.

### (c) 32-bit integers in the body

A gather, a scatter and a scatter-add through a buffer of `Int32`, at `Float32` and `Float64`, with neighbouring and
with spread indices, with and without bounds tests, at the default target and at `avx2,fma`, `n = 1000` and `10⁶`: 96
rows. The time with 64-bit integers over the time with 32-bit integers is 0.87–1.24, with no pattern by kernel, size
or target. At `avx2,fma` clang uses no gather instruction for the `Float32` gather at either width. AVX-512 was not
measured.

### (d) Collecting the launches of a declaration

| declaration | listed | collection |
|---|---|---|
| `bz` | nothing | 13 ms for two scalars, the first of the module |
| `valueLaunch` | `(d := 1, 2, 3)` | 16 ms for six kernels |
| `updLaunch` | `(_ := 1, 2, 3)` | 2 ms for three kernels |
| `updN` (a family of kernels) | `(op := .mul, .set) (r := 1, 2) (rowMajor := false)` | 2 ms for four kernels |

`hostLaunchProtoBench check` under `NUMLEAN_JIT=off` launches the three declarations at 200000 work items with the
collected entries only: no text was compiled or loaded, and the bits are those of the compiled kernels.

## Decisions

### 1. Fields of `KernelOps`

```lean
  /-- The certificate of a host scalar, if this backend is the host. -/
  hostScalar : Option (HostScalar R Rs) := none
  /-- Below this many work items a per-element launch may run the Lean function; `0`: never. -/
  loopBelow : Nat := 0
```

Neither has a law: the logic of a launch does not read them, and the loop and the launch are both proved equal to
`Kernel.evalAll`. The four launches and their laws stay as they are. Two things change in the host instance:

* it overrides `launchPre` and `launchNewPre`. On `main` it does not and passes `proved := false`, so a kernel with a
  precondition (`floorIn`) always runs the interpreter in a generic launch;
* `ElemKernel.runFlatNew` uses `Kernel.runNewCovered`.

### 2. The text

* **Two functions, body and entry**, as C statement expressions with holes for their arguments. The same pieces make the
  stand-alone text of the JIT and the inline `extern`s of a module; only the prelude differs.
* **Nested loops.** The text of the JIT runs a range of groups in one loop that carries the indices of the axes, and
  clang does not vectorize it on a grid of several axes: `bz` at 10⁶ is 2.3 times slower than the precompiled C. The
  entry prototype uses the nested loops of `Kernel.toHostC` for a whole launch. **A range must be lowered to nested
  loops before precompiled texts replace typed sites**, else Lanyon's kernels get slower. It is also the form that a
  team needs, and the prototype runs a team of one only.
* **The test** uses 64-bit integers that saturate. It never accepts a launch that the 128-bit test refuses, and it needs no
  division helper of the C compiler, which a module would not link.
* **Integers that are not small** (a `Nat` or `Int` that Lean boxes) give the verdict "not run by this code", and the
  launch takes the slow path of today. `launch-table` adds a function to the table of process functions that reads them.
* **64-bit integers only**, by (c). The rows of NumLeanPerf decide again before `Host/Ops` is deleted, since its
  kernels have strided bodies that (c) did not measure. The printer takes the width as an argument, so adding a 32-bit
  body is a local change.

### 3. The registration and its trusted statement

Per kernel, scalar and target the precompiler declares the body and the entry as exported functions with names made
from the module's declaration, the address of the entry, and an `[init]` declaration that puts the entry into the table
of the JIT under the text.

> **Trusted:** the address registered with a text is that of the function which the C compiler of the build made from
> that text. This is the assumption of a run-time compilation (`Host.Jit.resolve`) with the compiler of the build in
> the place of the JIT's.

The table compares the whole text at every lookup. The function that fills it is `unsafe`, and only the precompiler
writes calls of it. The entry adds one assumption to the JIT's: it reads Lean's objects by their layout in `lean.h`
(constructors, scalar arrays, small numbers), so `launch-table` pins that layout with a test for every constructor it
reads (`AnyBuf`, the tuples, `List Nat`).

* **The interpreter must not take the address.** It runs the `[init]` declarations of a module without native code,
  and calling an `extern` without native code ends the process with an uncaught exception. The registration therefore
  first tests whether the body is a native function. Checked: a program; an import without native code, also with
  `Elab.inServer` (skipped); a precompiled library under `#eval` (registered).
* **Equal texts.** An environment extension holds the texts that a module registered; a kernel whose text an import
  registered is not compiled again. Two unrelated modules may both compile it: their names differ, and the first one
  registered serves the launches.
* **Targets.** A launch looks for the text of the CPU's target, then for the default target, then asks the JIT.

### 4. The attribute

```lean
@[jit_precompile Float32, Float64 (d := 2, 3) (p := 1, 2)]        -- every combination
@[jit_precompile Float64 ((d, p) := (2, 1), (3, 2))]              -- tuples: these combinations
@[jit_precompile Float64 (_ := 0, 1, 2, 3)]                       -- a number computed at run time
@[jit_precompile Float64 (B := _)]                                -- accepted: compiled at run time
attribute [jit_precompile Float32, Float64 (op := .axpy) (r := 1, 2) (rowMajor := false)] updN   -- a family
@[jit_unfold]                                                     -- a helper: looked through
```

The prototype has the first, the third and the fifth form, as a command (`launch_precompile … in decl`); tuples and
`(B := _)` are designed, not built.

* The scalar and the listed values are put into the declaration, its instances are found, and the constants tagged
  `@[jit_unfold]` are unfolded down to `KernelOps.launch*`. A method of a class (`KernelElem.run`) is unfolded at its
  instance.
* **A number computed at run time needs its own form.** The kernel of `updLaunch` depends on
  `(Layout.grid2 xmap ymap).dims.length`, which is no parameter, so listing parameters is not enough. `(_ := …)`
  gives its values. It is accepted only when a kernel depends on one such number; otherwise the attribute goes on the
  family.
* **`@[csimp]` and `@[implemented_by]` are not followed.** The compiled code that they put in place of a definition
  launches an equal kernel, whose text is the same, so the table finds it. A replacement that launches a *different*
  kernel with the same result is missed; the linter and a run with `NUMLEAN_JIT=off` show it.
* **Messages** (those of the prototype):
  * "`valueLaunch` launches the kernel … which depends on [d]: list the values to compile, (d := …)";
  * "… which depends on the run-time number …: list the values to compile, (_ := …), or give the attribute to the family
    of the kernel";
  * "`updN` is a family of kernels with the open parameters [rowMajor]: list the values to compile, (rowMajor := …)";
  * "`f` launches no kernel: no call of a field of `KernelOps` is reached through the constants that are unfolded";
  * "`valueLaunch` has no parameter `e`"; "the host scalars are `Float32` and `Float64`, not `Float16`".

### 5. Typed sites

**Not for `ofFnK` and the maps; yes for the operations of `Ops/` on operands.**

* `ofFnK`: the covered entry costs 185 ns more than the typed site at `n = 1`, 5 % more at 1000 points, and is 19 %
  faster at 10⁶. That does not pay for a second trusted swap.
* `Ops/`: `upd` at `n = 1000` takes 550 ns against 205 ns on operands. NumLeanPerf's budget (no row slower by more than
  5 %) would be missed for short vectors.

`ops-once` therefore keeps one typed route: the precompiler adds to the text a second entry that takes the operands as
arguments (numbers, the storages of the buffers, their sizes), with the same test and body, and declares it as
`decl.launch_i`. The operation calls it through `implemented_by`, chosen by `KernelOps.hostScalar`, as the typed sites
of `compile_ofFn` do now. Its cost should be that of *operands* (46–68 ns), as it passes the same arguments; it was not
built. It is asked for by name (`(typed := true)`), so the trusted swaps stay few and listed.

A cheaper step that helps every launch comes first: 250 of the 445 ns are the tuples of the call site, mostly boxed
numbers and one object per buffer.

### 6. First launch

The first launch of a registered kernel prints its text to find it: 1.1 ms (`upd`), 2.5 ms (`bz`), 5.1 ms (`value`,
`d = 2`). For `value` a large part is `Host.Plan.of`, which the entry and the size of its arguments each compute.
Sharing one plan is the first fix and belongs to `launch-table`; its effect was not measured. If that is not enough, the next design is a second key, the structural hash
that the memo of the JIT computes already, with the kernel object of the module compared in place of the text.

## Corrections to the stages

* **`launch-table`**: also the nested loops of a range; the overrides of `launchPre` and `launchNewPre`; the covered
  launch of per-element kernels; one shared plan; the function that reads large integers; the test of the object
  layouts. Parameters that are small arrays depend on the representation `Rt`; until its certificate covers them they
  take the slow path.
* **`jit-precompile`**: the form `(_ := …)` and the attribute on families are needed for `Ops.update`. Budget the
  elaboration as 50 ms per kernel and scalar plus 100 ms per module.
* **`thin-ofFnK`**: needs the nested loops of `launch-table`, not typed sites. Its gate is `hostJitBench` and Lanyon
  at 1000 points and more; smaller grids lose up to 200 ns per launch. The constants `decl.jitOfFn_i` go, so the
  launch is visible in the declaration without a tag on them.
* **`thin-map`**: `loopBelow` must be set for the entry (about 400 ns), not for the typed launch (30 ns).
* **`ops-once`**: needs the typed entries of decision 5. The normalization of layouts (about 0.5–1 µs in `Ops.update`)
  costs more than the launch at small `n` and needs its own fix.

## Reproduce

```
lake build hostLaunchProtoBench
taskset -c 6 .lake/build/bin/hostLaunchProtoBench launch 10     # the table of (b)
taskset -c 6 .lake/build/bin/hostLaunchProtoBench width 3       # (c)
NUMLEAN_JIT=off .lake/build/bin/hostLaunchProtoBench first      # first launches
NUMLEAN_JIT=off .lake/build/bin/hostLaunchProtoBench check      # the registered entries serve the launches
```
