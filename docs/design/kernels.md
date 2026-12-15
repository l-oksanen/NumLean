# The kernel language: decisions and open items

What `NumLean/Kernel/` is, folder by folder, is the module docstring of `NumLean/Kernel.lean`; how a tensor operation
reaches compiled code (the dispatch, tuning, threads, fall-backs, devices) is `docs/design/overview.md`, "Kernels and
backends". This document holds what neither says: the decisions behind the design, with their reasons and the
alternatives that were rejected, and what is still open. It condenses the plans of the port (November 2026); their
history is in git.

Measurements: `docs/performance/host.md` (the host: generic loops, compiled kernels, the dispatch, OpenBLAS, threads)
and `docs/performance/device.md` (the generated kernels on a GPU against hand-written ones).

## Principles

* **A launch is logically the reference semantics.** Every launch of compiled code is equal, as a function, to
  `Kernel.evalTensor`; the one trusted statement of the host is `Host.Compiled.trustedCall` (`NumLean/TRUSTED.md`).
  A backend implements `KernelOps R`, whose laws say the same, so a backend is lawful by construction.
* **`LawfulTensorRingOps` is not wanted on the real floats.** A kernel-backed instance promises
  `LawfulRoundingTensorRingOps` only, so kernels may fuse (`fma`) and choose the order of additions. The complex
  dispatches of the host compute the specification exactly and are swapped in by `@[csimp]`.
* **Performance first, correctness by proof.** Where a fact is needed for fast code (a range, an in-bounds load),
  the caller proves it rather than the kernel checking it at run time (see "Primitives with preconditions").
* **No `-march=native`** in the lakefile: `-mfma -ffp-contract=off`. The wide tiles of the matrix product are
  chosen at run time (`@[kernel_extern (wide := …)]`).
* **One integer analysis** (`Machine/`). A kernel that it cannot bound is an error of `@[kernel_extern]` on the host;
  the interval analysis of NumLeanKernel was dropped.

## Tuning tables

* **A tuning table is like a compiler flag.** It is fixed when NumLean is built (a literal constant,
  `Kernel/Host/Tuning/Built.lean`): one build computes the same bits in every run; two builds may differ in the
  last bits, within the rounding bounds. Nothing is tuned inside a pure call: tuning is a separate program
  (`lake exe numleanTune`) that writes a file. A table read when the program starts was rejected: it allowed a proof
  of `False` by `native_decide` from two modules built under two settings (NumLeanNativeFalse).
* **Every backend tunes itself, per device.** A backend owns the type of its table (keys and variants); the files,
  the settings (`NUMLEAN_TUNING_<BACKEND>`, else `NUMLEAN_TUNING`: `default`, `native` or a path) and the command line
  are shared (`Kernel/TuningFiles.lean`). The `default` tables make no claim of bit-exactness across machines.
* **The key includes the shape of a call**: the method, the class of its layouts (`fast`, `strided`, `many`,
  `other`) and its work. A floor per method decides a small call by one comparison.
* **Schedules change no bit.** The threads of a launch are a schedule of the table; every group runs exactly once
  on one thread, so `NUMLEAN_THREADS` changes the speed only.
* `TensorRingOps` stays a fixed class (a user may give a higher-priority hand-tuned instance); it is not derived
  from the generic launch.

## Finding compiled code: the registry `HasCode`

The obstacle is the identity of a kernel at run time: `Kernel` has no decidable equality (a primitive holds its
meaning as a function). Three ways were considered:

1. **A static registry, by instance search** (chosen). `@[kernel_extern]` on `X` declares
   `HasCode X Float64 := ⟨some X.host64⟩` (and `HasFamilyCode` for a family); a launch takes `[HasCode k R]`, whose
   default instance has no code (`Kernel/Host/Compiled/Registry.lean`). No new trust, no cost at run time.
2. A table keyed by the C text, filled by `@[kernel_extern]` and by a JIT on a miss: the same trust read differently,
   but the text of every kernel must be computed once per kernel. Not done instead of 1; **built later on top of
   it** (branch `lane/host-jit`, 2026-12): the table by the C text, the JIT on a miss, a disk cache, and generic code
   at `Float32`/`Float64` reaching compiled code (`Kernel/Host/Jit/`, `docs/design/host-jit.md`).
3. Pointer equality on kernels: rejected, not a function of the logical value.

Consequences, accepted:

* **No sharing between call sites.** Two call sites that make equal kernels (`compile_map`) declare two constants and
  compile twice.
* **Code generic in the scalar gets no compiled code from the registry.** At a generic `R` instance search finds no
  `HasCode k R`, and Lean's specialiser does not search instances again at `Float32`/`Float64`. Compiled code is
  found where the scalar is concrete at the call site (the maps); for `Tensor.ofFnK` and `ElemKernel.run` at any scalar, and
  the generic maps above their floor, the JIT of way 2 closes the gap (or `@[jit_precompile]` compiles them with the module).
* A kernel compiled at a call site exists only in the C of that module: `#eval` of it in the same module fails with
  "could not find native implementation".
* **`TensorKernelOps` stays** as the backend's dispatch: on the host the generic loops at a generic scalar (the
  host's `KernelOps` is the interpreter, at `Float32`/`Float64` the JIT, whose first launch compiles: removing the
  class would slow every generic caller), on a device the
  kernels of the language. The code of a tree is an argument of `Tensor.map` (`map_code`), not of the class.

## `Tensor.ofFnK` and `compile_ofFn`

* **A meta-program, not an `apply_rulesets` search**: it has to be fast. The extension points are the step lemmas
  (one per construct, `Kernel/OfFn/Internal/Rules.lean`) and `@[kernel_rewrite]` equations, through which a library
  hands its own loops to the translator.
* `Tensor.ofFn` is unchanged; **`Tensor.ofFnK`** is the kernel version (`ofFnK f = ofFn f`), chosen explicitly by the
  caller. A launch has a fixed cost (break-even around 10–15 elements), so small `ofFn`s keep the plain loop.
* `compile_ofFn` makes the kernel, its operands and the proof, and no code: the launch is that of every kernel (`ElemKernel.run`
  through `KernelOps R`), so its code comes from `@[jit_precompile]` on the declaration or from the JIT.
* Encodings: a scalar is itself; a natural `n` is `(n : Int)`; an index `t` is `((toFin t).val : Int)`; a decidable
  `p` is `decide p`. A pair index is kept as its components until a load needs its position. Small tensors of a
  literal shape are scalarized (one node per component), `let`s of them are one local `real[s]`, and sums keep
  NumLean's order (`unrolledSum`), so results are bit-identical to `ofFn`.
* New scalar functions are added as primitives (`tanh` is `Lib.tanh`), never translated through others, which would
  change the bits.
* **A power `x ^ n` with a literal `n : Nat` is one node, `runa (.npow n)`**, not the products: at a generic `R`
  `MonoidOps.npow` is data, and `x ^ 2 = x * x` is a law (`LawfulRoundingROps.npow_two`) that the translation, which
  assumes only the operations, does not have, so the node keeps the meaning `x ^ n`. The emitters
  print it as the float scalars compute it (`Lower.npowC`, the same cases as `Float64.powNat` and `Float32.powNat`):
  `1`, `x`, `x * x`, `x * x * x` for `n ≤ 3`, `pow(x, n)` above (`pow` is a built-in of the host dialect, so the
  host prints `powf` at `Float32`), so a kernel at `Float64` or `Float32` agrees with `ofFn` bit for bit. The trees
  of `compile_map` have the node too (`MapExpr.npow n`, and `RealMapExpr.npow n` for the real parts of a complex
  map), lowered to `RUn.npow`. Write `x ^ 2` in the body of `Tensor.ofFnK`, `map`, `zipWith` or a real part of
  `cmap`, not `x * x`: it is one use of `x` for automatic differentiation. Not yet a power of a complex value
  (see "Open").

## Primitives with preconditions

Motivation: computing the cell of a point, `cell = ⌊ξ⌋` with `ξ ∈ [0, B)`, with **one bare conversion** in the
generated code, no clamp, no bisection; the integer range of `cell` (needed for machine integers and for unchecked
loads) comes from a proof the caller gives at the launch.

* **`Prim.pre?`**: a primitive may have a precondition. **The semantics stays total**: a call whose precondition fails
  still has the value `f.spec xs` in the reference and every proof; only compiled code is promised to agree, and only
  under the precondition. The range rule and the text of the library operation (`LibOp.Pre`) are sound under it.
* **`Lib.floorIn lo hi`**: one meaning, the exact floor `ROps.floorInt`, with two texts: a truncation `(int)x` when
  `0 ≤ lo`, a truncation and a correction when `lo < 0`. The bounds are Lean literals, so both analyses use them; a
  run-time `hi` only if a kernel needs it. `(int)` then a widening, not `(int64_t)`: the 32-bit conversion is packed
  below AVX-512DQ.
* **The launch obligation `Kernel.CallsPre` is eager**: every call of an evaluated expression counts, both sides of
  a `select`, because the bound analysis and the machine semantics evaluate both. A call that holds only on some
  inputs goes under a statement `if`.
* **Separate launches with a proof** (`runAtPre`, `runPre`, `runInPlacePre`, `runAtIn`, `KernelOps.launchPre`); the
  launches without a proof run the semantics, with the reason, for a kernel with preconditions. An auto-param on the
  existing launches was rejected: every launch would reduce `hasPre` of its kernel during elaboration, and it fails
  for a family with a variable member.
* **`trustedCall` takes `CallsPre` in its type** (an erased argument), so that a future launch that forgets the check
  does not compile, instead of being undefined behaviour in C.
* `CallsPre` is its own definition, parallel to `Prog.GuardedLoadsInBounds`, not a generalisation of `Expr.GLoads`.
* `runAtIn` also takes the caller's in-bounds proofs in place of the bounds tests, for launches whose bounds the
  analysis cannot find.
* **From a proof about points to the obligation**, two routes: when every preconditioned call is on a load of an
  input buffer, `@[kernel_extern]` emits `X.callsPre_of_loads` (one hypothesis per buffer); for an argument computed
  in the kernel, the author proves a short lemma from `ElemKernel.Lemmas.callsPre_toKernel` (the worked example is
  `g2pA_callsPre`, `Benchmarks/Kernel/Host/CellIndexBenchmark.lean`).
* Rejected: a clamped `floorIntClamp lo hi` (a `min`/`max` per axis for a proved fact, and it hides bugs: a point
  outside its block snaps to the boundary cell); a floor by bisection (`log2 B` selects per axis); a host pass that
  computes the cells into an `int` buffer (5–10 times the kernel); a run-time check of the precondition per launch
  (kept only as a `Decidable` helper for tests, `Machine/InBoundsDecidable.lean`).
* Trusted, as for `fma` and `tanh`: the texts of `truncI32` and `floorI32` compute `ROps.floorInt x` at `Float32` and
  `Float64` whenever `LibOp.Pre` holds. The conversion does not depend on the rounding mode or on flush-to-zero.

## Parallel host kernels

* NumLean's own pool (`c/numlean_par.c`): fork-join, launch slots with generations, a budget of threads, futex
  parking, `pthread_atfork`, topology from sysfs. Cache affinity: a fixed range per participant and the same worker
  per index (an update of 17–67 MB on 16 threads ran 3 times faster than with one shared counter).
* The team of a memory-bound launch grows with its work (`Host.teamPer`); compute-bound kernels use the end point of
  `gemm`. The dispatch takes the compiled kernel when several threads run a call (`Host.parWorth`).
* The matrix product chooses by regime: packed panels of `B` while `B` fits in a share of the L3 cache of a domain,
  row blocks beyond.
* A worker spins about twice the average of its own idle times below 200 µs, else 2 µs: a fixed 50 µs had the same
  speed and burnt a seventh of the CPU after long gaps.
* Measured and rejected: the serial text inline in the driver of a parallel kernel (1 % at `n = 64` for twice the
  C); recruiting from the caller's L3 domain and pinning the workers (up to 1.57 times for teams of one domain on
  cached data, but 0.72 for team 8 at `n = 512`).

## Device kernels

A device backend (NumLeanOpenCL) gives `KernelOps (CL K)`, prints `Kernel.toOpenCL` once per kernel, and takes
NumLean's structures `tensorRingOpsByLanes` and `Cx.tensorRingOpsLanes` over it, with their rounding theorems. The
rule for speeding them up: where a body changes, **a new operation stands next to the old one**, proved to be the same
tensor in every model (`X_eq`); the structures take the new one and re-prove their laws by rewriting, and the old
operations and their theorems stay (the host proves its compiled operations equal to them by name). Fresh outputs
that a launch provably covers (`Kernel.Covers`) are not filled. Details and numbers: `docs/performance/device.md`.

## Open

* **NumLeanOpenCL and preconditions**: its `launch`/`launchNew` must refuse a kernel with `hasPre` (semantics with a
  message) and override `launchPre`/`launchNewPre` with its compiled text, before SciLeanAMR runs a `floorIn` kernel
  on a device. Also open: `Family.runAtPre`/`runAtIn` (add with a caller); `sub_floorIn_exact` needs a law that small
  integers cast exactly.
* **Threads**: the cost per entry of a launch (a column-major update through two axes is bound by its walk, not by
  memory); a tuner for the schedules other than the matrix product's; the fork-join cost of the pool at 16 threads
  (5–9 µs against 2 µs for OpenMP); launches not on the pool (the complex gather, the untiling of the strips, the
  complex products below a strip, `gemmBatch`, the reductions). Sums and dot products by a fixed number of groups,
  so that their bits change once and then not with the threads. Recruiting by domain for launches that do not get
  the full team.
* **The host's complex map-reductions** (`cmapMax`, `cmapSum`) run NumLean's loops; only `maxEntry`, `minEntry` have
  compiled folds on the host.
* **The device's complex `cmapSum`** (its tree is a body of statements, so the lanes need an update by a statement),
  the fold of the maximum by segments (2.7–3.2 times the hand-written tree), the fused complex matrix-vector product
  (`docs/performance/device.md`, "Open").
* **`compile_ofFn`**: the rest of the fixed cost (the run-time test whose bounds are known by typing, the zero fill);
  the direct launch for kernels with buffers of integers; small tensors at non-literal indices, ranks above 2,
  small-tensor `let`s inside loop bodies, vector loads; other leaf index types (`Idx`, `FinHTuple`); the compile time
  of `@[kernel_extern]` (~650 ms per kernel, mostly generated Lean text and `rfl` checks); reverse mode.
* **More variants per tuning key** (tile sizes of `gemm`, lanes of the reductions), and the host tuner inside the
  library (it uses the layouts of `Benchmarks/Kernel/Host/TableLayouts.lean`).
* **NumLeanAD on a device**: its device test imports the former `NumLeanKernelOpenCL` and is not ported.
* **`Ty.width` and `Ty.outWidth`** are two widths of an element type; one should go.
* **The 32-bit index text** computes an index with the wrap of the semantics and is not vectorised; the host runs the
  64-bit text (`docs/performance/host.md`, "The integers of the C").
* **`AddZeroExact`** is a hypothesis of the rounding theorems of `Ring/`; it could be a field of
  `LawfulRoundingROps`, which every instance can prove.
* `copyGather`, `copySliceSelf`, `swapSliceSelf` and the complex `TensorType` run NumLean's loops.
* **Powers** (`RUn.npow`, `MapExpr.npow`): a power of a complex value `z ^ n` has no node (`ComplexMapExpr`, and
  `compile_ofFn` at a complex scalar): the IR has no complex power, and the translation has no law
  `z ^ 2 = z * z` (`LawfulRoundingRCOps.npow_two`), so it needs a complex node (`Cx` lanes) printed as
  `Complex64.powNat` computes it. An integer
  exponent `x ^ (k : Int)` is not translated by `compile_ofFn` or `compile_map`. On the host, `x ^ (k : Int)` with a
  negative literal `k` does not fold when Lean compiles it (`Int.neg` of a literal stays a closed constant): a
  branch at run time before `pow`, where `x ^ (-1)` could be `1 / x`.
