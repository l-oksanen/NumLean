# The platform of a scalar

`NumLean/Scalar/Platform.lean`, `NumLean/Scalar/PlatformLemmas.lean`; tests `Tests/Scalar/Platform.lean`,
`Tests/IR/PlatformIR.lean`.

## Design and why

Tomáš, 2026-12-06: host and device implementations may need different kernels (different performance
characteristics), so code must be able to choose by platform; and when a theorem is stated at the reals it must
have to be proved for all platforms.

* `inductive Platform | cpu | gpu`. No case for the reals.
* `class HasPlatform (R : Type) where platform : Platform`: the platform is data of the scalar, a parent of
  `RealModelOps R Rs`, so `{R Rs} [RealModelOps R Rs]` is enough to select. The complex scalars select by their
  real scalar `R` (`ComplexModelOps R K Ks` has the real model as an instance argument): no second field, no
  diamond.
* Instances: `Float32`, `Float64` are `cpu`. At `ℝ` the platform is `Platform.undetermined :=
  Classical.choice ⟨.cpu⟩`, a `noncomputable def`: no code (so `native_decide` cannot read it, unlike an
  `opaque`), and the logic cannot prove it equal to `cpu` or to `gpu`. `ℂ` selects by `ℝ`.
* `Platform.select R (cpu := a) (gpu := b) : α` (`α : Sort u`), `@[macro_inline]` as `ite`: lazy in both branches.
  At a known scalar it is `rfl` the branch and the compiled code has no test and no code of the other branch; in
  code generic in the model it is one read of the dictionary and a branch (`Tests/IR/PlatformIR.lean`).
* Consequence: a theorem at `ℝ` (or generic in a lawful model) about code that selects is stuck until both branches
  are proved. `rfl`, `decide`, `simp` with the unfolding and a proof of the `cpu` branch alone all fail
  (`Tests/Scalar/Platform.lean`, under `#guard_msgs`).
* The precision is not part of the platform (`ROps.machinePrec`; on the host-jit branch, the host certificate).

## Rules for automation

User code selects only through `Platform.select`, never by a `match` on `platform R`, so the automation needs
rules for one function. Every rule about a selection takes both branches; the only way to drop one is a proof of
the platform (`select_of_cpu h`, `select_of_gpu h`), which exists at the floats and not at `ℝ`.

* Cases: `Platform.Lemmas.select_eq` (both branches equal `c`, each under `platform R = .cpu/.gpu`),
  `select_cases` (a property of both branches), the tactic `split_platform [with h]` (two goals `cpu`, `gpu`, the
  selections by `R` rewritten to the branch, the hypothesis on the platform in context; it closes neither goal).
* `simp`: `select_self`, `select_select_left`, `select_select_right`, `select_apply`, `select_float64`,
  `select_float32`, `platform_float64`, `platform_float32`; `@[congr] select_congr` (so `simp` rewrites in both
  branches, each with the hypothesis on the platform, and `select_self` closes a selection whose branches it made
  equal).
* Pushing through: `apply_select`, `select_apply`, `select_fun`, `comp_select`, `select_comp`.
* `fun_prop`: `continuous_select`, `continuousAt_select`, `differentiable_select`, `differentiableAt_select`, for
  `fun x => Platform.select R (f x) (g x)`. No `Measurable` rule: NumLean does not import measure theory.

## What NumLeanOpenCL must add

`instance : HasPlatform (CL K) := ⟨.gpu⟩` at its device scalars (`CLFloat32`, `CLFloat64`, and the real scalars of
`CLComplex32`, `CLComplex64`). Its two `RealModelOps` instances, at `CL Float32` and `CL Float64` (`NumLeanOpenCL/Data/Model.lean`), take
the parent `HasPlatform` from these by instance search, with no field to write. The field `toKernelOps` they must set
(`docs/design/kernels.md`, "The backend of a model").

## What NumLeanAD needs

`data_synth` / `fun_trans` rules for `Platform.select` that take both branches: the derivative (`fderiv`,
`revFDeriv`, …) of `fun x => Platform.select R (f x) (g x)` is `Platform.select R (D f) (D g)` under the
differentiability of both branches, and the `data_synth` goals likewise with one goal per branch. Proof pattern:
`select_fun` and `select_cases` (as the `fun_prop` rules in `PlatformLemmas.lean`).

## Instances that differ per platform today

These are not changed by this node (they are instances, not selections):

* `TensorRingOps`: at `Float64`/`Float32` the dispatch of the host (`KernelLang.Host.tensorRingOpsAuto64/32`:
  the loops or the compiled kernels, which fuse and reorder); at the device scalars NumLeanOpenCL's kernels
  (`instTensorRingOpsCLFloat64`, …: lane reductions, tiles). **Their algorithms are never read at `ℝ`**: at `ℝ`
  the instance is the generic loops on `Array ℝ`, and its laws are exact, so the order of a reduction is
  invisible there. A theorem at `ℝ` does not cover them; what covers them is the rounding instances.
* `KernelOps`: host and device backends, the field `toKernelOps` of the model. A launch equals the reference semantics (`launch_eq`), so the
  algorithm is in the kernel, not in the backend: this one holds no per-platform algorithm. The element-wise maps and their
  reductions (`Kernel/Map.lean`) are launches through it, the reductions in the order of their law on every platform.

The selection is for the code that is written once and wants a different algorithm per platform *and* a theorem
at `ℝ` that covers both; the instances above get neither.

## The host-jit branch

The host certificate of `lane/host-jit` is about the storage and the precision of the machine code of one kernel
(what the compiled C may assume). It is not this class: a scalar has one platform; a kernel has a certificate.
`lane/host-jit` also changes the parents of `RealModelOps`; this node adds exactly one parent (`HasPlatform R`,
first in the list) and no instance field, so the merge is a one-line union.

## Questions for Tomáš (taken as recommended)

* Name of the class: `HasPlatform R` (as `HasFlatRepr`), field `platform`, exported so that `platform R` reads.
* The class is a parent of `RealModelOps` (decided by the manager); the platform of a complex scalar is the one
  of its real scalar, with no instance `HasPlatform K` at the complex scalars.
