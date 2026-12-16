/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Run.MultiOut
public meta import Tests.Kernel.Run.MultiOut
public import Tests.Kernel.Host.Floor
public meta import Tests.Kernel.Host.Floor

/-!
# Kernels registered by a module (`kernel_precompile`)

The kernels of `Tests/Kernel/Host/JitRegister.lean`, and their launches by code generic in the scalar:

* `stencil` for the default target only, at both scalars;
* `wide` for the targets `avx512f` and `avx2,fma` only: a CPU with neither has no code for it;
* `MultiOut.pair`, two outputs;
* `floorLoad 0 16`, whose primitive has a precondition;
* `elementary`, elementary functions of constants, and `elementaryJit`, the same not registered;
* `bare`, which is not registered.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitRegister

open NumLean NumLean.KernelLang NumLean.Tensor

/-- A sum of three neighbours. -/
def stencil : ElemKernel .real := kernel% (a : real) [x] => return a * (x[gid - 1] + x[gid] + x[gid + 1])

/-- A square and a sum. -/
def wide : ElemKernel .real := kernel% [x] => return x[gid] * x[gid] + 0.5

/-- A kernel that no module registers. -/
def bare : ElemKernel .real := kernel% [x] => return x[gid] - 0.25

/-- Elementary functions of constants, the function chosen by the entry: at `Float32` the C compiler of Lean computes a
built-in such as `__builtin_cosf(0.85f)` in double precision, which is not the value of `cosf`. -/
def elementary : ElemKernel .real := kernel% [x] =>
  let mut v := exp(6.2)
  if gid % 6 == 1 then v := cos(0.85)
  if gid % 6 == 2 then v := sin(0.68)
  if gid % 6 == 3 then v := log(1.7)
  if gid % 6 == 4 then v := tanh(0.43)
  if gid % 6 == 5 then v := cos(2.3)
  return x[gid] * v

/-- The function that `elementary` computes; no module registers it, so its launch asks the JIT. -/
def elementaryJit : ElemKernel .real := kernel% [x] =>
  let mut v := exp(6.2)
  if gid % 6 == 1 then v := cos(0.85)
  if gid % 6 == 2 then v := sin(0.68)
  if gid % 6 == 3 then v := log(1.7)
  if gid % 6 == 4 then v := tanh(0.43)
  if gid % 6 == 5 then v := cos(2.3)
  return v * x[gid]

/-- `c * x[i]` for `c` the number `(p + 1) q`: a family of kernels with two numbers known at run time. -/
def scaleBy (p q : Nat) : ElemKernel .real where
  sig := { params := [], bufs := [.real] }
  body := .ret (.rbin .mul (.litNat ((p + 1) * q)) (.load .here .gid))

kernel_precompile stencil at Float64, Float32
kernel_precompile wide at Float64 (target "avx2,fma")
kernel_precompile elementary at Float32, Float64
kernel_precompile MultiOut.pair, Floor.floorLoad 0 16 at Float64

/--
error: kernel_precompile: no launch looks for the target `fma,avx2`; the targets are `avx512f`, `avx2,fma`, and the default one without `(target …)`
-/
#guard_msgs in
kernel_precompile bare at Float64 (target "fma,avx2")

-- what a CPU looks up: every target that it runs, the widest first
#guard Host.Jit.targetsOf (fun _ => true) == ["avx512f", "avx2,fma", ""]
#guard Host.Jit.targetsOf (· == "avx2,fma") == ["avx2,fma", ""]
#guard Host.Jit.targetsOf (fun _ => false) == [""]

/-- info: kernel_precompile: `stencil` at NumLean.Float64 is registered already -/
#guard_msgs in
kernel_precompile stencil at Float64

/-- error: kernel_precompile: the host scalars are `Float32` and `Float64`, not `UInt8` -/
#guard_msgs in
kernel_precompile stencil at UInt8

/--
error: kernel_precompile: not a kernel:
  42
-/
#guard_msgs in
kernel_precompile (42 : Nat) at Float64

variable {R Rs : Type} [RealModelOps R Rs]

/-- The launch of `stencil`. -/
@[noinline] def stencilG {n : Nat} (a : R) (x : R^[n]) : R^[n] := stencil.run (a, ()) (AnyBuf.ofTensor x, ()) (Fin n)

/-- The launch of `wide`. -/
@[noinline] def wideG {n : Nat} (x : R^[n]) : R^[n] := wide.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- The launch of `elementary`. -/
@[noinline] def elementaryG {n : Nat} (x : R^[n]) : R^[n] := elementary.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- The launch of `elementaryJit`. -/
@[noinline] def elementaryJitG {n : Nat} (x : R^[n]) : R^[n] := elementaryJit.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- The launch of `bare`. -/
@[noinline] def bareG {n : Nat} (x : R^[n]) : R^[n] := bare.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- Counts a call (the counter `3` of the JIT, which nothing else uses) and gives `x`. -/
unsafe def countedImpl {α : Type} (n : α) : α := unsafeBaseIO do Host.Jit.countAdd 3; pure n

/-- `n`; at run time the call is counted: how often a family of kernels is built. -/
@[implemented_by countedImpl, noinline] def counted {α : Type} (n : α) : α := n

/-- The launch of `scaleBy p q` through `Kernel.memo`. -/
@[noinline] def scaleByG (p q : Nat) {n : Nat} (x : R^[n]) : R^[n] :=
  (scaleBy p q).run () (AnyBuf.ofTensor x, ()) (Fin n)
    (K := Kernel.memo (fun (p, q) => (scaleBy (counted p) q).toKernel) (p, q)) (hK := rfl)

/-- The launch of `floorLoad 0 16` without a proof of the precondition of its primitive. -/
@[noinline] def floorG {n : Nat} (x : R^[n]) : R^[n] := (Floor.floorLoad 0 16).run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- The launch of `floorLoad 0 16` with a proof that every entry of `x` has its floor in `[0, 16)`, into a fresh output
(`KernelOps.launchNewPre`). -/
@[noinline] def floorPreG {n : Nat} (x : R^[n])
    (h : (Floor.floorLoad 0 16).toKernel.CallsPre (R := R) ()
      (Ins.views (Floor.floorLoad 0 16).sig.bufs (AnyBuf.ofTensor x, ())) [n]) : R^[n] :=
  let ops : KernelOps R := inferInstance
  let k := Floor.floorLoad 0 16
  let y : Outs R [n] := (ops.launchNewPre k.toKernel () (AnyBuf.ofTensor x, ()) [n] [n] false
    (ElemKernel.Lemmas.independent_toKernel k () (Ins.views k.sig.bufs (AnyBuf.ofTensor x, ())) [n] n) nofun h).val
  y.1

/-- The same from the contents of `init` (`KernelOps.launchPre`). -/
@[noinline] def floorPreFrom {n : Nat} (x init : R^[n])
    (h : (Floor.floorLoad 0 16).toKernel.CallsPre (R := R) ()
      (Ins.views (Floor.floorLoad 0 16).sig.bufs (AnyBuf.ofTensor x, ())) [n]) : R^[n] :=
  let ops : KernelOps R := inferInstance
  let k := Floor.floorLoad 0 16
  let y : Outs R [n] := (ops.launchPre k.toKernel () (AnyBuf.ofTensor x, ()) [n] [.fresh n] (init, ())
    (ElemKernel.Lemmas.independent_toKernel k () (Ins.views k.sig.bufs (AnyBuf.ofTensor x, ())) [n] n)
    ⟨trivial, List.nodup_nil⟩ h).val
  y.1

end NumLean.Tests.KernelLang.Host.JitRegister
