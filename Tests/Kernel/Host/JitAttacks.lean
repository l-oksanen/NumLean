module

public import NumLean
public meta import NumLean

/-!
# The host JIT: what a user cannot do

Elaboration-time checks (no group to run) of the attack list of the host JIT (`ai/notes/host_jit.md`):

* **the certificate of a host scalar cannot be made**: `HostScalar.Seal R Rs p` has no constructor; the certificates
  of NumLean (`hostCert64`, `hostCert32`) are of one scalar, one storage and one precision each, so they certify no
  other (`UInt64` stored in `Buffer UInt64`, `Float64` at binary32);
* **a certificate from `Classical.choice`** (the type is `Nonempty`) is noncomputable: no compiled code can hold it,
  so no instance that runs can carry it;
* **`@[jit_precompile …]`** names only the host scalars, and on a declaration that exists already it is an error
  (it would have no effect);
* **the linter** `linter.numlean.jitSites` warns at a generic `Tensor.ofFnK` without the attribute, and is quiet
  with it;
* **`#check_jit_keys`**: the literal keys of the typed call sites are the keys of their kernels.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitAttacks

open NumLean NumLean.Tensor NumLean.KernelLang

/-! ### The certificate -/

/--
error: Type mismatch
  hostCert64
has type
  HostScalar.Seal Float64 (Buffer Float64) HostPrec.f64
but is expected to have type
  HostScalar.Seal UInt64 (Buffer UInt64) HostPrec.f64
-/
#guard_msgs in
example : HostScalar.Seal UInt64 (Buffer UInt64) .f64 := hostCert64

/--
error: Type mismatch
  hostCert64
has type
  HostScalar.Seal Float64 (Buffer Float64) HostPrec.f64
but is expected to have type
  HostScalar.Seal Float64 (Buffer Float64) HostPrec.f32
-/
#guard_msgs in
example : HostScalar.Seal Float64 (Buffer Float64) .f32 := hostCert64

/--
error: `Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
def forged : HostScalar UInt64 (Buffer UInt64) := ⟨.f64, Classical.choice inferInstance⟩

/-! ### The attribute -/

variable {R Rs : Type} [RealModelOps R Rs]

/-- A generic per-element kernel, elaborated without the attribute. -/
def late {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] + x[i]

/--
error: `@[jit_precompile]` on `NumLean.Tests.KernelLang.Host.JitAttacks.late`, which is elaborated already: the attribute is read while the body is elaborated, so it must be written on the declaration itself
-/
#guard_msgs in
attribute [jit_precompile Float64] late

/--
error: `@[jit_precompile]`: the host scalars are `Float32` and `Float64`, not `UInt8`
-/
#guard_msgs in
@[jit_precompile UInt8]
def wrongScalar {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] + x[i]

/-! ### The linter -/

/--
warning: `Tensor.ofFnK` in `NumLean.Tests.KernelLang.Host.JitAttacks.unannotated` launches the kernel language at a scalar that is a variable without code precompiled at the host scalars: at `Float32` and `Float64` its first launch compiles it (the JIT). Precompile it with `@[jit_precompile Float32, Float64]` on the declaration, or justify it with `set_option linter.numlean.jitSites false in`
-/
#guard_msgs in
set_option linter.numlean.jitSites true in
def unannotated {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]

#guard_msgs in
set_option linter.numlean.jitSites true in
@[jit_precompile Float64, Float32]
def annotated {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i]

/-! ### The literal keys -/

/--
info: #check_jit_keys: the literal keys of the 3 call sites are the keys of their kernels
-/
#guard_msgs in
#check_jit_keys

end NumLean.Tests.KernelLang.Host.JitAttacks
