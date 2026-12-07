/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.CodeLemmas

/-!
# The registry of compiled code: `HasCode` and `HasFamilyCode`

Compiled code is found **statically, by instance search** (`docs/design/kernels.md`, "Finding compiled code"):

* `Host.HasCode k R`: the compiled code of the kernel `k` at the scalar `R`, or none. `@[kernel_extern]` on a kernel
  constant `X` (`Host/Extern/Attr.lean`) declares `instance : HasCode X R` (`X.toKernel` for a store or per-element kernel)
  with its code `X.host32`, `X.host64`;
* `Host.HasFamilyCode fam R`: the compiled members of a family of kernels (`Host.Family fam R`).
  `@[kernel_extern (members := n)]` on a family `X : Nat → Kernel` declares `instance : HasFamilyCode X R`;
* **the default instances** (`HasCode.none`, `HasFamilyCode.none`, low priority): no code. A launch that takes the
  registry runs the semantics, or its caller's generic code, when instance search finds nothing else.

So the code of a kernel is found where the kernel is a constant at the call site (the library's kernels; the kernels
that `compile_ofFn` and `map_code` declare at a call site at `Float32`/`Float64`). **Known gap, accepted:** code that
is generic in the scalar `R` gets the default instance (instance search runs where the code is elaborated, and the
specialiser does not search again at `Float32`). Two call sites that make equal kernels make two constants and
compile twice (no sharing between call sites).

The launches through the registry, each logically the launch of the kernel (`Host/Compiled/RegistryLemmas.lean`):

* `Host.launch k params ins gdims init h`: `Kernel.run k` (the compiled code when the registry has it, the
  semantics otherwise);
* `Host.launchInPlace k params ins gdims j h hs`: `Kernel.runInPlace k`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Host

/-- **The compiled code of the kernel `k` at the scalar `R`**, or none: the registry of compiled code, filled by
`@[kernel_extern]`. -/
class HasCode (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ROps R] : Type 2 where
  /-- The compiled code, if any. -/
  code : Option (Code k R)

/-- **No compiled code**: the default of the registry. -/
instance (priority := low) HasCode.none (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ROps R] : HasCode k R :=
  ⟨Option.none⟩

/-- **The compiled members of the family of kernels `fam` at the scalar `R`**: the registry of compiled families,
filled by `@[kernel_extern (members := n)]`. -/
class HasFamilyCode (fam : Nat → Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ROps R] : Type 2 where
  /-- The compiled members. -/
  family : Family fam R

/-- **No compiled member**: the default of the registry. -/
instance (priority := low) HasFamilyCode.none (fam : Nat → Kernel) (R : Type) {Rs : Type}
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ROps R] :
    HasFamilyCode fam R :=
  ⟨Family.nil⟩

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch of the kernel `k` through the registry**: its compiled code when the registry has it, the
semantics otherwise (`Kernel.run k`: `Host.Lemmas.launch_eq`). -/
@[inline] def launch (k : Kernel) [c : HasCode k R] (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  match c.code with
  | some c => c.run params ins gdims init h
  | Option.none => semantics (fun _ => "a launch through the registry (`Host.launch`)")
      (fun _ => "the kernel has no compiled code at this scalar: no `@[kernel_extern]` declaration gives it " ++
        "(instance resolution found the default `HasCode.none`; a call site that is generic in the scalar finds " ++
        "only the default)")
      fun _ => k.evalTensor params ins gdims init

/-- **The update in place of the kernel `k` through the registry**: its compiled code when the registry has it,
the semantics otherwise (`Kernel.runInPlace k`: `Host.Lemmas.launchInPlace_eq`). -/
@[inline] def launchInPlace (k : Kernel) [c : HasCode k R] (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size) :=
  match c.code with
  | some c => c.runInPlace params ins gdims j h hs
  | Option.none => semantics (fun _ => "a launch through the registry (`Host.launchInPlace`)")
      (fun _ => "the kernel has no compiled code at this scalar: no `@[kernel_extern]` declaration gives it " ++
        "(instance resolution found the default `HasCode.none`; a call site that is generic in the scalar finds " ++
        "only the default)")
      fun _ => k.evalTensor params ins gdims (ins.get j).tensor

end Host

end NumLean.KernelLang
