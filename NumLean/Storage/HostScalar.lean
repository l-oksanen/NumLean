/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.ROps
public import NumLean.Interface.ArrayType
public import NumLean.Storage.HasFlatRepr

/-!
# `HostScalar R Rs`: the certificate of a host scalar

Code that is generic in the scalar `R` (`{R Rs : Type} [RealModelOps R Rs]`) launches kernels through the class
methods of its model. At `Float32` and `Float64` such a launch may run compiled C (precompiled, or compiled at run
time by the host JIT, `Kernel/Host/Jit.lean`); that C reads the storage `Rs` of the tensors as an array of IEEE
numbers of one precision. What the run-time code must know about `R` for that is **its precision, and that its
storage is the array the C reads, and that the operations the logic computes with are those the C computes**, and
it is what a value of `HostScalar R Rs` says:

* `prec : HostPrec`: binary32 (`f32`) or binary64 (`f64`);
* `bits : R → UInt64`: the bits of a value, zero-extended, which is how a launch passes a real to the C;
* `cert : HostScalar.Seal R Rs prec bits ops arr flat`: the certificate, of an opaque type without a constructor that is
  indexed by `R`, `Rs`, the precision, the function `bits` **and the instances** `ops : ROps R`, `arr : ArrayType Rs R`,
  `flat : HasDefaultFlatRepr R Rs` (the instance arguments of `HostScalar`). **Safe Lean has no value of it**: a
  value exists only where trusted code makes one (an `@[extern]`, `@[implemented_by]` or `unsafe` declaration).
  NumLean makes two, at `Float32` with `Buffer Float32` (`f32`) and at `Float64` with `Buffer Float64` (`f64`), each
  at NumLean's own instances of the three classes: `Scalar/Float32/Storage.lean`, `Scalar/Float64/Storage.lean`.
  Because the type is indexed by the scalar, its storage and the instances, the certificate of one scalar is no
  certificate of another, and **a model whose operations or storage are not NumLean's** (an `ROps Float` whose
  `mul` adds, an `ArrayType (Buffer Float) Float` that reads the bytes otherwise) **cannot carry it**: its instances
  are not definitionally NumLean's, so the certificate does not have the type the model needs
  (`Tests/Kernel/Host/JitAttacks.lean`). The interpreter that is the logical value of a launch computes with these
  instances, and the C computes IEEE arithmetic on the bytes: the index is what makes the two the same
  computation.

The certificate reaches the launches through the class `HasHostScalar R Rs`, whose one field is an optional host scalar. **The
host's `KernelOps R` is built from it** (`Host.Jit.instKernelOpsHost`, `Kernel/Host/Jit/KernelOps.lean`): with `some` it runs compiled code,
with `none` (`ℝ`, a scalar of a user) the interpreter. Code generic in a model launches on the backend of the model,
`RealModelOps.toKernelOps` (`Kernel/Model.lean`), which holds the certificate it was built from; `HasHostScalar` is a parent of the model too, but no
launch reads it there. **No logical definition reads it**: only
the implementations (`implemented_by`) of the host's launches do (`Kernel/Host/Jit/`), and the statements about
generic code are the same at every scalar.

**What is believed** (trusted, `docs/TRUSTED.md`): for the two certificates NumLean makes, a value of `R` is at
run time a float of the precision `prec` (a `double` for `f64`, a `float` for `f32`, boxed in generic code), and a
value of `Rs` is a scalar array (`lean_sarray_cptr`) of such numbers, as `Buffer` stores them. The certificate is
not the platform of a scalar (where its code runs, a separate question): a device scalar has a platform and no host
certificate.

There are no theorems.
-/

@[expose] public section

namespace NumLean

universe u

/-- **The precision of a host scalar**: IEEE binary32 or binary64. -/
inductive HostPrec where
  /-- binary32 (`float`). -/
  | f32
  /-- binary64 (`double`). -/
  | f64
  deriving DecidableEq, Repr, Inhabited

/-- The type of the certificate that the scalar `R` with the storage `Rs` and the instances `ops`, `arr`, `flat` is
a host float of the precision `p` whose bits are `bits` (see the module documentation). An opaque type without a constructor. -/
opaque HostScalar.SealPointed (R Rs : Type) (p : HostPrec) (bits : R → UInt64) (ops : ROps R) (arr : ArrayType Rs R)
  (flat : HasDefaultFlatRepr R Rs) : NonemptyType

/-- **The certificate that the scalar `R` with the storage `Rs`, computed with the instances `ops`, `arr`, `flat`,
is a host float of the precision `p` whose bits are `bits`**: safe Lean has no value of it (see the module documentation). -/
def HostScalar.Seal (R Rs : Type) (p : HostPrec) (bits : R → UInt64) (ops : ROps R) (arr : ArrayType Rs R)
    (flat : HasDefaultFlatRepr R Rs) : Type :=
  (HostScalar.SealPointed R Rs p bits ops arr flat).type

instance (R Rs : Type) (p : HostPrec) (bits : R → UInt64) (ops : ROps R) (arr : ArrayType Rs R)
    (flat : HasDefaultFlatRepr R Rs) :
    Nonempty (HostScalar.Seal R Rs p bits ops arr flat) :=
  (HostScalar.SealPointed R Rs p bits ops arr flat).property

/-- **A host scalar**: the precision of `R` and the certificate that its storage `Rs` is the array of numbers of
that precision that the C of a kernel reads, and that its instances (`ROps R`, `ArrayType Rs R`,
`HasDefaultFlatRepr R Rs`, the instance arguments) are those whose arithmetic the C computes (see the module
documentation). -/
structure HostScalar (R Rs : Type) [ops : ROps R] [arr : ArrayType Rs R] [flat : HasDefaultFlatRepr R Rs] where
  /-- The precision. -/
  prec : HostPrec
  /-- The bits of a value, zero-extended to 64 bits: what the C of a kernel reads for a real parameter. A field, so that code
  specialized at a scalar has it as one instruction, without a box. -/
  bits : R → UInt64
  /-- The certificate, which only NumLean's instances at `Float32` and `Float64` make. -/
  cert : HostScalar.Seal R Rs prec bits ops arr flat

/-- **The certificate that `R`, stored in `Rs`, is a host scalar**, when it is one: `some` at `Float32` and `Float64`
with their `Buffer` storage (`Scalar/Float32/Storage.lean`, `Scalar/Float64/Storage.lean`), `none` (the default) at
every other scalar. What the host's `KernelOps R` is built from (`Host.Jit.instKernelOpsHost`, `Kernel/Host/Jit/KernelOps.lean`). No
logical definition reads it: the compiled code of the launches of the host does.

It is a parent of `RealModelOps R Rs`, but the launches of code generic in the model follow the backend of the model (`toKernelOps`), not this
parent: to change what they run, set `toKernelOps`. The field has a default, so a model declared where the instance of its scalar is not in
scope gets `none` here without an error: `Tests/Scalar/HostScalar.lean` checks, for `Float32` and `Float64`, this parent and the host scalar of the
backend. -/
@[hierarchy_graph algebra_ops]
class HasHostScalar (R : Type) (Rs : outParam Type) [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] where
  /-- The host scalar, if `R` is one. -/
  hostScalar : Option (HostScalar R Rs) := none

end NumLean
