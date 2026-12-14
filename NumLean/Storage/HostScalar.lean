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
* `cert : HostScalar.Seal R Rs prec ops arr flat`: the certificate, of an opaque type without a constructor that is
  indexed by `R`, `Rs`, the precision **and the instances** `ops : ROps R`, `arr : ArrayType Rs R`,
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

The certificate travels in a dictionary that generic code already has: the class `HasHostScalar R Rs`, a parent of
`RealModelOps R Rs` (`Scalar/Model.lean`), whose one field is an optional host scalar. Its absence (`none`: `ℝ`,
a device scalar, a scalar of a user) means "the interpreter, or the class method as it is". **No logical definition reads it**: only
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
a host float of the precision `p` (see the module documentation). An opaque type without a constructor. -/
opaque HostScalar.SealPointed (R Rs : Type) (p : HostPrec) (ops : ROps R) (arr : ArrayType Rs R)
  (flat : HasDefaultFlatRepr R Rs) : NonemptyType

/-- **The certificate that the scalar `R` with the storage `Rs`, computed with the instances `ops`, `arr`, `flat`,
is a host float of the precision `p`**: safe Lean has no value of it (see the module documentation). -/
def HostScalar.Seal (R Rs : Type) (p : HostPrec) (ops : ROps R) (arr : ArrayType Rs R)
    (flat : HasDefaultFlatRepr R Rs) : Type :=
  (HostScalar.SealPointed R Rs p ops arr flat).type

instance (R Rs : Type) (p : HostPrec) (ops : ROps R) (arr : ArrayType Rs R) (flat : HasDefaultFlatRepr R Rs) :
    Nonempty (HostScalar.Seal R Rs p ops arr flat) :=
  (HostScalar.SealPointed R Rs p ops arr flat).property

/-- **A host scalar**: the precision of `R` and the certificate that its storage `Rs` is the array of numbers of
that precision that the C of a kernel reads, and that its instances (`ROps R`, `ArrayType Rs R`,
`HasDefaultFlatRepr R Rs`, the instance arguments) are those whose arithmetic the C computes (see the module
documentation). -/
structure HostScalar (R Rs : Type) [ops : ROps R] [arr : ArrayType Rs R] [flat : HasDefaultFlatRepr R Rs] where
  /-- The precision. -/
  prec : HostPrec
  /-- The certificate, which only NumLean's instances at `Float32` and `Float64` make. -/
  cert : HostScalar.Seal R Rs prec ops arr flat

/-- **The certificate that `R`, stored in `Rs`, is a host scalar**, when it is one: `some` at `Float32` and `Float64`
with their `Buffer` storage (`Scalar/Float32/Storage.lean`, `Scalar/Float64/Storage.lean`), `none` (the default) at
every other scalar. A parent of `RealModelOps R Rs`, so code generic in the model has it with no binder of its own. No
logical definition reads it: the compiled code of the launches of the host does (`Kernel/Host/Jit/KernelOps.lean`).

The field has a default, so a model declared where the instance of its scalar is not in scope gets `none` without an
error, and its launches run the interpreter: `Tests/Scalar/HostScalar.lean` checks the models of `Float32` and
`Float64`. -/
@[hierarchy_graph algebra_ops]
class HasHostScalar (R : Type) (Rs : outParam Type) [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] where
  /-- The host scalar, if `R` is one. -/
  hostScalar : Option (HostScalar R Rs) := none

/-- **The value at the precision of a host scalar**: `f32 ()` or `f64 ()` when `o` is a host scalar of that
precision, `dflt ()` when it is `none`. The compiled code of the call sites of generic code chooses with it
(`Kernel/Host/Jit/Annotation.lean`, `Kernel/OfFn/Internal/Host.lean`); no logical definition does. -/
@[inline] def HostScalar.select {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {α : Sort u}
    (o : Option (HostScalar R Rs)) (dflt f32 f64 : Unit → α) : α :=
  match o with
  | some ⟨.f32, _⟩ => f32 ()
  | some ⟨.f64, _⟩ => f64 ()
  | none => dflt ()

end NumLean
