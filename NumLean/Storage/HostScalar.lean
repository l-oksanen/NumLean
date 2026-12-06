module

public import Init.Prelude
public import Init.Core

/-!
# `HostScalar R Rs`: the certificate of a host scalar

Code that is generic in the scalar `R` (`{R Rs : Type} [RealModelOps R Rs]`) launches kernels through the class
methods of its model. At `Float32` and `Float64` such a launch may run compiled C (precompiled, or compiled at run
time by the host JIT, `Kernel/Host/Jit.lean`); that C reads the storage `Rs` of the tensors as an array of IEEE
numbers of one precision. What the run-time code must know about `R` for that is **its precision, and that its
storage is the array the C reads**, and it is what a value of `HostScalar R Rs` says:

* `prec : HostPrec`: binary32 (`f32`) or binary64 (`f64`);
* `cert : HostScalar.Cert R Rs prec`: the certificate, of an opaque type without a constructor that is indexed by
  `R`, `Rs` and the precision. **Safe Lean has no value of it**: a value exists only where trusted code makes one
  (an `@[extern]`, `@[implemented_by]` or `unsafe` declaration). NumLean makes two, at `Float32` with
  `Buffer Float32` (`f32`) and at `Float64` with `Buffer Float64` (`f64`): `Scalar/Float32/Storage.lean`,
  `Scalar/Float64/Storage.lean`. Because the type is indexed by the scalar and its storage, the certificate of one
  scalar is no certificate of another.

The certificate travels in a dictionary that generic code already has: the field `hostScalar` of
`TensorKernelOps Rs R` (`Interface/TensorKernel.lean`), which `RealModelOps R Rs` extends. Its absence (`none`: `ℝ`,
a device scalar, a scalar of a user) means "the class method as it is". **No logical definition reads it**: only
the implementations (`implemented_by`) of the host's launches do (`Kernel/Host/Jit/`), and the statements about
generic code are the same at every scalar.

**What is believed** (trusted, `NumLean/TRUSTED.md`): for the two certificates NumLean makes, a value of `R` is at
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

/-- The type of the certificate that the scalar `R` with the storage `Rs` is a host float of the precision `p`
(see the module documentation). An opaque type without a constructor. -/
opaque HostScalar.CertPointed (R Rs : Type) (p : HostPrec) : NonemptyType

/-- **The certificate that the scalar `R` with the storage `Rs` is a host float of the precision `p`**: safe Lean
has no value of it (see the module documentation). -/
def HostScalar.Cert (R Rs : Type) (p : HostPrec) : Type := (HostScalar.CertPointed R Rs p).type

instance (R Rs : Type) (p : HostPrec) : Nonempty (HostScalar.Cert R Rs p) := (HostScalar.CertPointed R Rs p).property

/-- **A host scalar**: the precision of `R` and the certificate that its storage `Rs` is the array of numbers of
that precision that the C of a kernel reads (see the module documentation). -/
structure HostScalar (R Rs : Type) where
  /-- The precision. -/
  prec : HostPrec
  /-- The certificate, which only NumLean's instances at `Float32` and `Float64` make. -/
  cert : HostScalar.Cert R Rs prec

/-- **The value at the precision of a host scalar**: `f32 ()` or `f64 ()` when `o` is a host scalar of that
precision, `dflt ()` when it is `none`. The compiled code of the call sites of generic code chooses with it
(`Kernel/Host/Jit/Annotation.lean`, `Kernel/OfFn/Internal/Host.lean`); no logical definition does. -/
@[inline] def HostScalar.select {R Rs : Type} {α : Sort u} (o : Option (HostScalar R Rs)) (dflt f32 f64 : Unit → α) :
    α :=
  match o with
  | some ⟨.f32, _⟩ => f32 ()
  | some ⟨.f64, _⟩ => f64 ()
  | none => dflt ()

end NumLean
