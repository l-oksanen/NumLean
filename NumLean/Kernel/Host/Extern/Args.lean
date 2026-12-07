/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Buffers

/-!
# The arguments of a compiled kernel, read from a launch

One function per kind of argument of the `extern` of a kernel (`Host.Arg`, `Host/Extern/Text.lean`): it reads the
argument from the parameters `Env R ts` and the inputs `Ins R Γ` of a launch. `@[kernel_extern]` writes the call
of the `extern` with them, one application per argument, so nothing about the layout of these tuples is known to
the C: the accessors are ordinary Lean, compiled by Lean, and they allocate nothing.

* `Host.bufReal`, `Host.bufI32`, `Host.bufU32`, `Host.bufU64`: the storage of the input buffer `i` (no copy). An
  input that is not stored that way gives an empty storage; the test of a launch (`Host/Test.lean`) has excluded
  it. `Host.bufReal … skip` with `skip = true` gives the empty storage: the input that an update in place stores
  to is not passed a second time (the launch would then hold it twice, and the C would have to copy it);
* `Host.bufSize`, `Host.bufDim`: the number of elements and the extent of an axis of the input buffer `i`;
* `Host.paramReal`, `Host.paramInt`, `Host.paramU32`, `Host.paramU64`, `Host.paramBool`: the parameter `i`, or
  its component `c`.

`Host.Release` is the argument `#6` of the `extern`: what the C releases before it runs. Proof obligation kept
here: `Host.Lemmas.release_eq`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The storage of a buffer of reals or of small arrays of reals (no copy); `d` for a buffer of integers. -/
def AnyBuf.hostReal (d : Rs) : {τ : Ty} → AnyBuf R τ → Rs
  | _, .scalar _ x => x.data
  | _, .array _ x => x.data
  | _, _ => d

/-- The host storage of a buffer of integers, when it is of 32-bit signed integers; else an empty one. -/
def IntStore.hostI32 : IntStore → Buffer Int32
  | .host (.i32 b) => b
  | _ => default

/-- The host storage of a buffer of integers, when it is of 32-bit unsigned integers; else an empty one. -/
def IntStore.hostU32 : IntStore → Buffer UInt32
  | .host (.u32 b) => b
  | _ => default

/-- The host storage of a buffer of integers, when it is of 64-bit unsigned integers; else an empty one. -/
def IntStore.hostU64 : IntStore → Buffer UInt64
  | .host (.u64 b) => b
  | _ => default

/-- The storage of a buffer of integers, through `f`; `d` for a buffer of reals. A match on the buffer, so
that nothing is allocated. -/
def AnyBuf.hostStore (f : IntStore → α) (d : α) : {τ : Ty} → AnyBuf R τ → α
  | _, .ints st _ _ _ _ => f st
  | _, .u32s st _ _ => f st
  | _, .u64s st _ _ => f st
  | _, _ => d

namespace Host

/-- **Something a call of the C holds and releases before it runs**: a value of any type. -/
structure Held : Type 1 where
  /-- The type of the value. -/
  {α : Type}
  /-- The value. -/
  val : α

/-- **What a call of the C releases before it runs** (the argument `#6` of the `extern` of a kernel,
`Host/Extern/Text.lean`): the tuple of the inputs of a launch that reads its arguments from that tuple, or nothing. For
the logic it carries no information: any two values are equal (`Host.Lemmas.release_eq`; it is `Squash`), so two
calls that differ in it are the same call. For the compiled code it is the value itself (the tuple, which the C
releases) or a scalar (which the C leaves alone). -/
abbrev Release : Type 1 := Squash Held

/-- Release the value `a` (the tuple of the inputs) before the C runs. -/
@[inline] def Release.of {α : Type} (a : α) : Release := Squash.mk ⟨a⟩

/-- Nothing to release: the caller holds no tuple. -/
@[inline] def Release.none : Release := Squash.mk ⟨()⟩

/-- **Any two values of `Host.Release` are equal.** (Kept here: the equations of the calls on the operands that
`@[kernel_extern]` proves, `X.callP…_eq`, are this.) -/
theorem Lemmas.release_eq (a b : Release) : a = b := Subsingleton.elim a b

/-- **The storage of the input buffer `i`**, of reals or of small arrays of reals; `d` when `skip` is set, when
there is no such input or when it is a buffer of integers. -/
def bufReal (d : Rs) : (Γ : List Ty) → Ins R Γ → (i : Nat) → (skip : Bool) → Rs
  | [], _, _, _ => d
  | _ :: _, ins, 0, skip => if skip then d else ins.1.hostReal d
  | _ :: Γ, ins, i + 1, skip => bufReal d Γ ins.2 i skip

/-- **The storage of the input buffer `i`**, of `int` stored as 32-bit signed integers. -/
def bufI32 : (Γ : List Ty) → Ins R Γ → (i : Nat) → Buffer Int32
  | [], _, _ => default
  | _ :: _, ins, 0 => ins.1.hostStore IntStore.hostI32 default
  | _ :: Γ, ins, i + 1 => bufI32 Γ ins.2 i

/-- **The storage of the input buffer `i`**, of `u32`. -/
def bufU32 : (Γ : List Ty) → Ins R Γ → (i : Nat) → Buffer UInt32
  | [], _, _ => default
  | _ :: _, ins, 0 => ins.1.hostStore IntStore.hostU32 default
  | _ :: Γ, ins, i + 1 => bufU32 Γ ins.2 i

/-- **The storage of the input buffer `i`**, of `u64`. -/
def bufU64 : (Γ : List Ty) → Ins R Γ → (i : Nat) → Buffer UInt64
  | [], _, _ => default
  | _ :: _, ins, 0 => ins.1.hostStore IntStore.hostU64 default
  | _ :: Γ, ins, i + 1 => bufU64 Γ ins.2 i

/-- **The number of elements of the input buffer `i`** (`0` when there is none). -/
def bufSize : (Γ : List Ty) → Ins R Γ → (i : Nat) → USize
  | [], _, _ => 0
  | _ :: _, ins, 0 => ins.1.size.toUSize
  | _ :: Γ, ins, i + 1 => bufSize Γ ins.2 i

/-- **The extent of the axis `a` of the input buffer `i`** (`1` for an axis it does not have). -/
def bufDim : (Γ : List Ty) → Ins R Γ → (i a : Nat) → USize
  | [], _, _, _ => 1
  | _ :: _, ins, 0, a => (ins.1.dims.getD a 1).toUSize
  | _ :: Γ, ins, i + 1, a => bufDim Γ ins.2 i a

/-- **The `real` parameter `i`**, or the component `c` of the small array of reals that the parameter `i` is
(`0` otherwise). -/
def paramReal : (ts : List Ty) → Env R ts → (i c : Nat) → R
  | [], _, _, _ => 0
  | .real :: _, ρ, 0, _ => ρ.1
  | .arr s :: _, ρ, 0, c => if h : c < s.numel then SmallTensor.getFlat (ρ.1 : SmallTensor R s) ⟨c, h⟩ else 0
  | _ :: _, _, 0, _ => 0
  | _ :: ts, ρ, i + 1, c => paramReal ts ρ.2 i c

/-- **The `int` parameter `i`**, or the component `c` of the small array of integers that the parameter `i` is,
as a 64-bit integer (the test of a launch has checked that it fits; `0` for a parameter of another type). -/
def paramInt : (ts : List Ty) → Env R ts → (i c : Nat) → Int64
  | [], _, _, _ => 0
  | .int :: _, ρ, 0, _ => Int64.ofInt ρ.1
  | .iarr s :: _, ρ, 0, c =>
    if h : c < s.numel then Int64.ofInt (SmallTensor.getFlat (ρ.1 : SmallTensor Int s) ⟨c, h⟩) else 0
  | _ :: _, _, 0, _ => 0
  | _ :: ts, ρ, i + 1, c => paramInt ts ρ.2 i c

/-- **The `u32` parameter `i`** (`0` for a parameter of another type). -/
def paramU32 : (ts : List Ty) → Env R ts → (i : Nat) → UInt32
  | [], _, _ => 0
  | .uint false :: _, ρ, 0 => ρ.1
  | _ :: _, _, 0 => 0
  | _ :: ts, ρ, i + 1 => paramU32 ts ρ.2 i

/-- **The `u64` parameter `i`** (`0` for a parameter of another type). -/
def paramU64 : (ts : List Ty) → Env R ts → (i : Nat) → UInt64
  | [], _, _ => 0
  | .uint true :: _, ρ, 0 => ρ.1
  | _ :: _, _, 0 => 0
  | _ :: ts, ρ, i + 1 => paramU64 ts ρ.2 i

/-- **The `bool` parameter `i`**, `1` or `0` (`0` for a parameter of another type). -/
def paramBool : (ts : List Ty) → Env R ts → (i : Nat) → UInt8
  | [], _, _ => 0
  | .bool :: _, ρ, 0 => if (ρ.1 : Bool) then 1 else 0
  | _ :: _, _, 0 => 0
  | _ :: ts, ρ, i + 1 => paramBool ts ρ.2 i

end Host

end NumLean.KernelLang
