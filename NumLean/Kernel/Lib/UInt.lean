/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.KFun

/-!
# Unsigned integers with modular arithmetic: `u32` and `u64`

`Ty.uint false` is Lean's `UInt32` and `Ty.uint true` is `UInt64`, in every model. Unlike `int` (the mathematical
integers, with a machine width chosen per launch), their width is part of the type and their arithmetic wraps, on
the host and on the device alike: hashes, random number generators and bit manipulation are written with them.

Every operation is a **primitive** of the library (`Prim` with `lib`, a `LibOp`): its meaning is the Lean operation
and its text (`LibOp.tag`) is the C expression.
The tags make the C operations total where C leaves them undefined, so that they agree with Lean's:

* `/` and `%` by zero give `0` and the dividend (`UInt32`'s `x / 0 = 0`, `x % 0 = x`);
* a shift is by the amount modulo the width.

Conversions: `u32(i)` and `u64(i)` reduce an `int` modulo the width; `int(u)` is the value as an `int`, with the
range `[0, 2^32)` or `[0, 2^64)` for the integer analysis (so a launch that converts a `u32` to an `int` uses
64-bit machine integers, and one that converts a `u64` runs the semantics: narrow it first); `ureal(u)` is the
value as a real; `widen` and `narrow` go between the widths.

The front end maps the operators `+ - * / %`, the comparisons and `&&& ||| ^^^ <<< >>>` on unsigned operands to
these primitives, and finds the conversions by name in this namespace.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- A binary operation on both widths. -/
def ubin (name : String) (op : UBin) : (b : Bool) → Prim [.uint b, .uint b] (.uint b)
  | false => { name := name, spec := fun xs => op.eval32 xs.1 xs.2.1, lib := some (.ubin op false) }
  | true => { name := name, spec := fun xs => op.eval64 xs.1 xs.2.1, lib := some (.ubin op true) }

/-- A comparison on both widths. -/
def ucmp (name : String) (op : UCmp) : (b : Bool) → Prim [.uint b, .uint b] .bool
  | false => { name := name, spec := fun xs => op.eval32 xs.1 xs.2.1, lib := some (.ucmp op false) }
  | true => { name := name, spec := fun xs => op.eval64 xs.1 xs.2.1, lib := some (.ucmp op true) }

namespace Lib

/-- `a + b` modulo the width. -/
def uadd {b : Bool} := ubin "uadd" .add b
/-- `a - b` modulo the width. -/
def usub {b : Bool} := ubin "usub" .sub b
/-- `a * b` modulo the width. -/
def umul {b : Bool} := ubin "umul" .mul b
/-- `a / b`, and `0` when `b = 0`. -/
def udiv {b : Bool} := ubin "udiv" .div b
/-- `a % b`, and `a` when `b = 0`. -/
def umod {b : Bool} := ubin "umod" .mod b
/-- Bitwise and. -/
def uand {b : Bool} := ubin "uand" .and b
/-- Bitwise or. -/
def uor {b : Bool} := ubin "uor" .or b
/-- Bitwise exclusive or. -/
def uxor {b : Bool} := ubin "uxor" .xor b
/-- Shift left by `b` modulo the width. -/
def ushl {b : Bool} := ubin "ushl" .shl b
/-- Shift right by `b` modulo the width. -/
def ushr {b : Bool} := ubin "ushr" .shr b

def ult {b : Bool} := ucmp "ult" .lt b
def ule {b : Bool} := ucmp "ule" .le b
def ueq {b : Bool} := ucmp "ueq" .eq b
def une {b : Bool} := ucmp "une" .ne b

/-- `u32(i)`: the integer modulo `2^32`. -/
def u32 : Prim [.int] (.uint false) where
  name := "u32"
  lib := some .u32
  spec xs := UInt32.ofNat ((xs.1 : Int) % 4294967296).toNat

/-- `u64(i)`: the integer modulo `2^64`. -/
def u64 : Prim [.int] (.uint true) where
  name := "u64"
  lib := some .u64
  spec xs := UInt64.ofNat ((xs.1 : Int) % 18446744073709551616).toNat

/-- `int(u)`: the value as an integer. Its range is `[0, 2^32)` or `[0, 2^64)`. -/
def int : {b : Bool} → Prim [.uint b] .int
  | false =>
    { name := "int", lib := some (.toInt false)
      spec := fun xs => ((xs.1 : UInt32).toNat : Int)
      range := fun _ => some ⟨0, 4294967295⟩
      range_sound := by
        intro R _ Rt _ v rs _ _
        have h := (v ⟨0, by decide⟩ : UInt32).toNat_lt
        exact ⟨by show (0 : Int) ≤ ((v ⟨0, _⟩ : UInt32).toNat : Int); omega,
          by show (((v ⟨0, _⟩ : UInt32).toNat : Nat) : Int) ≤ 4294967295; omega⟩ }
  | true =>
    { name := "int", lib := some (.toInt true)
      spec := fun xs => ((xs.1 : UInt64).toNat : Int)
      range := fun _ => some ⟨0, 18446744073709551615⟩
      range_sound := by
        intro R _ Rt _ v rs _ _
        have h := (v ⟨0, by decide⟩ : UInt64).toNat_lt
        exact ⟨by show (0 : Int) ≤ ((v ⟨0, _⟩ : UInt64).toNat : Int); omega,
          by show (((v ⟨0, _⟩ : UInt64).toNat : Nat) : Int) ≤ 18446744073709551615; omega⟩ }

/-- `ureal(u)`: the value as a real (rounded, on floats). -/
def ureal : {b : Bool} → Prim [.uint b] .real
  | false => { name := "ureal", spec := fun xs => litNatVal (xs.1 : UInt32).toNat, lib := some (.ureal false) }
  | true => { name := "ureal", spec := fun xs => litNatVal (xs.1 : UInt64).toNat, lib := some (.ureal true) }

/-- `widen(u)`: a `u32` as a `u64`. -/
def widen : Prim [.uint false] (.uint true) where
  name := "widen"
  lib := some .widen
  spec xs := (xs.1 : UInt32).toUInt64

/-- `narrow(u)`: a `u64` modulo `2^32`. -/
def narrow : Prim [.uint true] (.uint false) where
  name := "narrow"
  lib := some .narrow
  spec xs := (xs.1 : UInt64).toUInt32

end Lib

end NumLean.KernelLang
