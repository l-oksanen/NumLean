module

public import NumLean.Kernel.IR.KFun

/-!
# Unsigned integers with modular arithmetic: `u32` and `u64`

`Ty.uint false` is Lean's `UInt32` and `Ty.uint true` is `UInt64`, in every model. Unlike `int` (the mathematical
integers, with a machine width chosen per launch), their width is part of the type and their arithmetic wraps, on
the host and on the device alike: hashes, random number generators and bit manipulation are written with them.

Every operation is a **primitive** (`Prim`): its meaning is the Lean operation and its tag is the C expression.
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
def ubin (name tag32 tag64 : String) (f32 : UInt32 → UInt32 → UInt32) (f64 : UInt64 → UInt64 → UInt64) :
    (b : Bool) → Prim [.uint b, .uint b] (.uint b)
  | false => { name := name, tag := tag32, spec := fun xs => f32 xs.1 xs.2.1 }
  | true => { name := name, tag := tag64, spec := fun xs => f64 xs.1 xs.2.1 }

/-- A comparison on both widths. -/
def ucmp (name tag : String) (f32 : UInt32 → UInt32 → Bool) (f64 : UInt64 → UInt64 → Bool) :
    (b : Bool) → Prim [.uint b, .uint b] .bool
  | false => { name := name, tag := tag, spec := fun xs => f32 xs.1 xs.2.1 }
  | true => { name := name, tag := tag, spec := fun xs => f64 xs.1 xs.2.1 }

namespace Lib

/-- `a + b` modulo the width. -/
def uadd {b : Bool} := ubin "uadd" "({0} + {1})" "({0} + {1})" (· + ·) (· + ·) b
/-- `a - b` modulo the width. -/
def usub {b : Bool} := ubin "usub" "({0} - {1})" "({0} - {1})" (· - ·) (· - ·) b
/-- `a * b` modulo the width. -/
def umul {b : Bool} := ubin "umul" "({0} * {1})" "({0} * {1})" (· * ·) (· * ·) b
/-- `a / b`, and `0` when `b = 0`. -/
def udiv {b : Bool} :=
  ubin "udiv" "(({1}) == 0 ? ({1}) : ({0}) / ({1}))" "(({1}) == 0 ? ({1}) : ({0}) / ({1}))" (· / ·) (· / ·) b
/-- `a % b`, and `a` when `b = 0`. -/
def umod {b : Bool} :=
  ubin "umod" "(({1}) == 0 ? ({0}) : ({0}) % ({1}))" "(({1}) == 0 ? ({0}) : ({0}) % ({1}))" (· % ·) (· % ·) b
/-- Bitwise and. -/
def uand {b : Bool} := ubin "uand" "({0} & {1})" "({0} & {1})" (· &&& ·) (· &&& ·) b
/-- Bitwise or. -/
def uor {b : Bool} := ubin "uor" "({0} | {1})" "({0} | {1})" (· ||| ·) (· ||| ·) b
/-- Bitwise exclusive or. -/
def uxor {b : Bool} := ubin "uxor" "({0} ^ {1})" "({0} ^ {1})" (· ^^^ ·) (· ^^^ ·) b
/-- Shift left by `b` modulo the width. -/
def ushl {b : Bool} := ubin "ushl" "({0} << (({1}) & 31u))" "({0} << (({1}) & 63ul))" (· <<< ·) (· <<< ·) b
/-- Shift right by `b` modulo the width. -/
def ushr {b : Bool} := ubin "ushr" "({0} >> (({1}) & 31u))" "({0} >> (({1}) & 63ul))" (· >>> ·) (· >>> ·) b

def ult {b : Bool} := ucmp "ult" "({0} < {1})" (fun x y => decide (x < y)) (fun x y => decide (x < y)) b
def ule {b : Bool} := ucmp "ule" "({0} <= {1})" (fun x y => decide (x ≤ y)) (fun x y => decide (x ≤ y)) b
def ueq {b : Bool} := ucmp "ueq" "({0} == {1})" (fun x y => x == y) (fun x y => x == y) b
def une {b : Bool} := ucmp "une" "({0} != {1})" (fun x y => x != y) (fun x y => x != y) b

/-- `u32(i)`: the integer modulo `2^32`. -/
def u32 : Prim [.int] (.uint false) where
  name := "u32"
  tag := "((uint)({0}))"
  spec xs := UInt32.ofNat ((xs.1 : Int) % 4294967296).toNat

/-- `u64(i)`: the integer modulo `2^64`. -/
def u64 : Prim [.int] (.uint true) where
  name := "u64"
  tag := "((ulong)({0}))"
  spec xs := UInt64.ofNat ((xs.1 : Int) % 18446744073709551616).toNat

/-- `int(u)`: the value as an integer. Its range is `[0, 2^32)` or `[0, 2^64)`. -/
def int : {b : Bool} → Prim [.uint b] .int
  | false =>
    { name := "int", tag := "((I)({0}))"
      spec := fun xs => ((xs.1 : UInt32).toNat : Int)
      range := fun _ => some ⟨0, 4294967295⟩
      range_sound := by
        intro R _ Rt _ v rs _
        have h := (v ⟨0, by decide⟩ : UInt32).toNat_lt
        exact ⟨by show (0 : Int) ≤ ((v ⟨0, _⟩ : UInt32).toNat : Int); omega,
          by show (((v ⟨0, _⟩ : UInt32).toNat : Nat) : Int) ≤ 4294967295; omega⟩ }
  | true =>
    { name := "int", tag := "((I)({0}))"
      spec := fun xs => ((xs.1 : UInt64).toNat : Int)
      range := fun _ => some ⟨0, 18446744073709551615⟩
      range_sound := by
        intro R _ Rt _ v rs _
        have h := (v ⟨0, by decide⟩ : UInt64).toNat_lt
        exact ⟨by show (0 : Int) ≤ ((v ⟨0, _⟩ : UInt64).toNat : Int); omega,
          by show (((v ⟨0, _⟩ : UInt64).toNat : Nat) : Int) ≤ 18446744073709551615; omega⟩ }

/-- `ureal(u)`: the value as a real (rounded, on floats). -/
def ureal : {b : Bool} → Prim [.uint b] .real
  | false => { name := "ureal", tag := "((T)({0}))", spec := fun xs => litNatVal (xs.1 : UInt32).toNat }
  | true => { name := "ureal", tag := "((T)({0}))", spec := fun xs => litNatVal (xs.1 : UInt64).toNat }

/-- `widen(u)`: a `u32` as a `u64`. -/
def widen : Prim [.uint false] (.uint true) where
  name := "widen"
  tag := "((ulong)({0}))"
  spec xs := (xs.1 : UInt32).toUInt64

/-- `narrow(u)`: a `u64` modulo `2^32`. -/
def narrow : Prim [.uint true] (.uint false) where
  name := "narrow"
  tag := "((uint)({0}))"
  spec xs := (xs.1 : UInt64).toUInt32

end Lib

end NumLean.KernelLang
