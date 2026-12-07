/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.OpsLemmas
public meta import NumLean.Kernel.Complex.OpsLemmas
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Helpers of the tests of the complex kernels

Deterministic complex data at `Complex64` and `Complex32` (`c64`, `c32`: parts with many digits, so that every
product and sum rounds; `e64`, `e32`: small integers, so that the arithmetic is exact), and comparison bit for bit
of two host tensors (`same64`, `same32`: the bits of the real and of the imaginary part of every entry).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- A complex number with rounding parts. -/
def c64 (seed i : Nat) : Complex64 := ⟨f64 (i * 3 + seed), f64 (i * 5 + seed + 1000)⟩
/-- A complex number with rounding parts. -/
def c32 (seed i : Nat) : Complex32 := ⟨f32 (i * 3 + seed), f32 (i * 5 + seed + 1000)⟩

/-- A complex number with small integer parts: sums and products of a few of them are exact. -/
def e64 (seed i : Nat) : Complex64 :=
  ⟨Float.ofNat ((i * 7 + seed) % 13) - 6, Float.ofNat ((i * 5 + seed + 3) % 11) - 5⟩
/-- A complex number with small integer parts: sums and products of a few of them are exact. -/
def e32 (seed i : Nat) : Complex32 :=
  ⟨Float32.ofNat ((i * 7 + seed) % 13) - 6, Float32.ofNat ((i * 5 + seed + 3) % 11) - 5⟩

/-- A host tensor of `n` complex numbers. -/
def t64 (n : Nat) (f : Nat → Complex64) : Complex64^[n] := Tensor.ofFn fun i => f i.val
/-- A host tensor of `n` complex numbers. -/
def t32 (n : Nat) (f : Nat → Complex32) : Complex32^[n] := Tensor.ofFn fun i => f i.val

/-- The bits of the parts of the entries. -/
def bits64 {n : Nat} (x : Complex64^[n]) : Array UInt64 :=
  x.data.toArray.flatMap fun z => #[z.re.toBits, z.im.toBits]
/-- The bits of the parts of the entries. -/
def bits32 {n : Nat} (x : Complex32^[n]) : Array UInt32 :=
  x.data.toArray.flatMap fun z => #[z.re.toBits, z.im.toBits]

/-- Two host tensors hold the same bits. -/
def same64 {n : Nat} (x y : Complex64^[n]) : Bool := bits64 x == bits64 y
/-- Two host tensors hold the same bits. -/
def same32 {n : Nat} (x y : Complex32^[n]) : Bool := bits32 x == bits32 y

/-- Two complex numbers have the same bits. -/
def sameZ64 (z w : Complex64) : Bool := z.re.toBits == w.re.toBits && z.im.toBits == w.im.toBits
/-- Two complex numbers have the same bits. -/
def sameZ32 (z w : Complex32) : Bool := z.re.toBits == w.re.toBits && z.im.toBits == w.im.toBits

end NumLean.Tests.KernelLang.Cx
