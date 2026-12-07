/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Batteries

@[expose] public section

/-!
# NumLean next to all of Batteries

Regression test for name clashes: a module importing `NumLean` together with all of `Batteries`
must build. NumLean declares no root names that Batteries uses (`ByteArray.size_set`, `Float.ofBits_toBits`, the
`UnpackedFloat` lemmas `pack_unpack`, `Sign.toBitVec_ofBitVec`, ...): `Batteries.Data.ByteArray` and
`Batteries.Data.Float.Lemmas` declare names of the same kind, and a clash would make every file
importing both fail with "environment already contains". Only `Batteries` is imported here,
not all of `Mathlib`: only NumLean's own Mathlib modules have prebuilt objects.

The bit-pattern facts (`Float.ofBits_toBits`, `Float.toBits_inj`) are Batteries'; NumLean states
none of them itself, so the examples below use them through the root names.
-/

namespace NumLean.Tests.BatteriesCompat

open NumLean

/-- Batteries' round trip, used through the root name. -/
example (x : Float) : Float.ofBits x.toBits = x := Float.ofBits_toBits x

example (x : Float32) : Float32.ofBits x.toBits = x := Float32.ofBits_toBits x

/-- Batteries' injectivity of `toBits`. -/
example : Function.Injective Float.toBits := fun _ _ h => Float.toBits_inj.mp h

/-- NumLean's `ByteArray` lemma, under `open NumLean`. -/
example (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    bs.set i v h = bs.set! i v := ByteArray.set_eq_set! bs i v h

/-- Batteries' `ByteArray.size_set`. -/
example (bs : ByteArray) (i : Fin bs.size) (v : UInt8) : (bs.set i v).size = bs.size :=
  _root_.ByteArray.size_set bs i v

end NumLean.Tests.BatteriesCompat
