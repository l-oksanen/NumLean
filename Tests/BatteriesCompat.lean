module

public import NumLean
public import Batteries

@[expose] public section

/-!
# NumLean next to all of Batteries

Regression test for name clashes: a module importing `NumLean` together with all of `Batteries`
must build. NumLean used to declare `ByteArray.size_set` and `Float.ofBits_toBits` (and the
`UnpackedFloat` lemmas `pack_unpack`, `Sign.toBitVec_ofBitVec`, ...) at the root, where
`Batteries.Data.ByteArray` and `Batteries.Data.Float.Lemmas` declare names of the same kind, so every
file importing both failed with "environment already contains". Only `Batteries` is imported here,
not all of `Mathlib`: only NumLean's own Mathlib modules have prebuilt objects.
-/

namespace NumLean.Tests.BatteriesCompat

open NumLean

/-- Batteries' round trip, used through the root name. -/
example (x : Float) : Float.ofBits x.toBits = x := Float.ofBits_toBits x

example (x : Float32) : Float32.ofBits x.toBits = x := Float32.ofBits_toBits x

/-- NumLean's injectivity, proved from the round trip. -/
example : Function.Injective Float.toBits := Float.toBits_injective

/-- NumLean's `ByteArray` lemma, under `open NumLean`. -/
example (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    bs.set i v h = bs.set! i v := ByteArray.set_eq_set! bs i v h

/-- Batteries' `ByteArray.size_set`. -/
example (bs : ByteArray) (i : Fin bs.size) (v : UInt8) : (bs.set i v).size = bs.size :=
  _root_.ByteArray.size_set bs i v

/-- Batteries' generic round trip next to NumLean's model version. -/
example (x : Float.Model) : Float.Model.ofBits x.toBits = x := Float.Model.ofBits_toBits x

end NumLean.Tests.BatteriesCompat
