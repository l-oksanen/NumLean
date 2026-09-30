module

public import NumLean.Data.Scalars.Complex64.Complex64Vector
public import NumLean.Interfaces.VectorType.Basic

@[expose] public section

namespace NumLean

open Complex64Vector

instance : VectorType Complex64Vector Complex64 where
  toVector := Complex64Vector.toVector
  fromVector := Complex64Vector.ofVector
  left_inv := Complex64Vector.ofVector_toVector
  right_inv := Complex64Vector.toVector_ofVector
  emptyWithCapacity c := Complex64Vector.emptyWithCapacity c
  get xs i h := xs.get i h
  get_spec := by intros; simp [Complex64Vector.toVector]
  set xs i x h := Complex64Vector.ofVector ((Complex64Vector.toVector xs).set i x h)
  set_spec _ _ _ _ := Complex64Vector.toVector_ofVector _
  pop := Complex64Vector.pop
  pop_spec := Complex64Vector.toVector_pop
  replicate := Complex64Vector.replicate
  replicate_spec := Complex64Vector.toVector_replicate
  swap xs i j hi hj := Complex64Vector.ofVector
    (((Complex64Vector.toVector xs).set i ((Complex64Vector.toVector xs)[j]'hj) hi).set j
      ((Complex64Vector.toVector xs)[i]'hi) hj)
  swap_spec _ _ _ _ _ := Complex64Vector.toVector_ofVector _
  push := Complex64Vector.push
  push_spec := Complex64Vector.toVector_push
  append xs ys := Complex64Vector.ofVector
    ((Complex64Vector.toVector xs).append (Complex64Vector.toVector ys))
  append_spec _ _ := Complex64Vector.toVector_ofVector _

end NumLean
