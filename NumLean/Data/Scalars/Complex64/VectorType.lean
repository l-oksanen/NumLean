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
  set xs i x h := Complex64Vector.set xs i x h
  set_spec := Complex64Vector.toVector_set
  pop := Complex64Vector.pop
  pop_spec := Complex64Vector.toVector_pop
  replicate := Complex64Vector.replicate
  replicate_spec := Complex64Vector.toVector_replicate
  swap xs i j hi hj := Complex64Vector.swap xs i j hi hj
  swap_spec := Complex64Vector.toVector_swap
  push := Complex64Vector.push
  push_spec := Complex64Vector.toVector_push
  append := Complex64Vector.append
  append_spec := Complex64Vector.toVector_append

end NumLean
