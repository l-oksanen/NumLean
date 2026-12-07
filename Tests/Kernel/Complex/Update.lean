/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.OpsLemmas
public meta import NumLean.Kernel.Complex.OpsLemmas
public import NumLean.Kernel.Complex.ReprLemmas
public meta import NumLean.Kernel.Complex.ReprLemmas
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# Complex tensors as `real[2]`, and the complex updates in place, on host tensors

* the correspondence of `Complex/Repr.lean` on packed host storage: `Cx.toPairs` and `Cx.ofPairs` **share the
  storage** (the addresses of the data are compared), and the round trip gives the tensor back;
* `caxpy`, `cmul`, `cscal` (`Complex/Ops.lean`) run by the interpreter on host tensors of `Complex64` and
  `Complex32`, against NumLean's `tensorAxpy`, `tensorMul`, `tensorScal` (the generic host instance), **bit for
  bit** on data that rounds: the kernels do the operations of the complex scalar in the same order;
* the axioms of the equalities with NumLean's methods.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.Update

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/--
info: 'NumLean.KernelLang.Ops.Lemmas.caxpy_eq_tensorAxpy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.caxpy_eq_tensorAxpy

/--
info: 'NumLean.KernelLang.Ops.Lemmas.toVector_caxpy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.toVector_caxpy

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cmul_eq_tensorMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cmul_eq_tensorMul

/--
info: 'NumLean.KernelLang.Ops.Lemmas.cscal_eq_tensorScal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.cscal_eq_tensorScal

/--
info: 'NumLean.KernelLang.Cx.Lemmas.getElem_toPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.getElem_toPairs

/-- Over `ℂ` (the exact model) the equality is an instance of the theorem: the storage is `Array ℂ`, the pairs
are `Array ℝ`. -/
example {q : Rank} {shape : Shape q} {n m : Nat} (a : ℂ) (xs : ℂ^[n]) (xmap : Layout shape h(n))
    (ys : ℂ^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    caxpy a xs xmap ys ymap hymap = TensorRingOps.tensorAxpy a xs xmap ys ymap hymap :=
  Ops.Lemmas.caxpy_eq_tensorAxpy a xs xmap ys ymap hymap

/-- On `Complex64` the kernel computes the `Vector` specification of `tensorAxpy`: the law of a lawful
instance, in the float model. -/
example {q : Rank} {shape : Shape q} {n m : Nat} (a : Complex64) (xs : Complex64^[n]) (xmap : Layout shape h(n))
    (ys : Complex64^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    (caxpy a xs xmap ys ymap hymap).toVector = Vector.tensorAxpy a xs.toVector xmap ys.toVector ymap hymap :=
  Ops.Lemmas.toVector_caxpy a xs xmap ys ymap hymap

/-! ### The correspondence shares the storage -/

/-- `Cx.toPairs` and `Cx.ofPairs` on packed buffers: the same storage, and the round trip is the tensor. -/
def testRepr : IO Unit := do
  let x : Complex64^[5] := t64 5 (c64 3)
  let p : Tensor (SmallTensor Float64 h(2)) (Fin 5) := Cx.toPairs x
  check (unsafe ptrAddrUnsafe p.data == ptrAddrUnsafe x.data) "Repr: Cx.toPairs copies a Buffer Complex64"
  let x' : Complex64^[5] := Cx.ofPairs p
  check (unsafe ptrAddrUnsafe x'.data == ptrAddrUnsafe x.data) "Repr: Cx.ofPairs copies a Buffer Float64"
  check (same64 x x') "Repr: the round trip changes a Complex64 tensor"
  -- the entries of the pairs are the parts
  let parts : Array UInt64 := (Array.ofFn fun i : Fin 5 => #[(Cx.re p[i]).toBits, (Cx.im p[i]).toBits]).flatten
  check (parts == bits64 x) "Repr: the pairs of a Complex64 tensor are not its parts"
  let y : Complex32^[4] := t32 4 (c32 9)
  let q : Tensor (SmallTensor Float32 h(2)) (Fin 4) := Cx.toPairs y
  check (unsafe ptrAddrUnsafe q.data == ptrAddrUnsafe y.data) "Repr: Cx.toPairs copies a Buffer Complex32"
  let y' : Complex32^[4] := Cx.ofPairs q
  check (unsafe ptrAddrUnsafe y'.data == ptrAddrUnsafe y.data) "Repr: Cx.ofPairs copies a Buffer Float32"
  check (same32 y y') "Repr: the round trip changes a Complex32 tensor"
  let parts32 : Array UInt32 := (Array.ofFn fun i : Fin 4 => #[(Cx.re q[i]).toBits, (Cx.im q[i]).toBits]).flatten
  check (parts32 == bits32 y) "Repr: the pairs of a Complex32 tensor are not its parts"

#eval testRepr

/-! ### The updates against NumLean's methods -/

/-- `caxpy`, `cmul`, `cscal` on `Complex64` for a shape, with the row-major and the column-major layouts. -/
def test64 {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let n := shape.numel
  let xs := t64 n (c64 1)
  let ys := t64 n (c64 77)
  let a : Complex64 := ⟨0.37, -1.73⟩
  let one (xmap ymap : Layout shape h(n)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    check (same64 (caxpy a xs xmap ys ymap hy) (TensorRingOps.tensorAxpy a xs xmap ys ymap hy))
      s!"Complex64 {name}, {lname}: caxpy differs from tensorAxpy"
    check (same64 (cmul xs xmap ys ymap hy) (TensorRingOps.tensorMul xs xmap ys ymap hy))
      s!"Complex64 {name}, {lname}: cmul differs from tensorMul"
    check (same64 (cscal a ys ymap hy) (TensorRingOps.tensorScal a ys ymap hy))
      s!"Complex64 {name}, {lname}: cscal differs from tensorScal"
  one (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "row/col"
  one (Layout.colMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "col/col"

/-- The same on `Complex32`. -/
def test32 {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let n := shape.numel
  let xs := t32 n (c32 1)
  let ys := t32 n (c32 77)
  let a : Complex32 := ⟨0.37, -1.73⟩
  let one (xmap ymap : Layout shape h(n)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    check (same32 (caxpy a xs xmap ys ymap hy) (TensorRingOps.tensorAxpy a xs xmap ys ymap hy))
      s!"Complex32 {name}, {lname}: caxpy differs from tensorAxpy"
    check (same32 (cmul xs xmap ys ymap hy) (TensorRingOps.tensorMul xs xmap ys ymap hy))
      s!"Complex32 {name}, {lname}: cmul differs from tensorMul"
    check (same32 (cscal a ys ymap hy) (TensorRingOps.tensorScal a ys ymap hy))
      s!"Complex32 {name}, {lname}: cscal differs from tensorScal"
  one (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "row/col"
  one (Layout.colMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "col/col"

#eval test64 h(7) "7"
#eval test64 h(2, 3) "2 x 3"
#eval test64 h(2, (3, 2)) "2 x (3 x 2)"
#eval test32 h(7) "7"
#eval test32 h(3, 4) "3 x 4"
#eval test32 h((2, 2), 3) "(2 x 2) x 3"

end NumLean.Tests.KernelLang.Cx.Update
