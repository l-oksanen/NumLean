/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public import Tests.Kernel.Lib.Examples.Update
public meta import Tests.Kernel.Lib.Examples.Update

/-!
# A store kernel of small arrays, in place

`StoreKernel (.vec 2)`: a store kernel whose values are `real[2]`, and `StoreKernel.runInPlaceArr`: the launch
that stores into its input buffer of `real[2]`.

* `updV`: `y[yo + i ys] := y[yo + i ys] * a + x[i]` on vectors of two reals, component by component;
* `updV_independent`: the launch is independent when the stride is not zero
  (`StoreKernel.Lemmas.independent_of_injW`);
* `updV_inPlace`: the launch may store into `y` (`StoreKernel.Lemmas.inPlace_of_own`, by unfolding the bodies:
  `y` is loaded at the destination of the slot only);
* `updInto`: the update of a tensor of `real[2]`, one launch (`StoreKernel.runInPlaceArr`);
* `getElem_updInto`: its element at the destination of a work item is the value the work item computes, in every
  model and on every backend (`StoreKernel.Lemmas.getElem_runInPlaceArr_dest`);
* the same store kernel into a fresh output (`StoreKernel.runNew`), read as small arrays;
* a store kernel of reals (`StoreKernel`, the element type `real`): its launch against its specification
  `StoreKernel.evalSeq`, computed in Lean;
* `run`: on host tensors against plain loops.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.StoreArr

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang
open NumLean.Tests.KernelLang.Examples

/-- `y[yo + i ys] := y[yo + i ys] * a + x[i]` on `real[2]`, component by component. Buffers: `y`, then `x`. -/
def updV : StoreKernel (.vec 2) where
  sig := { params := [.vec 2, .int, .int], bufs := [.vec 2, .vec 2] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there .here))))
    (.ibin .mul .gid (.param (.there (.there (.there (.there .here)))))))
  -- `y[loc] * a + x[gid]`
  val := .ret (.vbin .add (.vbin .mul (.load .here (.param (.there .here))) (.param (.there (.there .here))))
    (.load (.there .here) .gid))

section Theorems

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The destination of the work item `i`. -/
theorem updV_destAt (a : SmallTensor R h(2)) (yo ys : Int) (y x : BufView R (.vec 2)) (n : Grid) (i s : Nat) :
    updV.destAt (R := R) (a, (yo, (ys, ()))) (y, (x, ())) n i s = yo + (i : Int) * ys := rfl

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **The launch is independent** when the stride is not zero. -/
theorem updV_independent (a : SmallTensor R h(2)) (yo ys : Int) (hys : ys ≠ 0) (y x : BufView R (.vec 2))
    (n : Grid) (m : Nat) : updV.Independent (R := R) (a, (yo, (ys, ()))) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_injW _ _ _ _ _ fun i s i' s' _ hs _ hs' he => ?_
  have hc : ∀ j, updV.countAt (R := R) (a, (yo, (ys, ()))) (y, (x, ())) n j = 1 := fun _ => rfl
  rw [hc] at hs hs'
  rw [updV_destAt, updV_destAt] at he
  have : (i : Int) * ys = (i' : Int) * ys := by omega
  exact ⟨by exact_mod_cast Int.eq_of_mul_eq_mul_right hys this, by omega⟩

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **The launch may store into `y`**: the bodies load `y` at the destination of the slot only. -/
theorem updV_inPlace (a : SmallTensor R h(2)) (yo ys : Int) (y x : BufView R (.vec 2)) (n : Grid) (m : Nat) :
    updV.InPlaceW (R := R) (a, (yo, (ys, ()))) (y, (x, ())) n m (Ty.vec 2).outWidth 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_) <;>
    simp [updV, Body.Loads, Expr.Loads, Expr.eval, Var.idx, Env.get]

/-- `y[i] := y[i] * a + x[i]` on a tensor of `real[2]`, into the storage of `y`: one launch. -/
def updInto [KernelOps R] {m : Nat} (a : SmallTensor R h(2)) (y x : Tensor (SmallTensor R h(2)) (Fin m)) :
    Tensor (SmallTensor R h(2)) (Fin m) :=
  updV.runInPlaceArr (a, ((0 : Int), ((1 : Int), ()))) (AnyBuf.ofTensorArr y, (AnyBuf.ofTensorArr x, ())) m .here
    (updV_independent a 0 1 (by decide) _ _ m _) (updV_inPlace a 0 1 _ _ m _)

/-- **The element `i` of the update is the value that the work item `i` computes** from the contents of the
buffers before the launch, in every model and on every backend. -/
theorem getElem_updInto [KernelOps R] {m : Nat} (a : SmallTensor R h(2))
    (y x : Tensor (SmallTensor R h(2)) (Fin m)) (i : Fin m) :
    (updInto a y x)[i]
      = updV.valAt (a, ((0 : Int), ((1 : Int), ())))
          ((AnyBuf.ofTensorArr y).view, ((AnyBuf.ofTensorArr x).view, ())) m i.val 0 := by
  unfold updInto
  refine StoreKernel.Lemmas.getElem_runInPlaceArr_dest updV (a, ((0 : Int), ((1 : Int), ())))
    (AnyBuf.ofTensorArr y, (AnyBuf.ofTensorArr x, ())) (m : Grid) .here _ _ i.val 0 i.isLt Nat.one_pos i ?_
  show (0 : Int) + (i.val : Int) * 1 = (i.val : Int)
  omega

/-- **The value of a work item**: `y[i] * a + x[i]`, component by component. -/
theorem updV_valAt {m : Nat} (a : SmallTensor R h(2)) (y x : Tensor (SmallTensor R h(2)) (Fin m)) (i : Fin m) :
    updV.valAt (R := R) (a, ((0 : Int), ((1 : Int), ())))
        ((AnyBuf.ofTensorArr y).view, ((AnyBuf.ofTensorArr x).view, ())) m i.val 0
      = vzip RBin.add.eval (vzip RBin.mul.eval y[i] a) x[i] := by
  have hy : (AnyBuf.ofTensorArr y).view.read ((0 : Int) + (i.val : Int) * 1) = y[i] := by
    rw [Int.zero_add, Int.mul_one, BufView.Lemmas.read_natCast _ _ i.isLt]
    exact AnyBuf.Lemmas.view_ofTensorArr_get y i
  have hx : (AnyBuf.ofTensorArr x).view.read (i.val : Int) = x[i] := by
    rw [BufView.Lemmas.read_natCast _ _ i.isLt]
    exact AnyBuf.Lemmas.view_ofTensorArr_get x i
  simp only [updV, StoreKernel.valAt, Body.eval, Expr.eval, sctx, vctx, Env.pre, Env.get, Bufs.get, IBin.eval]
  rw [hy, hx]

end Theorems

/--
info: 'NumLean.Tests.KernelLang.StoreArr.getElem_updInto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms getElem_updInto

/--
info: 'NumLean.KernelLang.StoreKernel.Lemmas.inPlace_toKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms StoreKernel.Lemmas.inPlace_toKernel

/-! ### On host tensors -/

def run : IO Unit := do
  let m := 19
  let y : Tensor (SmallTensor Float64 h(2)) (Fin m) :=
    Tensor.ofFn fun i => SmallTensor.ofFn1 fun c => Util.g64 (1 + c.val) i.val
  let x : Tensor (SmallTensor Float64 h(2)) (Fin m) :=
    Tensor.ofFn fun i => SmallTensor.ofFn1 fun c => Util.g64 (5 + c.val) i.val
  let a : SmallTensor Float64 h(2) := SmallTensor.ofFn1 fun c => 0.5 + Float.ofNat c.val
  let ya := y.data.toArray
  let xa := x.data.toArray
  -- in place, every element
  let z := updInto a y x
  let za := z.data.toArray
  check (za.size == 2 * m) s!"StoreArr: the storage has {za.size} reals"
  for i in [0 : m] do
    for c in [0 : 2] do
      let ref := ya[2 * i + c]! * (0.5 + Float.ofNat c) + xa[2 * i + c]!
      check (za[2 * i + c]!.toBits == ref.toBits) s!"StoreArr: updInto at {i}, {c}: {za[2 * i + c]!} and {ref}"
  -- in place, with an offset and a stride: the elements that are no destination keep their contents
  let k := 6
  let x6 : Tensor (SmallTensor Float64 h(2)) (Fin k) :=
    Tensor.ofFn fun i => SmallTensor.ofFn1 fun c => Util.g64 (9 + c.val) i.val
  let x6a := x6.data.toArray
  let w := updV.runInPlaceArr (a, ((2 : Int), ((3 : Int), ()))) (AnyBuf.ofTensorArr y, (AnyBuf.ofTensorArr x6, ())) k
    .here (updV_independent a 2 3 (by decide) _ _ k _) (updV_inPlace a 2 3 _ _ k _)
  let wa := w.data.toArray
  for e in [0 : m] do
    for c in [0 : 2] do
      let ref : Float64 :=
        if e ≥ 2 ∧ (e - 2) % 3 == 0 ∧ (e - 2) / 3 < k then
          ya[2 * e + c]! * (0.5 + Float.ofNat c) + x6a[2 * ((e - 2) / 3) + c]!
        else ya[2 * e + c]!
      check (wa[2 * e + c]!.toBits == ref.toBits) s!"StoreArr: strided update at {e}, {c}: {wa[2 * e + c]!} and {ref}"
  -- the operand is not changed
  check (mism64 y.data.toArray ya == 0) "StoreArr: the buffer updated in place was changed for its other readers"
  -- into a fresh output: the elements that are no destination are zero
  let f : Float64^[m * 2] := updV.runNew (a, ((2 : Int), ((3 : Int), ())))
    (AnyBuf.ofTensorArr y, (AnyBuf.ofTensorArr x6, ())) k (m * 2) (updV_independent a 2 3 (by decide) _ _ k _)
  let fa := f.data.toArray
  for e in [0 : m] do
    for c in [0 : 2] do
      -- the value reads `y` at the destination: the launch into a fresh output still reads the input `y`
      let ref : Float64 :=
        if e ≥ 2 ∧ (e - 2) % 3 == 0 ∧ (e - 2) / 3 < k then
          ya[2 * e + c]! * (0.5 + Float.ofNat c) + x6a[2 * ((e - 2) / 3) + c]!
        else 0
      check (fa[2 * e + c]!.toBits == ref.toBits) s!"StoreArr: fresh output at {e}, {c}: {fa[2 * e + c]!} and {ref}"
  -- a store kernel of reals (the element type `real`): the launch is its specification
  let n := 11
  let yr : Float64^[n] := Tensor.ofFn fun i => Util.g64 3 i.val
  let xr : Float64^[n] := Tensor.ofFn fun i => Util.g64 4 i.val
  let hind := Update.Lemmas.axpyS_independent (R := Float64) 0.25 0 1 0 1 (by decide)
    (AnyBuf.ofTensor yr).view (AnyBuf.ofTensor xr).view n n
  let r1 := axpyS.run (0.25, (0, (1, (0, (1, ()))))) (AnyBuf.ofTensor yr, (AnyBuf.ofTensor xr, ())) n yr hind
  let spec := axpyS.evalSeq (R := Float64) (0.25, (0, (1, (0, (1, ())))))
    ((AnyBuf.ofTensor yr).view, ((AnyBuf.ofTensor xr).view, ())) n n (initFn yr)
  for i in List.finRange n do
    check (r1[i].toBits == (spec i.val).toBits) s!"StoreArr: axpyS differs from its specification at {i}"

#eval run

end NumLean.Tests.KernelLang.StoreArr
