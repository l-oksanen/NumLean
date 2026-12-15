/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Reduce.ChunkLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# The run-time bodies of `Ops.sumByChunks` and `Ops.dotByChunks`: the numbers of the launch computed once

`Ops.sumByChunks` and `Ops.dotByChunks` (`Ops/Reduce.lean`) name the integers of their launch by functions of the layouts, each of
which normalises the axes. The bodies here are the same launch with the axes normalised once; for a shape of one axis nothing is
normalised, and the launch takes the operands themselves (`KernelOps.launchOperands`). They replace the operations in compiled
code (`Ops.Lemmas.sumByChunks_eq_impl`, `dotByChunks_eq_impl`, `@[csimp]`, `Ops/Reduce.lean`).

* `dotInts`: the integers of two layouts on their normalised axes;
* `Internal.sumByChunksImpl`, `Internal.dotByChunksImpl`, and `sumByChunksImpl_eq`, `dotByChunksImpl_eq`: each is the launch that
  the operation is defined as.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

/-- The integers of `dotLanesN`, `dotChunkN` for two layouts: the axes, then the layout of `x` and the layout of `y`. -/
def dotInts {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Nat → Int :=
  Axes.axesInts (Layout.dims2 xmap ymap)
    (Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0 ++ Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)

namespace Internal

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A launch is the reference from the contents of its output. -/
theorem run_eq_eval (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat}
    (init : R^[m]) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.run params ins gdims init h = k.evalTensorAt params ins gdims 0 init :=
  congrArg Prod.fst (KernelOps.launch_eq k params ins gdims [.fresh m] (init, ()) h ⟨trivial, List.nodup_nil⟩)

/-! ### `sumByChunks` -/

/-- The launch of `sumByChunks` on the axes `d` and the integers `l` of the layout. -/
@[jit_unfold]
def sumByChunksWith {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat) (_hd : d = Layout.dims1 xmap)
    (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[1] :=
  (sumChunkN4 d.length).run ((shape.numel : Int), Env.ofList l _) (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0)
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)

/-- `sumByChunks` for a shape of one axis: the launch on the operands. A shape of one index has no axis after the
normalisation. -/
@[inline, jit_unfold]
def sumByChunksLeaf {e n : Nat} (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) : R^[1] :=
  if e = 1 then
    (KernelOps.launchOperands (Rt := Rt) (sumChunkN4 0) false 2 false 1 rfl rfl 0 1 (Layout.offZ xmap) 0 0 0 0 0 0
      (Tensor.replicate 0 : R^[1]) xs xs true 1
      (Reduce.Lemmas.sumChunkN_independent 4 0 1 (fun j => Operands.ints 1 (Layout.offZ xmap) 0 0 0 0 0 0 (j + 1)) _ 1 1) nofun).1
  else
    (KernelOps.launchOperands (Rt := Rt) (sumChunkN4 1) false 5 false 1 rfl rfl 0 (e : Int) 1 (e : Int) (Layout.offZ xmap)
      (Layout.leafStride xmap) 0 0 0 (Tensor.replicate 0 : R^[1]) xs xs true 1
      (Reduce.Lemmas.sumChunkN_independent 4 1 e
        (fun j => Operands.ints e 1 e (Layout.offZ xmap) (Layout.leafStride xmap) 0 0 0 (j + 1)) _ 1 1) nofun).1

/-- `Ops.sumByChunks` on the normalised axes of the layout, which are computed once. -/
@[jit_unfold]
def sumByChunksAxes {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  sumByChunksWith xs xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0))
    (Layout.Lemmas.ints1List_ints1 xmap)

/-- The run-time body of `Ops.sumByChunks`: the axes are normalised once, and not at all for a shape of one axis. Inlined, so that
a caller that knows its shape builds no object for it. -/
@[inline, jit_unfold]
def sumByChunksImpl {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[1] :=
  match q, shape, xmap with
  | _, .leaf _, xmap => sumByChunksLeaf xs xmap
  | _, _, xmap => sumByChunksAxes xs xmap

/-! ### `dotByChunks` -/

/-- The launch of `dotByChunks` on the axes `d` and the integers `l` of the two layouts. -/
@[jit_unfold]
def dotByChunksWith {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (d : List Nat) (_hd : d = Layout.dims2 xmap ymap) (l : List Int) (_hl : (fun j => l.getD j 0) = dotInts xmap ymap) :
    R^[1] :=
  (dotChunkN4 d.length).run ((shape.numel : Int), Env.ofList l _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1]
    (Tensor.replicate 0)
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)

/-- `dotByChunks` for a shape of one axis: the launch on the operands, as `sumByChunksLeaf`. -/
@[inline, jit_unfold]
def dotByChunksLeaf {e n m : Nat} (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (ys : R^[m]) (ymap : Layout (.leaf e) h(m)) :
    R^[1] :=
  if e = 1 then
    (KernelOps.launchOperands (Rt := Rt) (dotChunkN4 0) false 3 false 2 rfl rfl 0 1 (Layout.offZ xmap) (Layout.offZ ymap)
      0 0 0 0 0 (Tensor.replicate 0 : R^[1]) xs ys true 1
      (Reduce.Lemmas.dotChunkN_independent 4 0 1
        (fun j => Operands.ints 1 (Layout.offZ xmap) (Layout.offZ ymap) 0 0 0 0 0 (j + 1)) _ _ 1 1) nofun).1
  else
    (KernelOps.launchOperands (Rt := Rt) (dotChunkN4 1) false 7 false 2 rfl rfl 0 (e : Int) 1 (e : Int) (Layout.offZ xmap)
      (Layout.leafStride xmap) (Layout.offZ ymap) (Layout.leafStride ymap) 0 (Tensor.replicate 0 : R^[1]) xs ys true 1
      (Reduce.Lemmas.dotChunkN_independent 4 1 e (fun j => Operands.ints e 1 e (Layout.offZ xmap) (Layout.leafStride xmap)
        (Layout.offZ ymap) (Layout.leafStride ymap) 0 (j + 1)) _ _ 1 1) nofun).1

/-- `Ops.dotByChunks` on the normalised axes of the two layouts, which are computed once. -/
@[jit_unfold]
def dotByChunksAxes {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) : R^[1] :=
  let ax := Layout.axes2 xmap ymap
  let d := ax.map (·.1)
  dotByChunksWith xs xmap ys ymap d rfl
    (Axes.axesIntsList d (Layout.offZ xmap :: Axes.strides ax 0 ++ Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- The run-time body of `Ops.dotByChunks`: the axes are normalised once, and not at all for a shape of one axis. Inlined, as
`sumByChunksImpl`. -/
@[inline, jit_unfold]
def dotByChunksImpl {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) : R^[1] :=
  match q, shape, xmap, ymap with
  | _, .leaf _, xmap, ymap => dotByChunksLeaf xs xmap ys ymap
  | _, _, xmap, ymap => dotByChunksAxes xs xmap ys ymap

/-! ### They are the launches of the operations -/

/-- The integers of a layout of one axis: the stride and the extent of the axis, the offset, the stride. -/
theorem one_ints1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.ints1 l = fun j => [1, (e : Int), Layout.offZ l, Layout.leafStride l].getD j 0 := by
  unfold Layout.ints1 Layout.dims1
  rw [Layout.Lemmas.one_axes1 l he]
  rfl

/-- The integers of a layout of one index: the offset. -/
theorem unit_ints1 {n : Nat} (l : Layout (.leaf 1) h(n)) : Layout.ints1 l = fun j => [Layout.offZ l].getD j 0 := by
  unfold Layout.ints1 Layout.dims1
  rw [Layout.Lemmas.unit_axes1 l]
  rfl

/-- The integers of two layouts of one axis. -/
theorem one_dotInts {e n m : Nat} (xl : Layout (.leaf e) h(n)) (yl : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    dotInts xl yl = fun j =>
      [1, (e : Int), Layout.offZ xl, Layout.leafStride xl, Layout.offZ yl, Layout.leafStride yl].getD j 0 := by
  unfold dotInts Layout.dims2
  rw [Layout.Lemmas.one_axes2 xl yl he]
  rfl

/-- The integers of two layouts of one index: the two offsets. -/
theorem unit_dotInts {n m : Nat} (xl : Layout (.leaf 1) h(n)) (yl : Layout (.leaf 1) h(m)) :
    dotInts xl yl = fun j => [Layout.offZ xl, Layout.offZ yl].getD j 0 := by
  unfold dotInts Layout.dims2
  rw [Layout.Lemmas.unit_axes2 xl yl]
  rfl

/-- The launch of `sumChunkN4` on axes and a list of integers is the reference. -/
theorem sumByChunksWith_eval {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat) (hd : d = Layout.dims1 xmap)
    (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    sumByChunksWith xs xmap d hd l hl
      = (sumChunkN4 d.length).evalTensorAt ((shape.numel : Int), Env.ofList l _) (AnyBuf.ofTensor xs, ()) [1] 0
        (Tensor.replicate 0) :=
  run_eq_eval (sumChunkN4 d.length) ((shape.numel : Int), Env.ofList l _) (AnyBuf.ofTensor xs, ()) [1] _ _

/-- The launch of `sumChunkN4` on axes and a list of integers is the launch `Ops.sumByChunks` is defined as. -/
theorem sumByChunksWith_eq {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat) (hd : d = Layout.dims1 xmap)
    (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    sumByChunksWith xs xmap d hd l hl
      = (sumChunkN4 (Layout.dims1 xmap).length).run ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
        (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0) (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1) := by
  subst hd
  refine (sumByChunksWith_eval xs xmap _ rfl l hl).trans (Eq.trans ?_ (run_eq_eval (sumChunkN4 _) _ _ _ _ _).symm)
  rw [KernelLang.Lemmas.ofList_eq, hl]

/-- `sumByChunksLeaf` is the launch `Ops.sumByChunks` is defined as. -/
theorem sumByChunksLeaf_eq {e n : Nat} (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) :
    sumByChunksLeaf xs xmap
      = (sumChunkN4 (Layout.dims1 xmap).length).run (((HTuple.leaf e : Shape .leaf).numel : Int), Env.ints (Layout.ints1 xmap) _)
        (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0) (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1) := by
  unfold sumByChunksLeaf
  split
  · rename_i he
    subst he
    rw [← sumByChunksWith_eq xs xmap [] (by unfold Layout.dims1; rw [Layout.Lemmas.unit_axes1]; rfl) [Layout.offZ xmap]
      (unit_ints1 xmap).symm]
    rw [sumByChunksWith_eval]
    exact (KernelOps.launchOperands ..).2
  · rename_i he
    rw [← sumByChunksWith_eq xs xmap [e] (by unfold Layout.dims1; rw [Layout.Lemmas.one_axes1 xmap he]; rfl)
      [1, (e : Int), Layout.offZ xmap, Layout.leafStride xmap] (one_ints1 xmap he).symm]
    rw [sumByChunksWith_eval]
    exact (KernelOps.launchOperands ..).2

/-- `sumByChunksImpl` is the launch `Ops.sumByChunks` is defined as, in every model and on every backend. -/
theorem sumByChunksImpl_eq {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    sumByChunksImpl xs xmap
      = (sumChunkN4 (Layout.dims1 xmap).length).run ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
        (AnyBuf.ofTensor xs, ()) [1] (Tensor.replicate 0) (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1) := by
  unfold sumByChunksImpl
  split
  · exact sumByChunksLeaf_eq xs _
  · exact sumByChunksWith_eq xs _ _ rfl _ (Layout.Lemmas.ints1List_ints1 _)

/-- The launch of `dotChunkN4` on axes and a list of integers is the reference. -/
theorem dotByChunksWith_eval {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (d : List Nat) (hd : d = Layout.dims2 xmap ymap) (l : List Int) (hl : (fun j => l.getD j 0) = dotInts xmap ymap) :
    dotByChunksWith xs xmap ys ymap d hd l hl
      = (dotChunkN4 d.length).evalTensorAt ((shape.numel : Int), Env.ofList l _)
        (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] 0 (Tensor.replicate 0) :=
  run_eq_eval (dotChunkN4 d.length) ((shape.numel : Int), Env.ofList l _) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] _ _

/-- The launch of `dotChunkN4` on axes and a list of integers is the launch `Ops.dotByChunks` is defined as. -/
theorem dotByChunksWith_eq {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (d : List Nat) (hd : d = Layout.dims2 xmap ymap) (l : List Int) (hl : (fun j => l.getD j 0) = dotInts xmap ymap) :
    dotByChunksWith xs xmap ys ymap d hd l hl
      = (dotChunkN4 (Layout.dims2 xmap ymap).length).run ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
        (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] (Tensor.replicate 0)
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1) := by
  subst hd
  refine (dotByChunksWith_eval xs xmap ys ymap _ rfl l hl).trans (Eq.trans ?_ (run_eq_eval (dotChunkN4 _) _ _ _ _ _).symm)
  rw [KernelLang.Lemmas.ofList_eq, hl]

/-- `dotByChunksLeaf` is the launch `Ops.dotByChunks` is defined as. -/
theorem dotByChunksLeaf_eq {e n m : Nat} (xs : R^[n]) (xmap : Layout (.leaf e) h(n)) (ys : R^[m])
    (ymap : Layout (.leaf e) h(m)) :
    dotByChunksLeaf xs xmap ys ymap
      = (dotChunkN4 (Layout.dims2 xmap ymap).length).run
        (((HTuple.leaf e : Shape .leaf).numel : Int), Env.ints (dotInts xmap ymap) _)
        (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] (Tensor.replicate 0)
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1) := by
  unfold dotByChunksLeaf
  split
  · rename_i he
    subst he
    rw [← dotByChunksWith_eq xs xmap ys ymap [] (by unfold Layout.dims2; rw [Layout.Lemmas.unit_axes2]; rfl)
      [Layout.offZ xmap, Layout.offZ ymap] (unit_dotInts xmap ymap).symm]
    rw [dotByChunksWith_eval]
    exact (KernelOps.launchOperands ..).2
  · rename_i he
    rw [← dotByChunksWith_eq xs xmap ys ymap [e] (by unfold Layout.dims2; rw [Layout.Lemmas.one_axes2 xmap ymap he]; rfl)
      [1, (e : Int), Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap]
      (one_dotInts xmap ymap he).symm]
    rw [dotByChunksWith_eval]
    exact (KernelOps.launchOperands ..).2

/-- `dotByChunksImpl` is the launch `Ops.dotByChunks` is defined as, in every model and on every backend. -/
theorem dotByChunksImpl_eq {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) :
    dotByChunksImpl xs xmap ys ymap
      = (dotChunkN4 (Layout.dims2 xmap ymap).length).run ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
        (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] (Tensor.replicate 0)
        (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1) := by
  unfold dotByChunksImpl
  split
  · exact dotByChunksLeaf_eq xs _ ys _
  · exact dotByChunksWith_eq xs _ ys _ _ rfl _ rfl

end Internal

end NumLean.KernelLang.Ops
