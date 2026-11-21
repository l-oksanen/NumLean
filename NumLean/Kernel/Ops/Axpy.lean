module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.UpdateNLemmas
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# `y := a x + y` through NumLean's layouts of any rank

`axpyR a xs xmap ys ymap hymap`: the store kernel `axpyN` over the axes of `shape`, in place, for two layouts
`Layout shape h(n)` of **any shape** and the injectivity of the destination layout: the arguments of NumLean's
`tensorAxpy`. One launch over the **normalised** axes of the shape (`Axes.normOf`: axes of extent 1 dropped,
chained axes merged; two contiguous layouts of any rank run the kernel of one axis).

The theorems are in `Ops/AxpyLemmas.lean`, proved in `Ops/Internal/Axpy.lean`: every entry of the result in every
model (`Lemmas.getElem_axpyR`), and `axpyR` is NumLean's `tensorAxpy` (`Lemmas.axpyR_eq_tensorAxpy`,
`Lemmas.axpyR_eq_tensorAxpy_real`).

Proof obligations kept here, for `axpyR` (the independence of the launch, from the injectivity of the layout):
`Lemmas.axpy_length_strsZ`, `Lemmas.axpy_length_strides`, `Lemmas.axpy_posX`, `Lemmas.axpy_posY`,
`Lemmas.axpy_posY_inj`. `Lemmas.axpy_posX` and `Lemmas.axpy_posY` say that the positions the kernel computes for
the work item `i` are the entries the layouts send the index `fromFin i` to.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

/-- The normalised axes of the launch for two layouts (`Axes.normOf`): axes of extent 1 dropped, chained axes
merged. Two contiguous layouts of any rank are one axis. -/
def axpyAxes {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]

/-- The launch: all the indices of the shape, on the normalised axes. -/
def axpyGrid {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Grid :=
  ⟨shape.numel, (axpyAxes xmap ymap).map (·.1), by
    rw [Lemmas.axesSize_eq_prod, Axes.Lemmas.numel_eq_prod]
    exact (Axes.Lemmas.prod_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]).symm⟩

/-- The integer parameters of `axpyN` for two layouts: the layout of `x`, then the layout of `y`, each its offset
and its strides on the normalised axes. -/
def axpyInts {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Nat → Int :=
  fun j => ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
    (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)).getD j 0

/-! ### Proof obligations: the launch of `axpyR` is independent -/

/-- A layout has one stride per leaf of the shape. (For `Lemmas.axpy_posX`, `Lemmas.axpy_posY`.) -/
theorem Lemmas.axpy_length_strsZ {m : Nat} (l : Layout shape h(m)) : (Layout.strsZ l).length = shape.toList.length := by
  rw [Layout.strsZ, List.length_map, HTuple.Lemmas.length_toList, HTuple.Lemmas.length_toList]

/-- The normalised strides are as many as the normalised axes. (For `Lemmas.axpy_posX`, `Lemmas.axpy_posY`.) -/
theorem Lemmas.axpy_length_strides {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (l : Nat) :
    (Axes.strides (axpyAxes xmap ymap) l).length = (axpyGrid xmap ymap).dims.length := by
  simp [Axes.strides, axpyGrid]

/-- The position the kernel computes in the layout of `x`: the entry of the index `fromFin i`. -/
theorem Lemmas.axpy_posX {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length 0 (axpyGrid xmap ymap) i
      = (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD [] (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1) (Layout.offZ xmap)
    (Axes.strides (axpyAxes xmap ymap) 0) (axpyGrid xmap ymap) (Lemmas.axpy_length_strides xmap ymap 0) i
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 0 (by simp)
    (Lemmas.axpy_length_strsZ xmap) i (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ xmap + ·) hd)

/-- The position the kernel computes in the layout of `y`: the entry of the index `fromFin i`. (For
`Lemmas.axpy_posY_inj`.) -/
theorem Lemmas.axpy_posY {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i
      = (((ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD (Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) [] (Layout.offZ ymap)
    (Axes.strides (axpyAxes xmap ymap) 1) (axpyGrid xmap ymap) (Lemmas.axpy_length_strides xmap ymap 1) i
  rw [List.append_nil] at h
  have e : (Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0).length = (axpyGrid xmap ymap).dims.length + 1 := by
    rw [List.length_cons, Lemmas.axpy_length_strides]
  rw [e] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 1 (by simp)
    (Lemmas.axpy_length_strsZ ymap) i (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ ymap + ·) hd)

/-- An injective layout sends different work items to different positions: the hypothesis of the independence of
the launch of `axpyR` (and of `mulR`, `Ops/Update.lean`). -/
theorem Lemmas.axpy_posY_inj {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    ∀ i i' : Nat, i < (axpyGrid xmap ymap).n → i' < (axpyGrid xmap ymap).n →
      Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i
        = Update.posN (axpyInts xmap ymap) (axpyGrid xmap ymap).dims.length ((axpyGrid xmap ymap).dims.length + 1) (axpyGrid xmap ymap) i' →
      i = i' := by
  intro i i' hi hi' he
  rw [Lemmas.axpy_posY xmap ymap i hi, Lemmas.axpy_posY xmap ymap i' hi'] at he
  have key : ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩)
      = ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg (fun t : FinHTuple shape => (IndexType.toFin t).val) (hymap key)
  simpa using this

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`y := a x + y` through two layouts of any shape**, in place: what NumLean's `tensorAxpy` takes. One launch
over the axes of the shape. -/
def axpyR {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : R^[m] :=
  (axpyN (axpyGrid xmap ymap).dims.length).runInPlaceWith (axpyN.built _) rfl (a, Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

end NumLean.KernelLang.Ops
