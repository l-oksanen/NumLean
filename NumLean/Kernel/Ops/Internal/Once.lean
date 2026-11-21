module

public import NumLean.Kernel.Ops.Once
public import NumLean.Kernel.Ops.Internal.Update

/-!
# The updates in place with the numbers of a launch computed once: the proofs

The theorems about `axpyD`, `mulD` and `scalD` (`Ops/Once.lean`), in the namespace `Ops.Lemmas`;
`Ops/OnceLemmas.lean` lists the ones to use.

* `axpyWithD_eq`, `axpyD_eq`: `axpyD` is `axpyR`;
* `mulWithD_eq`, `mulD_eq`: `mulD` is `mulR`;
* `scalWithD_eq`, `scalD_eq_run`: `scalD` is the launch of `scalN` on the grid and the integers of the layout;
* `getElem_scalD_dest`, `getElem_scalD_other`, `getElem_scalD`: every entry of `scalD`, in every model;
* `scalD_eq`: `scalD` is `scalR`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Lemmas

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- An update in place of a store kernel on equal parameters. -/
theorem runInPlace_congrD (k : StoreKernel) {p p' : Env R k.sig.params} (hp : p = p')
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent p (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace p (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs' : k.InPlace p' (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    k.runInPlace p ins n j h hs = k.runInPlace p' ins n j h' hs' := by
  subst hp
  rfl

/-- The launch of `axpyR` on a grid and a list of integers is `axpyR`. -/
theorem axpyWithD_eq {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    axpyWithD a xs xmap ys ymap hymap g hg l hl = axpyR a xs xmap ys ymap hymap := by
  subst hg
  unfold axpyWithD axpyR StoreKernel.runInPlaceWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- **`axpyD` is `axpyR`**: the same launch, in every model and on every backend. -/
theorem axpyD_eq {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyD a xs xmap ys ymap hymap = axpyR a xs xmap ys ymap hymap := by
  unfold axpyD
  split
  · split <;> exact axpyWithD_eq a xs _ ys _ _ _ _ _ _
  · exact axpyWithD_eq a xs _ ys _ _ _ rfl _ rfl

/-- The launch of `mulR` on a grid and a list of integers is `mulR`. -/
theorem mulWithD_eq {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    mulWithD xs xmap ys ymap hy g hg l hl = mulR xs xmap ys ymap hy := by
  subst hg
  unfold mulWithD mulR StoreKernel.runInPlaceWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (axpy_posY_inj xmap ymap hy))
    (Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- **`mulD` is `mulR`**: the same launch, in every model and on every backend. -/
theorem mulD_eq {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : mulD xs xmap ys ymap hy = mulR xs xmap ys ymap hy := by
  unfold mulD
  split
  · split <;> exact mulWithD_eq xs _ ys _ _ _ _ _ _
  · exact mulWithD_eq xs _ ys _ _ _ rfl _ rfl

/-- The launch of `scalN` on a grid and a list of integers is its launch on the grid and the integers of the
layout. -/
theorem scalWithD_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWithD a xs xmap hx g hg l hl
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (a, Env.ints (Layout.ints0 xmap) _)
          (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
          (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
          (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  subst hg
  unfold scalWithD StoreKernel.runInPlaceWith
  exact runInPlace_congrD _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- `scalD` is the launch of `scalN` on the grid and the integers of the layout. -/
theorem scalD_eq_run {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalD a xs xmap hx
      = (scalN (Layout.grid1 xmap).dims.length).runInPlace (a, Env.ints (Layout.ints0 xmap) _)
          (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here
          (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
          (Update.Lemmas.scalN_inPlace _ a _ _ _ n) := by
  unfold scalD
  split
  · split <;> exact scalWithD_eq a xs _ _ _ _ _ _
  · exact scalWithD_eq a xs _ _ _ rfl _ rfl

/-- **The entry of `scalD` at the position of the work item `i`.** -/
theorem getElem_scalD_dest {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (scalD a xs xmap hx)[j] = a * xs[j] := by
  have hpos := Layout.Lemmas.posN_ints0 xmap i.val i.isLt
  rw [hj] at hpos
  rw [scalD_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace (scalN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  have hd := Update.Lemmas.scalN_destAt (Layout.grid1 xmap).dims.length a (Layout.ints0 xmap)
    (AnyBuf.ofTensor xs).view (Layout.grid1 xmap) i.val 0
  have hv := Update.Lemmas.scalN_valAt (Layout.grid1 xmap).dims.length a (Layout.ints0 xmap)
    (AnyBuf.ofTensor xs).view (Layout.grid1 xmap) i.val 0
  rw [hpos] at hd
  rw [hpos, AnyBuf.Lemmas.read_ofTensor] at hv
  have key := StoreKernel.Lemmas.evalSeq_dest (scalN (Layout.grid1 xmap).dims.length)
    (a, Env.ints (Layout.ints0 xmap) _) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) n
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx)) (initFn xs)
    (i := i.val) (s := 0) i.isLt (by rw [Update.Lemmas.scalN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  exact key

/-- **An entry of `scalD` outside the layout is the entry of `xs`.** -/
theorem getElem_scalD_other {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (j : Fin n)
    (hno : ∀ i : Fin shape.numel,
      (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (scalD a xs xmap hx)[j] = xs[j] := by
  rw [scalD_eq_run]
  refine (StoreKernel.Lemmas.getElem_runInPlace (scalN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (scalN (Layout.grid1 xmap).dims.length)
    (a, Env.ints (Layout.ints0 xmap) _) ((AnyBuf.ofTensor xs).view, ())
    (Layout.grid1 xmap) n (initFn xs) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin xs j)
  rw [Update.Lemmas.scalN_destAt, Layout.Lemmas.posN_ints0 xmap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `scalD`, in every model**: inside the range of the layout `a * xs[idx]`, outside it
`xs[idx]`. -/
theorem getElem_scalD {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (idx : Nat)
    (hidx : idx < n) :
    (scalD a xs xmap hx)[idx] = if idx ∈ xmap.rangeNat then a * xs[idx] else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_scalD_dest a xs xmap hx (IndexType.toFin (xmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_scalD_other a xs xmap hx ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

open Classical in
/-- **`scalD` is `scalR`**: the same tensor, in every model and on every backend. -/
theorem scalD_eq {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    scalD a xs xmap hx = scalR a xs xmap hx := by
  refine Tensor.Lemmas.ext fun j => ?_
  unfold scalR
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_scalD,
    getElem_scatterOp]
  split <;> rfl

end NumLean.KernelLang.Ops.Lemmas
