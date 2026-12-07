/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.ComplexMap
public import NumLean.Kernel.Ops.Internal.MapLayout
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
# Element-wise maps of complex tensors: the proofs

The proofs of the theorems about `Ops.cmap`, `Ops.czip`, `Ops.gatherRealMap` (`Ops/ComplexMap.lean`), listed in
`Ops/ComplexMapLemmas.lean`:

* `getElem_cmapFlat_dest`, `getElem_cmapFlat_other`: the scalars of the flat launch, at a destination (a part of
  the tree on pairs) and elsewhere (unchanged); the same for `czipFlat`;
* `getElem_cmap`, `getElem_czip`: every entry, in every model: inside the range of the layout the complex scalar of
  the tree on the pairs, outside it the entry;
* `toVector_cmap`, `toVector_czip`: **`Vector.tensorMap f`, `Vector.tensorZip f`** for a complex scalar that computes
  on pairs, when the tree computes `f`;
* `getElem_gatherRealMap`: the entry `t` of the gather is the real tree at the entry of the layout at `fromFin t`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

section Flat

variable {R K Rs : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The scalar `c` of the entry `j` of `cmapFlat` at the position of the work item `i`**: the part `c` of the tree
on the pair of the entry. -/
theorem getElem_cmapFlat_dest {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) (c : Fin 2) :
    (cmapFlat k rparams cparams xs xmap hx)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
      = SmallTensor.getFlat (s := h(2))
          (k.evalP (fun _ => Cx.mk xs[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
              xs[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (n * 2))]) rparams
            (fun i => Cx.toPair (cparams i))) c := by
  have hpos := Layout.Lemmas.posN_ints0 xmap i.val i.isLt
  rw [hj] at hpos
  have hd := ComplexMapExpr.Lemmas.cmapN_destAt k (Layout.grid1 xmap).dims.length (Layout.ints0 xmap) rparams
    cparams ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0
  have hv := ComplexMapExpr.Lemmas.cmapN_valAt k (Layout.grid1 xmap).dims.length (Layout.ints0 xmap) rparams
    cparams ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0
  rw [hpos] at hd
  unfold cmapFlat
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.cmapN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _
    ⟨2 * j.val + c.val, show 2 * j.val + c.val < n * 2 by have := j.isLt; have := c.isLt; omega⟩).trans ?_
  have hin : Stores.InB (n * 2) (((Ty.vec 2).outWidth : Int) *
      (k.cmapN (Layout.grid1 xmap).dims.length).destAt (k.layoutParams _ (Layout.ints0 xmap) rparams cparams)
        ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0 + (c.val : Int)) := by
    rw [hd]
    have := j.isLt
    have := c.isLt
    constructor <;> simp [Ty.outWidth] <;> omega
  have key := StoreKernel.Lemmas.evalSeq_destW (k.cmapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) rparams cparams) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) (n * 2)
    (ComplexMapExpr.Lemmas.cmapN_independent k _ _ rparams cparams _ _ (n * 2)
      (Layout.Lemmas.posN_ints0_inj xmap hx))
    (initFn xs) (i := i.val) (s := 0) (c := c.val) i.isLt Nat.one_pos c.isLt hin
  have e : ((((Ty.vec 2).outWidth : Int) *
      (k.cmapN (Layout.grid1 xmap).dims.length).destAt (k.layoutParams _ (Layout.ints0 xmap) rparams cparams)
        ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0 + (c.val : Int)).toNat) = 2 * j.val + c.val := by
    rw [hd]
    simp [Ty.outWidth]
    omega
  have hargs : (fun v : Fin 1 => Cx.readPair (Bufs.get (rvar (0 + 1) v.val v.isLt) ((AnyBuf.ofTensor xs).view, ()))
      (Update.posN (Layout.ints0 xmap) (Layout.grid1 xmap).dims.length (v.val * ((Layout.grid1 xmap).dims.length + 1))
        (Layout.grid1 xmap) i.val))
      = fun _ => Cx.mk xs[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
          xs[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (n * 2))] := by
    funext v
    match v with
    | 0 =>
      show Cx.readPair (AnyBuf.ofTensor xs).view (Update.posN (Layout.ints0 xmap) _ (0 * _) _ _) = _
      rw [Nat.zero_mul, hpos]
      exact readPair_ofTensor xs j
  rw [e, hv] at key
  refine key.trans ?_
  rw [hargs]
  simp [Ty.scalar, c.isLt]

/-- **A scalar of `cmapFlat` outside the layout is the scalar of `xs`.** -/
theorem getElem_cmapFlat_other {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (j : Fin n)
    (hno : ∀ i : Fin shape.numel, (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val)
    (c : Fin 2) :
    (cmapFlat k rparams cparams xs xmap hx)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
      = xs[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))] := by
  unfold cmapFlat
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.cmapN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _
    ⟨2 * j.val + c.val, show 2 * j.val + c.val < n * 2 by have := j.isLt; have := c.isLt; omega⟩).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouchedW (k.cmapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) rparams cparams) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap)
    (n * 2) (initFn xs) (2 * j.val + c.val) fun g s c' hg _ hc' => ?_).trans
      (Lemmas.initFn_fin xs ⟨2 * j.val + c.val, by have := j.isLt; have := c.isLt; omega⟩)
  rw [ComplexMapExpr.Lemmas.cmapN_destAt, Layout.Lemmas.posN_ints0 xmap g hg]
  intro he
  have hc : c.val < 2 := c.isLt
  have hc'' : c' < 2 := hc'
  simp [Ty.outWidth] at he
  exact hno ⟨g, hg⟩ (by omega)

/-- **The scalar `c` of the entry `j` of `czipFlat` at the position of the work item `i`**: the part `c` of the tree
on the pairs of the entry and of the entry of `ys` of the same index. -/
theorem getElem_czipFlat_dest {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m))
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) (j' : Fin m)
    (hj' : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j'.val) (c : Fin 2) :
    (czipFlat k rparams cparams xs xmap hx ys ymap)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
      = SmallTensor.getFlat (s := h(2))
          (k.evalP ![Cx.mk xs[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
                xs[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (n * 2))],
              Cx.mk ys[(⟨2 * j'.val, by have := j'.isLt; omega⟩ : Fin (m * 2))]
                ys[(⟨2 * j'.val + 1, by have := j'.isLt; omega⟩ : Fin (m * 2))]] rparams
            (fun i => Cx.toPair (cparams i))) c := by
  have hpos := Layout.Lemmas.posN_ints2_x xmap ymap i.val i.isLt
  rw [hj] at hpos
  have hposY := Layout.Lemmas.posN_ints2_y xmap ymap i.val i.isLt
  rw [hj'] at hposY
  have hd := ComplexMapExpr.Lemmas.cmapN_destAt k (Layout.grid2 xmap ymap).dims.length (Layout.ints2 xmap ymap) rparams
    cparams ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
  have hv := ComplexMapExpr.Lemmas.cmapN_valAt k (Layout.grid2 xmap ymap).dims.length (Layout.ints2 xmap ymap) rparams
    cparams ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
  rw [hpos] at hd
  unfold czipFlat
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.cmapN (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) (Layout.grid2 xmap ymap) .here _ _
    ⟨2 * j.val + c.val, show 2 * j.val + c.val < n * 2 by have := j.isLt; have := c.isLt; omega⟩).trans ?_
  have hin : Stores.InB (n * 2) (((Ty.vec 2).outWidth : Int) *
      (k.cmapN (Layout.grid2 xmap ymap).dims.length).destAt (k.layoutParams _ (Layout.ints2 xmap ymap) rparams cparams)
        ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
          + (c.val : Int)) := by
    rw [hd]
    have := j.isLt
    have := c.isLt
    constructor <;> simp [Ty.outWidth] <;> omega
  have key := StoreKernel.Lemmas.evalSeq_destW (k.cmapN (Layout.grid2 xmap ymap).dims.length)
    (k.layoutParams _ (Layout.ints2 xmap ymap) rparams cparams)
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) (n * 2)
    (ComplexMapExpr.Lemmas.cmapN_independent k _ _ rparams cparams _ _ (n * 2) (Lemmas.zip_posX_inj xmap ymap hx))
    (initFn xs) (i := i.val) (s := 0) (c := c.val) i.isLt Nat.one_pos c.isLt hin
  have e : ((((Ty.vec 2).outWidth : Int) *
      (k.cmapN (Layout.grid2 xmap ymap).dims.length).destAt (k.layoutParams _ (Layout.ints2 xmap ymap) rparams cparams)
        ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
          + (c.val : Int)).toNat) = 2 * j.val + c.val := by
    rw [hd]
    simp [Ty.outWidth]
    omega
  have hargs : (fun v : Fin 2 => Cx.readPair (Bufs.get (rvar (1 + 1) v.val v.isLt)
        ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())))
      (Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length
        (v.val * ((Layout.grid2 xmap ymap).dims.length + 1)) (Layout.grid2 xmap ymap) i.val))
      = ![Cx.mk xs[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
            xs[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (n * 2))],
          Cx.mk ys[(⟨2 * j'.val, by have := j'.isLt; omega⟩ : Fin (m * 2))]
            ys[(⟨2 * j'.val + 1, by have := j'.isLt; omega⟩ : Fin (m * 2))]] := by
    funext v
    match v with
    | 0 =>
      show Cx.readPair (AnyBuf.ofTensor xs).view (Update.posN (Layout.ints2 xmap ymap) _ (0 * _) _ _) = _
      rw [Nat.zero_mul, hpos]
      exact readPair_ofTensor xs j
    | 1 =>
      show Cx.readPair (AnyBuf.ofTensor ys).view (Update.posN (Layout.ints2 xmap ymap) _ (1 * _) _ _) = _
      rw [Nat.one_mul, hposY]
      exact readPair_ofTensor ys j'
  rw [e, hv] at key
  refine key.trans ?_
  rw [hargs]
  simp [Ty.scalar, c.isLt]

/-- **A scalar of `czipFlat` outside the destination layout is the scalar of `xs`.** -/
theorem getElem_czipFlat_other {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m))
    (j : Fin n)
    (hno : ∀ i : Fin shape.numel, (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val)
    (c : Fin 2) :
    (czipFlat k rparams cparams xs xmap hx ys ymap)[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
      = xs[(⟨2 * j.val + c.val, by have := j.isLt; omega⟩ : Fin (n * 2))] := by
  unfold czipFlat
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.cmapN (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) (Layout.grid2 xmap ymap) .here _ _
    ⟨2 * j.val + c.val, show 2 * j.val + c.val < n * 2 by have := j.isLt; have := c.isLt; omega⟩).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouchedW (k.cmapN (Layout.grid2 xmap ymap).dims.length)
    (k.layoutParams _ (Layout.ints2 xmap ymap) rparams cparams)
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap)
    (n * 2) (initFn xs) (2 * j.val + c.val) fun g s c' hg _ hc' => ?_).trans
      (Lemmas.initFn_fin xs ⟨2 * j.val + c.val, by have := j.isLt; have := c.isLt; omega⟩)
  rw [ComplexMapExpr.Lemmas.cmapN_destAt, Layout.Lemmas.posN_ints2_x xmap ymap g hg]
  intro he
  have hc : c.val < 2 := c.isLt
  have hc'' : c' < 2 := hc'
  simp [Ty.outWidth] at he
  exact hno ⟨g, hg⟩ (by omega)

/-- **The entry `t` of `rgmapFlat`**: the real tree on the pair of the entry of the layout at `fromFin t`. -/
theorem getElem_rgmapFlat {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor R (Fin (n * 2)))
    (xmap : Layout shape h(n)) (t : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) t).val).toScalar = j.val) :
    (rgmapFlat k rparams cparams xs xmap)[t]
      = k.evalP (fun _ => Cx.mk xs[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
          xs[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (n * 2))]) rparams (fun i => Cx.toPair (cparams i)) := by
  have hpos := Layout.Lemmas.posN_ints0 xmap t.val t.isLt
  rw [hj] at hpos
  unfold rgmapFlat
  refine (StoreKernel.Lemmas.getElem_runNew (k.rgmapN (Layout.grid1 xmap).dims.length) _ (AnyBuf.ofTensor xs, ())
    (Layout.grid1 xmap) shape.numel _ t).trans ?_
  have key := StoreKernel.Lemmas.evalSeq_dest (k.rgmapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) rparams cparams) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap)
    shape.numel (RealMapExpr.Lemmas.rgmapN_independent k _ _ rparams cparams _ _ shape.numel) (fun _ => 0)
    (i := t.val) (s := 0) t.isLt (by rw [RealMapExpr.Lemmas.rgmapN_countAt]; omega)
    (by rw [RealMapExpr.Lemmas.rgmapN_destAt]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast t.isLt⟩)
  rw [RealMapExpr.Lemmas.rgmapN_destAt, RealMapExpr.Lemmas.rgmapN_valAt] at key
  refine key.trans ?_
  congr 1
  funext v
  match v with
  | 0 =>
    show Cx.readPair (AnyBuf.ofTensor xs).view (Update.posN (Layout.ints0 xmap) _ (0 * _) _ _) = _
    rw [Nat.zero_mul, hpos]
    exact readPair_ofTensor xs j

end Flat

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The entry of `cmap` at the position of the work item `i`**: the complex scalar of the tree on the pair of the
entry. -/
theorem getElem_cmap_dest {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (cmap k rparams cparams xs xmap hx)[j]
      = Cx.ofPair (k.evalP (fun _ => Cx.toPair xs[j]) rparams (fun i => Cx.toPair (cparams i))) := by
  unfold cmap
  rw [Cx.Lemmas.getElem_ofFlatPairs]
  congr 1
  have h0 := getElem_cmapFlat_dest k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx i j hj ⟨0, by decide⟩
  have h1 := getElem_cmapFlat_dest k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx i j hj ⟨1, by decide⟩
  rw [Cx.Lemmas.flatPairs_pair] at h0 h1
  exact Cx.Lemmas.ext ((Cx.Lemmas.re_mk _ _).trans h0) ((Cx.Lemmas.im_mk _ _).trans h1)

/-- **An entry of `cmap` outside the layout is the entry of `xs`.** -/
theorem getElem_cmap_other {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (j : Fin n)
    (hno : ∀ i : Fin shape.numel, (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (cmap k rparams cparams xs xmap hx)[j] = xs[j] := by
  unfold cmap
  rw [Cx.Lemmas.getElem_ofFlatPairs]
  have h0 := getElem_cmapFlat_other k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx j hno ⟨0, by decide⟩
  have h1 := getElem_cmapFlat_other k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx j hno ⟨1, by decide⟩
  have e : Cx.mk
      (cmapFlat k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx)[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (n * 2))]
      (cmapFlat k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx)[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ :
        Fin (n * 2))]
      = Cx.toPair xs[j] := by
    rw [← Cx.Lemmas.flatPairs_pair (R := R) xs j]
    exact congrArg₂ Cx.mk h0 h1
  rw [e, Cx.Lemmas.ofPair_toPair]

open Classical in
/-- **Every entry of `cmap`, in every model**: inside the range of the layout the complex scalar of the tree on the
pair of the entry, outside it the entry. -/
theorem getElem_cmap {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (cmap k rparams cparams xs xmap hx)[idx]
      = if idx ∈ xmap.rangeNat then
          Cx.ofPair (k.evalP (fun _ => Cx.toPair xs[idx]) rparams (fun i => Cx.toPair (cparams i)))
        else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_cmap_dest k rparams cparams xs xmap hx (IndexType.toFin (xmap.rangeNatInv idx hi)) ⟨idx, hidx⟩
      hspec
  · rename_i hi
    refine getElem_cmap_other k rparams cparams xs xmap hx ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-- **`cmap` is `Vector.tensorMap f`** for a complex scalar that computes on pairs, when the tree computes `f`. -/
theorem toVector_cmap [ComplexPairMapArith R K] {nrparam ncparam n : Nat} (k : ComplexMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (f : K → K) (hk : IsComplexMap₁ k rparams cparams f)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    (cmap k rparams cparams xs xmap hx).toVector = Vector.tensorMap f xs.toVector xmap hx := by
  ext idx hidx
  rw [Vector.getElem_tensorMap, Tensor.Lemmas.getElem_toVector]
  show (cmap k rparams cparams xs xmap hx)[(⟨idx, hidx⟩ : Fin n)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_cmap]
  by_cases hi : idx ∈ xmap.rangeNat
  · simp only [hi, ↓reduceIte, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    have e := ComplexMapExpr.Lemmas.evalP_toPair k (fun _ => xs[idx]) rparams cparams
    rw [e, Cx.Lemmas.ofPair_toPair]
    refine (hk _).trans ?_
    exact congrArg f (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm
  · simp only [hi, ↓reduceIte, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    exact (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm

/-- **The entry of `czip` at the position of the work item `i`**. -/
theorem getElem_czip_dest {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) (j' : Fin m)
    (hj' : (ymap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j'.val) :
    (czip k rparams cparams xs xmap hx ys ymap)[j]
      = Cx.ofPair (k.evalP ![Cx.toPair xs[j], Cx.toPair ys[j']] rparams (fun i => Cx.toPair (cparams i))) := by
  unfold czip
  rw [Cx.Lemmas.getElem_ofFlatPairs]
  congr 1
  have h0 := getElem_czipFlat_dest k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys)
    ymap i j hj j' hj' ⟨0, by decide⟩
  have h1 := getElem_czipFlat_dest k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys)
    ymap i j hj j' hj' ⟨1, by decide⟩
  rw [Cx.Lemmas.flatPairs_pair, Cx.Lemmas.flatPairs_pair] at h0 h1
  exact Cx.Lemmas.ext ((Cx.Lemmas.re_mk _ _).trans h0) ((Cx.Lemmas.im_mk _ _).trans h1)

/-- **An entry of `czip` outside the destination layout is the entry of `xs`.** -/
theorem getElem_czip_other {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (j : Fin n)
    (hno : ∀ i : Fin shape.numel, (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (czip k rparams cparams xs xmap hx ys ymap)[j] = xs[j] := by
  unfold czip
  rw [Cx.Lemmas.getElem_ofFlatPairs]
  have h0 := getElem_czipFlat_other k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys)
    ymap j hno ⟨0, by decide⟩
  have h1 := getElem_czipFlat_other k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys)
    ymap j hno ⟨1, by decide⟩
  have e : Cx.mk
      (czipFlat k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys) ymap)[(⟨2 * j.val,
        by have := j.isLt; omega⟩ : Fin (n * 2))]
      (czipFlat k rparams cparams (Cx.flatPairs (R := R) xs) xmap hx (Cx.flatPairs (R := R) ys) ymap)[(⟨2 * j.val + 1,
        by have := j.isLt; omega⟩ : Fin (n * 2))]
      = Cx.toPair xs[j] := by
    rw [← Cx.Lemmas.flatPairs_pair (R := R) xs j]
    exact congrArg₂ Cx.mk h0 h1
  rw [e, Cx.Lemmas.ofPair_toPair]

open Classical in
/-- **Every entry of `czip`, in every model.** -/
theorem getElem_czip {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (idx : Nat) (hidx : idx < n) :
    (czip k rparams cparams xs xmap hx ys ymap)[idx]
      = if hi : idx ∈ xmap.rangeNat then
          Cx.ofPair (k.evalP ![Cx.toPair xs[idx], Cx.toPair (ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(
            FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt))] rparams
            (fun i => Cx.toPair (cparams i)))
        else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    have hspec' := hspec
    rw [← hft] at hspec'
    refine (getElem_czip_dest k rparams cparams xs xmap hx ys ymap (IndexType.toFin (xmap.rangeNatInv idx hi))
      ⟨idx, hidx⟩ hspec' ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt⟩
      (by rw [hft])).trans ?_
    rfl
  · rename_i hi
    refine getElem_czip_other k rparams cparams xs xmap hx ys ymap ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-- **`czip` is `Vector.tensorZip f`** for a complex scalar that computes on pairs, when the tree computes `f`. -/
theorem toVector_czip [ComplexPairMapArith R K] {nrparam ncparam n m : Nat} (k : ComplexMapExpr R K 2 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (f : K → K → K) (hk : IsComplexMap₂ k rparams cparams f)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) :
    (czip k rparams cparams xs xmap hx ys ymap).toVector = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap := by
  ext idx hidx
  rw [Vector.getElem_tensorZip, Tensor.Lemmas.getElem_toVector]
  show (czip k rparams cparams xs xmap hx ys ymap)[(⟨idx, hidx⟩ : Fin n)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_czip]
  by_cases hi : idx ∈ xmap.rangeNat
  · simp only [hi, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    have e := ComplexMapExpr.Lemmas.evalP_toPair k ![xs[idx], ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(
      FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt)] rparams cparams
    have e' : (fun i => Cx.toPair (![xs[idx], ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(
        FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt)] i))
        = ![Cx.toPair (R := R) xs[idx], Cx.toPair (ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(
        FinHTupleMap.Lemmas.eval_toScalar_lt ymap _ (xmap.rangeNatInv idx hi).isLt))] := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
    rw [e'] at e
    rw [e, Cx.Lemmas.ofPair_toPair]
    refine (hk _).trans ?_
    show f _ _ = f _ _
    congr 1
    exact Tensor.Lemmas.getElem_nat_eq_getElem_toVector ..
  · simp only [hi, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    exact (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm

/-- **The entry `t` of `gatherRealMap`**: the real tree at the entry of the layout at `fromFin t`, as the tree on pairs. -/
theorem getElem_gatherRealMap {nrparam ncparam n : Nat} (k : RealMapExpr R K 1 nrparam ncparam)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (t : Fin shape.numel) :
    (gatherRealMap k rparams cparams xs xmap)[t]
      = k.evalP (fun _ => Cx.toPair (xs[(xmap.eval (IndexType.fromFin (I := FinHTuple shape) t).val).toScalar]'(
          FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) t).isLt)))
          rparams (fun i => Cx.toPair (cparams i)) := by
  unfold gatherRealMap
  rw [getElem_rgmapFlat k rparams cparams (Cx.flatPairs (R := R) xs) xmap t
    ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) t).isLt⟩ rfl,
    Cx.Lemmas.flatPairs_pair]
  rfl

end NumLean.KernelLang.Ops.Internal
