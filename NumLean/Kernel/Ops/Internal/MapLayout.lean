/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.Map
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Interface.Spec.TensorKernelLemmas

/-!
# Element-wise maps through layouts of any rank: the proofs

The proofs of the theorems about `Ops.map`, `Ops.zip` (`Ops/Map.lean`), listed in `Ops/MapLemmas.lean`:

* `getElem_map_dest`, `getElem_map_other`, `getElem_map`: every entry of `map`, in every model: inside the range of
  the layout the tree at the entry, outside it the entry;
* `getElem_zip_dest`, `getElem_zip_other`, `getElem_zip`: the same for `zip`, the second operand read at the entry
  of the same index under its layout;
* `toVector_map`, `toVector_zip`: **`Vector.tensorMap f`, `Vector.tensorZip f`** when the tree computes `f`.
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}
variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-! ### `map` -/

/-- **The entry of `map` at the position of the work item `i`**: the tree at the entry. -/
theorem getElem_map_dest {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (map k params xs xmap hx)[j] = k.eval (fun _ => xs[j]) params := by
  have hpos := Layout.Lemmas.posN_ints0 xmap i.val i.isLt
  rw [hj] at hpos
  unfold map
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.mapN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  have hd := MapExpr.Lemmas.mapN_destAt k (Layout.grid1 xmap).dims.length (Layout.ints0 xmap) params
    ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0
  have hv := MapExpr.Lemmas.mapN_valAt k (Layout.grid1 xmap).dims.length (Layout.ints0 xmap) params
    ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) i.val 0
  rw [hpos] at hd
  have key := StoreKernel.Lemmas.evalSeq_dest (k.mapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) params) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap) n
    (MapExpr.Lemmas.mapN_independent k _ _ params _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx)) (initFn xs)
    (i := i.val) (s := 0) i.isLt (by rw [MapExpr.Lemmas.mapN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  refine key.trans ?_
  congr 1
  funext v
  match v with
  | 0 =>
    show (AnyBuf.ofTensor xs).view.read (Update.posN (Layout.ints0 xmap) _ (0 * _) _ _) = _
    rw [Nat.zero_mul, hpos, AnyBuf.Lemmas.read_ofTensor]

/-- **An entry of `map` outside the layout is the entry of `xs`.** -/
theorem getElem_map_other {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (j : Fin n)
    (hno : ∀ i : Fin shape.numel,
      (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (map k params xs xmap hx)[j] = xs[j] := by
  unfold map
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.mapN (Layout.grid1 xmap).dims.length) _
    (AnyBuf.ofTensor xs, ()) (Layout.grid1 xmap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (k.mapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) params) ((AnyBuf.ofTensor xs).view, ())
    (Layout.grid1 xmap) n (initFn xs) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin xs j)
  rw [MapExpr.Lemmas.mapN_destAt, Layout.Lemmas.posN_ints0 xmap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `map`, in every model**: inside the range of the layout the tree at the entry, outside it the
entry. -/
theorem getElem_map {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (idx : Nat) (hidx : idx < n) :
    (map k params xs xmap hx)[idx]
      = if idx ∈ xmap.rangeNat then k.eval (fun _ => xs[idx]) params else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    rw [← hft] at hspec
    exact getElem_map_dest k params xs xmap hx (IndexType.toFin (xmap.rangeNatInv idx hi)) ⟨idx, hidx⟩ hspec
  · rename_i hi
    refine getElem_map_other k params xs xmap hx ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-- **`map` is `Vector.tensorMap f`** when the tree computes `f`, in every model. -/
theorem toVector_map {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    (map k params xs xmap hx).toVector = Vector.tensorMap f xs.toVector xmap hx := by
  ext idx hidx
  rw [Vector.getElem_tensorMap, Tensor.Lemmas.getElem_toVector]
  show (map k params xs xmap hx)[(⟨idx, hidx⟩ : Fin n)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_map]
  by_cases hi : idx ∈ xmap.rangeNat
  · simp only [hi, ↓reduceIte, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    refine (hk _).trans ?_
    exact congrArg f (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm
  · simp only [hi, ↓reduceIte, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    exact (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm

/-! ### `zip` -/

/-- **The entry of `zip` at the position of the work item `i`**: the tree at the entry and at the entry of `ys` of
the same index. -/
theorem getElem_zip_dest {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m))
    (i : Fin shape.numel) (j : Fin n)
    (hj : (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar = j.val) :
    (zip k params xs xmap hx ys ymap)[j]
      = k.eval ![xs[j], ys[(⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap
          (IndexType.fromFin (I := FinHTuple shape) i).val (IndexType.fromFin (I := FinHTuple shape) i).isLt⟩ :
            Fin m)]] params := by
  have hpos := Layout.Lemmas.posN_ints2_x xmap ymap i.val i.isLt
  rw [hj] at hpos
  have hposY := Layout.Lemmas.posN_ints2_y xmap ymap i.val i.isLt
  unfold zip
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.mapN (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) (Layout.grid2 xmap ymap) .here _ _ j).trans ?_
  have hd := MapExpr.Lemmas.mapN_destAt k (Layout.grid2 xmap ymap).dims.length (Layout.ints2 xmap ymap) params
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
  have hv := MapExpr.Lemmas.mapN_valAt k (Layout.grid2 xmap ymap).dims.length (Layout.ints2 xmap ymap) params
    ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ())) (Layout.grid2 xmap ymap) i.val 0
  rw [hpos] at hd
  have key := StoreKernel.Lemmas.evalSeq_dest (k.mapN (Layout.grid2 xmap ymap).dims.length)
    (k.layoutParams _ (Layout.ints2 xmap ymap) params) ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ()))
    (Layout.grid2 xmap ymap) n
    (MapExpr.Lemmas.mapN_independent k _ _ params _ _ n (Lemmas.zip_posX_inj xmap ymap hx)) (initFn xs)
    (i := i.val) (s := 0) i.isLt (by rw [MapExpr.Lemmas.mapN_countAt]; omega)
    (by rw [hd]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast j.isLt⟩)
  rw [hd, hv] at key
  refine key.trans ?_
  congr 1
  funext v
  match v with
  | 0 =>
    show (AnyBuf.ofTensor xs).view.read (Update.posN (Layout.ints2 xmap ymap) _ (0 * _) _ _) = _
    rw [Nat.zero_mul, hpos, AnyBuf.Lemmas.read_ofTensor]
    rfl
  | 1 =>
    show (AnyBuf.ofTensor ys).view.read (Update.posN (Layout.ints2 xmap ymap) _ (1 * _) _ _) = _
    rw [Nat.one_mul, hposY]
    exact AnyBuf.Lemmas.read_ofTensor ys ⟨_, _⟩

/-- **An entry of `zip` outside the destination layout is the entry of `xs`.** -/
theorem getElem_zip_other {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m)) (j : Fin n)
    (hno : ∀ i : Fin shape.numel,
      (xmap.eval (IndexType.fromFin (I := FinHTuple shape) i).val).toScalar ≠ j.val) :
    (zip k params xs xmap hx ys ymap)[j] = xs[j] := by
  unfold zip
  refine (StoreKernel.Lemmas.getElem_runInPlace (k.mapN (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) (Layout.grid2 xmap ymap) .here _ _ j).trans ?_
  refine (StoreKernel.Lemmas.evalSeq_untouched (k.mapN (Layout.grid2 xmap ymap).dims.length)
    (k.layoutParams _ (Layout.ints2 xmap ymap) params) ((AnyBuf.ofTensor xs).view, ((AnyBuf.ofTensor ys).view, ()))
    (Layout.grid2 xmap ymap) n (initFn xs) j.val fun i s hi _ => ?_).trans (KernelLang.Lemmas.initFn_fin xs j)
  rw [MapExpr.Lemmas.mapN_destAt, Layout.Lemmas.posN_ints2_x xmap ymap i hi]
  intro h
  exact hno ⟨i, hi⟩ (by exact_mod_cast h)

open Classical in
/-- **Every entry of `zip`, in every model**: inside the range of the destination layout the tree at the entry and
at the entry of `ys` of the same index, outside it the entry. -/
theorem getElem_zip {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m]) (ymap : Layout shape h(m)) (idx : Nat)
    (hidx : idx < n) :
    (zip k params xs xmap hx ys ymap)[idx]
      = if hi : idx ∈ xmap.rangeNat then
          k.eval ![xs[idx], ys[(ymap (xmap.rangeNatInv idx hi) : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
            (xmap.rangeNatInv idx hi).isLt)] params
        else xs[idx] := by
  split
  · rename_i hi
    have hspec : (xmap.eval (xmap.rangeNatInv idx hi).val).toScalar = idx := Classical.choose_spec hi
    have hft : IndexType.fromFin (I := FinHTuple shape) (IndexType.toFin (xmap.rangeNatInv idx hi))
        = xmap.rangeNatInv idx hi := IndexType.fromFin_toFin _
    have hspec' := hspec
    rw [← hft] at hspec'
    refine (getElem_zip_dest k params xs xmap hx ys ymap (IndexType.toFin (xmap.rangeNatInv idx hi)) ⟨idx, hidx⟩
      hspec').trans ?_
    simp only [hft]
    rfl
  · rename_i hi
    refine getElem_zip_other k params xs xmap hx ys ymap ⟨idx, hidx⟩ fun i he => hi ?_
    exact ⟨IndexType.fromFin (I := FinHTuple shape) i, he⟩

/-- **`zip` is `Vector.tensorZip f`** when the tree computes `f`, in every model. -/
theorem toVector_zip {nparam n m : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (f : R → R → R)
    (hk : IsMap₂ k params f) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : R^[m])
    (ymap : Layout shape h(m)) :
    (zip k params xs xmap hx ys ymap).toVector = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap := by
  ext idx hidx
  rw [Vector.getElem_tensorZip, Tensor.Lemmas.getElem_toVector]
  show (zip k params xs xmap hx ys ymap)[(⟨idx, hidx⟩ : Fin n)] = _
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat, getElem_zip]
  by_cases hi : idx ∈ xmap.rangeNat
  · simp only [hi, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    refine (hk _).trans ?_
    show f _ _ = f _ _
    congr 1
    exact Tensor.Lemmas.getElem_nat_eq_getElem_toVector ..
  · simp only [hi, ↓reduceDIte, Tensor.Lemmas.getElem_toVector]
    exact (Tensor.Lemmas.getElem_fin_eq_getElem_nat xs ⟨idx, hidx⟩).symm

end NumLean.KernelLang.Ops.Internal
