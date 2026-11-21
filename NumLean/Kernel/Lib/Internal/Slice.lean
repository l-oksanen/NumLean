module

public import NumLean.Kernel.Lib.Slice
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoresLemmas

/-!
# A contiguous part of a tensor: the theorems

* `Lemmas.getElem_sliceT`: the entry `e` of `sliceT off len x` is `x` read at `off + e`, in every model;
* `Lemmas.getElem_placeT`: the entries of `placeT off x y`: `x[g - off]` inside `off, …, off + k - 1`, else `y[g]`.

The kernels are in `Lib/Slice.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The entries of a slice**: `x` read at the offset plus the position. -/
theorem Lemmas.getElem_sliceT [KernelOps R] {n : Nat} (off len : Nat) (x : Tensor R (Fin n)) (e : Fin len) :
    (sliceT off len x)[e] = (AnyBuf.ofTensor x).view.read (((off + e.val : Nat)) : Int) := by
  unfold sliceT
  refine (ElemKernel.Lemmas.getElem_run sliceK _ _ (Fin len) e).trans ?_
  show (AnyBuf.ofTensor x).view.read ((off : Int) + (e.val : Int)) = _
  push_cast
  rfl

/-- **The entries of a tensor with a part put in**: the part inside its positions, the tensor elsewhere. -/
theorem Lemmas.getElem_placeT [KernelOps R] {k m : Nat} (off : Nat) (x : Tensor R (Fin k)) (y : Tensor R (Fin m))
    (g : Fin m) :
    (placeT off x y)[g] = if h : off ≤ g.val ∧ g.val < off + k then x[(⟨g.val - off, by omega⟩ : Fin k)] else y[g] := by
  unfold placeT
  refine (StoreKernel.Lemmas.getElem_run placeS _ _ (k : Grid) y _ g).trans ?_
  have hd : ∀ j t, placeS.destAt (R := R) ((off : Int), ()) ((AnyBuf.ofTensor x).view, ()) (k : Grid) j t
      = (off : Int) + (j : Int) := fun _ _ => rfl
  split
  · rename_i h
    have hmem : (placeS.destAt (R := R) ((off : Int), ()) ((AnyBuf.ofTensor x).view, ()) (k : Grid) (g.val - off) 0,
        placeS.valAt (R := R) ((off : Int), ()) ((AnyBuf.ofTensor x).view, ()) (k : Grid) (g.val - off) 0)
        ∈ placeS.stores (R := R) ((off : Int), ()) ((AnyBuf.ofTensor x).view, ()) (k : Grid) :=
      List.mem_flatMap.2 ⟨g.val - off, List.mem_range.2 (by show g.val - off < k; omega),
        List.mem_map.2 ⟨0, List.mem_range.2 (by show 0 < 1; omega), rfl⟩⟩
    have key := Stores.Lemmas.run_eq_writer (placeS.Lemmas.independent (R := R) _ _ k m) (initFn y) hmem
      (by rw [hd]; exact ⟨by omega, by have := g.isLt; omega⟩)
    rw [hd] at key
    have e1 : ((off : Int) + ((g.val - off : Nat) : Int)).toNat = g.val := by omega
    rw [e1] at key
    refine key.trans ?_
    exact AnyBuf.Lemmas.read_ofTensor x ⟨g.val - off, by omega⟩
  · rename_i h
    refine (Stores.Lemmas.run_of_not_dest m _ (initFn y) g.val fun w hw => ?_).trans
      (by simp only [initFn, g.isLt, ↓reduceDIte])
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hw
    show placeS.destAt (R := R) ((off : Int), ()) ((AnyBuf.ofTensor x).view, ()) (k : Grid) i s ≠ _
    rw [hd]
    have hi' : i < k := List.mem_range.1 hi
    omega

end NumLean.KernelLang
