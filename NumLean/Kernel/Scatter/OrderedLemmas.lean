module

public import NumLean.Kernel.Scatter.Internal.Entries
public import NumLean.Kernel.Scatter.Internal.Ordered

/-!
# The ordered scatter-add through layouts: the theorems

The theorems about the definitions of `Scatter/Ordered.lean`, in the namespace `ScatterAdd.Lemmas`, proved in
`Scatter/Internal/Ordered.lean` and `Scatter/Internal/Entries.lean`:

* `fold_eq`: **the contributions to the destination of the indices `u` (along the axes along which the
  destination moves), in the row-major order of the positions on all the axes, are the entries along the axis
  along which it does not move, in the order of that axis**;
* `dot_keptDig`, `inBox_keptDig`: the destination position of indices is that of their indices along the axes
  along which the destination moves, and those are inside their axes;
* `dot_inj`: under `injCheck`, different indices have different positions;
* `inBox_dig`, `posN_inj`: the work items of the launch over the axes along which the destination moves have
  different destinations (the independence of `scatterRedN`);
* `red_le_of_ok`, `injCheck_of_ok`: what `ScatterAdd.ok` says;
* `entries_rowMajorIndex`: the entries of `0...shape` have the row-major positions `0, 1, …` in this order.
-/

@[expose] public section

namespace NumLean.KernelLang.ScatterAdd

open Axes

/-- **The ordered fold of the contributions to one destination**: over the positions of the axes `A` (at most one
of which does not move the destination), the fold that adds `g` of the source position of the positions whose
indices along the axes along which the destination moves are `u` is the fold over the axis along which it does
not move. -/
theorem Lemmas.fold_eq {R : Type} [Add R] (A : List (Nat × List Int)) (hred : (red A).length ≤ 1)
    (g : Int → R) (u : List Nat) (hu : InBox ((kept A).map (·.1)) u) (v : R) :
    (List.range (A.map (·.1)).prod).foldl (fun acc e =>
        if keptDig A (dig (A.map (·.1)) e) = u then acc + g (dot (dig (A.map (·.1)) e) (strides A 0)) else acc) v
      = (List.range (count A)).foldl (fun acc (t : Nat) =>
          acc + g (dot u (strides (kept A) 0) + ((t : Nat) : Int) * redStride A)) v :=
  Internal.fold_eq A hred g u hu v

/-- The destination position of indices is the position of their indices along the axes along which the
destination moves. -/
theorem Lemmas.dot_keptDig (A : List (Nat × List Int)) (ds : List Nat) (h : ds.length = A.length) :
    dot ds (strides A 1) = dot (keptDig A ds) (strides (kept A) 1) :=
  Internal.dot_keptDig A ds h

/-- The indices along the axes along which the destination moves of indices inside the axes are inside those
axes. -/
theorem Lemmas.inBox_keptDig (A : List (Nat × List Int)) (ds : List Nat) (h : InBox (A.map (·.1)) ds) :
    InBox ((kept A).map (·.1)) (keptDig A ds) :=
  Internal.inBox_keptDig A ds h

/-- **Under `injCheck`, different indices along the axes have different positions.** -/
theorem Lemmas.dot_inj (l : List (Nat × Int)) (h : injCheck l = true) (u u' : List Nat)
    (hu : InBox (l.map (·.1)) u) (hu' : InBox (l.map (·.1)) u') (he : dot u (l.map (·.2)) = dot u' (l.map (·.2))) :
    u = u' :=
  Internal.dot_inj l h u u' hu hu' he

/-- The indices by division of a position on the axes are inside the axes. -/
theorem Lemmas.inBox_dig (dims : List Nat) (i : Nat) (hi : i < dims.prod) : InBox dims (dig dims i) :=
  Internal.inBox_dig dims i hi

/-- `ok` bounds the number of axes along which the destination does not move. -/
theorem Lemmas.red_le_of_ok {A : List (Nat × List Int)} (h : ok A = true) : (red A).length ≤ 1 :=
  Internal.red_le_of_ok h

/-- `ok` gives `injCheck` of the axes along which the destination moves. -/
theorem Lemmas.injCheck_of_ok {A : List (Nat × List Int)} (h : ok A = true) : injCheck (keptAxes A) = true :=
  Internal.injCheck_of_ok h

/-- **The work items of the launch over the axes along which the destination moves have different
destinations**, under `injCheck` (the hypothesis of `Update.Lemmas.scatterRedN_independent`). -/
theorem Lemmas.posN_inj (A : List (Nat × List Int)) (h : injCheck (keptAxes A) = true) (off : Int)
    (post : List Int) (w w' : Nat) (hw : w < (Grid.ofDims ((kept A).map (·.1))).n)
    (hw' : w' < (Grid.ofDims ((kept A).map (·.1))).n)
    (he : Update.posN (fun j => (off :: strides (kept A) 1 ++ post).getD j 0)
        (Grid.ofDims ((kept A).map (·.1))).dims.length 0 (Grid.ofDims ((kept A).map (·.1))) w
      = Update.posN (fun j => (off :: strides (kept A) 1 ++ post).getD j 0)
        (Grid.ofDims ((kept A).map (·.1))).dims.length 0 (Grid.ofDims ((kept A).map (·.1))) w') : w = w' :=
  Internal.posN_inj A h off post w w' hw hw' he

/-- **The entries of `0...shape` have the row-major positions `0, 1, …, shape.numel - 1`, in this order.** -/
theorem Lemmas.entries_rowMajorIndex {p : HTuple.Profile} (shape : HTuple Nat p) :
    (NumLean.entries ((0 : HTuple Nat p)...shape)).map (fun x => x.1.rowMajorIndex shape)
      = List.range shape.numel :=
  Internal.entries_rowMajorIndex shape

end NumLean.KernelLang.ScatterAdd
