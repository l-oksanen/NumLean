module

public import NumLean.Sparse.Internal.Compressed.Pattern
public import NumLean.Sparse.Internal.SparseVector.Algebra
public import NumLean.Sparse.SparseVector

/-!
# `CompressedLayout`: the operations on the values that keep the pattern

`0` (the empty pattern), `c • L`, `-L` and `addSamePattern L M h` (`h : L.pattern = M.pattern`) act on the
values with the tensor operations of NumLean and keep the pattern, so they are `O(nnz)` and move no
index. The entry at `(o, n)` follows the operation (`get_smul`, `get_neg`, `get_addSamePattern`,
`get_zero`) because an entry that is not stored is `0` and the operation fixes `0` for every `X` with the
flat laws (`SparseVector.Internal.smul_zero_of_flat`, `neg_zero_of_flat`, `add_zero_of_flat`). They are
the operations of `CsrMatrix` and `CscMatrix`, which are the two readings of the layout.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The layout with no stored entry: the empty pattern. -/
instance : Zero (CompressedLayout X nOuter nInner) :=
  ⟨⟨CompressedPattern.empty nOuter nInner, Tensor.ofFn fun i => i.elim0⟩⟩

section Ops

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- `c • L` has the pattern of `L` and the values `c • L.values`. -/
instance : SMul K (CompressedLayout X nOuter nInner) := ⟨fun c L => ⟨L.pattern, c • L.values⟩⟩

/-- `-L` has the pattern of `L` and the values `-L.values`. -/
instance : Neg (CompressedLayout X nOuter nInner) := ⟨fun L => ⟨L.pattern, -L.values⟩⟩

/-- The sum of two layouts with the same pattern: the pattern of `L` and the sum of the values
(`Tensor.reindex` moves no data). -/
def addSamePattern (L M : CompressedLayout X nOuter nInner) (h : L.pattern = M.pattern) :
    CompressedLayout X nOuter nInner :=
  ⟨L.pattern, L.values + M.values.reindex (congrArg CompressedPattern.nnz h).symm⟩

omit [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K] in
/-- Nothing is stored in the zero layout. -/
@[simp] theorem get_zero [Zero X] (o : Fin nOuter) (n : Fin nInner) :
    (0 : CompressedLayout X nOuter nInner).get o n = 0 := by
  unfold get
  cases (0 : CompressedLayout X nOuter nInner).pattern.find o n.1 with
  | none => rfl
  | some k => exact k.elim0

variable [Zero X] [LawfulRingOps K] [LawfulTensorRingOps Ks K] [HasFlatRepr.LawfulZero X Ks]

theorem get_smul [SMul K X] [HasFlatRepr.LawfulSMul K X Ks] (c : K)
    (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Fin nInner) :
    (c • L).get o n = c • L.get o n :=
  SparseVector.Internal.entry_map L.values (L.pattern.find o n.1) _ (c • ·)
    (SparseVector.Internal.smul_zero_of_flat c) fun k => Tensor.getElem_smul c L.values k

theorem get_neg [Neg X] [HasFlatRepr.LawfulNeg X Ks] (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) (n : Fin nInner) : (-L).get o n = -L.get o n :=
  SparseVector.Internal.entry_map L.values (L.pattern.find o n.1) _ Neg.neg
    SparseVector.Internal.neg_zero_of_flat fun k => Tensor.getElem_neg L.values k

theorem get_addSamePattern [Add X] [HasFlatRepr.LawfulAdd X Ks] (L M : CompressedLayout X nOuter nInner)
    (h : L.pattern = M.pattern) (o : Fin nOuter) (n : Fin nInner) :
    (L.addSamePattern M h).get o n = L.get o n + M.get o n := by
  obtain ⟨pL, vL⟩ := L
  obtain ⟨pM, vM⟩ := M
  cases h
  exact SparseVector.Internal.entry_add vL (pL.find o n.1) vM _
    SparseVector.Internal.add_zero_of_flat fun k => Tensor.getElem_add _ _ k

end Ops

end CompressedLayout

end NumLean
