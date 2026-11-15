module

public import NumLean.Index.HTupleNotation
public import NumLean.Index.Range

@[expose] public section

/-!
# Lemmas on ranges of hierarchical tuples

The simp lemmas of `HTuple.numel`, `dot_map_mul_left` and the agreement of `rowMajorIndex`,
`colMajorIndex` with the dot product against their strides. It serves `NumLean/Index/Range.lean`.
-/

namespace NumLean

namespace HTuple

@[simp]
theorem numel_leaf (n : Nat) : (h(n) : HTuple Nat .leaf).numel = n := rfl

@[simp]
theorem numel_unit : (h() : HTuple Nat .unit).numel = 1 := rfl

@[simp]
theorem numel_prod {p q : Profile} (ns : HTuple Nat p) (ms : HTuple Nat q) :
    (HTuple.prod ns ms).numel = ns.numel * ms.numel := rfl

@[simp]
theorem rowMajorIndex_prod_leaf_leaf (i j n m : Nat) :
    (HTuple.prod (HTuple.leaf i) (HTuple.leaf j)).rowMajorIndex
      (HTuple.prod (HTuple.leaf n) (HTuple.leaf m)) = j + m * i := rfl

theorem dot_map_mul_left (n : Nat) {p : Profile} (i stride : HTuple Nat p) :
    i.dot (stride.map (fun x => n * x)) = n * i.dot stride := by
  induction p with
  | unit =>
      cases i
      cases stride
      rfl
  | leaf =>
      cases i with | leaf i =>
      cases stride with | leaf stride =>
      change i * (n * stride) = n * (i * stride)
      ac_rfl
  | prod p q hp hq =>
      cases i with | prod il ir =>
      cases stride with | prod sl sr =>
      change il.dot (sl.map (fun x => n * x)) + ir.dot (sr.map (fun x => n * x)) =
        n * (il.dot sl + ir.dot sr)
      rw [hp il sl, hq ir sr, Nat.left_distrib]

/-- Recursive row-major indexing agrees with evaluating against the row-major stride. -/
theorem rowMajorIndex_eq_dot_rowMajorStride {p : Profile} (i shape : HTuple Nat p) :
    rowMajorIndex i shape = i.dot (rowMajorStride shape) := by
  induction p with
  | unit =>
      cases i
      cases shape
      simp [rowMajorIndex, rowMajorStride, dot, dotWith]
  | leaf =>
      cases i with | leaf i =>
      cases shape with | leaf shape =>
      simp [rowMajorIndex, rowMajorStride, dot, dotWith]
  | prod p q hp hq =>
      cases i with | prod il ir =>
      cases shape with | prod sl sr =>
      change rowMajorIndex ir sr + sr.numel * rowMajorIndex il sl =
        il.dot ((rowMajorStride sl).map (fun x => sr.numel * x)) + ir.dot (rowMajorStride sr)
      rw [hp il sl, hq ir sr, dot_map_mul_left]
      omega

/-- Recursive column-major indexing agrees with evaluating against the column-major stride. -/
theorem colMajorIndex_eq_dot_colMajorStride {p : Profile} (i shape : HTuple Nat p) :
    colMajorIndex i shape = i.dot (colMajorStride shape) := by
  induction p with
  | unit =>
      cases i
      cases shape
      simp [colMajorIndex, colMajorStride, dot, dotWith]
  | leaf =>
      cases i with | leaf i =>
      cases shape with | leaf shape =>
      simp [colMajorIndex, colMajorStride, dot, dotWith]
  | prod p q hp hq =>
      cases i with | prod il ir =>
      cases shape with | prod sl sr =>
      change colMajorIndex il sl + sl.numel * colMajorIndex ir sr =
        il.dot (colMajorStride sl) + ir.dot ((colMajorStride sr).map (fun x => sl.numel * x))
      rw [hp il sl, hq ir sr, dot_map_mul_left]

end HTuple

end NumLean
