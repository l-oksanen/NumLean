module

public import NumLean.Loop.Fold
public import NumLean.Loop.FoldLemmas
public import NumLean.Loop.ForAll
public import NumLean.Loop.ForAllLemmas
public import NumLean.Loop.HTupleLoops
public import NumLean.Loop.HTupleRange
public import NumLean.Loop.HTupleRangeLemmas
public import NumLean.Loop.IdxRange
public import NumLean.Loop.Internal.Commute
public import NumLean.Loop.Internal.Embedding
public import NumLean.Loop.Internal.Filter
public import NumLean.Loop.Internal.ForAllElab
public import NumLean.Loop.Internal.ForAllRcoNative
public import NumLean.Loop.Internal.ForAllSimpAttr
public import NumLean.Loop.Internal.HTupleFold
public import NumLean.Loop.Internal.HTupleForAllIn
public import NumLean.Loop.Internal.ProdFold
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range
public import NumLean.Loop.RangeIso
public import NumLean.Loop.RangeLemmas
public import NumLean.Loop.RcoFold
public import NumLean.Loop.RcoLoops

/-!
# Loops: folds, ranges and the `for_all` notation

Entry point of the loop library: the class `Fold` and its range instances (`NumLean/Loop/Fold.lean`,
`Range.lean`, `HTupleRange.lean`) and the `for_all` / `for_all_fast` loop notation
(`NumLean/Loop/ForAll.lean`), and the loops over integer index ranges, in two forms: `for_all (i : Idx64 lo hi)`
with a static fits proof, and `for_all (i : Idx lo hi)` with one run-time check (`IdxRange.lean`).
The lemmas are in `FoldLemmas.lean`, `ForAllLemmas.lean` (`for_all_fast` over `ℕ` ranges),
`RangeLemmas.lean`, `RangeIso.lean`
and `HTupleRangeLemmas.lean`; the instances of the ranges are declared in `RcoFold.lean` (native
`Std.Rco` folds), `RcoLoops.lean` (`for_all` over `Std.Rco`, product ranges) and `HTupleLoops.lean`
(`HTuple` ranges).
-/

@[expose] public section
