/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Fold
public import NumLean.Loop.FoldLemmas
public import NumLean.Loop.ForAll
public import NumLean.Loop.ForAllLemmas
public import NumLean.Loop.Range.HTupleLoops
public import NumLean.Loop.Range.HTuple
public import NumLean.Loop.Range.HTupleLemmas
public import NumLean.Loop.Range.Idx
public import NumLean.Loop.Internal.Commute
public import NumLean.Loop.Internal.Embedding
public import NumLean.Loop.Internal.Filter
public import NumLean.Loop.Internal.ForAllElab
public import NumLean.Loop.Internal.ForAllRcoNative
public import NumLean.Loop.Internal.ForAllSimpAttr
public import NumLean.Loop.Internal.HTupleEntries
public import NumLean.Loop.Internal.HTupleFold
public import NumLean.Loop.Internal.HTupleForAllIn
public import NumLean.Loop.Internal.ProdFold
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range
public import NumLean.Loop.Range.Iso
public import NumLean.Loop.RangeLemmas
public import NumLean.Loop.Range.Rco
public import NumLean.Loop.Range.RcoLoops

/-!
# Loops: folds, ranges and the `for_all` notation

Entry point of the loop library:

* `Fold.lean`: the class `Fold`; `ForAll.lean`: the `for_all` / `for_all_fast` loop notation.
* `Range.lean`: ranges of a fold (native steps, finite views); `Range/`: the ranges themselves:
  * `Range/Rco.lean`: native folds over `Std.Rco`; `Range/RcoLoops.lean`: `for_all` over `Std.Rco`
    and folds over product ranges;
  * `Range/HTuple.lean`, `Range/HTupleLoops.lean`: ranges of hierarchical tuples, their folds and
    `for_all`;
  * `Range/Idx.lean`: loops over integer index ranges, `for_all (i : Idx64 lo hi)` with a static
    fits proof and `for_all (i : Idx lo hi)` with one run-time check;
  * `Range/Iso.lean`: folds transported along range isomorphisms.

The lemmas are in `FoldLemmas.lean`, `ForAllLemmas.lean` (`for_all_fast` over `ℕ` ranges),
`RangeLemmas.lean` and `Range/HTupleLemmas.lean`.
-/

@[expose] public section
