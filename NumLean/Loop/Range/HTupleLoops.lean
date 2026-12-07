/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Internal.HTupleFold
public import NumLean.Loop.Internal.HTupleForAllIn

/-!
# Folds and `for_all` over `HTuple` ranges

* `FoldEntries` and `Fold` of `Std.Rco (HTuple α p)`: the row-major fold over a box of
  hierarchical tuples (`Loop/Internal/HTupleFold.lean`);
* `ForAllIn' (Std.Rco (HTuple α p)) …`, through `ForAllInProfile p α β` built leaf by leaf
  (`Loop/Internal/HTupleForAllIn.lean`).

Each instance is a call to its construction in `Loop/Internal/`; the lawful instances are there
too.
-/

@[expose] public section

namespace NumLean

namespace HTuple.Range

section

variable {α : Type u} [LE α] [LT α]
variable [FoldEntries (Std.Rco α) α inferInstance]

instance {p : HTuple.Profile} : FoldEntries (Std.Rco (HTuple α p))
    (HTuple α p) HTuple.Range.instMembershipRcoHTuple :=
  NumLean.HTuple.Range.Internal.instFoldEntriesStdRco

end

section

variable {α : Type u} [LE α] [LT α]
variable [FoldEntries (Std.Rco α) α inferInstance]
variable [Fold (Std.Rco α)]

instance {p : HTuple.Profile} : Fold (Std.Rco (HTuple α p)) :=
  NumLean.HTuple.Range.Internal.instFoldStdRco

end

end HTuple.Range

section

variable {α : Type u} {β : Type v} [LE α] [LT α] [DecidableLT α]

@[always_inline, inline]
instance [ForAllIn' (Std.Rco α) α β inferInstance] : ForAllInProfile .leaf α β :=
  NumLean.Internal.instForAllInProfileLeaf

end

section

variable {α : Type u} {β : Type v} [LE α] [LT α] [DecidableLT α]

@[always_inline, inline] instance {p q : HTuple.Profile}
    [ForAllInProfile p α β] [ForAllInProfile q α β] : ForAllInProfile (.prod p q) α β :=
  NumLean.Internal.instForAllInProfileProd

end

section

variable {α : Type u} {β : Type v} [LE α] [LT α] [DecidableLT α]

@[always_inline, inline]
instance {p : HTuple.Profile} [ForAllInProfile p α β] : ForAllIn' (Std.Rco (HTuple α p))
    (HTuple α p) β HTuple.Range.instMembershipRcoHTuple :=
  NumLean.Internal.instForAllInStdRco

end

end NumLean
