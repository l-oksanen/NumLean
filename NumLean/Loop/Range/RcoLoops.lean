/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Internal.ForAllRcoNative
public import NumLean.Loop.Internal.ProdFold

/-!
# `for_all` over `Std.Rco` ranges and folds over product ranges

* `ForAllIn' (Std.Rco α) α β` for every `RcoNativeStep α`: `for_all i ∈ [lo:hi)` is a native
  loop (`Loop/Internal/ForAllRcoNative.lean`);
* `Membership`, `FoldEntries` and `Fold` of `Std.Rco (α × β)`: the row-major fold over a product
  range, first component outer (`Loop/Internal/ProdFold.lean`).

Each instance is a call to its construction in `Loop/Internal/`; the lawful instances are there
too.
-/

@[expose] public section

namespace NumLean

section

@[always_inline, inline, default_instance low] instance instForAllIn'RcoNative {α : Type u}
    {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
        : ForAllIn' (Std.Rco α) α β inferInstance :=
  NumLean.Internal.instForAllIn'RcoNative

end

namespace Fold

section

variable {α : Type u} {β : Type v} [Membership α (Std.Rco α)] [Membership β (Std.Rco β)]

instance instMembershipRcoProd : Membership (α × β) (Std.Rco (α × β)) :=
  NumLean.Fold.Internal.instMembershipRcoProd

end

section

variable {α : Type u} {β : Type v} [Membership α (Std.Rco α)] [Membership β (Std.Rco β)]
variable [FoldEntries (Std.Rco α) α inferInstance] [FoldEntries (Std.Rco β) β inferInstance]

/-- Row-major fold over a product range: first component is outer, second component is inner. -/
@[always_inline, inline, default_instance low]
instance instFoldEntriesRcoProd : FoldEntries (Std.Rco (α × β)) (α × β) inferInstance :=
  NumLean.Fold.Internal.instFoldEntriesRcoProd

end

section

variable {α : Type u} {β : Type v} [Membership α (Std.Rco α)] [Membership β (Std.Rco β)]
variable [FoldEntries (Std.Rco α) α inferInstance] [FoldEntries (Std.Rco β) β inferInstance]
variable [Fold (Std.Rco α)] [Fold (Std.Rco β)]

@[always_inline, inline, default_instance low] instance instFoldRcoProd : Fold (Std.Rco (α × β)) :=
  NumLean.Fold.Internal.instFoldRcoProd

end

end Fold

end NumLean
