/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Internal.RcoNative

/-!
# Folds over `Std.Rco` ranges

The native steps `RcoNativeStep` of `Nat`, `Int`, `UInt64`, `USize`, `Int64`, `Int32`, and the
`FoldEntries` and `Fold` instances of `Std.Rco α` for every `RcoNativeStep α`: a fold over
`[lo:hi)` is a native loop on the machine type (`Loop/Range.lean` has the classes). Each instance
is a call to its construction in `Loop/Internal/RcoNative.lean`; the lawful instances are there
too.
-/

@[expose] public section

namespace NumLean

section

@[always_inline, inline] instance instRcoNativeStepNat : RcoNativeStep Nat :=
  NumLean.Internal.instRcoNativeStepNat

end

section

@[always_inline, inline] instance instRcoNativeStepInt : RcoNativeStep Int :=
  NumLean.Internal.instRcoNativeStepInt

end

section

@[always_inline, inline] instance instRcoNativeStepUInt64 : RcoNativeStep UInt64 :=
  NumLean.Internal.instRcoNativeStepUInt64

end

section

@[always_inline, inline] instance instRcoNativeStepUSize : RcoNativeStep USize :=
  NumLean.Internal.instRcoNativeStepUSize

end

section

@[always_inline, inline] instance instRcoNativeStepInt64 : RcoNativeStep Int64 :=
  NumLean.Internal.instRcoNativeStepInt64

end

section

@[always_inline, inline] instance instRcoNativeStepInt32 : RcoNativeStep Int32 :=
  NumLean.Internal.instRcoNativeStepInt32

end

section

@[always_inline, inline, default_instance low] instance instFoldEntriesRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] : FoldEntries (Std.Rco α) α inferInstance :=
  NumLean.Internal.instFoldEntriesRcoNative

end

section

@[always_inline, inline, default_instance low] instance instFoldRcoNative {α : Type u}
    [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] : Fold (Std.Rco α) :=
  NumLean.Internal.instFoldRcoNative

end

end NumLean
