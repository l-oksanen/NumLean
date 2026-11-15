module

public import Lean

/-!
# The `grind_htuple_order` attribute

Registers the `grind` attribute set `grind_htuple_order` that tags the lemmas on the elementwise
order and the range membership of `HTuple`; `NumLean/Index/Internal/GetElemTactic.lean` runs it.
-/

@[expose] public section

open Lean

namespace NumLean.HTuple.Range

register_grind_attr grind_htuple_order

end NumLean.HTuple.Range
