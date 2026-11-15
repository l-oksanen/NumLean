module

public import Lean

@[expose] public section

/-!
# The `grind_htuple_order` attribute

Registers the `grind` attribute set `grind_htuple_order` that tags the lemmas on the elementwise
order and the range membership of `HTuple`; `NumLean/Index/Internal/GetElemTactic.lean` runs it.
-/

open Lean

namespace NumLean.HTuple.Range

register_grind_attr grind_htuple_order

end NumLean.HTuple.Range
