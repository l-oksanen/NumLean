module

public import NumLean.Tactic.ApplyRuleSets
public import NumLean.Tactic.GetTensorElem
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Tactic.TBounds

/-!
# Tactic: tactics of the library

* `ApplyRuleSets.lean` (with `ApplyRuleSets/`): the framework of the rule-set tactics, whose rules
  are declared with attributes and applied by a rule procedure.
* `GetTensorElem.lean`, `GetTensorElemInit.lean`: `get_tensor_elem_tactic`, the proof of the bound of
  an index in a tensor.
* `TBounds.lean`: `tbounds`, the index bounds of flat tensor access.
-/

@[expose] public section
