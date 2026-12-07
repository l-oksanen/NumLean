/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tactic.ApplyRuleSets
public import NumLean.Tactic.GetTensorElem
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Tactic.IdxBounds
public import NumLean.Tactic.TBounds

/-!
# Tactic: tactics of the library

* `ApplyRuleSets.lean` (with `ApplyRuleSets/`): the framework of the rule-set tactics, whose rules
  are declared with attributes and applied by a rule procedure.
* `GetTensorElem.lean`, `GetTensorElemInit.lean`: `get_tensor_elem_tactic`, the proof of the bound of
  an index in a tensor.
* `IdxBounds.lean`: `idx_bounds`, the index bounds of `Idx` arithmetic (`x[i - 1]` for `i : Idx 0 n` on
  `R^[Idx (-1) (n + 1)]`), by `omega`.
* `TBounds.lean`: `tbounds`, the index bounds of flat tensor access.
-/

@[expose] public section
