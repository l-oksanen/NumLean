/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.Internal.RowMajor
public import NumLean.Index.HTuple.RangeLemmas

/-!
# The tactic `get_tensor_elem_tactic`

Proves the bounds of `xs[f i]` from `HTuple` range membership with `grind` and the lemmas tagged
`grind_htuple_order`, and extends `get_elem_tactic_extensible` with it. The lemmas are in
`NumLean/Index/HTuple/Order.lean` and `NumLean/Index/HTuple/RangeLemmas.lean`. The `FinHTupleMap` rules that extend
`get_tensor_elem_tactic` are in `NumLean/Index/Layout.lean`.
-/

@[expose] public section

open Lean Std PRange

namespace NumLean.HTuple.Range

/-- Base fallback for `get_tensor_elem_tactic`, using the generic `HTuple` order grind set. -/
macro "get_tensor_elem_tactic_base" : tactic =>
  `(tactic|
    first
    | grind only [$(mkIdent `grind_htuple_order):ident]
    | exact mem_rco_mono (by assumption)
        (by grind only [$(mkIdent `grind_htuple_order):ident])
        (by grind only [$(mkIdent `grind_htuple_order):ident]))

/-- Prove simple scalar bounds from `HTuple` half-open range membership hypotheses. -/
macro "get_tensor_elem_tactic" : tactic => `(tactic| get_tensor_elem_tactic_base)

macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| get_tensor_elem_tactic)


end NumLean.HTuple.Range
