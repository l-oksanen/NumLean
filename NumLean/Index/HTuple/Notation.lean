/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple

/-!
# Notation for hierarchical tuples

The syntax categories and macros of `h(a, b, (c, d))` (an `HTuple` with leaves `a`, `b`, `c`, `d`)
and `hp(•, (•, •))` (a `HTuple.Profile`), and the unexpanders that print `HTuple.leaf`,
`HTuple.prod` and `Profile.{unit,leaf,prod}` in this notation. It serves
`NumLean/Index/HTuple.lean`.
-/

@[expose] public section

namespace NumLean

namespace HTuple

declare_syntax_cat htuple_stx (behavior := both)
syntax term : htuple_stx
syntax (priority := high) htuple_stx ", " htuple_stx,* : htuple_stx
syntax (priority := high) "(" htuple_stx ")" : htuple_stx

/-- Tuple notation for homogeneous hierarchical tuples.

Each argument becomes a leaf, comma-separated arguments become right-associated products, and
syntactic nested tuples are decomposed recursively. -/
syntax "h(" htuple_stx ")" : term
syntax "h()" : term

open Lean Syntax
macro_rules
  | `(term| h()) => `(HTuple.unit)
  | `(htuple_stx| ( $x:htuple_stx ) ) =>
    `(htuple_stx| $x:htuple_stx )

  | `(htuple_stx| $x:term )     => `(HTuple.leaf $x)

  | `(htuple_stx| $x:htuple_stx , $y:htuple_stx, $ys:htuple_stx,* ) =>
    `(htuple_stx| $x:htuple_stx , ($y:htuple_stx, $ys:htuple_stx,*) )

  | `(htuple_stx| $x:htuple_stx , $y:htuple_stx ) => `(HTuple.prod h($x:htuple_stx) h($y:htuple_stx))

  | `(term| h( $x:htuple_stx )) => do
    let x ← `(htuple_stx| ( $x:htuple_stx ))
    match ← Macro.expandMacro? x.raw with
    | some x => return x
    | none => Macro.throwUnsupported

@[app_unexpander HTuple.leaf] meta def unexpandHTupleLeaf : Lean.PrettyPrinter.Unexpander
  | `($(_) $x:term) => `(h($x:term))
  | _ => throw ()

@[app_unexpander HTuple.prod] meta def unexpandHTupleProd : Lean.PrettyPrinter.Unexpander
  | `($(_) h($x:term) h($y:htuple_stx) ) => `(h($x:term, $y))
  | `($(_) h($x:htuple_stx) h($y:htuple_stx) ) => `(h(($x), $y))
  | _ => throw ()


declare_syntax_cat htuple_profile_stx (behavior := both)
syntax "•" : htuple_profile_stx
syntax (priority := high) htuple_profile_stx ", " htuple_profile_stx,* : htuple_profile_stx
syntax (priority := high) "(" htuple_profile_stx ")" : htuple_profile_stx

open Lean Syntax
syntax:max "hp(" htuple_profile_stx ")" : term
syntax:max "hp()" : term

macro_rules
  | `(term| hp()) => `(HTuple.Profile.unit)
  | `(htuple_profile_stx| ( $x:htuple_profile_stx ) ) =>
    `(htuple_profile_stx| $x:htuple_profile_stx )

  | `(htuple_profile_stx| • ) => `(HTuple.Profile.leaf)

  | `(htuple_profile_stx| $x:htuple_profile_stx , $y:htuple_profile_stx, $ys:htuple_profile_stx,* ) =>
    `(htuple_profile_stx| $x:htuple_profile_stx , ($y:htuple_profile_stx, $ys:htuple_profile_stx,*) )

  | `(htuple_profile_stx| $x:htuple_profile_stx , $y:htuple_profile_stx ) =>
    `(HTuple.Profile.prod hp($x:htuple_profile_stx) hp($y:htuple_profile_stx))

  | `(term| hp( $x:htuple_profile_stx )) => do
    let x ← `(htuple_profile_stx| ( $x:htuple_profile_stx ))
    match ← Macro.expandMacro? x.raw with
    | some x => return x
    | none => Macro.throwUnsupported

@[app_unexpander Profile.leaf] meta def unexpandHTupleProfileLeaf : Lean.PrettyPrinter.Unexpander
  | `($(_)) => `(hp(•))

@[app_unexpander Profile.unit] meta def unexpandHTupleProfileUnit : Lean.PrettyPrinter.Unexpander
  | `($_) => `(hp())

@[app_unexpander Profile.prod] meta def unexpandHTupleProfileProd : Lean.PrettyPrinter.Unexpander
  | `($(_) hp(•) hp($y:htuple_profile_stx)) => `(hp(•, $y))
  | `($(_) hp($x:htuple_profile_stx) hp($y:htuple_profile_stx)) => `(hp(($x), $y))
  | _ => throw ()

end HTuple

end NumLean
