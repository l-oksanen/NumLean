/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.View
public import NumLean.Tactic.GetTensorElem
public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Index.Internal.RowMajor
public meta import NumLean.Index.HTuple
public meta import NumLean.Index.HTupleLemmas
public meta import NumLean.Index.HTuple.Notation
public meta import NumLean.Index.HTuple.RefinesLemmas
public meta import NumLean.Index.Internal.Descriptor
public meta import NumLean.Index.HTuple.Range
public meta import NumLean.Index.HTuple.RangeLemmas
public meta import NumLean.Tensor.Internal.Notation.Meta
public meta import Lean

/-!
# Elaborator of the slice notation

The syntax `x[a:b, i]&` (categories `hrange_axis` and `tensor_slice_axis`, term
`tensorSliceNotation`) and its elaborator: from the shape of the index type of `x` it builds the
layout of the slice, and the result is `Tensor.mkView x layout` followed by `View.toInjective`. The
axis forms are documented, with examples, in `Tensor/Notation.lean`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

open Lean Elab Term Meta Macro

declare_syntax_cat hrange_axis (behavior := both)
syntax term : hrange_axis
syntax ":" : hrange_axis
syntax term ":" : hrange_axis
syntax ":" term : hrange_axis
syntax term ":" term : hrange_axis

declare_syntax_cat tensor_slice_axis (behavior := both)
syntax hrange_axis : tensor_slice_axis
syntax "[" tensor_slice_axis,* "]" : tensor_slice_axis

syntax (name := tensorSliceNotation) term noWs "[" tensor_slice_axis,* "]&" : term

/-- The syntax of the `HTuple` shape of `shape`: `HTuple.unit`, `HTuple.leaf dim`, `HTuple.prod _ _`. -/
meta def IndexShape.toTerm (shape : IndexShape) : TermElabM (TSyntax `term) := do
  match shape with
  | .unit => `(HTuple.unit)
  | .leaf dim _ => do `(HTuple.leaf $(← Term.exprToSyntax dim))
  | .prod left right => do `(HTuple.prod $(← left.toTerm) $(← right.toTerm))

namespace SliceNotation

abbrev TermStx := TSyntax `term

meta def natLit? (t : TermStx) : Option Nat := t.raw.isNatLit?

meta def numLit? (n : TSyntax `num) : Option Nat := n.raw.isNatLit?

meta def subStx (hi lo : TermStx) : MacroM TermStx := do
  match natLit? hi, natLit? lo with
  | some hi, some lo => pure (Syntax.mkNatLit (hi - lo))
  | _, some 0 => pure hi
  | _, _ => `($hi - $lo)

meta def normalizeBoundStx (dim : TermStx) (bound : TermStx) : MacroM TermStx := do
  match bound with
  | `(term| - $n:num) => `($dim - $n)
  | _ => pure bound

meta def negNum? (bound : TermStx) : Option Nat :=
  match bound with
  | `(term| - $n:num) => numLit? n
  | _ => none

meta def rangeLenStx (dim? : Option Nat) (lo hi : TermStx) : MacroM TermStx := do
  match natLit? lo, natLit? hi with
  | some loNat, some hiNat => pure (Syntax.mkNatLit (hiNat - loNat))
  | some loNat, none =>
      match dim? with
      | some dimNat => pure (Syntax.mkNatLit (dimNat - loNat))
      | none => subStx hi lo
  | none, some _hiNat => subStx hi lo
  | none, none =>
      match dim?, negNum? lo, negNum? hi with
      | some _, some loNat, some hiNat => pure (Syntax.mkNatLit (loNat - hiNat))
      | some dimNat, some loNat, none => pure (Syntax.mkNatLit (dimNat - loNat))
      | _, _, _ => subStx hi lo

structure SliceOut where
  shape : TermStx
  layout : TermStx

structure SliceBuild where
  point : TermStx
  out? : Option SliceOut

instance : Inhabited SliceOut where
  default := { shape := ⟨Syntax.missing⟩, layout := ⟨Syntax.missing⟩ }

instance : Inhabited SliceBuild where
  default := { point := ⟨Syntax.missing⟩, out? := none }

meta def singleAxis? (axis : TSyntax `tensor_slice_axis) : Option (TSyntax `hrange_axis) :=
  match axis.raw with
  | .node _ k args =>
      if k == ``Parser.Term.hole then none else
      if args.size == 1 then some ⟨args[0]!⟩ else none
  | _ => none

meta def parseNested? (axis : TSyntax `tensor_slice_axis) : Option (Array (TSyntax `tensor_slice_axis)) :=
  let args := axis.raw.getArgs
  if args.size == 3 && isAtom "[" args[0]! && isAtom "]" args[2]! then
    some (args[1]!.getArgs.filter (fun stx => !(isAtom "," stx)) |>.map (fun stx => ⟨stx⟩))
  else
    none

meta def axisBounds (dim : TermStx) (dim? : Option Nat) (axis : TSyntax `hrange_axis) : MacroM (Bool × TermStx × TermStx × TermStx) := do
  match axis with
  | `(hrange_axis| :) =>
      pure (true, ← `(0), dim, dim)
  | `(hrange_axis| - $n:num :) =>
      let lo ← `($dim - $n)
      let len : TermStx ←
        match dim?, numLit? n with
        | some _, some n => pure (Syntax.mkNatLit n)
        | _, _ => subStx dim lo
      pure (true, lo, dim, len)
  | `(hrange_axis| $lo:term :) =>
      let lo ← normalizeBoundStx dim lo
      pure (true, lo, dim, ← rangeLenStx dim? lo dim)
  | `(hrange_axis| : - $n:num) =>
      let hi ← `($dim - $n)
      let len : TermStx ←
        match dim?, numLit? n with
        | some dimNat, some n => pure (Syntax.mkNatLit (dimNat - n))
        | _, _ => subStx hi (← `(0))
      pure (true, ← `(0), hi, len)
  | `(hrange_axis| : $hi:term) =>
      let hi ← normalizeBoundStx dim hi
      pure (true, ← `(0), hi, hi)
  | `(hrange_axis| - $n:num : - $m:num) =>
      let lo ← `($dim - $n)
      let hi ← `($dim - $m)
      let len : TermStx ←
        match numLit? n, numLit? m with
        | some n, some m => pure (Syntax.mkNatLit (n - m))
        | _, _ => subStx hi lo
      pure (true, lo, hi, len)
  | `(hrange_axis| $lo:term : - $m:num) =>
      let lo ← normalizeBoundStx dim lo
      let hi ← `($dim - $m)
      pure (true, lo, hi, ← rangeLenStx dim? lo hi)
  | `(hrange_axis| - $n:num : $hi:term) =>
      let lo ← `($dim - $n)
      let hi ← normalizeBoundStx dim hi
      pure (true, lo, hi, ← subStx hi lo)
  | `(hrange_axis| $lo:term : $hi:term) =>
      let lo ← normalizeBoundStx dim lo
      let hi ← normalizeBoundStx dim hi
      pure (true, lo, hi, ← rangeLenStx dim? lo hi)
  | `(hrange_axis| $point:term) =>
      let point ← normalizeBoundStx dim point
      pure (false, point, point, ← `(1))
  | _ => Macro.throwUnsupported

meta partial def buildSlice (sourceShape : IndexShape) (axis : TSyntax `tensor_slice_axis) :
    TermElabM SliceBuild := do
  match sourceShape with
  | .unit =>
      let some axes := parseNested? axis
        | throwErrorAt axis "expected an empty slice axis for tensor rank zero"
      if axes.size != 0 then
        throwErrorAt axis "tensor rank zero expects no slice axes"
      pure { point := ← `(HTuple.unit), out? := none }
  | .leaf dimExpr dim? =>
      let some axis := singleAxis? axis
        | throwErrorAt axis "expected a slice axis for tensor rank leaf"
      let dim ← Term.exprToSyntax dimExpr
      let (isRange, lo, _hi, len) ← liftMacroM <| axisBounds dim dim? axis
      let point ← `(HTuple.leaf $lo)
      if isRange then
        let shape ← `(HTuple.leaf $len)
        let layout ← `(FinHTupleMap.contiguous1D (len := $len) (n := $dim) $lo (by first | omega | (simp; omega) | simp))
        pure { point, out? := some { shape, layout } }
      else
        pure { point, out? := none }
  | .prod left right =>
      let some axes := parseNested? axis
        | throwErrorAt axis "expected nested slice axes for tensor product rank"
      if axes.size != 2 then
        throwErrorAt axis "nested tensor slice rank mismatch: expected exactly two components"
      let leftShape ← left.toTerm
      let rightShape ← right.toTerm
      let leftBuild ← buildSlice left ⟨axes[0]!⟩
      let rightBuild ← buildSlice right ⟨axes[1]!⟩
      let point ← `(HTuple.prod $leftBuild.point $rightBuild.point)
      let out? ←
        match leftBuild.out?, rightBuild.out? with
        | none, none => pure none
        | some out, none => do
            let constRight ← `(FinHTupleMap.const $out.shape $rightShape $(rightBuild.point) (by get_elem_tactic))
            let layout ← `(($out.layout).prod $constRight)
            pure (some { out with layout })
        | none, some out => do
            let constLeft ← `(FinHTupleMap.const $out.shape $leftShape $(leftBuild.point) (by get_elem_tactic))
            let layout ← `(($constLeft).prod $out.layout)
            pure (some { out with layout })
        | some lout, some rout => do
            let shape ← `(HTuple.prod $lout.shape $rout.shape)
            let layout ← `(($lout.layout).pair $rout.layout)
            pure (some { shape, layout })
      pure { point, out? }

meta def mkTopAxis (axes : Array (TSyntax `tensor_slice_axis)) : MacroM (TSyntax `tensor_slice_axis) := do
  match axes.toList with
  | [] => Macro.throwError "tensor slice notation needs at least one axis"
  | [axis] => pure axis
  | axis :: rest =>
      let mut args : Array Syntax := #[axis.raw]
      for axis in rest do
        args := args.push (mkAtom ",") |>.push axis.raw
      let node := Syntax.node SourceInfo.none `NumLean.Tensor.tensor_slice_axis_ #[mkAtom "[", Syntax.node SourceInfo.none nullKind args, mkAtom "]"]
      pure ⟨node⟩

end SliceNotation

open SliceNotation

@[term_elab tensorSliceNotation]
meta def elabTensorSliceNotation : TermElab := fun stx expectedType? => do
  match stx with
  | `(term| $x:term[$axes:tensor_slice_axis,*]&) => do
      let xExpr ← elabTerm x none
      let some (_X, I) ← tensorType? (← inferType xExpr)
        | throwErrorAt x "tensor slice notation expects a `Tensor`, got{indentExpr (← inferType xExpr)}"
      let sourceShape ←
        match ← indexShape? I with
        | some shape => pure shape
        | none => do
            -- This branch only reports an error: the instances below do not exist for an index type
            -- that `indexShape?` does not read, so it never recovers a shape.
            let nI ← mkFreshExprMVar (mkConst ``Nat)
            let indexCls ← mkAppM ``IndexType #[I, nI]
            let _ ← synthInstance indexCls
            let cls ← mkAppM ``TensorIndexType #[I, nI]
            let _ ← synthInstance cls
            throwError "tensor slice notation could not recover tensor shape from index type{indentExpr I}"
      let topAxis ← liftMacroM <| mkTopAxis axes.getElems
      let built ← buildSlice sourceShape topAxis
      let sourceShapeTerm ← sourceShape.toTerm
      let layoutStx ← liftMacroM <|
        match built.out? with
        | some out => pure out.layout
        | none => do
            `(FinHTupleMap.const (HTuple.leaf 1) $sourceShapeTerm $(built.point) (by get_elem_tactic))
      let xStx ← Term.exprToSyntax xExpr
      let viewStx ← `(Tensor.mkView $xStx $layoutStx)
      let injectiveViewStx ← `(($viewStx).toInjective (by simp [Tensor.mkView]; grind))
      match expectedType? with
      | some expected => elabTermEnsuringType injectiveViewStx expected
      | none => elabTerm injectiveViewStx none
  | _ => throwUnsupportedSyntax

end Tensor
end NumLean
