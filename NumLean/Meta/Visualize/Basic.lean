/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Server.Rpc.Basic
public import ProofWidgets.Component.Basic
public import NumLean.Meta.Visualize.JavaScript
public meta import NumLean.Meta.Visualize.JavaScript

/-!
# Visualizer classes

The classes `Visualizer` (a visual representation that knows which widget JavaScript renders it) and
`Visualizable` (a type that has such a representation), and the widget component that displays it.
-/

@[expose] public section

namespace NumLean

open Lean Server ProofWidgets

/-- A concrete visual representation that knows which widget JavaScript renders it. -/
class Visualizer (α : Type u) where
  javascript : String
  encodeProps : α → StateM RpcObjectStore Json

/-- Convert a Lean value to visual data handled by a `Visualizer`. -/
class Visualizable (α : Type u) (vis : outParam (Type v)) where
  toVis : α → vis

namespace Visualize

@[widget_module]
meta def Component : ProofWidgets.Component Json where
  javascript := javascript

end Visualize

namespace Visualizable

def toRpc {α : Type u} {vis : Type v} [Visualizable α vis] [Visualizer vis]
    (x : α) : StateM RpcObjectStore Json :=
  Visualizer.encodeProps (Visualizable.toVis (vis := vis) x)

def javascriptFor {α : Type u} {vis : Type v} [Visualizable α vis] [Visualizer vis]
    (_x : α) : String :=
  Visualizer.javascript (α := vis)

end Visualizable

end NumLean
