/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import Lean.Data.Json.FromToJson

/-!
# Data of the class hierarchy graph

The structures `HierarchyClassNode`, `HierarchyClassEdge`, `HierarchyInstanceEdge` and `HierarchyGraph`,
with their JSON encoding, that `Meta/HierarchyGraph.lean` fills and the widget reads.
-/

@[expose] public section

namespace NumLean
namespace HierarchyGraph

open Lean

inductive HierarchyEdgeKind where
  | extends
  | assumes
deriving Repr, BEq, Inhabited, ToJson, FromJson

structure HierarchyClassNode where
  name : Name
  label : String
  type : String
  tag? : Option Name
  tags : Array Name := #[]
deriving Repr, Inhabited, ToJson, FromJson

structure HierarchyClassEdge where
  source : Name
  target : Name
  kind : HierarchyEdgeKind
deriving Repr, Inhabited, ToJson, FromJson

structure HierarchyInstanceEdge where
  name : Name
  label : String
  inputs : Array Name
  output : Name
  type : String
  priority? : Option Nat
  tag? : Option Name
  tags : Array Name := #[]
deriving Repr, Inhabited, ToJson, FromJson

structure HierarchyGraph where
  classes : Array HierarchyClassNode
  classEdges : Array HierarchyClassEdge
  instances : Array HierarchyInstanceEdge
deriving Repr, Inhabited, ToJson, FromJson

end HierarchyGraph
end NumLean
