/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import Lean.Data.Json.FromToJson
public import NumLean.Meta.Visualize.Basic
public import NumLean.Meta.HierarchyGraph.Types
public meta import NumLean.Meta.HierarchyGraph.Types

/-!
# The class hierarchy graph

The attribute `hierarchy_graph` marks a class (with optional tags) or an instance. This file collects the
marked declarations into a `HierarchyGraph` (`HierarchyGraph/Types.lean`): the classes, their `extends` and
`assumes` edges and the instances between them. It is rendered by the widget of `Visualize.lean`.
-/

@[expose] public section

namespace NumLean
namespace HierarchyGraph

open Lean Meta Elab Command Server ProofWidgets

structure HierarchyGraphEntry where
  declName : Name
  tags : Array Name := #[]
deriving Inhabited, Repr

meta initialize hierarchyGraphExt : SimpleScopedEnvExtension HierarchyGraphEntry (Array HierarchyGraphEntry) ←
  registerSimpleScopedEnvExtension {
    name := by exact decl_name%
    initial := #[]
    addEntry := fun s e => s.push e
  }

syntax (name := hierarchyGraphAttr) "hierarchy_graph" (ppSpace ident)* : attr

meta def parseTags : Syntax → CoreM (Array Name)
  | `(attr| hierarchy_graph $[$tags]*) => pure (tags.map (·.getId))
  | _ => throwUnsupportedSyntax

meta initialize registerBuiltinAttribute {
  name := `hierarchyGraphAttr
  descr := "mark a class or instance declaration for hierarchy graph generation"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    let tags ← parseTags stx
    if !tags.isEmpty && (← getInstancePriority? decl).isSome then
      throwError "hierarchy_graph tags are only allowed on class declarations; use bare @[hierarchy_graph] for instances"
    hierarchyGraphExt.add { declName := decl, tags } kind
  erase := fun _ => throwError "can't remove hierarchy_graph attributes"
}

meta def shortLabel (name : Name) : String :=
  name.components.getLast?.map toString |>.getD name.toString

meta def generalTag : Name := `general

meta def otherTag : Name := `other

meta def entryMatchesTags (tags : Array Name) (entry : HierarchyGraphEntry) : Bool :=
  tags.isEmpty || entry.tags.any (tags.contains ·) || (entry.tags.isEmpty && tags.contains generalTag)

meta def classEntryTags (entry : HierarchyGraphEntry) : Array Name :=
  if entry.tags.isEmpty then #[generalTag] else entry.tags

meta def appClassName? (e : Expr) : MetaM (Option Name) := do
  let e ← whnfR e
  let fn := e.getAppFn
  let some n := fn.constName? | return none
  if (← isClass? e).isSome then
    return some n
  return none

meta def collectAssumedClasses (type : Expr) : MetaM (Array Name) := do
  forallTelescopeReducing type fun xs _ => do
    let mut result := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if decl.binderInfo.isInstImplicit then
        if let some cls ← appClassName? decl.type then
          unless result.contains cls do
            result := result.push cls
    return result

meta def resultClass? (type : Expr) : MetaM (Option Name) := do
  forallTelescopeReducing type fun _ body => appClassName? body

meta def typeString (e : Expr) : CoreM String :=
  return toString e

meta def classNode? (entry : HierarchyGraphEntry) : MetaM (Option HierarchyClassNode) := do
  unless isStructure (← getEnv) entry.declName do
    return none
  let info ← getConstInfo entry.declName
  return some {
    name := entry.declName
    label := shortLabel entry.declName
    type := ← typeString info.type
    tag? := (classEntryTags entry)[0]?
    tags := classEntryTags entry
  }

meta def parentClassEdges (className : Name) : CoreM (Array HierarchyClassEdge) := do
  let env ← getEnv
  if !isStructure env className then
    return #[]
  let info := getStructureInfo env className
  let mut edges := #[]
  for p in info.parentInfo do
    edges := edges.push { source := className, target := p.structName, kind := .extends }
  return edges

meta def ensureClassNode (nodes : Array HierarchyClassNode) (name : Name) : Array HierarchyClassNode :=
  if nodes.any (·.name == name) then
    nodes
  else
    nodes.push { name, label := shortLabel name, type := "", tag? := none }

meta def mergeTags (a b : Array Name) : Array Name := Id.run do
  let mut result := a
  for tag in b do
    unless result.contains tag do
      result := result.push tag
  return result

meta def ensureOtherClassNode (nodes : Array HierarchyClassNode) (name : Name) : Array HierarchyClassNode :=
  if nodes.any (·.name == name) then
    nodes
  else
    nodes.push { name, label := shortLabel name, type := "", tag? := some otherTag, tags := #[otherTag] }

meta def mergeClassNodes (nodes : Array HierarchyClassNode) : Array HierarchyClassNode := Id.run do
  let mut result := #[]
  for node in nodes do
    if let some i := result.findIdx? (·.name == node.name) then
      if h : i < result.size then
        let old := result[i]
        result := result.set i {
          old with
          type := if old.type.isEmpty then node.type else old.type
          tag? := old.tag? <|> node.tag?
          tags := mergeTags old.tags node.tags
        } h
      else
        result := result.push node
    else
      result := result.push node
  return result

meta def closeClassNodes (nodes : Array HierarchyClassNode) (edges : Array HierarchyClassEdge)
    (instances : Array HierarchyInstanceEdge) : Array HierarchyClassNode := Id.run do
  let mut nodes := nodes
  for edge in edges do
    nodes := ensureClassNode nodes edge.source
    nodes := ensureClassNode nodes edge.target
  for inst in instances do
    nodes := ensureOtherClassNode nodes inst.output
    for input in inst.inputs do
      nodes := ensureOtherClassNode nodes input
  return nodes

meta def assumeClassEdges (className : Name) : MetaM (Array HierarchyClassEdge) := do
  let info ← getConstInfo className
  let parents ← parentClassEdges className
  let parentNames := parents.map (·.target)
  let assumptions ← collectAssumedClasses info.type
  let mut edges := #[]
  for cls in assumptions do
    unless parentNames.contains cls do
      edges := edges.push { source := className, target := cls, kind := .assumes }
  return edges

meta def instanceEdge? (entry : HierarchyGraphEntry) : MetaM (Option HierarchyInstanceEdge) := do
  unless (← getInstancePriority? entry.declName).isSome do
    return none
  let info ← getConstInfo entry.declName
  let some output ← resultClass? info.type | return none
  let inputs ← collectAssumedClasses info.type
  return some {
    name := entry.declName
    label := shortLabel entry.declName
    inputs := inputs
    output := output
    type := ← typeString info.type
    priority? := ← getInstancePriority? entry.declName
    tag? := none
    tags := #[]
  }

meta def generateHierarchyGraphWithTags (tags : Array Name := #[]) : CoreM HierarchyGraph := do
  let allEntries := hierarchyGraphExt.getState (← getEnv)
  MetaM.run' do
    let mut classes := #[]
    let mut classEdges := #[]
    let mut instances := #[]
    for entry in allEntries do
      if let some node ← classNode? entry then
        if entryMatchesTags tags entry then
          classes := classes.push node
          classEdges := classEdges ++ (← parentClassEdges entry.declName)
          classEdges := classEdges ++ (← assumeClassEdges entry.declName)
      if let some edge ← instanceEdge? entry then
        if tags.isEmpty || tags.contains otherTag then
          instances := instances.push edge
    classes := mergeClassNodes (closeClassNodes classes classEdges instances)
    return { classes, classEdges, instances }

meta def generateHierarchyGraphJsonWithTags (tags : Array Name := #[]) : CoreM Json := do
  return toJson (← generateHierarchyGraphWithTags tags)

end HierarchyGraph

namespace Visualize

abbrev HierarchyGraph := NumLean.HierarchyGraph.HierarchyGraph

end Visualize

instance : Visualizer Visualize.HierarchyGraph where
  javascript := Visualize.javascript
  encodeProps graph := pure (Lean.toJson graph)

namespace HierarchyGraph

open Lean Elab Command Server ProofWidgets

syntax (name := printHierarchyGraphCmd) "#hierarchy_graph_json" (ppSpace ident)* : command

@[command_elab printHierarchyGraphCmd]
meta def elabHierarchyGraphJson : CommandElab := fun stx => do
  let tags ← match stx with
    | `(#hierarchy_graph_json $[$tags]*) => pure (tags.map fun tag => tag.getId)
    | _ => throwUnsupportedSyntax
  let json ← liftCoreM <| generateHierarchyGraphJsonWithTags tags
  logInfo m!"{json}"

syntax (name := visualizeHierarchyGraphCmd) "#visualize_hierarchy_graph" (ppSpace ident)* : command

@[command_elab visualizeHierarchyGraphCmd]
meta def elabVisualizeHierarchyGraph : CommandElab := fun stx => do
  let tags ← match stx with
    | `(#visualize_hierarchy_graph $[$tags]*) => pure (tags.map fun tag => tag.getId)
    | _ => throwUnsupportedSyntax
  let graph ← liftCoreM <| generateHierarchyGraphWithTags tags
  liftCoreM <| Widget.savePanelWidgetInfo
    (hash Visualize.javascript)
    (pure (toJson graph))
    stx

end HierarchyGraph
end NumLean
