/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize.Basic
public import NumLean.Meta.Visualize.Command
public import NumLean.Meta.Visualize.JavaScript
public import NumLean.Meta.Visualize.Plot2D
public import NumLean.Meta.Visualize.Table
public import NumLean.Meta.Visualize.Visualizers

/-!
# Visualization in the infoview

`#visualize e` shows `e` in the widget of the infoview. This file imports the class `Visualizer`
(`Visualize/Basic.lean`), the command (`Visualize/Command.lean`), the stock visualizers
(`Visualize/Visualizers.lean`), plots (`Visualize/Plot2D.lean`), tables (`Visualize/Table.lean`) and the
widget source (`Visualize/JavaScript.lean`).
-/

@[expose] public section

