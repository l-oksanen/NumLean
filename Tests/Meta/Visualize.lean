/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize
public meta import NumLean.Meta.Visualize
public meta import NumLean.Meta.Visualize.Visualizers

@[expose] public section

namespace NumLean
namespace VisualizeExamples

/-! Examples for the generic `#visualize` command.

The generic instances compose visualizations in Lean:

* `A × B` displays visualizations of `A` and `B` horizontally.
* `Array A` displays a responsive flow layout; the JavaScript picks the number of columns from
  the available widget width.
* `Array (Array A)` displays fixed rows: the outer array stacks vertically and each inner array
  lays out horizontally.
* `Visualize.animation` cycles through visualizations as animation frames.
* `Visualize.prodBox` is the explicit product wrapper when alignment options matter.
-/

/-! Base objects. -/

#visualize Visualize.latex "\\sum_{i=0}^{n-1} x_i^2"

#visualize Visualize.prodBox
  (Visualize.latex "A(i,j) \\mapsto i + n j")
  (Visualize.latex "\\sum_{i=0}^{n-1} x_i^2")
  { direction := .vertical
    weights := (1, 3)
    aspectRatio? := some (1, 1)
    alignItems := "stretch"
    justifyItems := "stretch"
    gap := 8 }

/-! Product composition: two independently visualizable objects side by side. -/

#visualize (Visualize.latex "a", Visualize.latex "b")

/-! Responsive array: Lean only says “these belong together”; JS chooses a useful grid. -/

#visualize #[Visualize.latex "a", Visualize.latex "b", Visualize.latex "c"]

#visualize Visualize.animation #[Visualize.latex "a", Visualize.latex "b", Visualize.latex "c"] 700

def scene3D : Visualize.Scene3D where
  points := #[
    Visualize.point3D (-1) (-1) 0,
    Visualize.point3D 1 (-1) 0,
    Visualize.point3D 1 1 0,
    Visualize.point3D (-1) 1 0,
    Visualize.point3D 0 0 1.35,
    Visualize.point3D 0 0 (-1)]
  primitives := #[
    Visualize.quad3D 0 1 2 3 "#4ea1ff",
    Visualize.triangle3D 0 1 4 "#ff8a80",
    Visualize.triangle3D 1 2 4 "#ffd166",
    Visualize.triangle3D 2 3 4 "#8ff0c7",
    Visualize.triangle3D 3 0 4 "#c792ea",
    Visualize.tube3D 4 5 "#f8fbff" 0.045,
    Visualize.ball3D 4 "#ffffff" 0.12,
    Visualize.ball3D 5 "#ff8a80" 0.1]

#visualize scene3D

/-! Explicit 2D array: outer array is vertical, inner arrays are horizontal. -/

#visualize #[#[Visualize.latex "a", Visualize.latex "b"], #[Visualize.latex "c"]]

/-! Product options: use an explicit wrapper when bounding-box alignment matters. -/

def centeredPair := Visualize.prodBox (Visualize.latex "a") (Visualize.latex "b")
  { alignItems := "center", justifyItems := "stretch", gap := 18 }

#visualize centeredPair

end VisualizeExamples
end NumLean
