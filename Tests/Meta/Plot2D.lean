/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize
public meta import NumLean.Meta.Visualize

@[expose] public section

namespace NumLean
namespace Plot2DExamples

open Lean Visualize

/-! Examples of `Visualize.Plot2D`, and checks of the JSON the widget reads. -/

/-! The graph of a function, and a vertical segment in a color of one's own. -/

def g (x : Float64) : Float64 := x ^ 3 / 10 - x + 0.5

#visualize plot (xlabel := "x") (ylabel := "g(x)")
  |>.fn g (linspace (-4) 4)
  |>.lines #[1, 1] #[-0.5, 0.5] (color := "red")

/-! A logarithmic axis, several series and a legend: rates of convergence. -/

def ns : Array Float64 := (Array.range 20).map (·.toFloat + 1)

#visualize plot (title := "Convergence") (xlabel := "n") (yscale := .log10)
  |>.lines ns (ns.map (0.5 ^ ·)) (label := "2⁻ⁿ")
  |>.lines (ns.extract 0 5) ((ns.extract 0 5).map fun n => 0.5 ^ (2 ^ n)) (label := "2^(-2ⁿ)")
  |>.points ns (ns.map (1 / ·)) (label := "1/n")
  |>.legend .bottomLeft

/-! Values that cannot be drawn break the line: `NaN`, infinities, and `0` on a logarithmic axis. -/

#visualize plot (yscale := .log10)
  |>.lines #[1, 2, 3, 4, 5, 6] #[1, 0.1, 0, 1e-3, 0.0 / 0.0, 1e-5]

/-! Axis limits: what lies outside is clipped. -/

#visualize plot |>.fn (fun x => 1 / x) (linspace (-1) 1 101) |>.ylim (-10) 10 |>.xlim (-1) 1

/-! Plots compose with the other visualizations: a formula beside its graph. -/

#visualize (latex "x \\mapsto x^3/10 - x + 1/2", plot |>.fn g (linspace (-4) 4))

/-! The JSON. -/

def small : Plot2D := plot (xlabel := "x") (yscale := .log10)
  |>.lines #[1, 2] #[10, 0.0 / 0.0] (label := "a") |>.legend |>.ylim 1 100

#guard small.toPlotJson.compress ==
  "{\"kind\":\"plot2d\",\"legend\":\"topRight\",\"series\":[{\"color\":null,\"kind\":\"lines\",\"label\":\"a\",\"width\":2,\"x\":[1,2],\"y\":[10,\"NaN\"]}],\"title\":null,\"xlabel\":\"x\",\"xlim\":null,\"xscale\":\"linear\",\"ylabel\":\"\",\"ylim\":[1,100],\"yscale\":\"log10\"}"

#guard linspace 0 1 5 == #[0, 0.25, 0.5, 0.75, 1]
#guard linspace 2 3 1 == #[2]

end Plot2DExamples
end NumLean
