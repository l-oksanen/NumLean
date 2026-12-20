/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize.Basic
public import NumLean.Scalar.Float64

/-!
# Two-dimensional plots

`Visualize.Plot2D`: lines and points in the plane, with linear or logarithmic axes, axis limits and
a legend, drawn as SVG in the colors of the editor's theme. Build one with `Visualize.plot` and the
builders `lines`, `points`, `fn`, `legend`, `xlim`, `ylim`:

```lean
#visualize Visualize.plot (xlabel := "n") (yscale := .log10)
  |>.lines ns (ns.map (0.5 ^ ·)) (label := "2⁻ⁿ")
  |>.points ns (ns.map (1 / ·)) (label := "1/n")
  |>.legend
```

A point with a coordinate that is not finite, or not positive on a logarithmic axis, is not drawn,
and breaks its line.
-/

@[expose] public section

namespace NumLean

open Lean Server

namespace Visualize

/-- The scale of an axis. -/
inductive Scale where
  /-- Linear. -/
  | linear
  /-- Logarithmic, with ticks at powers of ten. Only the positive values are drawn. -/
  | log10
deriving Inhabited, Repr, BEq

/-- How a series is drawn. -/
inductive SeriesKind where
  /-- Line segments between consecutive points. -/
  | lines
  /-- A marker at each point. -/
  | points
deriving Inhabited, Repr, BEq

/-- A corner of the plot area, for the legend. -/
inductive Corner where
  | topRight
  | topLeft
  | bottomRight
  | bottomLeft
deriving Inhabited, Repr, BEq

/-- A series of a plot: the points `(xs[i], ys[i])`, as far as both arrays go. -/
structure Series where
  kind : SeriesKind
  xs : Array Float64
  ys : Array Float64
  /-- The name in the legend; a series without one is left out of the legend. -/
  label : Option String := none
  /-- A CSS color, such as `"red"` or `"#1f77b4"`; by default the next color of the theme's cycle. -/
  color : Option String := none
  /-- The width of a line, or the diameter of a marker, in CSS pixels. -/
  width : Float64 := 2
deriving Inhabited, Repr

/-- Visual data for a two-dimensional plot. The limits of an axis default to the range of the
data that can be drawn on it, widened by 5% on each side (in decades, on a logarithmic axis). -/
structure Plot2D where
  series : Array Series := #[]
  title : Option String := none
  xlabel : String := ""
  ylabel : String := ""
  xscale : Scale := .linear
  yscale : Scale := .linear
  xlim? : Option (Float64 × Float64) := none
  ylim? : Option (Float64 × Float64) := none
  /-- Where the legend goes; `none` for no legend. -/
  legend? : Option Corner := none
deriving Inhabited, Repr

/-- An empty plot, to which the builders below add series. -/
def plot (title : Option String := none) (xlabel ylabel : String := "")
    (xscale yscale : Scale := .linear) : Plot2D where
  title := title
  xlabel := xlabel
  ylabel := ylabel
  xscale := xscale
  yscale := yscale

/-- `n` evenly spaced points from `a` to `b`, both included (NumPy's `linspace`). -/
def linspace (a b : Float64) (n : Nat := 100) : Array Float64 :=
  if n ≤ 1 then #[a]
  else (Array.range n).map fun i => a + (b - a) * i.toFloat / (n - 1).toFloat

namespace Plot2D

/-- Adds the line through the points `(xs[i], ys[i])`. -/
def lines (p : Plot2D) (xs ys : Array Float64) (label : Option String := none)
    (color : Option String := none) (width : Float64 := 2) : Plot2D :=
  { p with series := p.series.push { kind := .lines, xs, ys, label, color, width } }

/-- Adds a marker at each point `(xs[i], ys[i])`. -/
def points (p : Plot2D) (xs ys : Array Float64) (label : Option String := none)
    (color : Option String := none) (size : Float64 := 6) : Plot2D :=
  { p with series := p.series.push { kind := .points, xs, ys, label, color, width := size } }

/-- Adds the graph of `f` over the points `xs`, such as `linspace a b`. -/
def fn (p : Plot2D) (f : Float64 → Float64) (xs : Array Float64) (label : Option String := none)
    (color : Option String := none) (width : Float64 := 2) : Plot2D :=
  p.lines xs (xs.map f) label color width

/-- Shows the legend of the labeled series, in the corner `corner`. -/
def legend (p : Plot2D) (corner : Corner := .topRight) : Plot2D :=
  { p with legend? := some corner }

/-- Sets the limits of the horizontal axis. -/
def xlim (p : Plot2D) (lo hi : Float64) : Plot2D := { p with xlim? := some (lo, hi) }

/-- Sets the limits of the vertical axis. -/
def ylim (p : Plot2D) (lo hi : Float64) : Plot2D := { p with ylim? := some (lo, hi) }

end Plot2D

/-- The JSON name of a scale. -/
def Scale.name : Scale → String
  | .linear => "linear"
  | .log10 => "log10"

/-- The JSON name of a corner. -/
def Corner.name : Corner → String
  | .topRight => "topRight"
  | .topLeft => "topLeft"
  | .bottomRight => "bottomRight"
  | .bottomLeft => "bottomLeft"

/-- A float as JSON: a number, or the string `"NaN"`, `"Infinity"` or `"-Infinity"`. -/
def Plot2D.floatJson (x : Float64) : Json := toJson (x : Float)

/-- An optional JSON value, `null` for `none`. -/
def Plot2D.optJson (x : Option Json) : Json := x.getD Json.null

/-- The series as the JSON the widget reads. -/
def Series.toPlotJson (s : Series) : Json :=
  let floatJson := Plot2D.floatJson
  let optJson := Plot2D.optJson
  Json.mkObj [
    ("kind", Json.str (match s.kind with | .lines => "lines" | .points => "points")),
    ("x", Json.arr (s.xs.map floatJson)),
    ("y", Json.arr (s.ys.map floatJson)),
    ("label", optJson (s.label.map Json.str)),
    ("color", optJson (s.color.map Json.str)),
    ("width", floatJson s.width)]

/-- The plot as the JSON the widget reads. -/
def Plot2D.toPlotJson (p : Plot2D) : Json :=
  let floatJson := Plot2D.floatJson
  let optJson := Plot2D.optJson
  let lim (l : Option (Float64 × Float64)) : Json :=
    optJson (l.map fun (lo, hi) => Json.arr #[floatJson lo, floatJson hi])
  Json.mkObj [
    ("kind", Json.str "plot2d"),
    ("series", Json.arr (p.series.map Series.toPlotJson)),
    ("title", optJson (p.title.map Json.str)),
    ("xlabel", Json.str p.xlabel),
    ("ylabel", Json.str p.ylabel),
    ("xscale", Json.str p.xscale.name),
    ("yscale", Json.str p.yscale.name),
    ("xlim", lim p.xlim?),
    ("ylim", lim p.ylim?),
    ("legend", optJson (p.legend?.map (Json.str ·.name)))]

end Visualize

instance : Visualizer Visualize.Plot2D where
  javascript := Visualize.javascript
  encodeProps p := pure p.toPlotJson

end NumLean
