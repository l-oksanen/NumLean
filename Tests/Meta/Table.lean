/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize
public meta import NumLean.Meta.Visualize

@[expose] public section

namespace NumLean
namespace TableExamples

open Lean Visualize

/-! Examples of `Visualize.Table`, and checks of its text and of the JSON the widget reads. -/

def ns : Array Nat := #[1, 2, 3, 4]

def xs : Array Float64 := #[1.5, 1.4166666666666667, 1.4142156862745099, 1.4142135623746899]

#visualize table #[
  column "n" toString ns,
  column "x" toString xs,
  column "error" (fun x => toString (x - Float.sqrt 2).abs) xs]

/-! A caption, alignments, and a column shorter than the others, padded with blanks. -/

def t : Table := table (caption := "Limits") #[
  column "" id #["smallest", "largest"] (align := .left),
  column "Float" id #["5e-324", "1.8e308"],
  column "note" id #["sub"] (align := .center)]

#visualize t

/-! A table beside a plot. -/

#visualize (t, plot |>.lines (ns.map (·.toFloat)) xs)

#guard toString t ==
  "Limits\n            Float  note\n--------  -------  ----\nsmallest   5e-324  sub \nlargest   1.8e308      "

#guard t.toTableJson.compress ==
  "{\"align\":[\"left\",\"right\",\"center\"],\"caption\":\"Limits\",\"cells\":[[\"smallest\",\"5e-324\",\"sub\"],[\"largest\",\"1.8e308\",\"\"]],\"header\":[\"\",\"Float\",\"note\"],\"kind\":\"table\"}"

end TableExamples
end NumLean
