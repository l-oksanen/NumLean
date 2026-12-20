/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.Visualize.Basic

/-!
# Tables of formatted columns

`Visualize.Table`: named columns of formatted entries, shown as a table in the colors of the
editor's theme. Build one with `Visualize.table` and `Visualize.column`, which formats each entry:

```lean
#visualize Visualize.table #[
  Visualize.column "n" toString ns,
  Visualize.column "error" (fun e => toString e) errs]
```

A column shorter than the others is padded with blanks. `toString` of a table is the table as
aligned text, for `#eval`.
-/

@[expose] public section

namespace NumLean

open Lean Server

namespace Visualize

/-- The alignment of the entries of a column. -/
inductive Align where
  | left
  | center
  | right
deriving Inhabited, Repr, BEq

/-- A heading and the formatted entries of a column. -/
structure Column where
  header : String
  cells : Array String
  /-- Numbers line up when right-aligned, the default. -/
  align : Align := .right
deriving Inhabited, Repr

/-- The column `header` with the entries `xs`, each formatted by `fmt`. -/
def column {α : Type u} (header : String) (fmt : α → String) (xs : Array α)
    (align : Align := .right) : Column :=
  { header, cells := xs.map fmt, align }

/-- Visual data for a table: its columns, side by side. -/
structure Table where
  columns : Array Column
  /-- A caption shown above the table. -/
  caption : Option String := none
deriving Inhabited, Repr

/-- The table of the given columns. -/
def table (columns : Array Column) (caption : Option String := none) : Table :=
  { columns, caption }

namespace Table

/-- The number of rows: that of the longest column. -/
def numRows (t : Table) : Nat := t.columns.foldl (fun m c => max m c.cells.size) 0

/-- Entry `i` of column `c`, blank past its end. -/
def cell (c : Column) (i : Nat) : String := c.cells[i]?.getD ""

/-- The table as text, each column aligned within its widest entry. -/
def toText (t : Table) : String :=
  let widths := t.columns.map fun c => c.cells.foldl (fun w s => max w s.length) c.header.length
  let pad (a : Align) (w : Nat) (s : String) : String :=
    let k := w - s.length
    match a with
    | .left => s.pushn ' ' k
    | .right => "".pushn ' ' k ++ s
    | .center => "".pushn ' ' (k / 2) ++ s |>.pushn ' ' (k - k / 2)
  let line (f : Column → String) : String :=
    "  ".intercalate ((t.columns.zip widths).map fun (c, w) => pad c.align w (f c)).toList
  let rule := "  ".intercalate (widths.map fun w => "".pushn '-' w).toList
  let body := [line (·.header), rule] ++ (List.range t.numRows).map fun i => line (cell · i)
  "\n".intercalate (t.caption.toList ++ body)

instance : ToString Table := ⟨toText⟩

/-- The JSON name of an alignment. -/
def alignName : Align → String
  | .left => "left"
  | .center => "center"
  | .right => "right"

/-- The table as the JSON the widget reads: its rows, padded to the same length. -/
def toTableJson (t : Table) : Json :=
  Json.mkObj [
    ("kind", Json.str "table"),
    ("caption", (t.caption.map Json.str).getD Json.null),
    ("header", Json.arr (t.columns.map (Json.str ·.header))),
    ("align", Json.arr (t.columns.map (Json.str <| alignName ·.align))),
    ("cells", Json.arr ((Array.range t.numRows).map fun i =>
      Json.arr (t.columns.map (Json.str <| cell · i))))]

end Table

end Visualize

instance : Visualizer Visualize.Table where
  javascript := Visualize.javascript
  encodeProps t := pure t.toTableJson

end NumLean
