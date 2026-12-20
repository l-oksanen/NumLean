/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# The widget source

`NumLean.Visualize.javascript`, the source of the widget module that renders every `Visualizer`:
`js/visualize.js`, followed by the renderers kept in files of their own, `js/plot2d.js` (plots) and
`js/table.js` (tables). These import nothing: they use the names of `js/visualize.js`.
-/

@[expose] public section

namespace NumLean.Visualize

/-- The source of the widget module that renders every `Visualizer`: `js/visualize.js`, then
`js/plot2d.js` and `js/table.js`. The first carries the version tag (`VERSION`), which changes the hash
of this string. -/
def javascript : String :=
  (include_str ".." / ".." / ".." / "js" / "visualize.js") ++ "\n" ++
  (include_str ".." / ".." / ".." / "js" / "plot2d.js") ++ "\n" ++
  (include_str ".." / ".." / ".." / "js" / "table.js")

end NumLean.Visualize
