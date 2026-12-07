/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# The widget source

`NumLean.Visualize.javascript`, the source of `js/visualize.js`, the widget module that renders every
`Visualizer`.
-/

@[expose] public section

namespace NumLean.Visualize

/-- The source of `js/visualize.js`, the widget module that renders every `Visualizer`.
The file carries its own version tag (`VERSION`), which changes the hash of this string. -/
def javascript : String := include_str ".." / ".." / ".." / "js" / "visualize.js"

end NumLean.Visualize
