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
