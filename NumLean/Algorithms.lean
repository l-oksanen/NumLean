module

public import NumLean.Algorithms.LinearInterp
public import NumLean.Algorithms.LogSumExp

/-!
# Algorithms: examples written once for every scalar

`linearInterp` (`LinearInterp.lean`), `logsumexp` and `softmax` (`LogSumExp.lean`), written against the
operation classes of `Algebra/` and the tensor classes of `Interface/`, with their equations at exact
arithmetic. They serve as examples of generic numerical code; the error bounds at floats are in
`NumLean/Rounding/Algorithms.lean`. There are no lemma files and no `Internal/` folder.
-/

@[expose] public section
