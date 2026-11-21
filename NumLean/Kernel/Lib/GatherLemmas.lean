module

public import NumLean.Kernel.Lib.Internal.Gather

/-!
# Gathering the entries of a layout: what it computes

The theorems about `gatherN` and `Layout.gather` (`Lib/Gather.lean`), proved in `Lib/Internal/Gather.lean`:

* `gatherN.Lemmas.evalAt_eq`: the work item `e` of `gatherN r` is `x.read (Axes.posZ … e)`, in every model;
* `Layout.Lemmas.getElem_gather`: **the entry `e` of `Layout.gather xs xmap` is `xs[xmap (fromFin e)]`**, in every
  model and on every backend, for a layout of any shape;
* `Layout.Lemmas.read_gather`: the same entry, as a kernel reads it from the gathered tensor at the row-major
  position of an index (`AnyBuf.ofTensor`).
-/

@[expose] public section

namespace NumLean.KernelLang

end NumLean.KernelLang
