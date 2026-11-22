module

public import NumLean.Kernel.Complex.Internal.Lib

/-!
# Complex kernels on buffers of `real[2]`: what they compute

The theorems about the kernels of `Complex/Lib.lean`, in the namespace `Cx.Lemmas`. They are proved in
`Complex/Internal/Lib.lean`; the ones to use, for `cupdN op r` with the complex parameter `a`, the integer
parameters `f` (`Env.ints`), the view `y` of the flat storage and the view `x` of the operand:

* `cupdN_countAt`, `cupdN_destAt`: a work item has one slot, whose destination is its position in the layout of
  `y` (`Update.posN f r (r + 1)`, the position of the real `updN`), an element of `real[2]`;
* `cupdN_valAt`: **what a work item stores**, in every model: `op.eval a (Cx.readPair y ypos) (x.read xpos)` (the
  operand is `0` for `scal`, which does not read it);
* `cupdN_independent`: the launch is independent when different work items have different positions in the
  layout of `y`;
* `cupdN_inPlace`: the launch may store into the buffer `y` it reads (`StoreKernel.InPlace`), with no hypothesis
  on the layouts;
* `eval_expr`, `loads_expr`: the expression of an update (`Cx.Op.expr`) evaluates to `Cx.Op.eval`, and loads what
  its operands load; `eval_loadv2`: a vector load of two scalars is `Cx.readPair`.
-/
