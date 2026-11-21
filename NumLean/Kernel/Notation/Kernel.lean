module

public import NumLean.Kernel.Notation.Internal.Expand
public meta import NumLean.Kernel.Notation.Internal.Expand
public meta import Lean

/-!
# `kernel%` and `kernel_fn`

The two entry points of the kernel notation:

* `kernel% (params) [buffers] : type => body` is a term of type `ElemKernel out`, and
  `kernel% (params) [buffers] -> [outputs] … => body` a term of type `Kernel` (a program with stores);
* `kernel_fn name {static} (args) : type where spec := … impl := … correct := …` declares a `KFun`.

What can be written in them is in `Notation/Syntax.lean` (the grammar and its documentation). The front end that
produces the IR is in `Notation/Internal/`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open Lean
open Lean.Elab Lean.Elab.Command in
@[command_elab kernelFn] meta def elabKernelFn : CommandElab := fun stx => do
  let (fns, decls) ← liftTermElabM (Elab.fnTable stx)
  let (cmd, info) ← liftMacroM ((expandKernelFn stx).run { fns := fns, fnDecls := decls })
  elabCommand cmd
  -- the names of functions and core operations in the implementation refer to their definitions (the variables
  -- of the implementation have no editor information yet)
  liftTermElabM do
    for (stx, n) in info.builtins do
      Term.addTermInfo' stx (← Meta.mkConstWithFreshMVarLevels n)

open Lean.Elab Lean.Elab.Term in
/-- The elaborator of `kernel%`: the IR term from `expandKernel`, and the info nodes for the editor. -/
@[term_elab kernelTerm] meta def elabKernel : TermElab := fun stx expected? => do
  -- relations in the header become their two buffers, and the loops over relations ordinary statements
  let stx ← liftMacroM do
    match stx with
    | `(kernel% $ps:kparam* $[[$bs?,*]]? $[: $out?]? $[@[$axes?,*]]? => $body:kseq) =>
      let bs := (bs?.map (·.getElems)).getD #[]
      let rels := Elab.relBufs bs
      let mut bs' : Array (TSyntax `NumLean.KernelLang.kbuf) := #[]
      for b in bs do
        match b with
        | `(kbuf| $x:ident : rel[$_]) =>
          let ptr := mkIdentFrom x (x.getId ++ `ptr)
          let items := mkIdentFrom x (x.getId ++ `items)
          let intTy ← `(kty| $(mkIdentFrom x `int):ident)
          bs' := bs'.push (← `(kbuf| $ptr:ident : $intTy))
          bs' := bs'.push (← `(kbuf| $items:ident : $intTy))
        | _ => bs' := bs'.push b
      let body' : TSyntax `NumLean.KernelLang.kseq := ⟨← Elab.desugarRelLoops rels body⟩
      if bs?.isSome then `(kernel% $ps:kparam* [$bs',*] $[: $out?]? $[@[$axes?,*]]? => $body')
      else `(kernel% $ps:kparam* $[: $out?]? $[@[$axes?,*]]? => $body')
    | _ => pure stx
  let (fns, decls) ← Elab.fnTable stx
  let (t, info) ← liftMacroM ((expandKernel stx).run { fns := fns, fnDecls := decls })
  let e ← elabTerm t expected?
  -- the editor support must never make a kernel fail
  try Elab.addKernelInfo info catch _ => pure ()
  return e

open Lean.Elab Lean.Elab.Term in
/-- The elaborator of `kernel%`: the IR term from `expandWorkgroup`, and the info nodes for the editor. -/
@[term_elab workgroupTerm] meta def elabWorkgroup : TermElab := fun stx expected? => do
  let (fns, decls) ← Elab.fnTable stx
  let (t, info) ← liftMacroM ((expandWorkgroup stx).run { fns := fns, fnDecls := decls })
  let e ← elabTerm t expected?
  try Elab.addKernelInfo info catch _ => pure ()
  return e

end NumLean.KernelLang
