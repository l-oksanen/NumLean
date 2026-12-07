/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import Lean.Compiler.IR.CompilerM

@[expose] public section

namespace NumLean.Tests.AxpyCompiler

open NumLean

/-! Generic `Axpy.axpy` code specialised at `Float` must compile to the unboxed `Float.mul` and
`Float.add`, whether the instance is hand-written or `Axpy.ofSMulAdd`: no `Axpy` dictionary, no
boxed float (the `Prod` variant boxes only the two components it stores in the pair). -/

def gaxpy {R : Type} [Axpy R R] (a x y : R) : R := Axpy.axpy a x y

def gaxpyProd {R X : Type} [Axpy R X] (a : R) (x y : X) : X := Axpy.axpy a x y

def faxpy (a x y : Float) : Float := gaxpy a x y

def faxpyProd (a : Float) (x y : Float × Float) : Float × Float := gaxpyProd a x y

def faxpy32 (a x y : Float32) : Float32 := gaxpy a x y

/-- The IR of `n` and of the `_at_.n.spec_i` functions it calls. -/
meta def irOf (g n : Lean.Name) : Lean.CoreM String := do
  let env ← Lean.getEnv
  let some decl := Lean.IR.findEnvDecl env n
    | throwError "no IR for {n}"
  let mut ir := toString (Lean.format decl)
  for i in [0:4] do
    let sp := g.str "_at_" |>.append n |>.str s!"spec_{i}"
    if let some d := Lean.IR.findEnvDecl env sp then ir := ir ++ "\n" ++ toString (Lean.format d)
  return ir

run_meta do
  for (g, n, fl) in [(``gaxpy, ``faxpy, "Float"), (``gaxpyProd, ``faxpyProd, "Float"),
      (``gaxpy, ``faxpy32, "Float32")] do
    let ir ← irOf g n
    for s in [s!"{fl}.mul", s!"{fl}.add"] do
      unless (ir.splitOn s).length > 1 do throwError "IR of {n} lacks {s}:\n{ir}"
    for s in ["Axpy.axpy", "instAxpy", "ofSMulAdd"] ++ (if g == ``gaxpyProd then [] else ["box"]) do
      if (ir.splitOn s).length > 1 then throwError "IR of {n} mentions {s}:\n{ir}"

end NumLean.Tests.AxpyCompiler
