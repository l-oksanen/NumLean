/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import Lean.Compiler.IR.CompilerM

@[expose] public section

namespace NumLean.Tests.ScalarCompareCompiler

open NumLean

/-! Generic comparisons on `[ROps R]` must specialize to the unboxed `Float` primitives
(`ROps.instDecidableLE/LT` are `macro_inline`). Before, the specialized code boxed both operands
and applied the `RCOps.decLe` closure of `instROpsFloat64`. -/

def gle {R : Type} [ROps R] (x y : R) : Bool := decide (x ≤ y)

def glt {R : Type} [ROps R] (x y : R) : Bool := decide (x < y)

def fcmp (x y : Float) : Bool := gle x y && glt y x

/- The final IR of `fcmp` calls `Float.decLe`/`Float.decLt` directly and never touches an `ROps`
dictionary or a boxed float. -/
run_meta do
  let some decl := Lean.IR.findEnvDecl (← Lean.getEnv) ``fcmp
    | throwError "no IR for fcmp"
  let ir := toString (Lean.format decl)
  for s in ["Float.decLe", "Float.decLt"] do
    unless (ir.splitOn s).length > 1 do throwError "IR of fcmp lacks {s}:\n{ir}"
  for s in ["ROps", "instDecidable", "box"] do
    if (ir.splitOn s).length > 1 then throwError "IR of fcmp mentions {s}:\n{ir}"

end NumLean.Tests.ScalarCompareCompiler
