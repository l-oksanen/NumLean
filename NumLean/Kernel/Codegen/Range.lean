/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.Lower

/-!
# The C tree of a range of the groups of a launch on the host

`Kernel.lowerHostRange k`: the code of `Kernel.lowerHost k` (`Codegen/Lower.lean`) for the groups `hk_lo, …, hk_hi - 1`
of a launch. A launch by a team of threads runs the ranges of its groups by calls of it, and a launch by the JIT
(`Host/Jit/`) is the range of all groups. For a grid of several axes it is nested loops (`Codegen.rangeNest`), as the
code of a whole launch is, so that the C compiler vectorizes the last axis.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- The name of the first group of the range of `Kernel.lowerHostRange`. -/
def Codegen.rangeLoName : String := "hk_lo"

/-- The name of the end (exclusive) of the range of `Kernel.lowerHostRange`. -/
def Codegen.rangeHiName : String := "hk_hi"

/-- **The nested loops over the groups `lo, …, hi - 1`** of a grid of `r ≥ 1` axes, around `group`, which reads `g0, …`
and `gid`. At the axis `a`, `hk_s<a>` is the number of groups of one step of the axis and `base` the first group of
the block that the outer axes fix; the block meets the range, so `base < hi`, and the steps that meet it are
`(lo - base) / hk_s<a>` (`0` when the block starts in the range) to `(hi - 1 - base) / hk_s<a>`, at most the last one
of the axis. The last axis is a plain loop without a division, which the C compiler vectorizes; the bounds of an axis
are computed once per block. The divisors are not `0` and the numbers are below the number of groups, because the
whole runs only for `lo < hi`. -/
def Codegen.rangeNest (r : Nat) (lo hi : C.Expr) (group : C.Stmt) : C.Stmt :=
  let g (a : Nat) : C.Expr := .var s!"g{a}" .int
  let one : C.Expr := C.Expr.int 1
  let s (a : Nat) : C.Expr := .var s!"hk_s{a}" .int
  let const (n : String) (e : C.Expr) : C.Stmt := .decl true .priv .int n [] (.expr e)
  -- the number of groups of a step of the axes `r - 2, …, 0` (`1` along the last axis, which has no variable)
  let steps := (List.range (r - 1)).reverse.map fun a =>
    const s!"hk_s{a}" (if a + 2 == r then gdim (a + 1) else .bin .mul (gdim (a + 1)) (s (a + 1)))
  let inSteps (a : Nat) (e : C.Expr) : C.Expr := if a + 1 == r then e else .bin .div e (s a)
  let rec go : (fuel a : Nat) → (base : C.Expr) → C.Stmt
    | 0, _, _ => .skip
    | fuel + 1, a, base =>
      let first : C.Expr := .cond (.bin .lt base lo) (inSteps a (.bin .sub lo base)) (C.Expr.int 0)
      let last : C.Expr := inSteps a (.bin .sub (.bin .sub hi one) base)
      let isLast := a + 1 == r
      let pos : C.Expr := .bin .add base (if isLast then g a else .bin .mul (g a) (s a))
      let body : C.Stmt :=
        if isLast then .seq (const "gid" pos) group
        else .seq (const s!"hk_b{a}" pos) (go fuel (a + 1) (.var s!"hk_b{a}" .int))
      C.Stmt.seqOf [const s!"hk_f{a}" first, const s!"hk_l{a}" last,
        const s!"hk_e{a}" (.cond (.bin .lt (.var s!"hk_l{a}" .int) (gdim a))
          (.bin .add (.var s!"hk_l{a}" .int) one) (gdim a)),
        .loop .int s!"g{a}" (.var s!"hk_f{a}" .int) (.var s!"hk_e{a}" .int) 1 body]
  .ite (.bin .lt lo hi) (C.Stmt.seqOf (steps ++ [go r 0 (C.Expr.int 0)])) .skip

/-- **The groups `hk_lo, …, hk_hi - 1` of a launch, as `Kernel.lowerHost` runs them**: the body of a range of a
parallel launch (`@[kernel_extern (parallel := true)]`, `Host.bodyText`) and of a launch by the JIT. The same code of a
group as `Kernel.lowerHost`, twice under the flag, in the same order within the range; the groups of a launch are the
union of its ranges. For a kernel whose host grid has `r` axes (`Codegen.gridRank`) it is `r` nested loops over the
part of each axis that meets the range (`Codegen.rangeNest`). `hk_lo` and `hk_hi`
are `size_t` variables of the context (`0 ≤ hk_lo ≤ hk_hi ≤ ng`). Its arguments are those of `Kernel.launchSig k
istore`; the function is never printed with its head (`C.Fn.printBody`). -/
def Kernel.lowerHostRange (k : Kernel) (istore : List (Nat × Bool) := []) : C.Fn :=
  let lo : C.Expr := .cast .int (.var Codegen.rangeLoName .uns)
  let hi : C.Expr := .cast .int (.var Codegen.rangeHiName .uns)
  let nest (tests : Bool) : C.Stmt :=
    let group := Codegen.hostGroup k istore tests
    match Codegen.gridRank k with
    | some r => Codegen.rangeNest r lo hi group
    | none => .loop .int "gid" lo hi 1 group
  { name := Codegen.fnName
    params := Codegen.fnParams k istore false
    body := C.Stmt.seqOf (Codegen.paramLocals k ++ [Codegen.underFlag nest]) }

end NumLean.KernelLang
