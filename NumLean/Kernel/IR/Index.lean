/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Uses

/-!
# Multi-indices, as derived forms

A buffer is a flat list of elements with the extents of the axes of the tensor behind it (`Expr.dim b k`); a launch
has one work item per index of an index type, `gid` is its row-major position, `Expr.odim k` the extents and
`Expr.gaxis r k` the index along axis `k`.

* `Expr.loadN b [i₀, i₁, …]`: the IR of the element at a multi-index, **zero when an index is outside its axis**
  (so a neighbour beyond an edge of a grid is zero, on every axis). The notation `x[i, j]` expands to it.
* `Expr.inAxes`, `Expr.flatIndex`, `Expr.zeroOf`: its parts: the test that every index is on its axis, the
  row-major position, the zero of an element type.

The theorems are in `IR/IndexLemmas.lean`, in the namespace `Expr.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {S : Sig} {Γ : List Ty}

namespace Expr

/-- The zero of a buffer element type. -/
def zeroOf : (τ : Ty) → Expr S Γ τ
  | .real => .litNat 0
  | .int => .litInt 0
  | .bool => .litBool false
  | .arr _ => .vconst (.litNat 0)
  | .uint b => .ulit b 0
  | .iarr _ => .izero

/-- `0 ≤ i < dim b k` for every index of the list, from axis `k` on. -/
def inAxes {τ : Ty} (b : Var S.bufs τ) : Nat → List (Expr S Γ .int) → Expr S Γ .bool
  | _, [] => .litBool true
  | k, [i] => .and (.icmp .le (.litInt 0) i) (.icmp .lt i (.dim b k))
  | k, i :: is => .and (.and (.icmp .le (.litInt 0) i) (.icmp .lt i (.dim b k))) (inAxes b (k + 1) is)

/-- The row-major position `(… (i₀ d₁ + i₁) d₂ + i₂ …)` of a multi-index, from the position `acc` of the indices
before axis `k`. -/
def flatIndex {τ : Ty} (b : Var S.bufs τ) : Nat → Expr S Γ .int → List (Expr S Γ .int) → Expr S Γ .int
  | _, acc, [] => acc
  | k, acc, i :: is => flatIndex b (k + 1) (.ibin .add (.ibin .mul acc (.dim b k)) i) is

/-- The element of the buffer `b` at the multi-index `idx` (one index per axis); zero when an index is outside
its axis. With one index this is `load` at that position. -/
def loadN {τ : Ty} (b : Var S.bufs τ) : List (Expr S Γ .int) → Expr S Γ τ
  | [] => .load b (.litInt 0)
  | [i] => .load b i
  | i :: is => .select (inAxes b 0 (i :: is)) (.load b (flatIndex b 1 i is)) (zeroOf τ)

end Expr

end NumLean.KernelLang
