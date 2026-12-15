module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Run.Buffers

/-!
# The operands of a launch as arguments

A launch takes its parameters and its inputs as tuples (`Env`, `Ins`) and its grid as a list. A small operation on vectors
builds about twenty objects for them, which costs more than its loop. `KernelOps.launchOperands` (`Run/Launch.lean`) takes the
numbers and the tensors themselves; this file says which tuples they stand for:

* the parameters `Operands.env`: a real `c` (or none), then `N ≤ 8` integers;
* the inputs `Operands.ins`: the tensor `y` of the output, when the launch updates it in place (`own`), then up to two tensors
  that it only reads;
* the grid `Operands.grid`: one axis, or none.

`Env.cast`, `Ins.cast`: the tuples at an equal list of types, the signature of the kernel. Where a kernel is launched the two
equations are `rfl`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The values of the parameters `Γ` as those of an equal list of types. -/
@[inline] def Env.cast {Γ Δ : List Ty} (h : Γ = Δ) (e : Env R Γ) : Env R Δ := h ▸ e

/-- The inputs of the buffers `Γ` as those of an equal list of types. -/
@[inline] def Ins.cast {Γ Δ : List Ty} (h : Γ = Δ) (i : Ins R Γ) : Ins R Δ := h ▸ i

namespace Operands

/-- The types of the parameters of a launch on operands: a real, when `real`, then `N` integers. -/
@[reducible] def params : (real : Bool) → (N : Nat) → List Ty
  | true, N => .real :: List.replicate N .int
  | false, N => List.replicate N .int

/-- The integers of a launch on operands, by their number; `0` beyond the eighth. -/
def ints (i0 i1 i2 i3 i4 i5 i6 i7 : Int) : Nat → Int
  | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4 | 5 => i5 | 6 => i6 | 7 => i7
  | _ => 0

/-- The parameters of a launch on operands. -/
def env (c : R) (f : Nat → Int) : (real : Bool) → (N : Nat) → Env R (params real N)
  | true, N => (c, Env.ints f N)
  | false, N => Env.ints f N

/-- The inputs of a launch on operands that only read: none, one, or two. -/
@[reducible] def reads : (B : Nat) → List Ty
  | 0 => []
  | 1 => [.real]
  | _ => [.real, .real]

/-- The inputs that a launch on operands only reads. -/
def insReads {n p : Nat} (x : R^[n]) (z : R^[p]) : (B : Nat) → Ins R (reads B)
  | 0 => ()
  | 1 => (AnyBuf.ofTensor x, ())
  | _ + 2 => (AnyBuf.ofTensor x, (AnyBuf.ofTensor z, ()))

/-- The types of the buffers of a launch on operands: the output first when the launch updates it in place (`own`). -/
@[reducible] def bufs : (own : Bool) → (B : Nat) → List Ty
  | true, B => .real :: reads B
  | false, B => reads B

/-- The inputs of a launch on operands. -/
def ins {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : (own : Bool) → (B : Nat) → Ins R (bufs own B)
  | true, B => (AnyBuf.ofTensor y, insReads x z B)
  | false, B => insReads x z B

/-- The grid of a launch on operands: one axis of `e` groups, or no axis (one group). -/
@[inline] def grid : (axis : Bool) → (e : Nat) → List Nat
  | true, e => [e]
  | false, _ => []

end Operands

end NumLean.KernelLang
