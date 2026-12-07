/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor
public import NumLean.Tensor

/-!
# The types, variables and signature of the kernel language

What every tree of the language is indexed by.

* `Ty`: the types (`real`, `int`, `bool`, small arrays `arr s` and `iarr s`, unsigned integers `uint b`), with
  `Ty.denote R`, the values of a type in the model `R`. The language mentions no scalar type: `Ty.real` is a
  symbol that each model interprets, so one tree has a meaning at `ℝ`, at `Float32` and at `Float64`. `int` is the
  mathematical integers in every model; a backend chooses a machine width per launch (`Kernel/Machine/`).
  `Ty.width` is the number of scalars a value takes in a buffer.
* `Env R Γ`: the values of the variables of a context `Γ` (`Env.ofFn`: from one value per position).
* `Range.Itv`, `Range.InR`: an interval of integers and the values of a type inside it, for the range rule of a
  primitive.
* `Var Γ τ`: a typed de Bruijn index into the context `Γ` (the innermost variable is `here`); `Var.inl`,
  `Var.inr`, `Var.split` are the variables of two contexts one after the other, `Var.cons` a function on the
  variables of `σ :: Γ`.
* `Sig`: the signature of a kernel: its scalar parameters, the buffers it reads, the buffers it stores to.

Proof obligation kept here: `Range.Lemmas.InR.none` (the default proof of `Prim.range_sound`, `IR/Prim.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The types of the language. `real` is the model's scalar; `int` is an integer without a bound; `vec n` is a
small vector of `n` reals, held in registers. The dimension `n` is a Lean number: it may be a variable of the Lean
function that builds the kernel, so a kernel is written once for every dimension and each dimension is its own
tree. -/
inductive Ty where
  | real
  | int
  | bool
  /-- A small array of reals with the shape `s`: a vector `real[n]` is `arr h(n)` (`Ty.vec n`), a matrix
  `real[m, n]` is `arr h(m, n)` (`Ty.mat m n`). Its values are NumLean's `SmallTensor R s`. -/
  | arr {r : Rank} (s : Shape r)
  /-- An unsigned machine integer with modular arithmetic: `u32` (`uint false`, Lean's `UInt32`) or `u64`
  (`uint true`, `UInt64`). Unlike `int`, its width is part of the type and its arithmetic wraps. -/
  | uint (bits64 : Bool)
  /-- A small array of integers with the shape `s` (`int[n]` is `iarr h(n)`): NumLean's `SmallTensor Int s`. As
  for `int`, the components are the mathematical integers, and a backend may use machine integers for a launch in
  which every component fits. -/
  | iarr {r : Rank} (s : Shape r)
  deriving Inhabited

/-- A small vector of `n` reals. -/
abbrev Ty.vec (n : Nat) : Ty := .arr h(n)

/-- A small vector of `n` integers. -/
abbrev Ty.ivec (n : Nat) : Ty := .iarr h(n)

/-- A small matrix of `m x n` reals. -/
abbrev Ty.mat (m n : Nat) : Ty := .arr h(m, n)

/-- The values of a type in the model with real scalar `R`: a small array is a `SmallTensor R s`. -/
@[reducible] def Ty.denote (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : Ty → Type
  | .real => R
  | .int => Int
  | .bool => Bool
  | .arr s => SmallTensor R s
  | .uint false => UInt32
  | .uint true => UInt64
  | .iarr s => SmallTensor Int s

/-- The number of scalars of a value of the type in a buffer: the number of components of a small array, else
`1`. `Ty.outWidth` (`IR/ElemKernel.lean`) is the same number for the element of an output, where only reals and
small arrays of reals are stored. Neither is the width of the machine integers of a launch, which is `IntW`
(`Kernel/Machine/Int.lean`). -/
def Ty.width : Ty → Nat
  | .arr s => s.numel
  | .iarr s => s.numel
  | _ => 1

/-- The values of the variables of a context: a nested tuple. -/
@[reducible] def Env (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : List Ty → Type
  | [] => Unit
  | τ :: Γ => τ.denote R × Env R Γ

/-- The values of a list of types from one value per position. -/
def Env.ofFn {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    (ts : List Ty) → ((i : Fin ts.length) → (ts.get i).denote R) → Env R ts
  | [], _ => ()
  | _ :: ts, f => (f ⟨0, Nat.succ_pos _⟩, Env.ofFn ts fun i => f i.succ)

namespace Range

/-- A closed interval of integers. -/
structure Itv where
  lo : Int
  hi : Int
  deriving Repr

/-- An integer value lies in its range when the range is known; nothing is claimed otherwise, or for a value of
another type. -/
def InR {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    (τ : Ty) → Option Itv → τ.denote R → Prop
  | .int, some i, x => i.lo ≤ (x : Int) ∧ (x : Int) ≤ i.hi
  | .iarr s, some i, x => ∀ k : Fin s.numel, i.lo ≤ (x : SmallTensor Int s).getFlat k ∧ (x : SmallTensor Int s).getFlat k ≤ i.hi
  | _, _, _ => True

/-- Proof obligation of `Prim` (the default of its field `range_sound`): no range holds of every value. -/
theorem Lemmas.InR.none {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (τ : Ty) (x : τ.denote R) :
    InR τ none x := by
  cases τ <;> trivial

end Range

/-- A variable of type `τ` in the context `Γ`: a typed de Bruijn index. -/
inductive Var : List Ty → Ty → Type where
  | here {τ : Ty} {Γ : List Ty} : Var (τ :: Γ) τ
  | there {τ σ : Ty} {Γ : List Ty} : Var Γ τ → Var (σ :: Γ) τ

/-- The de Bruijn index: `0` for the innermost variable. -/
def Var.idx {Γ : List Ty} {τ : Ty} : Var Γ τ → Nat
  | .here => 0
  | .there v => v.idx + 1

/-- A variable of the first of two lists. -/
def Var.inl : {Γ Δ : List Ty} → {τ : Ty} → Var Γ τ → Var (Γ ++ Δ) τ
  | _ :: _, _, _, .here => .here
  | _ :: _, _, _, .there v => .there (Var.inl v)

/-- A variable of the second of two lists. -/
def Var.inr : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var Δ τ → Var (Γ ++ Δ) τ
  | [], _, _, v => v
  | _ :: Γ, _, _, v => .there (Var.inr Γ v)

/-- A variable of two lists, one after the other, as a variable of one of them. -/
def Var.split : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var (Γ ++ Δ) τ → Var Γ τ ⊕ Var Δ τ
  | [], _, _, v => .inr v
  | _ :: _, _, _, .here => .inl .here
  | _ :: Γ, _, _, .there v =>
    match Var.split Γ v with
    | .inl u => .inl (.there u)
    | .inr u => .inr u

/-- A function on the variables of `σ :: Γ` from its value at the first variable and a function on the variables
of `Γ`. -/
def Var.cons {σ : Ty} {Γ : List Ty} {motive : Ty → Type 2} (head : motive σ)
    (tail : {τ : Ty} → Var Γ τ → motive τ) : {τ : Ty} → Var (σ :: Γ) τ → motive τ
  | _, .here => head
  | _, .there v => tail v

/-- The signature of a kernel: the types of its parameters, the element types of the buffers it reads, and the
element types of the buffers it may store to (none for a per-element kernel, whose only output is its result). -/
structure Sig where
  params : List Ty
  bufs : List Ty
  outs : List Ty := []

end NumLean.KernelLang
