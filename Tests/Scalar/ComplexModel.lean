/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
The storage conversions of `ComplexModelOps` on scalar tensors: `Tensor.ofReal`,
`Tensor.re`, `Tensor.im` at `Complex64^[3]` and `Complex32^[3]` (exact on these values), and the
`getElem` laws used at a generic complex model.
-/

namespace NumLean.Tests.ComplexModel

open NumLean

/-- The entries of a tensor, as a list. -/
def entries {X : Type} {Ks K : Type} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] {nX : Nat}
    [HasFlatRepr X Ks nX] {n : Nat} (x : Tensor X (Fin n)) : List X :=
  (List.finRange n).map fun i => x[i]

/-! ## `Float` / `Complex64` -/

def x64 : Float^[3] := ⊞[1.0, -2.5, 0.25]
def z64 : Complex64^[3] := Tensor.ofFn fun i : Fin 3 =>
  ⟨[3.0, -1.0, 0.5][i], [-4.0, 2.0, 0.0][i]⟩

#guard entries (Tensor.re (Tensor.ofReal (K := Complex64) x64)) == entries x64
#guard entries (Tensor.im (Tensor.ofReal (K := Complex64) x64)) == [0, 0, 0]
#guard entries (Tensor.ofReal (K := Complex64) x64) == [⟨1.0, 0⟩, ⟨-2.5, 0⟩, ⟨0.25, 0⟩]
#guard entries (Tensor.re z64) == [3.0, -1.0, 0.5]
#guard entries (Tensor.im z64) == [-4.0, 2.0, 0.0]

/-! ## `Float32` / `Complex32` -/

def x32 : Float32^[3] := ⊞[(1.0 : Float32), -2.5, 0.25]
def z32 : Complex32^[3] := Tensor.ofFn fun i : Fin 3 =>
  ⟨[3.0, -1.0, 0.5][i], [-4.0, 2.0, 0.0][i]⟩

#guard entries (Tensor.re (Tensor.ofReal (K := Complex32) x32)) == entries x32
#guard entries (Tensor.im (Tensor.ofReal (K := Complex32) x32)) == [0, 0, 0]
#guard entries (Tensor.ofReal (K := Complex32) x32) == [⟨1.0, 0⟩, ⟨-2.5, 0⟩, ⟨0.25, 0⟩]
#guard entries (Tensor.re z32) == [3.0, -1.0, 0.5]
#guard entries (Tensor.im z32) == [-4.0, 2.0, 0.0]

/-! ## Generic functions returning `K^[m, n]`, no storage binders -/

section Exit

/-- Generic in the complex model; the scalars `R`, `K` and the storages are inferred at the call
site. -/
def hessenbergLike {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
    (m n : Nat) (a b : K) : K^[m, n] :=
  Tensor.ofFn fun (i, j) => if j.1 + 1 ≥ i.1 then a * b else 0

/-- The `[RealModelOps R Rs]` version for a real scalar. There is no instance
`ComplexModelOps R R Rs` (it would change the instance path of all real code and slow it down), so
generic-`K` code does not run at `Float` and a real version is needed. -/
def hessenbergLikeReal {R Rs : Type} [RealModelOps R Rs] (m n : Nat) (a b : R) : R^[m, n] :=
  Tensor.ofFn fun (i, j) => if j.1 + 1 ≥ i.1 then a * b else 0

def hessenbergEntries {X Ks K : Type} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] {nX : Nat}
    [HasFlatRepr X Ks nX] {m n : Nat} (x : Tensor X (Fin m × Fin n)) : List X :=
  (List.finRange m).flatMap fun i => (List.finRange n).map fun j => x[(i, j)]

#guard hessenbergEntries (hessenbergLike 3 3 (⟨1.0, 1.0⟩ : Complex64) ⟨0.0, 2.0⟩) ==
  [⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, 0, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩]
#guard hessenbergEntries (hessenbergLike 3 3 (⟨1.0, 1.0⟩ : Complex32) ⟨0.0, 2.0⟩) ==
  [⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩, 0, ⟨-2.0, 2.0⟩, ⟨-2.0, 2.0⟩]
#guard hessenbergEntries (hessenbergLikeReal 3 3 (2.0 : Float) 3.0) ==
  [6.0, 6.0, 6.0, 6.0, 6.0, 6.0, 0.0, 6.0, 6.0]

end Exit

/-! ## The `getElem` laws at a generic complex model -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks] {n : Nat}

example (x : R^[n]) (i : Fin n) :
    (Tensor.re (Tensor.ofReal (K := K) x))[i] = RCOps.re (RCOps.make (K := K) x[i] 0) := by
  rw [Tensor.Lemmas.getElem_re, Tensor.Lemmas.getElem_ofReal]

example (x : R^[n]) (i : Fin n) :
    (Tensor.im (Tensor.ofReal (K := K) x))[i] = RCOps.im (RCOps.make (K := K) x[i] 0) := by
  simp

example (z : K^[n]) (i : Fin n) :
    RCOps.make (Tensor.re z)[i] (Tensor.im z)[i] = z[i] := by
  simp [RCOps.make_re_im]

end Generic

/-! ## Instance checks -/

section Instances

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]

example (m n : Nat) : Type := K^[m, n]

example (n : Nat) : Axpy K (K^[n]) := inferInstance

end Instances

end NumLean.Tests.ComplexModel
