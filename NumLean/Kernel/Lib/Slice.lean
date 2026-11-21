module

public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# A contiguous part of a tensor: taking it out and putting it in

* `sliceK`: the per-element kernel `out[e] = x[off + e]`: a contiguous part of a row-major tensor, as a fresh
  tensor.
* `placeS`: the store kernel `y[off + e] := x[e]`: a tensor put at an offset of a larger one (the destination is
  not read).
* `sliceT`, `placeT`: the two on tensors.

A batched operation that runs a one-matrix kernel per batch element takes its operands out and puts its result in
with them. The theorems are in `Lib/SliceLemmas.lean`, proved in `Lib/Internal/Slice.lean`.

Proof obligation kept here: `placeS.Lemmas.independent` (the launch of `placeS` is independent), for `placeT`.

`sliceK.built` and `placeS.built` are the kernels of the two (`toKernel`) as constants, built once: `sliceT`
and `placeT` launch these objects, so a backend finds what it keeps by the kernel object.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `out[e] = x[off + e]`. -/
def sliceK : ElemKernel .real := kernel% (off : int) [x] => return x[off + gid]

/-- `y[off + e] := x[e]`. Buffer: `x`. -/
def placeS : StoreKernel where
  sig := { params := [.int], bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (.ibin .add (.param (.there (.there .here))) .gid)
  val := .ret (.load .here .gid)

/-- **The kernel of `sliceK`** (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def sliceK.built : Kernel := sliceK.toKernel

/-- **The kernel of `placeS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def placeS.built : Kernel := placeS.toKernel

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The `len` entries of `x` from the position `off`, as a fresh tensor. -/
def sliceT [KernelOps R] {n : Nat} (off len : Nat) (x : Tensor R (Fin n)) : Tensor R (Fin len) :=
  sliceK.runWith sliceK.built rfl ((off : Int), ()) (AnyBuf.ofTensor x, ()) (Fin len)

/-- A launch of `placeS` is independent: different work items store at different positions. (Proof obligation of
`placeT`.) -/
theorem placeS.Lemmas.independent (off : Int) (x : BufView R .real) (n m : Nat) :
    placeS.Independent (R := R) (off, ()) (x, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  have hc : ∀ j, placeS.countAt (R := R) (off, ()) (x, ()) (n : Grid) j = 1 := fun _ => rfl
  have hd : ∀ j t, placeS.destAt (R := R) (off, ()) (x, ()) (n : Grid) j t = off + (j : Int) := fun _ _ => rfl
  rw [hc] at hs hs'
  rw [hd, hd] at he
  exact ⟨by omega, by omega⟩

/-- `y` with the `k` entries of `x` put at the positions `off, …, off + k - 1`. -/
def placeT [KernelOps R] {k m : Nat} (off : Nat) (x : Tensor R (Fin k)) (y : Tensor R (Fin m)) :
    Tensor R (Fin m) :=
  placeS.runWith placeS.built rfl ((off : Int), ()) (AnyBuf.ofTensor x, ()) k y
    (placeS.Lemmas.independent _ _ k m)

end

end NumLean.KernelLang
