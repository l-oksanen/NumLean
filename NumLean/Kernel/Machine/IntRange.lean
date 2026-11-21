module

public import NumLean.Kernel.Machine.Bound

/-!
# The exact range of a buffer of integers, by one pass

A buffer of integers of a launch carries a proved range of its elements (`AnyBuf.ints`), and the integer width of
a launch is decided from the magnitude of that range (`Kernel.launchWidth`, `Machine/Bound.lean`). A buffer made
by `AnyBuf.ofInt32` has the range of its storage type, of magnitude `2 ^ 31`: no launch that loads an element of
it computes with 32-bit integers, whatever the elements are, because the test of a launch asks that every integer
of the launch is below `2 ^ 31` in magnitude. (That is not too careful where the kernel does arithmetic on the
element: an index `3 * tri[t] + c` wraps for an element near `2 ^ 31`.)

An index buffer (the row pointers and the columns of a sparse matrix, the connectivity of a mesh) has small
elements, and what is missing is only the proof. Here it is computed:

* `AnyBuf.ofInt32Ranged x`, `AnyBuf.ofInt64Ranged x`: the buffer of `AnyBuf.ofInt32 x` (`ofInt64`), no copy, with
  **the least range that holds every element and zero**, found by one pass over the data. The pass is made once,
  where the buffer is made; the launches then test one inequality, as for any buffer. For indices below the size
  of the buffer they point into, the launch fits 32-bit integers when the sizes do.
* `AnyBuf.int32Range x`, `AnyBuf.int64Range x`: that range, with its proof.

A buffer with a range known beforehand needs no pass: `AnyBuf.withRange` (a proof) or `AnyBuf.ofInt32In?` (a
check of given bounds). The integers of a 64-bit buffer with small elements also get 32-bit code this way: the
generated code reads the storage at its own width and computes at the width of the launch.

The proofs of the ranges are in this file: they are what the definitions need.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Bound

/-- The least interval that holds zero and the values `g j` for `j < m`, with the proof; `lo`, `hi` hold zero and
the values before `j`. -/
def rangeLoop (m : Nat) (g : (j : Nat) → j < m → Int) (j : Nat) (lo hi : Int)
    (h : lo ≤ 0 ∧ 0 ≤ hi ∧ ∀ (i : Nat) (hi' : i < m), i < j → lo ≤ g i hi' ∧ g i hi' ≤ hi) :
    { r : Range.Itv // r.lo ≤ 0 ∧ 0 ≤ r.hi ∧ ∀ (i : Nat) (hi' : i < m), r.lo ≤ g i hi' ∧ g i hi' ≤ r.hi } :=
  if hj : j < m then
    rangeLoop m g (j + 1) (min lo (g j hj)) (max hi (g j hj))
      ⟨by omega, by omega, fun i hi' hij => by
        by_cases e : i = j
        · subst e; omega
        · have := h.2.2 i hi' (by omega); omega⟩
  else ⟨⟨lo, hi⟩, h.1, h.2.1, fun i hi' => h.2.2 i hi' (by omega)⟩
termination_by m - j

/-- **The least interval that holds zero and the values `g j` for `j < m`**, by one pass, with the proof. -/
def rangeOf (m : Nat) (g : (j : Nat) → j < m → Int) :
    { r : Range.Itv // r.lo ≤ 0 ∧ 0 ≤ r.hi ∧ ∀ (i : Nat) (hi' : i < m), r.lo ≤ g i hi' ∧ g i hi' ≤ r.hi } :=
  rangeLoop m g 0 0 0 ⟨Int.le_refl 0, Int.le_refl 0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

end Bound

namespace AnyBuf

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The least range that holds zero and every element of a tensor of 32-bit integers, by one pass. -/
def int32Range {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int32 I) :
    { r : Range.Itv // r.lo ≤ 0 ∧ 0 ≤ r.hi ∧
      ∀ (i : Nat) (h : i < nI), r.lo ≤ ((flatT x)[(⟨i, h⟩ : Fin nI)]).toInt ∧ ((flatT x)[(⟨i, h⟩ : Fin nI)]).toInt ≤ r.hi } :=
  Bound.rangeOf nI fun j h => ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt

/-- The least range that holds zero and every element of a tensor of 64-bit integers, by one pass. -/
def int64Range {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int64 I) :
    { r : Range.Itv // r.lo ≤ 0 ∧ 0 ≤ r.hi ∧
      ∀ (i : Nat) (h : i < nI), r.lo ≤ ((flatT x)[(⟨i, h⟩ : Fin nI)]).toInt ∧ ((flatT x)[(⟨i, h⟩ : Fin nI)]).toInt ≤ r.hi } :=
  Bound.rangeOf nI fun j h => ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt

/-- **A host tensor of 32-bit integers as a buffer of integers with the exact range of its elements** (and zero):
the buffer of `AnyBuf.ofInt32 x`, no copy, after one pass over the data that finds the least and the greatest
element. The integer analysis of a launch then works with that range instead of the range of the storage type
(`Kernel.launchWidth`): a launch that reads indices from the buffer computes with 32-bit integers when the
indices and the sizes allow it. Make the buffer once, where the data is made: the pass is not repeated at a
launch. -/
def ofInt32Ranged {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int32 I) : AnyBuf R .int :=
  let r := int32Range x
  .ints nI sh.toList (fun j => if h : j < nI then ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt else 0) (.i32 x.data) r.1
    (fun j => by
      split
      · rename_i h; exact r.2.2.2 j h
      · exact ⟨r.2.1, r.2.2.1⟩)
    ⟨r.2.1, r.2.2.1⟩

/-- **A host tensor of 64-bit integers as a buffer of integers with the exact range of its elements** (and zero):
the buffer of `AnyBuf.ofInt64 x`, no copy, after one pass over the data. With elements below `2 ^ 31` in
magnitude, a launch that reads them may compute with 32-bit integers. -/
def ofInt64Ranged {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int64 I) : AnyBuf R .int :=
  let r := int64Range x
  .ints nI sh.toList (fun j => if h : j < nI then ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt else 0) (.i64 x.data) r.1
    (fun j => by
      split
      · rename_i h; exact r.2.2.2 j h
      · exact ⟨r.2.1, r.2.2.1⟩)
    ⟨r.2.1, r.2.2.1⟩

end AnyBuf

end NumLean.KernelLang
