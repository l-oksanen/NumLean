/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array

/-!
# `HasFlatRepr`: flat scalar storage of a type

`HasFlatRepr X Ks nX` says that a value of `X` is `nX` scalars of the element type `K` of an
unsized array storage `Ks` (`ArrayType Ks K`): it converts to and from `Vector K nX` (the
specification, with `left_inv` and `right_inv`), reads and writes its components (`getComp`,
`setComp`), and reads, writes, appends, replicates and builds blocks of `nX` scalars in a storage
(`get`, `set`, `push`, `replicate`, `ofFn`), with the laws about sizes and elements as fields.
`HasDefaultFlatRepr X Ks` marks the storage `Ks` as the default of `X`. The bounds that the laws
use (`HasFlatRepr.add_lt_of_le_of_lt`, …, `HasFlatRepr.block_lt_of_le`) are before the class, so
that the statements carry no `by` blocks.

This file has the instance of a scalar `R` (`HasFlatRepr R Rs 1`) too: every importer of the class
uses it. The other instances and builders are in other files:

* `NumLean/Storage/HasFlatReprLemmas.lean`: the lemmas of the class (`HasFlatRepr.ext`,
  `HasFlatRepr.array_ext`, `HasFlatRepr.get_set_eq`, …);
* `NumLean/Storage/HasFlatRepr/Lawful.lean`: the `Lawful*` classes for the arithmetic operations on
  the components, and their instances for scalars;
* `NumLean/Storage/HasFlatRepr/Equiv.lean`: `HasFlatRepr.ofEquiv`, an instance moved along an
  equivalence;
* `NumLean/Storage/HasFlatRepr/Instances.lean`: the instances of `X × Y` (the components one after the
  other; construction in `Internal/HasFlatReprProd.lean`), of the sigma type `(_ : X) × Y` and of `Unit`;
* `NumLean/Storage/Internal/OfFlatFn.lean`: `HasFlatRepr.ofFlatFn`, the instance of a type that is
  isomorphic to `Fin n → K`;
* `NumLean/Storage/Internal/HasFlatReprDeriving.lean`: the handler `deriving HasFlatRepr` of structures.
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

/-! Bounds of the `get`/`set` laws below, named so that the statements carry no `by` blocks. `t` is
the size of the storage after the operation, `s` the size before. -/

theorem add_lt_of_le_of_lt {off i nX s : Nat} (hoff : off + nX ≤ s) (hi : i < nX) :
    off + i < s := by omega

theorem sub_lt_of_mem_block {off i nX : Nat} (hi : off ≤ i ∧ i < off + nX) : i - off < nX := by
  omega

theorem lt_of_size_eq {i s t : Nat} (hs : t = s) (hi : i < s) : i < t := by omega

theorem lt_of_mem_block {off i nX s t : Nat} (hs : t = s) (hoff : off + nX ≤ s)
    (hi : off ≤ i ∧ i < off + nX) : i < t := by omega

theorem lt_of_lt_add {i nX s t : Nat} (hs : t = s + nX) (hi : i < s) : i < t := by omega

theorem add_lt_of_size_eq {i nX s t : Nat} (hs : t = s + nX) (hi : i < nX) : s + i < t := by
  omega

theorem block_lt_of_le {i j n nX s : Nat} (hxs : s = n * nX) (hi : i * nX + nX ≤ n * nX)
    (hj : j < nX) : i * nX + j < s := by omega

end HasFlatRepr

/-- Type `X` has a flat scalar representation stored in the array type `Ks`.

It combines the specification-level vector equivalence with operations for reading and writing
packed scalar storage. `Ks` is unsized: the offsets of `get`/`set` are bounded by
`ArrayType.size`, and the laws about sizes are fields. -/
class HasFlatRepr (X : Type u) (Ks : Type v) (nX : outParam Nat)
    {K : outParam (Type w)} [ArrayType Ks K] where

  /-- Specification-level conversion to a fixed-size scalar vector. -/
  toVector : X → Vector K nX
  /-- Specification-level conversion from a fixed-size scalar vector. -/
  fromVector : Vector K nX → X

  left_inv : Function.LeftInverse fromVector toVector
  right_inv : Function.RightInverse fromVector toVector

  /-- Scalar coordinate projection of an `X`. -/
  getComp (x : X) (i : Nat) (h : i < nX) : K
  getComp_spec (x : X) (i : Nat) (h : i < nX) :
    getComp x i h = (toVector x)[i]

  setComp (x : X) (i : Nat) (xi : K) (h : i < nX) : X
  setComp_spec (x : X) (i : Nat) (xi : K) (h : i < nX) :
    setComp x i xi h = fromVector ((toVector x).set i xi h)

  /-- Read `X` from `ks` starting at scalar offset `off`. -/
  get (ks : Ks) (off : Nat) (h : off + nX ≤ ArrayType.size ks) : X
  getComp_get_eq_array_get (ks : Ks) (off i : Nat)
      (hoff : off + nX ≤ ArrayType.size ks) (hi : i < nX) :
    getComp (get ks off hoff) i hi =
      ArrayType.get ks (off + i) (HasFlatRepr.add_lt_of_le_of_lt hoff hi)

  /-- Write `x` into `ks` starting at scalar offset `off`. -/
  set (ks : Ks) (off : Nat) (x : X) (h : off + nX ≤ ArrayType.size ks) : Ks
  size_set (ks : Ks) (off : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks) :
    ArrayType.size (set ks off x hoff) = ArrayType.size ks
  array_get_set_eq (ks : Ks) (off i : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
      (hi : off ≤ i ∧ i < off + nX) :
    ArrayType.get (set ks off x hoff) i
        (HasFlatRepr.lt_of_mem_block (size_set ks off x hoff) hoff hi) =
      getComp x (i - off) (HasFlatRepr.sub_lt_of_mem_block hi)
  array_get_set_ne (ks : Ks) (off i : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
      (hi : i < off ∨ off + nX ≤ i) (hi' : i < ArrayType.size ks) :
    ArrayType.get (set ks off x hoff) i (HasFlatRepr.lt_of_size_eq (size_set ks off x hoff) hi') =
      ArrayType.get ks i hi'

  /-- Append `x` to the end of `ks` as one contiguous `X` block. -/
  push (ks : Ks) (x : X) : Ks
  size_push (ks : Ks) (x : X) : ArrayType.size (push ks x) = ArrayType.size ks + nX
  array_get_push_lt (ks : Ks) (x : X) (i : Nat) (hi : i < ArrayType.size ks) :
    ArrayType.get (push ks x) i (HasFlatRepr.lt_of_lt_add (size_push ks x) hi) =
      ArrayType.get ks i hi
  array_get_push_eq (ks : Ks) (x : X) (i : Nat) (hi : i < nX) :
    ArrayType.get (push ks x) (ArrayType.size ks + i)
        (HasFlatRepr.add_lt_of_size_eq (size_push ks x) hi) =
      getComp x i hi

  /-- `n` copies of `x`, without a fill. -/
  replicate (n : Nat) (x : X) : Ks
  size_replicate (n : Nat) (x : X) : ArrayType.size (replicate n x) = n * nX
  array_get_replicate (n : Nat) (x : X) (i j : Nat) (hi : i < n) (hj : j < nX) :
    ArrayType.get (replicate n x) (i * nX + j)
        (HasFlatRepr.lt_of_size_eq (size_replicate n x)
          (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj)) =
      getComp x j hj

  /-- The storage of `f 0, …, f (n - 1)`, built without a fill. `f i` is evaluated once per
  element and nothing is written twice; composite instances use `ArrayType.ofFnBlocks`. -/
  ofFn (n : Nat) (f : Fin n → X) : Ks
  size_ofFn (n : Nat) (f : Fin n → X) : ArrayType.size (ofFn n f) = n * nX
  array_get_ofFn (n : Nat) (f : Fin n → X) (i j : Nat) (hi : i < n) (hj : j < nX) :
    ArrayType.get (ofFn n f) (i * nX + j) (HasFlatRepr.lt_of_size_eq (size_ofFn n f)
        (Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj)) =
      getComp (f ⟨i, hi⟩) j hj

  /-- `get` at a `USize` offset (`uget_eq`), the read of compiled tensor indexing. The default is
  `get` at `off.toNat`; the scalar instance reads with `ArrayType.uget`. -/
  uget (ks : Ks) (off : USize) (h : off.toNat + nX ≤ ArrayType.size ks) : X := get ks off.toNat h
  uget_eq (ks : Ks) (off : USize) (h : off.toNat + nX ≤ ArrayType.size ks) :
    uget ks off h = get ks off.toNat h := by intros; rfl
  /-- `set` at a `USize` offset (`uset_eq`), the write of compiled tensor indexing. The default is
  `set` at `off.toNat`; the scalar instance writes with `ArrayType.uset`. -/
  uset (ks : Ks) (off : USize) (x : X) (h : off.toNat + nX ≤ ArrayType.size ks) : Ks :=
    set ks off.toNat x h
  uset_eq (ks : Ks) (off : USize) (x : X) (h : off.toNat + nX ≤ ArrayType.size ks) :
    uset ks off x h = set ks off.toNat x h := by intros; rfl
  /-- The width `nX` as a machine word, reduced modulo the word size (`nXUSize_eq`). -/
  nXUSize : USize := nX.toUSize
  nXUSize_eq : nXUSize = nX.toUSize := by rfl

/-- Run-time body of `fitsWord`. -/
@[inline] def fitsWordImpl {Ks : Type u} {K : Type w} [ArrayType Ks K] (_ks : Ks) : Bool := true

/-- Whether the scalars of the storage `ks` are addressed by a machine word with a bit to spare:
logically `decide (ArrayType.size ks < USize.size / 2)`, at run time the constant `true`
(`fitsWordImpl`), so a branch on it costs nothing in compiled code. The spare bit is the hypothesis
of `IndexType.toUSize_eq`, so offset formulas may compute values up to twice the size (a packed
triangle divides `i * (i + 1)` by two).

Trusted. The belief: **`ArrayType.size ks` is below `USize.size / 2` for every storage `ks` that
compiled code reads or writes**. It holds for a storage that exists in memory with at least a byte
per scalar (an `Array`, a `Buffer`): a larger one does not fit the address space. It
does not hold for every lawful `ArrayType` (the class is open): an instance whose storage stands for
its elements without holding them (a number `n` for `n` units, say) has `fitsWord` `true` at run
time and `false` in the logic at `n ≥ USize.size / 2` (NumLeanNativeFalse,
`storage/lazy-storage/fits-word`). Nor does it hold where the compiler erases the storage: the
run-time body ignores `ks`, so in `fitsWord (Array.replicate (2 ^ 64) ())` the array is never
built. `Tensor.getImpl` and `Tensor.setImpl` branch on it and compute offsets in `USize` in the
`true` branch, with the `Nat` specification in the other; the run-time bodies of `readFlat`,
`writeFlat`, `SmallTensor.readFlat` and `SmallTensor.writeFlat` branch on it in the same way, and
the other `USize` loops over a generic `ArrayType` (`readBlock`, the strided host kernels) assume it
without a branch.

Why not exact: an exact test (`lean_is_scalar` of the size, which also forces the storage to be
built) is folded to `true` by the C compiler for an `Array` or a `Buffer`, whose size is boxed from
a machine word, so it costs nothing in the C; but the Lean compiler cannot fold it, so every caller
keeps the `Nat` branch in its IR (tried: about 50 code-generation pins of `Tests/IR/` and
`Tests/Kernel/Host/` fail, with closures and `Nat` arithmetic in the dead branch). A constant `true`
for the in-memory instances only is as open: the argument of a constant body is erased, so the
instance can be applied to a storage that is never built. Closing it needs the exact test with the
`Nat` branches moved out of line in every caller and the pins moved to the C.

Tried again (branch `harden3`, NumLeanNativeFalse `uninit/through-fits-word`), and measured: an exact test in
machine words, `n.toUSize.toNat = n ∧ (n.toUSize + n.toUSize).toNat = n + n` (no closed term), is folded to
`true` by the C compiler for a `Buffer` in memory where the reads are simple (`finIndexBench` B and E: as fast as
before), but not everywhere: the five-point stencil of `idxStencilBenchmark` became 30 to 60 % slower and the
kmeans distance of `finIndexBench` 30 %. With the `Nat` branch out of line (`getCold`, not inlined), the index of
a read is built for the call and the reads became 5 to 28 times slower. A comparison with the closed constant
`USize.size / 2 - 1` (read from a cell) made them 2 to 7 times slower. So the belief stays, with its known
counterexample: the lazy storage, and, through it, a function that `Buffer.withUninit` runs on memory that is
not initialised (`Storage/Uninit.lean`). -/
@[implemented_by fitsWordImpl]
def fitsWord {Ks : Type u} {K : Type w} [ArrayType Ks K] (ks : Ks) : Bool :=
  decide (ArrayType.size ks < USize.size / 2)

theorem lt_usize_size_half_of_fitsWord {Ks : Type u} {K : Type w} [ArrayType Ks K] {ks : Ks}
    (h : fitsWord ks = true) : ArrayType.size ks < USize.size / 2 := by
  simpa [fitsWord] using h

/-- Whether `n` is below `USize.size`, by an exact test with no trust (a sufficient condition): `n` is at most
the largest scalar `Nat`, `USize.size / 2 - 1` (`LEAN_MAX_SMALL_NAT`, `2 ^ 63 - 1` on a 64-bit and
`2 ^ 31 - 1` on a 32-bit platform). The bound is a closed constant computed once, so for a scalar `n` the test
is one machine comparison (`Nat.decLe` of two scalars): no big-number call is reached and no `Nat` is
formed. A larger `n` fails the test, also where it is below `USize.size`; the caller then runs its `Nat`
specification. It is the test of a dimension that is the size of no storage (the inner dimension of a
sparse matrix, the length of a sparse vector), which `fitsWord` may not be applied to. Not
`decide (n < USize.size)`: `USize.size` is a big number, so that comparison calls `lean_nat_big_lt`. Not the
shift test `n >>> 63 = 0` of `RcoNatFast.hi64`: the shift forms a `Nat`, released after the test (a `dec`
in a caller's loop), and `63` is right on a 64-bit platform only. -/
@[inline] def fitsUSize (n : Nat) : Bool := decide (n ≤ USize.size / 2 - 1)

theorem lt_usize_size_of_fitsUSize {n : Nat} (h : fitsUSize n = true) : n < USize.size := by
  have h1 : n ≤ USize.size / 2 - 1 := of_decide_eq_true h
  have h2 := USize.size_pos
  omega

/-- `fitsUSize n` gives the bound of the machine-word law of an index type, `n < USize.size / 2`. -/
theorem lt_usize_size_half_of_fitsUSize {n : Nat} (h : fitsUSize n = true) : n < USize.size / 2 := by
  have h1 : n ≤ USize.size / 2 - 1 := of_decide_eq_true h
  have h0 : 0 < USize.size / 2 := by rcases USize.size_eq with h' | h' <;> rw [h'] <;> decide
  omega

/-- The default flat storage for `X`. -/
class HasDefaultFlatRepr (X : Type u) (Ks : outParam (Type v))

namespace HasFlatRepr

attribute [simp]
  getComp_get_eq_array_get
  size_set
  array_get_set_eq
  array_get_set_ne
  size_push
  array_get_push_lt
  array_get_push_eq
  size_replicate
  array_get_replicate
  size_ofFn
  array_get_ofFn

/-- A scalar is stored as itself, one element at a time. -/
@[inline] instance {R : Type u} {Rs : Type v} [ArrayType Rs R] : HasFlatRepr R Rs 1 where
  toVector x := #v[x]
  fromVector x := x[0]
  left_inv := by intro _; simp
  right_inv := by intro _; simp; ext <;> grind
  getComp x _ _ := x
  getComp_spec := by intros; simp
  setComp _ _ x _ := x
  setComp_spec := by intros; simp; grind
  get xs i h := ArrayType.get xs i (by omega)
  getComp_get_eq_array_get := by
    intros _ _ i; intros
    have h : i = 0 := by grind
    subst h
    exact ArrayType.get_congr _ (by omega) _ _
  set xs off x h := ArrayType.set xs off x (by omega)
  uget xs off h := ArrayType.uget xs off (by omega)
  uget_eq xs off h := ArrayType.uget_eq xs off (by omega)
  uset xs off x h := ArrayType.uset xs off x (by omega)
  uset_eq xs off x h := ArrayType.uset_eq xs off x (by omega)
  nXUSize := 1
  nXUSize_eq := rfl
  size_set := by intros; simp
  array_get_set_eq := by
    intro xs off i x hoff hi
    have hioff : i = off := by grind
    subst hioff
    simp
  array_get_set_ne := by
    intro xs off i x hoff hi hi'
    have hne : off ≠ i := by
      intro h
      omega
    exact ArrayType.get_set_ne _ _ _ _ _ hne _
  push xs x := ArrayType.push xs x
  size_push := by intros; simp
  array_get_push_lt := by
    intro xs x i hi
    exact ArrayType.get_push_lt _ _ hi _
  array_get_push_eq := by
    intro xs x i hi
    have hi0 : i = 0 := by grind
    subst hi0
    exact ArrayType.get_push_eq _ _ _
  replicate n x := ArrayType.replicate n x
  size_replicate := by intros; simp
  array_get_replicate := by intros; simp
  ofFn n f := ArrayType.ofFn n f
  size_ofFn := by intros; simp
  array_get_ofFn := by
    intro n f i j hi hj
    have hj0 : j = 0 := by grind
    subst hj0
    simp
end HasFlatRepr

end NumLean
