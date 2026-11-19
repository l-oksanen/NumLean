module

public import NumLean.SmallTensor.Internal.Generate
public import NumLean.SmallTensor.BasicLemmas
public import NumLean.Storage.Internal.OfFlatFn

/-!
# `HasFlatRepr` of `SmallTensor R s`: construction

The construction `SmallTensor.Internal.hasFlatRepr : HasFlatRepr (SmallTensor R s) Ks s.numel`
behind the instance `SmallTensor.instHasFlatRepr` (declared in `SmallTensor/Operations.lean`), for every family
`[SmallTensorOps R Rs]` and every storage `[ArrayType Ks R]`, declared on `SmallTensor R s` so that it is
found at a variable shape, and `HasDefaultFlatRepr (SmallTensor R s) Ks` from `HasDefaultFlatRepr R Ks`.
The components are stored row-major.

* The flat index `flatIndex i : Fin s.numel` is the row-major offset of the multi-index `i`, with
  non-recursive fast paths at ranks 1 and 2 (`HTuple.rowMajorIndex` is recursive and is not
  inlined; at a literal shape and index the fast paths fold to a literal), `unflatten` its inverse.
* The flat view `getFlat x k = x.get (unflatten k)`, `ofFlat f = ofFn fun i => f (flatIndex i)`;
  the storage laws come from `HasFlatRepr.ofFlatFnWithGetSet`.
* The read is `readFlat`, logically `HasFlatRepr.readFlat ofFlat`; its run-time body `readFlatImpl`
  is `ofFn` of the `USize` loads at `off + flatIndex i`, so the load is the component function that
  the generated `ofFn` inlines: one constructor of loads at a covered shape.
* The write is `writeFlat`, logically `HasFlatRepr.writeFlat (getFlat x) ks off s.numel`; its
  run-time body `writeFlatImpl` is generated once by `generate_small_tensor_flat_writer`
  (`Generate.lean`), generic in the scalar: straight-line `ArrayType.uset`s at a covered shape, the
  `USize` loop `HasFlatRepr.writeFlatImpl` elsewhere.

It serves `Operations.lean`: it is the flat storage of a `SmallTensor` inside a `Tensor`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

open NumLean.SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

/-! ### Flat index -/

/-- The row-major offset of the multi-index `i`. At rank 1 it is `i`, at `h(m, n)` it is
`i * n + j`, with no call (the recursive `HTuple.rowMajorIndex` is not inlined); at the other ranks
it is `i.val.rowMajorIndex s`. -/
@[inline] def flatIndex (i : FinHTuple s) : Fin s.numel :=
  match r, s, i with
  | .leaf, .leaf _, ⟨.leaf i, h⟩ => ⟨i, h⟩
  | .prod .leaf .leaf, .prod (.leaf _) (.leaf n), ⟨.prod (.leaf i) (.leaf j), h⟩ =>
    ⟨i * n + j, Nat.mul_add_lt_mul_of_lt_of_lt_right h.1 h.2⟩
  -- the other profiles, one complete non-overlapping pattern each
  | .unit, s, i | .prod .unit _, s, i | .prod (.prod _ _) _, s, i | .prod .leaf .unit, s, i
  | .prod .leaf (.prod _ _), s, i =>
    ⟨i.val.rowMajorIndex s, HTuple.Lemmas.rowMajorIndex_lt_numel i.isLt⟩

@[simp] theorem Lemmas.flatIndex_val (i : FinHTuple s) : (flatIndex i).val = i.val.rowMajorIndex s :=
  match r, s, i with
  | .leaf, .leaf _, ⟨.leaf _, _⟩ => rfl
  | .prod .leaf .leaf, .prod (.leaf _) (.leaf _), ⟨.prod (.leaf _) (.leaf _), _⟩ => by
    simp only [flatIndex, HTuple.Lemmas.rowMajorIndex_prod_leaf_leaf]
    rw [Nat.add_comm, Nat.mul_comm]
  | .unit, _, _ | .prod .unit _, _, _ | .prod (.prod _ _) _, _, _ | .prod .leaf .unit, _, _
  | .prod .leaf (.prod _ _), _, _ => rfl

/-- The multi-index of the row-major offset `k`. -/
@[inline] def unflatten (k : Fin s.numel) : FinHTuple s :=
  ⟨HTuple.rowMajorUnflatten s k, HTuple.Lemmas.rowMajorUnflatten_lt s k.2⟩

@[simp] theorem Lemmas.unflatten_flatIndex (i : FinHTuple s) : unflatten (flatIndex i) = i := by
  apply FinHTuple.Lemmas.ext
  simp [unflatten, HTuple.Lemmas.rowMajorUnflatten_rowMajorIndex s i.val i.isLt]

@[simp] theorem Lemmas.flatIndex_unflatten (k : Fin s.numel) : flatIndex (unflatten k) = k := by
  apply Fin.ext
  simp [unflatten, HTuple.Lemmas.rowMajorIndex_rowMajorUnflatten s k.2]

/-! ### Flat view -/

/-- The component at the row-major offset `k`. -/
@[inline] def getFlat (x : SmallTensor R s) (k : Fin s.numel) : R :=
  x.get (unflatten k)

/-- The small tensor with row-major components `f 0, f 1, …`. -/
@[inline] def ofFlat (f : Fin s.numel → R) : SmallTensor R s :=
  ofFn fun i => f (flatIndex i)

@[simp] theorem Lemmas.getFlat_ofFlat (f : Fin s.numel → R) (k : Fin s.numel) :
    getFlat (ofFlat f : SmallTensor R s) k = f k := by
  simp [getFlat, ofFlat]

@[simp] theorem Lemmas.ofFlat_getFlat (x : SmallTensor R s) : ofFlat (getFlat x) = x := by
  ext i
  simp [getFlat, ofFlat]

/-! ### The reader -/

/-- Run-time body of `readFlat`: `ofFn` of the `USize` loads at `off + flatIndex i`, the offset
converted once. The component function is the load itself, so the generated `ofFn` inlines it at
every literal multi-index of a covered shape, where `flatIndex` folds to a literal: one constructor
of loads. (Through `HasFlatRepr.readFlatImpl`, i.e. `ofFlat` of a loader, the loader is a separate
function applied once per component, which the compiler lambda-lifts.)

Logical definition: `readFlat ks off h`, i.e. `HasFlatRepr.readFlat ofFlat ks off h`. Sound
because `off + numel s ≤ size ks` (`h`) and arrays have fewer than `USize.size` elements, so
`off.toUSize + (flatIndex i).toUSize` is the `Nat` offset `off + flatIndex i` and is in bounds,
which `lcProof` supplies to `uget`. -/
@[inline] unsafe def readFlatImpl {Ks : Type} [ArrayType Ks R] (ks : Ks) (off : Nat)
    (_h : off + s.numel ≤ ArrayType.size ks) : SmallTensor R s :=
  let o := off.toUSize
  ofFn fun i => ArrayType.uget ks (o + (flatIndex i).val.toUSize) lcProof

/-- The small tensor stored row-major at `off, …, off + numel s - 1` of `ks`. Run time:
`readFlatImpl`. -/
@[implemented_by readFlatImpl, inline]
def readFlat {Ks : Type} [ArrayType Ks R] (ks : Ks) (off : Nat)
    (h : off + s.numel ≤ ArrayType.size ks) : SmallTensor R s :=
  HasFlatRepr.readFlat ofFlat ks off h

/-! ### The straight-line writer -/

generate_small_tensor_flat_writer

/-- Write the components of `x` row-major at `off, …, off + numel s - 1` of `ks`. Run time:
`writeFlatImpl`, one `ArrayType.uset` per component at a covered shape. -/
@[implemented_by writeFlatImpl]
def writeFlat {Ks : Type} [ArrayType Ks R] (ks : Ks) (off : Nat) (x : SmallTensor R s) : Ks :=
  HasFlatRepr.writeFlat (getFlat x) ks off s.numel

/-! ### The `HasFlatRepr` structures

The instances that use them are declared in `SmallTensor/Operations.lean`. -/

/-- The small tensors are stored flat, row-major, in any `ArrayType Ks R`:
`HasFlatRepr.ofFlatFnWithGetSet` of the flat view, with the reader `readFlat` as `get` and the
straight-line writer `writeFlat` as `set`. -/
@[instance_reducible] def Internal.hasFlatRepr {Ks : Type} [ArrayType Ks R] :
    HasFlatRepr (SmallTensor R s) Ks s.numel :=
  HasFlatRepr.ofFlatFnWithGetSet Ks getFlat ofFlat getFlat_ofFlat ofFlat_getFlat
    (fun ks off h => readFlat ks off h) (fun _ _ _ => rfl)
    (fun ks off x _ => writeFlat ks off x) (fun _ _ _ _ => rfl)

/-- The default storage of a small tensor is the default storage of its scalar. -/
@[instance_reducible] def Internal.hasDefaultFlatRepr {Ks : Type} [HasDefaultFlatRepr R Ks] :
    HasDefaultFlatRepr (SmallTensor R s) Ks := {}

end SmallTensor

end NumLean
