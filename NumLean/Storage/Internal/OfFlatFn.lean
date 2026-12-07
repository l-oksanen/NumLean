/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas

/-!
# `HasFlatRepr` from a flat component view

`HasFlatRepr.ofFlatFn` builds the instance of a type `X` that is isomorphic to `Fin n → K` through
`getFlat : X → Fin n → K` and `ofFlat : (Fin n → K) → X`, from the two flat laws only
(`getFlat (ofFlat f) i = f i` and `ofFlat (getFlat x) = x`). Generated structures, the `Packed`
fallback and the function model of `ℝ` all get their storage laws from here, once.

* `get` is `readFlat`: `ofFlat` of `n` loads, straight-line code when `ofFlat` is an unrolled
  constructor;
* `set` is `writeFlat`, a `USize` loop of `ArrayType.uset` at run time;
* `push` is `pushFlatFrom`, a loop of `ArrayType.push` (no temporary buffer);
* `replicate` and `ofFn` are one `ArrayType.ofFnBlocks`.

`HasFlatRepr.ofFlatFnWithSet` takes a given `set` that equals `writeFlat` logically but may have
another run-time body (a field-wise write of a generated structure, say), and
`HasFlatRepr.ofFlatFnWithGetSet` a given `get` that equals `readFlat ofFlat` as well (a reader whose
component function is the load itself, when `ofFlat` composes its argument with an index map, as
`SmallTensor.ofFlat` does: the composed loads are then not inlined into the constructor).
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

section Writers

variable {Ks : Type} {K : Type w} [ArrayType Ks K] {n : Nat}

/-! ### Writing `n` components in place -/

/-- `ks[off + j] := g j` for `j` from the current index to `m`, with `USize` offsets.

Logical definition: none (`unsafe`); it is only the run-time body of `writeFlat`. Sound under the
test of `writeFlatImpl`: `m ≤ n`, every `off + j` is in bounds of `ks`, and the size of `ks` is
below `USize.size / 2` (`fitsWord`), so the offsets do not wrap. -/
@[specialize] unsafe def writeFlatLoop (g : Fin n → K) (off m : USize) (ks : Ks) (j : USize) : Ks :=
  if j < m then
    writeFlatLoop g off m
      (ArrayType.uset ks (off + j) (g ⟨j.toNat, lcProof⟩) lcProof) (j + 1)
  else ks

/-- The logical body of `writeFlat` as a function of its own, for the run-time body to fall back
to (`writeFlat` itself would call its run-time body again): `writeFlatNat_eq`. -/
def writeFlatNat (g : Fin n → K) (ks : Ks) (off : Nat) : Nat → Ks
  | 0 => ks
  | j + 1 =>
    let ks' := writeFlatNat g ks off j
    if h : j < n ∧ off + j < ArrayType.size ks' then
      ArrayType.set ks' (off + j) (g ⟨j, h.1⟩) h.2
    else ks'

/-- Run-time body of `writeFlat`.

Logical definition: `writeFlat g ks off j` (`ArrayType.set` of `g 0, …, g (j - 1)` at
`off, …, off + j - 1`, skipping a position past `g` or past `ks`). It tests that the block is in
range, `j ≤ n` and `off + j ≤ size ks` (two scalar comparisons, once per block), and branches on
`fitsWord ks` (the constant `true` at run time, under the assumption stated there); then the `USize`
offsets are the `Nat` ones, no position is skipped, and `lcProof` discharges the bounds of `uset`
and of `Fin n` in `writeFlatLoop`. Otherwise it runs the logical body (`writeFlatNat`). -/
@[inline] unsafe def writeFlatImpl (g : Fin n → K) (ks : Ks) (off : Nat) (j : Nat) : Ks :=
  if j ≤ n && off + j ≤ ArrayType.size ks && fitsWord ks then
    writeFlatLoop g off.toUSize j.toUSize ks 0
  else writeFlatNat g ks off j

/-- Write `g 0, …, g (j - 1)` at `off, …, off + j - 1` of `ks` (positions out of range are
skipped). Run time: `writeFlatImpl`. -/
@[implemented_by writeFlatImpl]
def writeFlat (g : Fin n → K) (ks : Ks) (off : Nat) : Nat → Ks
  | 0 => ks
  | j + 1 =>
    let ks' := writeFlat g ks off j
    if h : j < n ∧ off + j < ArrayType.size ks' then
      ArrayType.set ks' (off + j) (g ⟨j, h.1⟩) h.2
    else ks'

theorem writeFlatNat_eq (g : Fin n → K) (ks : Ks) (off j : Nat) :
    writeFlatNat g ks off j = writeFlat g ks off j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [writeFlatNat, writeFlat, ih]

@[simp] theorem size_writeFlat (g : Fin n → K) (ks : Ks) (off j : Nat) :
    ArrayType.size (writeFlat g ks off j) = ArrayType.size ks := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [writeFlat]
    split <;> simp [ih]

/-- Positions outside the written block are unchanged. -/
theorem get_writeFlat_of_not_mem (g : Fin n → K) (ks : Ks) (off j i : Nat)
    (hi : i < ArrayType.size ks) (h : i < off ∨ off + j ≤ i) :
    ArrayType.get (writeFlat g ks off j) i (by simpa using hi) = ArrayType.get ks i hi := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [writeFlat]
    split
    · rw [ArrayType.get_set_ne _ _ _ _ _ (by omega)]
      exact ih (by omega)
    · exact ih (by omega)

/-- Position `off + k` of the written block is `g k`. -/
theorem get_writeFlat_of_mem (g : Fin n → K) (ks : Ks) (off j k : Nat) (hk : k < j)
    (hj : j ≤ n) (hoff : off + j ≤ ArrayType.size ks) (hi : off + k < ArrayType.size ks) :
    ArrayType.get (writeFlat g ks off j) (off + k) (by simpa using hi) = g ⟨k, by omega⟩ := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [writeFlat]
    have hb : j < n ∧ off + j < ArrayType.size (writeFlat g ks off j) := by
      simp only [size_writeFlat]; omega
    split
    · by_cases hkj : k = j
      · subst hkj
        simp
      · rw [ArrayType.get_set_ne _ _ _ _ _ (by omega)]
        exact ih (by omega) (by omega) (by omega)
    · rename_i hb'
      exact absurd hb hb'

/-! ### Reading `n` components -/

/-- Run-time body of `readFlat`.

Logical definition: `readFlat ofFlat ks off h`. Sound because `off + n ≤ size ks` (`h`) and, in
the branch on `fitsWord` (the constant `true` at run time, under the assumption stated there), the
size is below `USize.size / 2`, so `off.toUSize + k.toUSize` is the `Nat` offset `off + k` and is in
bounds, which `lcProof` supplies to `uget`. The offset is converted once. The other branch is the
logical body. -/
@[inline] unsafe def readFlatImpl {X : Type} (ofFlat : (Fin n → K) → X) (ks : Ks) (off : Nat)
    (h : off + n ≤ ArrayType.size ks) : X :=
  if fitsWord ks then
    let o := off.toUSize
    ofFlat fun k => ArrayType.uget ks (o + k.val.toUSize) lcProof
  else ofFlat fun k => ArrayType.get ks (off + k.val) (by have := k.2; omega)

/-- `ofFlat` of the `n` components `ks[off], …, ks[off + n - 1]`. Run time: `readFlatImpl`. -/
@[implemented_by readFlatImpl, inline]
def readFlat {X : Type} (ofFlat : (Fin n → K) → X) (ks : Ks) (off : Nat)
    (h : off + n ≤ ArrayType.size ks) : X :=
  ofFlat fun k => ArrayType.get ks (off + k.val) (by have := k.2; omega)

/-! ### Appending `n` components -/

/-- `ks.push (g i) … push (g (n - 1))`: the components from `i` on are appended one by one. -/
@[specialize] def pushFlatFrom (g : Fin n → K) (ks : Ks) (i : Nat) : Ks :=
  if h : i < n then pushFlatFrom g (ArrayType.push ks (g ⟨i, h⟩)) (i + 1) else ks
termination_by n - i

theorem pushFlatFrom_of_lt (g : Fin n → K) (ks : Ks) {i : Nat} (h : i < n) :
    pushFlatFrom g ks i = pushFlatFrom g (ArrayType.push ks (g ⟨i, h⟩)) (i + 1) := by
  rw [pushFlatFrom]; simp only [h, ↓reduceDIte]

theorem pushFlatFrom_of_le (g : Fin n → K) (ks : Ks) {i : Nat} (h : n ≤ i) :
    pushFlatFrom g ks i = ks := by
  rw [pushFlatFrom]; simp only [Nat.not_lt.2 h, ↓reduceDIte]

theorem size_pushFlatFrom_aux (g : Fin n → K) :
    ∀ (d : Nat) (ks : Ks) (i : Nat), n - i = d →
      ArrayType.size (pushFlatFrom g ks i) = ArrayType.size ks + d := by
  intro d
  induction d with
  | zero =>
    intro ks i hd
    rw [pushFlatFrom_of_le g ks (by omega)]
    rfl
  | succ d ih =>
    intro ks i hd
    rw [pushFlatFrom_of_lt g ks (by omega), ih _ _ (by omega)]
    simp only [ArrayType.size_push]
    omega

@[simp] theorem size_pushFlatFrom (g : Fin n → K) (ks : Ks) (i : Nat) :
    ArrayType.size (pushFlatFrom g ks i) = ArrayType.size ks + (n - i) :=
  size_pushFlatFrom_aux g _ ks i rfl

/-- The old entries are unchanged. -/
theorem get_pushFlatFrom_lt (g : Fin n → K) :
    ∀ (d : Nat) (ks : Ks) (i : Nat), n - i = d → ∀ (p : Nat) (hp : p < ArrayType.size ks),
      ArrayType.get (pushFlatFrom g ks i) p (by simp; omega) = ArrayType.get ks p hp := by
  intro d
  induction d with
  | zero =>
    intro ks i hd p hp
    simp only [pushFlatFrom_of_le g ks (show n ≤ i by omega)]
  | succ d ih =>
    intro ks i hd p hp
    simp only [pushFlatFrom_of_lt g ks (show i < n by omega)]
    rw [ih _ (i + 1) (by omega) p (by simp; omega)]
    exact ArrayType.get_push_lt _ _ hp _

/-- The entry `size ks + k` is `g (i + k)`. -/
theorem get_pushFlatFrom_ge (g : Fin n → K) :
    ∀ (d : Nat) (ks : Ks) (i : Nat) (hd : n - i = d) (k : Nat) (hk : k < d),
      ArrayType.get (pushFlatFrom g ks i) (ArrayType.size ks + k) (by simp; omega) =
        g ⟨i + k, by omega⟩ := by
  intro d
  induction d with
  | zero => intro ks i hd k hk; omega
  | succ d ih =>
    intro ks i hd k hk
    simp only [pushFlatFrom_of_lt g ks (show i < n by omega)]
    cases k with
    | zero =>
      have := get_pushFlatFrom_lt g d (ArrayType.push ks (g ⟨i, by omega⟩)) (i + 1) (by omega)
        (ArrayType.size ks) (by rw [ArrayType.size_push]; omega)
      rw [ArrayType.get_congr _ (Nat.add_zero (ArrayType.size ks)) _ (by simp; omega), this]
      simp
    | succ k =>
      have := ih (ArrayType.push ks (g ⟨i, by omega⟩)) (i + 1) (by omega) k (by omega)
      rw [ArrayType.get_congr _ (show ArrayType.size ks + (k + 1) =
        ArrayType.size (ArrayType.push ks (g ⟨i, by omega⟩)) + k by simp; omega) _
        (by simp; omega)]
      rw [this]
      congr 2
      omega

end Writers

end HasFlatRepr

/-- The `HasFlatRepr` instance of a type `X` with a flat view `getFlat`/`ofFlat` into `n`
components of `K`, stored in `Ks`, with a given `get` that equals `HasFlatRepr.readFlat ofFlat`
(`get_eq`) and a given `set` that equals `HasFlatRepr.writeFlat` (`set_eq`), both of which may have
another run-time body. The storage laws are proved from the two flat laws, `get_eq` and `set_eq`. -/
@[reducible, inline]
def HasFlatRepr.ofFlatFnWithGetSet {X : Type} {K : Type w} (Ks : Type) [ArrayType Ks K] {n : Nat}
    (getFlat : X → Fin n → K) (ofFlat : (Fin n → K) → X)
    (getFlat_ofFlat : ∀ f i, getFlat (ofFlat f) i = f i)
    (ofFlat_getFlat : ∀ x, ofFlat (getFlat x) = x)
    (get : (ks : Ks) → (off : Nat) → off + n ≤ ArrayType.size ks → X)
    (get_eq : ∀ ks off h, get ks off h = HasFlatRepr.readFlat ofFlat ks off h)
    (set : (ks : Ks) → (off : Nat) → X → off + n ≤ ArrayType.size ks → Ks)
    (set_eq : ∀ ks off x h, set ks off x h = HasFlatRepr.writeFlat (getFlat x) ks off n) :
    HasFlatRepr X Ks n where
  toVector x := Vector.ofFn (getFlat x)
  fromVector v := ofFlat (v[·])
  left_inv := by intro x; simpa using ofFlat_getFlat x
  right_inv := by
    intro v
    ext i hi
    simp [getFlat_ofFlat]
  getComp x i h := getFlat x ⟨i, h⟩
  getComp_spec := by intros; simp
  setComp x i xi _ := ofFlat fun k => if k.val = i then xi else getFlat x k
  setComp_spec := by
    intro x i xi h
    congr 1
    funext k
    by_cases hk : i = k.val
    · simp [hk]
    · simp [hk, Ne.symm hk]
  get := get
  getComp_get_eq_array_get := by
    intro ks off i hoff hi
    simp [get_eq, HasFlatRepr.readFlat, getFlat_ofFlat]
  set := set
  size_set := by intros; simp [set_eq]
  array_get_set_eq := by
    intro ks off i x hoff hi
    simp only [set_eq]
    obtain ⟨k, rfl⟩ : ∃ k, i = off + k := ⟨i - off, by omega⟩
    rw [HasFlatRepr.get_writeFlat_of_mem (getFlat x) ks off n k (by omega) (by omega) hoff
      (by omega)]
    simp
  array_get_set_ne := by
    intro ks off i x hoff hi hi'
    simp only [set_eq]
    exact HasFlatRepr.get_writeFlat_of_not_mem (getFlat x) ks off n i hi' hi
  push ks x := HasFlatRepr.pushFlatFrom (getFlat x) ks 0
  size_push := by intros; simp
  array_get_push_lt := by
    intro ks x i hi
    exact HasFlatRepr.get_pushFlatFrom_lt (getFlat x) n ks 0 (by omega) i hi
  array_get_push_eq := by
    intro ks x i hi
    simpa using HasFlatRepr.get_pushFlatFrom_ge (getFlat x) n ks 0 (by omega) i hi
  replicate m x := ArrayType.ofFnBlocks m n (fun _ => x) getFlat
  size_replicate := by intros; simp
  array_get_replicate := by
    intro m x i j hi hj
    exact ArrayType.get_ofFnBlocks m n (fun _ => x) getFlat ⟨i, hi⟩ ⟨j, hj⟩ _
  ofFn m f := ArrayType.ofFnBlocks m n f getFlat
  size_ofFn := by intros; simp
  array_get_ofFn := by
    intro m f i j hi hj
    exact ArrayType.get_ofFnBlocks m n f getFlat ⟨i, hi⟩ ⟨j, hj⟩ _

/-- The `HasFlatRepr` instance of a type `X` with a flat view `getFlat`/`ofFlat` into `n`
components of `K`, stored in `Ks`, with a given `set` that equals `HasFlatRepr.writeFlat`
(`set_eq`) but may have another run-time body; `get` is `HasFlatRepr.readFlat ofFlat`. -/
@[reducible, inline]
def HasFlatRepr.ofFlatFnWithSet {X : Type} {K : Type w} (Ks : Type) [ArrayType Ks K] {n : Nat}
    (getFlat : X → Fin n → K) (ofFlat : (Fin n → K) → X)
    (getFlat_ofFlat : ∀ f i, getFlat (ofFlat f) i = f i)
    (ofFlat_getFlat : ∀ x, ofFlat (getFlat x) = x)
    (set : (ks : Ks) → (off : Nat) → X → off + n ≤ ArrayType.size ks → Ks)
    (set_eq : ∀ ks off x h, set ks off x h = HasFlatRepr.writeFlat (getFlat x) ks off n) :
    HasFlatRepr X Ks n :=
  HasFlatRepr.ofFlatFnWithGetSet Ks getFlat ofFlat getFlat_ofFlat ofFlat_getFlat
    (fun ks off h => HasFlatRepr.readFlat ofFlat ks off h) (fun _ _ _ => rfl) set set_eq

/-- The `HasFlatRepr` instance of a type `X` with a flat view `getFlat`/`ofFlat` into `n`
components of `K`, stored in `Ks`. The storage laws are proved from the two flat laws; `set` is
`HasFlatRepr.writeFlat`. -/
@[reducible, inline]
def HasFlatRepr.ofFlatFn {X : Type} {K : Type w} (Ks : Type) [ArrayType Ks K] {n : Nat}
    (getFlat : X → Fin n → K) (ofFlat : (Fin n → K) → X)
    (getFlat_ofFlat : ∀ f i, getFlat (ofFlat f) i = f i)
    (ofFlat_getFlat : ∀ x, ofFlat (getFlat x) = x) : HasFlatRepr X Ks n :=
  HasFlatRepr.ofFlatFnWithSet Ks getFlat ofFlat getFlat_ofFlat ofFlat_getFlat
    (fun ks off x _ => HasFlatRepr.writeFlat (getFlat x) ks off n) (fun _ _ _ _ => rfl)

end NumLean
