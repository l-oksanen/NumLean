module

public import NumLean.Tensor.Internal.Compressed.PositionsSpec

/-!
# `CompressedPattern.Internal.positions`: the dispatch of the expansion kernel

`positions p so si bound h` is the array of `outer k * so + indices[k] * si`, all below `bound`, over the
stored positions `k` of `p`. Its meaning is the cold formula `positionsFormula` (`IndexArray.ofFn` of the
values, with the segment `outer k` searched), and its code is the template of `Storage/Internal/IndexArray/WithStorage.lean` on two input
arrays:

* the output kind is chosen from `bound` outside the loops: `UInt32` entries if `bound ≤ 2 ^ 31`, `UInt64`
  if `bound ≤ 2 ^ 63`, `Nat` otherwise, as `IndexArray.ofFn` chooses; the arithmetic is on `USize` when
  `bound ≤ USize.size` (`positionsKernel`) and on `Nat` above (`positionsKernelNat`, `Nat` output). The test
  `bound ≤ 2 ^ 31` comes first and needs no comparison with `USize.size` (`USize.size ≥ 2 ^ 32`), so a caller
  with a literal bound below it compiles to one dispatch. A fixed output width above `USize.size` (only on a
  32-bit platform) runs the formula;
* the outer `withStorage` on the pointers applies one call, `positionsInner` (or `positionsInnerNat`), which
  takes the pointer store and its link; its `withStorage` on the indices applies one call, `positionsArray`
  (or `positionsArrayNat`), at each of the 9 pairs of storages;
* `positionsArray` runs the kernel and falls back to the formula where it gives `none` (a size that does not
  fit a `USize`, or pointers that are not those of a pattern, which the link excludes):
  `match kernel … with | some r => Quot.mk _ r | none => positionsFormula …`. On the stores of a pattern its
  `some` result is the formula (`positionsKernel_eq`, `positionsKernelNat_eq`), so each level is the formula
  (`positionsArray_eq`, `positionsInner_eq`, by `withStorage_eq`) and `positions_eq` holds.

The kernels are generic over the output entry type `μ`: the instance is a constant at every call, and the
specialiser gives each output kind and each pair of input storages its own copy of the loops.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

variable {nOuter nInner : Nat}

/-- The meaning of `positions`: the values `outer k * so + indices[k] * si`, all below `bound`, in the
storage that `bound` chooses. The cold branch of the size rule and the fallback of the kernels. -/
@[noinline] def positionsFormula (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) : IndexArray p.nnz :=
  IndexArray.ofFn bound (fun k => (p.outer k).1 * so + p.indices[k] * si) h

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The expansion with the `USize` arithmetic into `μ` entries on the stores of the pointers and the
indices, as an array; the formula where the kernel gives `none`. -/
@[specialize] def positionsArray (μ : Type) [IndexInteger μ] (p : CompressedPattern nOuter nInner)
    (so si bound : Nat) (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz) :
    IndexArray p.nnz :=
  match positionsKernel μ sp hp sx hx so.toUSize si.toUSize with
  | some r => Quot.mk _ r
  | none => positionsFormula p so si bound h

/-- On the stores of `p`, `positionsArray` is the formula, if `bound ≤ USize.size` and `μ` holds the
values below `bound` (`hμ`). -/
theorem positionsArray_eq (μ : Type) [IndexInteger μ] (p : CompressedPattern nOuter nInner)
    (so si bound : Nat) (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices) :
    positionsArray μ p so si bound h sp hp sx hx = positionsFormula p so si bound h := by
  unfold positionsArray
  split
  · rename_i r hr
    exact positionsKernel_eq μ p sp hp sx hx hlp hlx hb hμ h hr
  · rfl

/-- The expansion with the `Nat` arithmetic into `Nat` entries, as an array; the formula where the kernel
gives `none`. -/
@[specialize] def positionsArrayNat (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz) :
    IndexArray p.nnz :=
  match positionsKernelNat sp hp sx hx so si with
  | some r => Quot.mk _ r
  | none => positionsFormula p so si bound h

/-- On the stores of `p`, `positionsArrayNat` is the formula. -/
theorem positionsArrayNat_eq (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = p.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hlx : Quot.mk _ (wrap sx hx) = p.indices) :
    positionsArrayNat p so si bound h sp hp sx hx = positionsFormula p so si bound h := by
  unfold positionsArrayNat
  split
  · rename_i r hr
    exact positionsKernelNat_eq p sp hp sx hx hlp hlx h hr
  · rfl

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): the
size rule, then `positionsArray` at the entry type of the indices. The function passed to `withStorage`
is one call. -/
@[specialize] def positionsInner (μ : Type) [IndexInteger μ] (p : CompressedPattern nOuter nInner)
    (so si bound : Nat) (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = p.pointers) :
    IndexArray p.nnz :=
  withStorage p.indices (fun _ => positionsFormula p so si bound h)
    (fun sx hx _ _ => positionsArray μ p so si bound h sp hp sx hx)
    (fun sx hx _ hlx => positionsArray_eq μ p so si bound h hb hμ sp hp sx hx hlp hlx)

theorem positionsInner_eq (μ : Type) [IndexInteger μ] (p : CompressedPattern nOuter nInner)
    (so si bound : Nat) (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = p.pointers) :
    positionsInner μ p so si bound h hb hμ sp hp hlp = positionsFormula p so si bound h :=
  withStorage_eq _ _ _ _

/-- The dispatch on the storage of the indices for the `Nat` arithmetic, as `positionsInner`. -/
@[specialize] def positionsInnerNat (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = p.pointers) :
    IndexArray p.nnz :=
  withStorage p.indices (fun _ => positionsFormula p so si bound h)
    (fun sx hx _ _ => positionsArrayNat p so si bound h sp hp sx hx)
    (fun sx hx _ hlx => positionsArrayNat_eq p so si bound h sp hp sx hx hlp hlx)

theorem positionsInnerNat_eq (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound)
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = p.pointers) :
    positionsInnerNat p so si bound h sp hp hlp = positionsFormula p so si bound h :=
  withStorage_eq _ _ _ _

/-- The positions `outer k * so + indices[k] * si`, all below `bound`: the output kind chosen from `bound`
(module docstring), then the size rule and one match on the storage of the pointers, whose branch runs the
dispatch on the indices. `CompressedPattern.Internal.positionsCompiled` (`Sparse/Internal/Compressed/Linear.lean`) is this definition compiled once. -/
@[inline] def positions (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) : IndexArray p.nnz :=
  if h1 : bound ≤ 2 ^ 31 then
    withStorage p.pointers (fun _ => positionsFormula p so si bound h)
      (fun sp hp _ hlp => positionsInner UInt32 p so si bound h
        (by have := USize.le_size; omega) (toNat_ofNatUSize_uint32 h1) sp hp hlp)
      (fun sp hp _ hlp => positionsInner_eq UInt32 p so si bound h
        (by have := USize.le_size; omega) (toNat_ofNatUSize_uint32 h1) sp hp hlp)
  else if bound ≤ 2 ^ 63 then
    if h3 : bound ≤ USize.size then
      withStorage p.pointers (fun _ => positionsFormula p so si bound h)
        (fun sp hp _ hlp => positionsInner UInt64 p so si bound h h3
          (toNat_ofNatUSize_uint64_of_le h3) sp hp hlp)
        (fun sp hp _ hlp => positionsInner_eq UInt64 p so si bound h h3
          (toNat_ofNatUSize_uint64_of_le h3) sp hp hlp)
    else
      positionsFormula p so si bound h
  else if h3 : bound ≤ USize.size then
    withStorage p.pointers (fun _ => positionsFormula p so si bound h)
      (fun sp hp _ hlp => positionsInner Nat p so si bound h h3
        (fun v _ => toNat_ofNatUSize_nat v _) sp hp hlp)
      (fun sp hp _ hlp => positionsInner_eq Nat p so si bound h h3
        (fun v _ => toNat_ofNatUSize_nat v _) sp hp hlp)
  else
    withStorage p.pointers (fun _ => positionsFormula p so si bound h)
      (fun sp hp _ hlp => positionsInnerNat p so si bound h sp hp hlp)
      (fun sp hp _ hlp => positionsInnerNat_eq p so si bound h sp hp hlp)

/-- `positions` is its formula. -/
theorem positions_eq (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) :
    positions p so si bound h = positionsFormula p so si bound h := by
  unfold positions
  split_ifs <;> first
    | rfl
    | exact withStorage_eq _ _ _ fun _ _ _ _ => positionsInner_eq ..
    | exact withStorage_eq _ _ _ fun _ _ _ _ => positionsInnerNat_eq ..

/-- Entry `k` of `positions` is `outer k * so + indices[k] * si`. -/
theorem getElem_positions (p : CompressedPattern nOuter nInner) (so si bound : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < bound) (k : Fin p.nnz) :
    (positions p so si bound h)[k] = (p.outer k).1 * so + p.indices[k] * si := by
  rw [positions_eq]
  exact IndexArray.Lemmas.getElem_ofFn _ _ _ k

end CompressedPattern.Internal

end NumLean
