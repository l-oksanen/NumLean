/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Kernel.Host.Model
public import NumLean.Tensor.IndirectLemmas

@[expose] public section

open NumLean NumLean.Tensor

namespace Tests.Ragged

def values : Tensor Real (Fin 5) := Tensor.ofFn fun i => i.1

/-- Three segments of five values: `[0, 2) [2, 2) [2, 5)`. -/
def offsets : IndexArray (3 + 1) := IndexArray.ofArray #[0, 2, 2, 5]

/-- The entries of the table, read at a `Nat` index and at a `Fin` index (`IndexArray.Lemmas.getElem_ofArray`). -/
@[simp] theorem offsets_get (i : Nat) (hi : i < 4) : offsets[i] = #[0, 2, 2, 5][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 2, 2, 5] ⟨i, hi⟩

@[simp] theorem offsets_get_fin (i : Fin 4) : offsets[i] = #[0, 2, 2, 5][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[0, 2, 2, 5] i

theorem offsets_valid : offsets.OffsetsValid 5 where
  size_pos := by omega
  getElem_zero := by simp
  getElem_le_getElem_succ i hi := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  getElem_le i := by
    fin_cases i <;> simp

theorem offsets_last : offsets[3] = 5 := by simp

def ragged? : Option (Tensor.Ragged Real 3 5) := Tensor.Ragged.mk? values offsets

example : ragged? = some { values, offsets := ⟨offsets, offsets_valid, offsets_last⟩ } :=
  Tensor.Lemmas.Ragged.mk?_eq_some values offsets offsets_valid offsets_last

abbrev ragged : Tensor.Ragged Real 3 5 :=
  { values, offsets := ⟨offsets, offsets_valid, offsets_last⟩ }

example : ragged.start 0 = 0 ∧ ragged.finish 0 = 2 := by
  constructor <;> simp [Tensor.Ragged.start, Tensor.Ragged.finish]

example : ragged.start 1 = 2 ∧ ragged.finish 1 = 2 := by
  constructor <;> simp [Tensor.Ragged.start, Tensor.Ragged.finish]

example : ragged.start 2 = 2 ∧ ragged.finish 2 = 5 := by
  constructor <;> simp [Tensor.Ragged.start, Tensor.Ragged.finish]

example : (ragged.segment 1).data = values := by
  exact (Tensor.Lemmas.Ragged.segment_data ragged) 1

example : ragged.start 2 + ragged.segmentLength 2 ≤ 5 := by
  exact Tensor.Lemmas.Offsets.start_add_segmentLength_le ragged.offsets 2

def j1 : Fin (ragged.segmentLength 2) := ⟨1, by
  simp [Tensor.Ragged.segmentLength, Tensor.Offsets.segmentLength]⟩

theorem segment_index_j1 : ragged.offsets.segmentIndex 2 j1 = (3 : Fin 5) := by
  apply Fin.ext
  simp [ragged, j1, Tensor.Offsets.segmentIndex]

example : (ragged.segment 2).layout h(j1.1) = h(3) := by
  have h := (Tensor.Lemmas.Ragged.segment_layout_apply ragged) 2 j1
  rw [segment_index_j1] at h
  exact h

example : (ragged.segment 2).data[ragged.offsets.segmentIndex 2 j1] =
    values[(3 : Fin 5)] := by
  rw [(Tensor.Lemmas.Ragged.segment_data ragged), segment_index_j1]

/-- A decreasing table is rejected. -/
def invalidOffsets : IndexArray (2 + 1) := IndexArray.ofArray #[0, 4, 3]

@[simp] theorem invalidOffsets_get (i : Nat) (hi : i < 3) :
    invalidOffsets[i] = #[0, 4, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 4, 3] ⟨i, hi⟩

theorem invalid_offsets : ¬ (invalidOffsets.OffsetsValid 5 ∧ invalidOffsets[2] = 5) := by
  rintro ⟨h, -⟩
  have hmono := h.getElem_le_getElem_succ 1 (by omega)
  simp at hmono

example : Tensor.Ragged.mk? (nSegments := 2) values invalidOffsets = none :=
  Tensor.Lemmas.Ragged.mk?_eq_none values invalidOffsets invalid_offsets

/-- A valid table whose last entry is not `nValues` is rejected. -/
def shortOffsets : IndexArray (1 + 1) := IndexArray.ofArray #[0, 3]

@[simp] theorem shortOffsets_get (i : Nat) (hi : i < 2) :
    shortOffsets[i] = #[0, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 3] ⟨i, hi⟩

example : Tensor.Ragged.mk? (nSegments := 1) values shortOffsets = none := by
  apply Tensor.Lemmas.Ragged.mk?_eq_none
  rintro ⟨-, h⟩
  simp at h

/-- No segments: the offsets are `[0]` and there are no values. -/
def emptyOffsets : IndexArray (0 + 1) := IndexArray.ofArray #[0]

@[simp] theorem emptyOffsets_get (i : Nat) (hi : i < 1) : emptyOffsets[i] = #[0][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0] ⟨i, hi⟩

@[simp] theorem emptyOffsets_get_fin (i : Fin 1) : emptyOffsets[i] = #[0][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[0] i

theorem empty_offsets_valid : emptyOffsets.OffsetsValid 0 where
  size_pos := by omega
  getElem_zero := by simp
  getElem_le_getElem_succ i hi := by omega
  getElem_le i := by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    simp

abbrev emptyRagged : Tensor.Ragged Real 0 0 :=
  { values := Tensor.replicate 0, offsets := ⟨emptyOffsets, empty_offsets_valid, by simp⟩ }

end Tests.Ragged
