module

public import NumLean.Data.Scalars.Real
public import NumLean.Data.Tensor.Ragged

@[expose] public section

open NumLean NumLean.Tensor

namespace Tests.Ragged

def values : Tensor Real (Fin 5) := Tensor.ofFn fun i => i.1

def offsets : USizeArray :=
  USizeArray.mk #[0, 2, 2, 5]

theorem offsets_valid : Tensor.OffsetsValid 5 offsets := by
  unfold Tensor.OffsetsValid
  refine ⟨by change 0 < 4; decide, by rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [offsets, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [offsets, USizeArray.get!]

example : Tensor.offsetsValid? 5 offsets = true := by
  exact (Tensor.offsetsValid?_eq_true 5 offsets).mpr offsets_valid

def ragged? : Option (Tensor.Ragged Real 5) := Tensor.Ragged.mk? values offsets

example : ragged? = some { values, offsets, valid := offsets_valid } := by
  exact Tensor.Ragged.mk?_eq_some values offsets offsets_valid

abbrev ragged : Tensor.Ragged Real 5 :=
  { values, offsets, valid := offsets_valid }

example : ragged.segmentCount = 3 := by
  change offsets.size - 1 = 3
  rfl

def i0 : Fin ragged.segmentCount := ⟨0, by change 0 < 3; decide⟩
def i1 : Fin ragged.segmentCount := ⟨1, by change 1 < 3; decide⟩
def i2 : Fin ragged.segmentCount := ⟨2, by change 2 < 3; decide⟩

example : ragged.start i0 = 0 ∧ ragged.finish i0 = 2 := by
  constructor <;> simp [ragged, i0, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets, USizeArray.get!]

example : ragged.start i1 = 2 ∧ ragged.finish i1 = 2 := by
  constructor <;> simp [ragged, i1, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets, USizeArray.get!]

example : ragged.start i2 = 2 ∧ ragged.finish i2 = 5 := by
  constructor <;> simp [ragged, i2, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets, USizeArray.get!]

example : (ragged.segment i1).data = values := by
  exact ragged.segment_data i1

example : ragged.start i2 + (ragged.finish i2 - ragged.start i2) ≤ 5 := by
  exact ragged.start_add_length_le_values i2

def j1 : Fin (ragged.finish i2 - ragged.start i2) := ⟨1, by
  simp [ragged, i2, Tensor.Ragged.start, Tensor.Ragged.finish, offsets, USizeArray.get!]⟩

theorem segment_index_j1 : ragged.segmentIndex i2 j1 = (3 : Fin 5) := by
  apply Fin.ext
  simp [ragged, offsets, i2, j1, Tensor.Ragged.start,
    Tensor.Ragged.segmentIndex, USizeArray.get!]

example : (ragged.segment i2).layout h(j1.1) = h(3) := by
  simpa [segment_index_j1] using ragged.segment_layout_apply i2 j1

example : (ragged.segment i2).data[ragged.segmentIndex i2 j1] =
    values[(3 : Fin 5)] := by
  rw [ragged.segment_data, segment_index_j1]

def invalidOffsets : USizeArray := USizeArray.mk #[0, 4, 3]

theorem invalid_offsets : ¬ Tensor.OffsetsValid 5 invalidOffsets := by
  intro h
  have hmono := h.2.2.1 (⟨1, by change 1 < 2; decide⟩ : Fin (invalidOffsets.size - 1))
  simp [invalidOffsets, USizeArray.get!] at hmono

example : Tensor.Ragged.mk? values invalidOffsets = none := by
  exact Tensor.Ragged.mk?_eq_none values invalidOffsets invalid_offsets

example : Tensor.offsetsValid? 5 invalidOffsets = false := by
  simp only [Bool.eq_false_iff]
  intro h
  exact invalid_offsets (Tensor.offsetsValid?_eq_true 5 invalidOffsets |>.mp h)

def emptyOffsets : USizeArray := USizeArray.mk #[0]

theorem empty_offsets_valid : Tensor.OffsetsValid 0 emptyOffsets := by
  unfold Tensor.OffsetsValid
  refine ⟨by change 0 < 1; decide, by rfl, ?_, ?_⟩
  · change ∀ i : Fin 0, _
    exact fun i => Fin.elim0 i
  · change ∀ i : Fin 1, _
    intro i
    fin_cases i
    simp [emptyOffsets, USizeArray.get!]

abbrev emptyRagged : Tensor.Ragged Real 0 :=
  { values := Tensor.replicate 0, offsets := emptyOffsets, valid := empty_offsets_valid }

example : emptyRagged.segmentCount = 0 := by
  rfl

end Tests.Ragged
