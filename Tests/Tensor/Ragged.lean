module

public import NumLean.Scalar.Real
public import NumLean.Scalar.Internal.Real.HasFlatRepr
public import NumLean.Scalar.Internal.Real.RealModel
public import NumLean.Tensor.IndirectLemmas

@[expose] public section

open NumLean NumLean.Tensor

namespace Tests.Ragged

def values : Tensor Real (Fin 5) := Tensor.ofFn fun i => i.1

def offsets : Buffer UInt64 :=
  Buffer.ofArray #[0, 2, 2, 5]

theorem offsets_valid : Tensor.OffsetsValid 5 offsets := by
  refine ⟨by simp [offsets], by simp [offsets], ?_, ?_⟩
  · rintro ⟨i, hi⟩
    have : i < 3 := by simpa [offsets] using hi
    interval_cases i <;> simp [offsets]
  · rintro ⟨i, hi⟩
    have : i < 4 := by simpa [offsets] using hi
    interval_cases i <;> simp [offsets]

example : Tensor.offsetsValid? 5 offsets = true := by
  exact (Tensor.Lemmas.offsetsValid?_eq_true 5 offsets).mpr offsets_valid

def ragged? : Option (Tensor.Ragged Real 5) := Tensor.Ragged.mk? values offsets

example : ragged? = some { values, offsets, valid := offsets_valid } := by
  exact Tensor.Lemmas.Ragged.mk?_eq_some values offsets offsets_valid

abbrev ragged : Tensor.Ragged Real 5 :=
  { values, offsets, valid := offsets_valid }

example : ragged.segmentCount = 3 := by
  simp [Tensor.Ragged.segmentCount, offsets]

def i0 : Fin ragged.segmentCount := ⟨0, by simp [Tensor.Ragged.segmentCount, offsets]⟩
def i1 : Fin ragged.segmentCount := ⟨1, by simp [Tensor.Ragged.segmentCount, offsets]⟩
def i2 : Fin ragged.segmentCount := ⟨2, by simp [Tensor.Ragged.segmentCount, offsets]⟩

example : ragged.start i0 = 0 ∧ ragged.finish i0 = 2 := by
  constructor <;> simp [ragged, i0, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets]

example : ragged.start i1 = 2 ∧ ragged.finish i1 = 2 := by
  constructor <;> simp [ragged, i1, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets]

example : ragged.start i2 = 2 ∧ ragged.finish i2 = 5 := by
  constructor <;> simp [ragged, i2, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets]

example : (ragged.segment i1).data = values := by
  exact (Tensor.Lemmas.Ragged.segment_data ragged) i1

example : ragged.start i2 + ragged.segmentLength i2 ≤ 5 := by
  exact (Tensor.Lemmas.Ragged.start_add_segmentLength_le ragged) i2

def j1 : Fin (ragged.segmentLength i2) := ⟨1, by
  simp [ragged, i2, Tensor.Ragged.segmentLength, Tensor.Ragged.start, Tensor.Ragged.finish,
    offsets]⟩

theorem segment_index_j1 : ragged.segmentIndex i2 j1 = (3 : Fin 5) := by
  apply Fin.ext
  simp [ragged, offsets, i2, j1, Tensor.Ragged.start,
    Tensor.Ragged.segmentIndex]

example : (ragged.segment i2).layout h(j1.1) = h(3) := by
  simpa [segment_index_j1] using (Tensor.Lemmas.Ragged.segment_layout_apply ragged) i2 j1

example : (ragged.segment i2).data[ragged.segmentIndex i2 j1] =
    values[(3 : Fin 5)] := by
  rw [(Tensor.Lemmas.Ragged.segment_data ragged), segment_index_j1]

def invalidOffsets : Buffer UInt64 := Buffer.ofArray #[0, 4, 3]

theorem invalid_offsets : ¬ Tensor.OffsetsValid 5 invalidOffsets := by
  intro h
  have hmono := h.getNat!_le_getNat!
    (⟨1, by simp [invalidOffsets]⟩ : Fin (invalidOffsets.size - 1))
  simp [invalidOffsets] at hmono

example : Tensor.Ragged.mk? values invalidOffsets = none := by
  exact Tensor.Lemmas.Ragged.mk?_eq_none values invalidOffsets invalid_offsets

example : Tensor.offsetsValid? 5 invalidOffsets = false := by
  simp only [Bool.eq_false_iff]
  intro h
  exact invalid_offsets (Tensor.Lemmas.offsetsValid?_eq_true 5 invalidOffsets |>.mp h)

def emptyOffsets : Buffer UInt64 := Buffer.ofArray #[0]

theorem empty_offsets_valid : Tensor.OffsetsValid 0 emptyOffsets := by
  refine ⟨by simp [emptyOffsets], by simp [emptyOffsets], ?_, ?_⟩
  · rintro ⟨i, hi⟩
    simp [emptyOffsets] at hi
  · rintro ⟨i, hi⟩
    have : i = 0 := by simpa [emptyOffsets] using hi
    subst this
    simp [emptyOffsets]

abbrev emptyRagged : Tensor.Ragged Real 0 :=
  { values := Tensor.replicate 0, offsets := emptyOffsets, valid := empty_offsets_valid }

example : emptyRagged.segmentCount = 0 := by
  simp [Tensor.Ragged.segmentCount, emptyOffsets]

end Tests.Ragged
