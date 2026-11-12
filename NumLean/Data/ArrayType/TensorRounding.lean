module

public import NumLean.Data.ArrayType.TensorAlgebra
public import NumLean.Data.Vector.TensorAlgebra.Foldl
public import NumLean.Interfaces.Rounding.TensorRingOps
public import NumLean.Mathlib.Rounding.Kernels
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# Rounding bounds of the generic `ArrayType` kernels

`ArrayType.lawfulRoundingTensorRingOps` proves `LawfulRoundingTensorRingOps Ks R` for the generic
`TensorRingOps` instance `instTensorRingOpsOfArrayType`, at every storage `Ks` of a real scalar `R`
with `LawfulRoundingROps R`. The `Float64`, `Float32` and `ℝ` instances are this proof.

The reductions `tensorSum` and `tensorDot` are left folds from `0` over the entries of `0...shape`
(`ArrayType.tensorSum_eq_foldl`, `ArrayType.tensorDot_eq_foldl`), bounded by the loop toolkit
`NumLean/Mathlib/Rounding/Loop.lean`; `tensorDot` uses `star x = x` (`LawfulRoundingROps.star_eq`). The loop sums
over entries become the `FinHTuple` sums of the laws by `FinHTuple.sum_map_entries_ofEntry`. The
elementwise kernels are one expression at each output position (`ArrayType.atLayout_tensor*`),
bounded by the single-step bounds of `NumLean/Mathlib/Rounding/Kernels.lean`; `gemv` and `gemm` are
an affine loop (`Rounding.affine_foldl_mul_error_le`), or the scaled loop
`Rounding.scaled_foldl_mul_error_le` for `beta = none`. The conjugation flags are rewritten away with
`star x = x` (`tensorGemv_conj_eq`, `tensorGemm_conj_eq`: the flags change nothing at a real scalar).
-/

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra IndexType

variable {Ks R : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [ROps R] [ToReal R]
  [LawfulRoundingROps R]

/-- The rounding laws of the generic `ArrayType` kernels over a real scalar. -/
theorem lawfulRoundingTensorRingOps : LawfulRoundingTensorRingOps Ks R where
  tensorSum_error_le {r _ shape} xs xmap := by
    intro N u γ s x hfin hn
    have e : s = _ := tensorSum_eq_foldl xs xmap
    rw [e] at hfin ⊢
    have key := Rounding.foldl_zero_add_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      hfin (by rwa [FinHTuple.length_entries_zeroRange])
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry shape x,
      FinHTuple.sum_map_entries_ofEntry shape (fun j => |x j|)] at key
  tensorDot_error_le {r _ _ shape} xs xmap ys ymap := by
    intro N u η γ s p hfin hn
    have e : s = _ := tensorDot_eq_foldl xs xmap ys ymap
    simp only [e, LawfulRoundingROps.star_eq] at hfin ⊢
    have key := Rounding.dotLoop_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape r)...shape)) (fun a => xs.atLayout xmap (FinHTuple.ofEntry a))
      (fun a => ys.atLayout ymap (FinHTuple.ofEntry a)) hfin
      (by rwa [FinHTuple.length_entries_zeroRange])
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry shape p,
      FinHTuple.sum_map_entries_ofEntry shape (fun j => |p j|)] at key
  tensorScal_error_le a xs xmap hxmap i := by
    intro u η out exact hfin
    have e : out = _ := atLayout_tensorScal a xs xmap hxmap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.mul_error_le hfin
  tensorMul_error_le xs xmap ys ymap hymap i := by
    intro u η out exact hfin
    have e : out = _ := atLayout_tensorMul xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.mul_error_le hfin
  tensorAxpy_error_le a xs xmap ys ymap hymap i := by
    intro u η γ out ax y hfin hu
    have e : out = _ := atLayout_tensorAxpy a xs xmap ys ymap hymap i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu
  tensorAxpySelf_error_le a data srcMap dstMap hdst h i := by
    intro u η γ out ax y hfin hu
    have e : out = _ := atLayout_tensorAxpySelf a data srcMap dstMap hdst h i
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_error_le hfin hu
  tensorGer_error_le alpha x xmap y ymap A amap hamap i j := by
    intro u η γ out αxy a hfin hu
    have e : out = _ := atLayout_tensorGer alpha x xmap y ymap A amap hamap i j
    rw [e] at hfin ⊢
    exact LawfulRoundingROps.isRoundingModel.add_mul_mul_error_le hfin hu
  tensorGemv_error_le {_ _ _ _ rc _ cols} conjA alpha beta A amap x xmap y ymap hymap i := by
    intro N u η γ out p β βy hfin hn
    have e : out = _ := atLayout_tensorGemv conjA alpha beta A amap x xmap y ymap hymap i
    rw [e] at hfin ⊢
    simp only [starIf, LawfulRoundingROps.star_eq, ite_self] at hfin ⊢
    have hn' : Rounding.GammaValid u ((NumLean.entries ((0 : Shape rc)...cols)).length + 2) := by
      rwa [FinHTuple.length_entries_zeroRange]
    cases beta with
    | none =>
      have key := Rounding.scaled_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
        (NumLean.entries ((0 : Shape rc)...cols))
        (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
        (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha hfin hn'
      dsimp only at key
      simp only [β, βy, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero]
      rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry cols p,
        FinHTuple.sum_map_entries_ofEntry cols (fun j => |p j|)] at key
    | some be =>
      have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
        (NumLean.entries ((0 : Shape rc)...cols))
        (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
        (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha be (y.atLayout ymap i)
        hfin hn'
      dsimp only at key
      simp only [β, βy, Option.map_some, Option.getD_some]
      rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry cols p,
        FinHTuple.sum_map_entries_ofEntry cols (fun j => |p j|)] at key
  tensorGemm_error_le {_ _ _ _ _ _ rk _ _ _ ks} conjA conjB alpha beta A amap B bmap C cmap hcmap
      b i j := by
    intro N u η γ out p β βc hfin hn
    have e : out = _ :=
      atLayout_tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap b i j
    rw [e] at hfin ⊢
    simp only [starIf, LawfulRoundingROps.star_eq, ite_self] at hfin ⊢
    have hn' : Rounding.GammaValid u ((NumLean.entries ((0 : Shape rk)...ks)).length + 2) := by
      rwa [FinHTuple.length_entries_zeroRange]
    cases beta with
    | none =>
      have key := Rounding.scaled_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
        (NumLean.entries ((0 : Shape rk)...ks))
        (fun a => A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a))))
        (fun a => B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j))) alpha hfin hn'
      dsimp only at key
      simp only [β, βc, Option.map_none, Option.getD_none, zero_mul, add_zero, abs_zero]
      rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry ks p,
        FinHTuple.sum_map_entries_ofEntry ks (fun j => |p j|)] at key
    | some be =>
      have key := Rounding.affine_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
        (NumLean.entries ((0 : Shape rk)...ks))
        (fun a => A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a))))
        (fun a => B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j))) alpha be
        (C.atLayout cmap (b.prod (i.prod j))) hfin hn'
      dsimp only at key
      simp only [β, βc, Option.map_some, Option.getD_some]
      rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry ks p,
        FinHTuple.sum_map_entries_ofEntry ks (fun j => |p j|)] at key
  tensorGemvNew_error_le {_ _ _ rc _ cols} conjA alpha A amap x xmap i := by
    intro N u η γ out p hfin hn
    have e : out = _ := get_tensorGemvNew_eq_foldl conjA alpha A amap x xmap i
    rw [e] at hfin ⊢
    simp only [starIf, LawfulRoundingROps.star_eq, ite_self] at hfin ⊢
    have hn' : Rounding.GammaValid u ((NumLean.entries ((0 : Shape rc)...cols)).length + 2) := by
      rwa [FinHTuple.length_entries_zeroRange]
    have key := Rounding.scaled_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rc)...cols))
      (fun a => A.atLayout amap (i.prod (FinHTuple.ofEntry a)))
      (fun a => x.atLayout xmap (FinHTuple.ofEntry a)) alpha hfin hn'
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry cols p,
      FinHTuple.sum_map_entries_ofEntry cols (fun j => |p j|)] at key
  tensorGemmNew_error_le {_ _ _ _ _ rk _ _ _ ks} conjA conjB alpha A amap B bmap b i j := by
    intro N u η γ out p hfin hn
    have e : out = _ := get_tensorGemmNew_eq_foldl conjA conjB alpha A amap B bmap b i j
    rw [e] at hfin ⊢
    simp only [starIf, LawfulRoundingROps.star_eq, ite_self] at hfin ⊢
    have hn' : Rounding.GammaValid u ((NumLean.entries ((0 : Shape rk)...ks)).length + 2) := by
      rwa [FinHTuple.length_entries_zeroRange]
    have key := Rounding.scaled_foldl_mul_error_le LawfulRoundingROps.isRoundingModel
      (NumLean.entries ((0 : Shape rk)...ks))
      (fun a => A.atLayout amap (b.prod (i.prod (FinHTuple.ofEntry a))))
      (fun a => B.atLayout bmap (b.prod ((FinHTuple.ofEntry a).prod j))) alpha hfin hn'
    dsimp only at key
    rwa [FinHTuple.length_entries_zeroRange, FinHTuple.sum_map_entries_ofEntry ks p,
      FinHTuple.sum_map_entries_ofEntry ks (fun j => |p j|)] at key

/-! ### The conjugation flags at real scalars -/

/-- At a real scalar `star` is the identity, so the conjugation flags of `tensorGemv` change
nothing. -/
theorem tensorGemv_conj_eq {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : R) (beta : Option R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor R (Fin yn)) (ymap : Layout rows h(yn)) (hymap : ymap.Injective) :
    tensorGemv (Ks := Ks) conjA alpha beta A amap x xmap y ymap hymap =
      tensorGemv (Ks := Ks) false alpha beta A amap x xmap y ymap hymap := by
  apply Tensor.toVector_injective
  simp only [toVector_tensorGemv]
  exact Vector.tensorGemv_conj_eq LawfulRoundingROps.star_eq conjA alpha beta A.toVector amap
    x.toVector xmap y.toVector ymap hymap

/-- At a real scalar `star` is the identity, so the conjugation flags of `tensorGemm` change
nothing. -/
theorem tensorGemm_conj_eq {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R) (beta : Option R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor R (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (hcmap : cmap.Injective) :
    tensorGemm (Ks := Ks) conjA conjB alpha beta A amap B bmap C cmap hcmap =
      tensorGemm (Ks := Ks) false false alpha beta A amap B bmap C cmap hcmap := by
  apply Tensor.toVector_injective
  simp only [toVector_tensorGemm]
  exact Vector.tensorGemm_conj_eq LawfulRoundingROps.star_eq conjA conjB alpha beta A.toVector
    amap B.toVector bmap C.toVector cmap hcmap

/-- At a real scalar `star` is the identity, so the conjugation flag of `tensorGemvNew` changes
nothing. -/
theorem tensorGemvNew_conj_eq {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor R (Fin xn)) (xmap : Layout cols h(xn)) :
    tensorGemvNew (Ks := Ks) conjA alpha A amap x xmap =
      tensorGemvNew (Ks := Ks) false alpha A amap x xmap := by
  apply Tensor.toVector_injective
  simp only [toVector_tensorGemvNew]
  exact Vector.tensorGemvNew_conj_eq LawfulRoundingROps.star_eq conjA alpha A.toVector amap
    x.toVector xmap

/-- At a real scalar `star` is the identity, so the conjugation flags of `tensorGemmNew` change
nothing. -/
theorem tensorGemmNew_conj_eq {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : R)
    (A : Tensor R (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor R (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    tensorGemmNew (Ks := Ks) conjA conjB alpha A amap B bmap =
      tensorGemmNew (Ks := Ks) false false alpha A amap B bmap := by
  apply Tensor.toVector_injective
  simp only [toVector_tensorGemmNew]
  exact Vector.tensorGemmNew_conj_eq LawfulRoundingROps.star_eq conjA conjB alpha A.toVector amap
    B.toVector bmap

end ArrayType

end NumLean
