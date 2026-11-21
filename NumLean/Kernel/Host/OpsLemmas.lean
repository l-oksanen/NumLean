module

public import NumLean.Kernel.Host.FrontLemmas
public import NumLean.Kernel.Host.Ops

/-!
# Operations with compiled launches: they are the operations of `Ops/`

`Host.Ops.Lemmas.axpyR_eq`, `sumPartials_eq`, `sumPartialsR_eq`, `sumR_eq`, `dotPartials_eq`, `dotPartialsR_eq`,
`dotR_eq`, `gather_eq`, `scalAll_eq`, `gemmNewR_eq`, `gemmNewFast_eq`: an operation of `Host/Ops.lean`, for any
codes `L`, is the operation of `Ops/` it copies, through any instance of `KernelOps R`. So the theorems of
`Ops/*Lemmas.lean` (the entries in every model, the equality with NumLean's `TensorRingOps` over the reals) and
the rounding bounds of `Ring/` hold for the compiled operations.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- The compiled `axpyR` is `Ops.axpyR`. -/
theorem Lemmas.axpyR_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyR L a xs xmap ys ymap hymap = KernelLang.Ops.axpyR a xs xmap ys ymap hymap :=
  Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _

/-- The compiled `sumPartials` is `sumPartials`. -/
theorem Lemmas.sumPartials_eq (L : LibCodes R) (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) :
    sumPartials L G x zero = KernelLang.sumPartials G x zero :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The compiled `sumPartialsR` is `Ops.sumPartialsR`. -/
theorem Lemmas.sumPartialsR_eq (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (zero : R^[G]) : sumPartialsR L G xs xmap zero = KernelLang.Ops.sumPartialsR G xs xmap zero :=
  Family.Lemmas.run_eq_run _ _ _ _ _ _ _

/-- The compiled `sumR` is `Ops.sumR`. -/
theorem Lemmas.sumR_eq (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : sumR L G xs xmap zero zero1 = KernelLang.Ops.sumR G xs xmap zero zero1 := by
  unfold sumR KernelLang.Ops.sumR
  rw [Lemmas.sumPartials_eq, Lemmas.sumPartialsR_eq]

/-- The compiled `dotPartials` is `dotPartials`. -/
theorem Lemmas.dotPartials_eq (L : LibCodes R) (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) :
    dotPartials L G x y zero = KernelLang.dotPartials G x y zero :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The compiled `dotPartialsR` is `Ops.dotPartialsR`. -/
theorem Lemmas.dotPartialsR_eq (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (zero : R^[G]) :
    dotPartialsR L G xs xmap ys ymap zero = KernelLang.Ops.dotPartialsR G xs xmap ys ymap zero :=
  Family.Lemmas.run_eq_run _ _ _ _ _ _ _

/-- The compiled `dotR` is `Ops.dotR`. -/
theorem Lemmas.dotR_eq (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) :
    dotR L G xs xmap ys ymap zero zero1 = KernelLang.Ops.dotR G xs xmap ys ymap zero zero1 := by
  unfold dotR KernelLang.Ops.dotR
  rw [Lemmas.sumPartials_eq, Lemmas.dotPartialsR_eq]

/-- The compiled `gather` is `Layout.gather`. -/
theorem Lemmas.gather_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    gather L xs xmap = Layout.gather xs xmap :=
  Family.Lemmas.runE_eq _ _ _ _ _

/-- The compiled `scalAll` is `Ops.scalAll`. -/
theorem Lemmas.scalAll_eq (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : scalAll L a y = KernelLang.Ops.scalAll a y :=
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The compiled `gemmNewR` is `Ops.gemmNewR`. -/
theorem Lemmas.gemmNewR_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewR L alpha A amap B bmap = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  unfold gemmNewR KernelLang.Ops.gemmNewR
  rw [Lemmas.gather_eq, Lemmas.gather_eq]
  exact ElemKernel.Lemmas.runHost_eq _ _ _ _ _

/-- The compiled `gemmNewFast` is `Ops.gemmNewFast`. -/
theorem Lemmas.gemmNewFast_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNewFast L alpha A amap B bmap zero = KernelLang.Ops.gemmNewFast alpha A amap B bmap zero := by
  unfold gemmNewFast KernelLang.Ops.gemmNewFast
  rw [Lemmas.scalAll_eq]
  simp only [Lemmas.gather_eq]
  exact congrArg _ (Code.Lemmas.run_eq_run _ _ _ _ _ _)

end NumLean.KernelLang.Host.Ops
