module

public import NumLean.Kernel.Lib.ScatterNLemmas
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Scattering a row-major tensor into a destination given by a NumLean layout

`scatterOpt beta P C cmap hc`: the row-major tensor `P` over `shape` is put into `C` through the injective layout
`cmap : Layout shape h(cn)` of **any shape**: `C[cmap t] := P[t]` for `beta = none` (the destination is not read),
`C[cmap t] := β * C[cmap t] + P[t]` (fused, in place) for `beta = some β`. One launch on the normalised axes.
`scatterR` and `scatterAddR` are the two cases, `newVal` the value a destination gets.

The theorems are in `Ops/ScatterLemmas.lean`, proved in `Ops/Internal/Scatter.lean`: every entry of the result, in
every model (`Lemmas.getElem_scatterOpt`).

No theorem is kept here: the proof the launches take is `Layout.Lemmas.posN_ints0_inj` (`Lib/ScatterNLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `C[cmap t] := P[t]`: the destination is not read. -/
def scatterR {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    R^[cn] :=
  (scatterK (Layout.grid1 cmap).dims.length).runWith (scatterK.built _) rfl (Env.ints (Layout.ints0 cmap) _) (AnyBuf.ofTensor P, ())
    (Layout.grid1 cmap) C
    (Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))

/-- `C[cmap t] := β * C[cmap t] + P[t]`, fused, in place. -/
def scatterAddR {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  (scatterAddK (Layout.grid1 cmap).dims.length).runInPlaceWith (scatterAddK.built _) rfl (beta, Env.ints (Layout.ints0 cmap) _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.scatterAddN_independent _ beta _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterAddN_inPlace _ beta _ _ _ _ cn)

/-- **A row-major tensor into a destination layout**, overwriting (`none`) or added to `β` times the destination
(`some β`). -/
def scatterOpt {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none => scatterR P C cmap hc
  | some β => scatterAddR β P C cmap hc

/-- The value a destination gets. -/
def newVal (beta : Option R) (p c : R) : R :=
  match beta with
  | none => p
  | some β => ROps.fma β c p

end NumLean.KernelLang.Ops
