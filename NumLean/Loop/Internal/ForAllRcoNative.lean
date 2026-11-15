module

public import NumLean.Loop.ForAll
public import NumLean.Loop.Range
public import NumLean.Loop.RangeLemmas
public import NumLean.Loop.Internal.RcoNative

/-!
# `ForAllIn'` over native-step ranges

The `ForAllIn'` and `LawfulForAllIn'` instances of `Std.Rco α` for `RcoNativeStep α`
(`instForAllIn'RcoNative`: the base loop `foldRcoNativeLoop`, the same loop as `for_all` over
`Fold`, so both elaborators compile one loop to the same code), and the arity loops for `MProd`
states: `rco_native_mprod_loop n` (`2 ≤ n ≤ 6`) declares `forAllInRcoNativeMProd{n}Loop` with
the `n` state components as separate unboxed arguments, its theorem
`forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop` and the instances
`instForAllIn'RcoNativeMProd{n}`, `instLawfulForAllIn'RcoNativeMProd{n}` with `default_instance`
priority `(n - 1) * 100`. The loops take the upper bound as a parameter (`upper`, with
`hupper : xs.upper = upper`), so `xs` occurs only in types and in the termination measure and is
erased. `foldRcoNativeLoop_eq_foldl` and the loop theorems give the `LawfulForAllIn'` instances. It
serves `ForAllIn'` in `NumLean/Loop/ForAll.lean`.
-/

@[expose] public section

namespace NumLean

open Lean in
set_option hygiene false in
/-- `rco_native_mprod_loop n` (`2 ≤ n ≤ 6`) declares the `for_all_fast` loop over `Std.Rco α` for an
`MProd` state of arity `n`, `MProd β₁ (MProd β₂ (… βₙ))`:

* `forAllInRcoNativeMProd{n}Loop`, `foldRcoNativeLoop` with the `n` state components as separate
  arguments, so that the compiled loop carries them unboxed instead of one `MProd` object;
* `forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop`: the loop is `foldRcoNativeLoop` started at
  `MProd.mk b₁ (… bₙ)`;
* `instForAllIn'RcoNativeMProd{n}`, running the loop, with `default_instance` priority
  `(n - 1) * 100`, so that the elaborator picks the largest arity that matches the state;
* `instLawfulForAllIn'RcoNativeMProd{n}`, from the theorem and `foldRcoNativeLoop_eq_foldl`. -/
macro "rco_native_mprod_loop " k:num : command => do
  let n := k.getNat
  unless 2 ≤ n ∧ n ≤ 6 do
    Macro.throwErrorAt k "rco_native_mprod_loop: the arity must be between 2 and 6"
  let names := #["b", "g", "d", "e", "z", "n"].extract 0 n
  let vs : Array Ident := names.map (mkIdent <| Name.mkSimple ·)
  let vs' : Array Ident := names.map (mkIdent <| Name.mkSimple <| · ++ "'")
  let tys : Array Ident := (#["β", "γ", "δ", "ε", "ζ", "η"].extract 0 n).map (mkIdent <| Name.mkSimple ·)
  -- `x₁ ∘ (x₂ ∘ (… ∘ xₙ))`, nested to the right
  let nest (xs : Array Ident) (node : Term → Term → MacroM Term) : MacroM Term := do
    let mut acc : Term := xs.back!
    for x in xs.pop.reverse do
      acc ← node x acc
    return acc
  -- `base.fst`, `base.snd.fst`, …, `base.snd.….snd`: the components of a nested `MProd`
  let projs (base : Name) : Array Term := (Array.range n).map fun j =>
    let snds := (List.replicate j "snd").foldl Name.mkStr base
    mkIdent (if j + 1 = n then snds else snds.mkStr "fst")
  let stateTy ← nest tys fun a r => `(MProd $a $r)
  let stateMk ← nest vs fun a r => `(MProd.mk $a $r)
  let pat ← nest vs' fun a r => `(⟨$a, $r⟩)
  let binders ← (vs.zip tys).mapM fun (v, t) => `(bracketedBinder| ($v : $t))
  let vsT : Array Term := vs.map (⟨·.raw⟩)
  let vsT' : Array Term := vs'.map (⟨·.raw⟩)
  let loop := mkIdent <| Name.mkSimple s!"forAllInRcoNativeMProd{n}Loop"
  let thm := mkIdent <| Name.mkSimple s!"forAllInRcoNativeMProd{n}Loop_eq_foldRcoNativeLoop"
  let inst := mkIdent <| Name.mkSimple s!"instForAllIn'RcoNativeMProd{n}"
  let lawfulInst := mkIdent <| Name.mkSimple s!"instLawfulForAllIn'RcoNativeMProd{n}"
  let prio := Syntax.mkNumLit (toString ((n - 1) * 100))
  `(@[always_inline, inline, specialize] def $loop {α : Type u}
        {$tys* : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
        (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
        (hlo : xs.lower ≤ i) $binders*
        (f : (a : α) → a ∈ xs → $stateTy → $stateTy) : $stateTy :=
      if hhi : i < upper then
        let hmem : i ∈ xs := by exact ⟨hlo, hupper ▸ hhi⟩
        let $pat:term := f i hmem $stateMk
        $loop xs upper hupper (RcoNativeStep.next i)
          (RcoNativeStep.lower_le_next hlo (hupper ▸ hhi)) $vsT'* f
      else
        $stateMk
    termination_by RcoNativeStep.measure xs i
    decreasing_by exact RcoNativeStep.measure_next_lt (by rwa [hupper])

    theorem $thm {α : Type u} {$tys* : Type v}
        [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
        (xs : Std.Rco α) (upper : α) (hupper : xs.upper = upper) (i : α)
        (hlo : xs.lower ≤ i) $binders*
        (f : (a : α) → a ∈ xs → $stateTy → $stateTy) :
        $loop xs upper hupper i hlo $vsT* f = foldRcoNativeLoop xs upper hupper i hlo $stateMk f := by
      subst hupper
      unfold $loop:ident foldRcoNativeLoop
      split
      · rename_i hhi
        let next := f i (by exact ⟨hlo, hhi⟩) $stateMk
        exact $thm xs xs.upper rfl (RcoNativeStep.next i)
          (RcoNativeStep.lower_le_next hlo hhi) $(projs `next)* f
      · rfl
    termination_by RcoNativeStep.measure xs i
    decreasing_by exact RcoNativeStep.measure_next_lt (by assumption)

    @[always_inline, inline, default_instance $prio] instance $inst:ident {α : Type u}
        {$tys* : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
        ForAllIn' (Std.Rco α) α $stateTy inferInstance where
      forAllIn' xs init f :=
        $loop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) $(projs `init)* f

    @[always_inline, inline, default_instance $prio] instance $lawfulInst:ident {α : Type u}
        {$tys* : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
        [LawfulRcoNativeStep α] :
        LawfulForAllIn' (Std.Rco α) α $stateTy inferInstance where
      entries := rcoNativeEntries
      mem_entries h := LawfulRcoNativeStep.mem_entries h
      forAllIn'_eq_foldl xs init f :=
        ($thm xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) $(projs `init)* f).trans
          (foldRcoNativeLoop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) _ f))

@[always_inline, inline, default_instance low] instance instForAllIn'RcoNative {α : Type u}
    {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α] :
    ForAllIn' (Std.Rco α) α β inferInstance where
  forAllIn' xs init f :=
    foldRcoNativeLoop xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

@[always_inline, inline, default_instance low] instance instLawfulForAllIn'RcoNative {α : Type u}
    {β : Type v} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] :
    LawfulForAllIn' (Std.Rco α) α β inferInstance where
  entries := rcoNativeEntries
  mem_entries h := LawfulRcoNativeStep.mem_entries h
  forAllIn'_eq_foldl xs init f :=
    foldRcoNativeLoop_eq_foldl xs xs.upper rfl xs.lower (RcoNativeStep.le_refl xs.lower) init f

rco_native_mprod_loop 2
rco_native_mprod_loop 3
rco_native_mprod_loop 4
rco_native_mprod_loop 5
rco_native_mprod_loop 6

end NumLean
