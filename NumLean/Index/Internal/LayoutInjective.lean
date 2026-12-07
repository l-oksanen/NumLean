/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas

/-!
# Injectivity and bijectivity of bounded affine maps

The `injective_*` and `bijective_*` theorems of the constructors of `FinHTupleMap` (`grind ←`
lemmas). They prove statements about `FinHTupleMap.Injective` and `Bijective` of
`NumLean/Index/Layout.lean`.
-/

@[expose] public section

namespace NumLean

namespace FinHTupleMap

variable {p q : HTuple.Profile} {src : HTuple Nat p} {dst : HTuple Nat q}

@[grind ←]
theorem Lemmas.injective_strided1D {len n : Nat} (off inc : Nat)
    (hb : off + len * inc ≤ n ∧ inc ≠ 0) :
    (strided1D (len := len) (n := n) off inc hb).Injective := by
  intro ⟨.leaf i, hi⟩ ⟨.leaf j, hj⟩ h
  apply FinHTuple.Lemmas.ext
  have hval := congrArg FinHTuple.val h
  simp [evalFin, eval_strided1D] at hval ⊢
  have hinc : 0 < inc := Nat.pos_of_ne_zero hb.2
  omega

open NumLean.FinHTupleMap.Lemmas

@[grind ←]
theorem Lemmas.injective_contiguous1D {len n : Nat} (off : Nat) (h : off + len ≤ n) :
    (contiguous1D (len := len) (n := n) off h).Injective := by
  simpa [contiguous1D] using
    (injective_strided1D (len := len) (n := n) off 1 (by omega))

@[grind ←]
theorem Lemmas.injective_const_singleton {dst : HTuple Nat q} (x : HTuple Nat q)
    (hx : x <ₑ dst := by get_elem_tactic) :
    (const h(1) dst x hx).Injective := by
  intro ⟨.leaf i, hi⟩ ⟨.leaf j, hj⟩ _h
  apply FinHTuple.Lemmas.ext
  simp at hi hj ⊢
  omega

@[grind ←]
theorem Lemmas.injective_id (src : HTuple Nat p) : (id src).Injective := by
  intro i j h
  apply FinHTuple.Lemmas.ext
  simpa using congrArg FinHTuple.val h

@[grind ←]
theorem Lemmas.injective_comp {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (f : FinHTupleMap src mid)
    (hg : g.Injective) (hf : f.Injective) : (g.comp f).Injective := by
  intro i j h
  apply hf
  apply hg
  apply FinHTuple.Lemmas.ext
  simpa using congrArg FinHTuple.val h

@[grind ←]
theorem Lemmas.injective_unitBatch {f : FinHTupleMap src dst} (hf : f.Injective) :
    f.unitBatch.Injective := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ h
  cases i with | prod bi i' =>
  cases j with | prod bj j' =>
  cases bi; cases bj
  have : f.evalFin ⟨i', hi.2⟩ = f.evalFin ⟨j', hj.2⟩ := by
    apply FinHTuple.Lemmas.ext
    have := congrArg FinHTuple.val h
    simpa [evalFin] using this
  have := congrArg FinHTuple.val (hf this)
  simp only at this
  subst this
  rfl

@[grind ←]
theorem Lemmas.injective_of_fst {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src dst') (hf : f.Injective) :
    (f.prod g).Injective := by
  intro i j h
  apply hf
  apply FinHTuple.Lemmas.ext
  have hval := congrArg FinHTuple.val h
  simpa using congrArg HTuple.fst hval

@[grind ←]
theorem Lemmas.injective_of_snd {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src dst') (hf : g.Injective) :
    (f.prod g).Injective := by
  intro i j h
  apply hf
  apply FinHTuple.Lemmas.ext
  have hval := congrArg FinHTuple.val h
  simpa using congrArg HTuple.snd hval

@[grind ←]
theorem Lemmas.injective_rowMajorMap (shape : HTuple Nat p) : (rowMajorMap shape).Injective := by
  intro i j h
  apply (FinHTuple.equivFin shape).injective
  apply Fin.ext
  have hval := congrArg FinHTuple.val h
  have hi := FinHTuple.Lemmas.equivFin_val_eq_linearIndex_zero shape i
  have hj := FinHTuple.Lemmas.equivFin_val_eq_linearIndex_zero shape j
  simp [evalFin, eval_rowMajorMap] at hval
  simpa [hi, hj, HTuple.Range.linearIndex_zero] using hval

@[grind ←]
theorem Lemmas.injective_prod_left {r : HTuple.Profile} {dst' : HTuple Nat r}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src dst'}
    (hf : f.Injective) : (f.prod g).Injective := by
  intro i j h
  apply hf
  apply FinHTuple.Lemmas.ext
  have hval := congrArg FinHTuple.val h
  simpa using congrArg HTuple.fst hval

@[grind ←]
theorem Lemmas.injective_prod_right {r : HTuple.Profile} {dst' : HTuple Nat r}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src dst'}
    (hg : g.Injective) : (f.prod g).Injective := by
  intro i j h
  apply hg
  apply FinHTuple.Lemmas.ext
  have hval := congrArg FinHTuple.val h
  simpa using congrArg HTuple.snd hval

@[grind ←]
theorem Lemmas.injective_of_pair {p' q' : HTuple.Profile} {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src' dst'}
    (hf : f.Injective) (hg : g.Injective) : (f.pair g).Injective := by
  intro i j h
  cases i with | mk ival hi =>
  cases j with | mk jval hj =>
  cases ival with | prod il ir =>
  cases jval with | prod jl jr =>
  have hval := congrArg FinHTuple.val h
  have hl : (⟨il, hi.1⟩ : FinHTuple src) = ⟨jl, hj.1⟩ := by
    apply hf
    apply FinHTuple.Lemmas.ext
    simpa [evalFin] using congrArg HTuple.fst hval
  have hr : (⟨ir, hi.2⟩ : FinHTuple src') = ⟨jr, hj.2⟩ := by
    apply hg
    apply FinHTuple.Lemmas.ext
    simpa [evalFin] using congrArg HTuple.snd hval
  cases hl
  cases hr
  rfl

@[grind ←]
theorem Lemmas.injective_point (shape : HTuple Nat p) (y : HTuple Nat p)
    (h : y <ₑ shape := by get_elem_tactic) :
    (point shape y).Injective := by
  intro ⟨.leaf i,hi⟩ ⟨.leaf j,hj⟩ h
  have h' : i = j := by grind
  simp [h']

@[grind ←]
theorem Lemmas.injective_of_cast {src' : HTuple Nat p} {dst' : HTuple Nat q}
    {f : FinHTupleMap src dst} (hsrc : src' = src) (hdst : dst' = dst)
    (hf : f.Injective) : (f.cast src' dst' hsrc hdst).Injective := by
  subst hsrc
  subst hdst
  simpa [cast] using hf

@[grind ←]
theorem Lemmas.bijective_id (src : HTuple Nat p) : (id src).Bijective := by
  constructor
  · exact injective_id src
  · intro i
    exact ⟨i, by ext; simp [evalFin]⟩

@[grind ←]
theorem Lemmas.bijective_comp {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (f : FinHTupleMap src mid)
    (hg : g.Bijective) (hf : f.Bijective) : (g.comp f).Bijective := by
  constructor
  · exact injective_comp g f hg.1 hf.1
  · intro k
    rcases hg.2 k with ⟨j, rfl⟩
    rcases hf.2 j with ⟨i, rfl⟩
    exact ⟨i, by ext; simp [evalFin]⟩

@[grind ←]
theorem Lemmas.bijective_pair {p' q' : HTuple.Profile} {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    {f : FinHTupleMap src dst} {g : FinHTupleMap src' dst'}
    (hf : f.Bijective) (hg : g.Bijective) : (f.pair g).Bijective := by
  constructor
  · exact injective_of_pair hf.1 hg.1
  · intro k
    cases k with | mk kval hk =>
    cases kval with | prod kl kr =>
    rcases hf.2 (⟨kl, hk.1⟩ : FinHTuple dst) with ⟨il, hil⟩
    rcases hg.2 (⟨kr, hk.2⟩ : FinHTuple dst') with ⟨ir, hir⟩
    refine ⟨⟨HTuple.prod il.val ir.val, ⟨il.isLt, ir.isLt⟩⟩, ?_⟩
    ext
    simpa [evalFin] using congrArg₂ HTuple.prod (congrArg FinHTuple.val hil)
      (congrArg FinHTuple.val hir)

@[grind ←]
theorem Lemmas.bijective_contiguous1D_self (n : Nat) :
    (contiguous1D (len := n) (n := n) 0 (Nat.zero_add n).le).Bijective := by
  constructor
  · exact injective_contiguous1D (len := n) (n := n) 0 (by omega)
  · intro j
    cases j with | mk jval hj =>
    cases jval with | leaf j =>
    refine ⟨⟨h(j), by simpa using hj⟩, ?_⟩
    ext
    simp [evalFin]

@[grind ←]
theorem Lemmas.bijective_rowMajorMap (shape : HTuple Nat p) : (rowMajorMap shape).Bijective := by
  constructor
  · exact injective_rowMajorMap shape
  · intro j
    cases j with | mk jval hj =>
    cases jval with | leaf j =>
    let i : FinHTuple shape := ⟨HTuple.rowMajorUnflatten shape j,
      HTuple.Lemmas.rowMajorUnflatten_lt shape (by simpa using hj)⟩
    refine ⟨i, ?_⟩
    have hidx : (HTuple.rowMajorUnflatten shape j).rowMajorIndex shape = j :=
      HTuple.Lemmas.rowMajorIndex_rowMajorUnflatten shape (by simpa using hj)
    apply FinHTuple.Lemmas.ext
    simp [i, evalFin, hidx]

@[grind ←]
theorem Lemmas.bijective_colMajorMap (shape : HTuple Nat p) : (colMajorMap shape).Bijective := by
  constructor
  · intro i j h
    apply FinHTuple.Lemmas.ext
    have hval := congrArg FinHTuple.val h
    have hidx : i.val.colMajorIndex shape = j.val.colMajorIndex shape := by
      simpa [evalFin, eval_colMajorMap] using congrArg HTuple.toScalar hval
    have hunflatten := congrArg (HTuple.colMajorUnflatten shape) hidx
    simpa [HTuple.Lemmas.colMajorUnflatten_colMajorIndex shape i.val i.isLt,
      HTuple.Lemmas.colMajorUnflatten_colMajorIndex shape j.val j.isLt] using hunflatten
  · intro j
    cases j with | mk jval hj =>
    cases jval with | leaf j =>
    let i : FinHTuple shape := ⟨HTuple.colMajorUnflatten shape j,
      HTuple.Lemmas.colMajorUnflatten_lt shape (by simpa using hj)⟩
    refine ⟨i, ?_⟩
    have hidx : (HTuple.colMajorUnflatten shape j).colMajorIndex shape = j :=
      HTuple.Lemmas.colMajorIndex_colMajorUnflatten shape (by simpa using hj)
    apply FinHTuple.Lemmas.ext
    simp [i, evalFin, hidx]

@[grind ←]
theorem Lemmas.bijective_of_cast {src' : HTuple Nat p} {dst' : HTuple Nat q}
    {f : FinHTupleMap src dst} (hsrc : src' = src) (hdst : dst' = dst)
    (hf : f.Bijective) : (f.cast src' dst' hsrc hdst).Bijective := by
  subst hsrc
  subst hdst
  simpa [cast] using hf

end FinHTupleMap

end NumLean
