/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Run.InPlaceLemmas

/-!
# The step lemmas of `compile_ofFn`

One lemma per construct that `compile_ofFn` (`Kernel/OfFn/Internal/Meta.lean`) translates: if the parts of an
IR node evaluate to the encodings of the parts of a Lean term, the node evaluates to the encoding of the term. The
meta-program applies them bottom-up, so the proof of a compiled body is a tree of these lemmas, checked once by the
kernel of Lean.

The encodings (the value an IR node of each type stands for):

* a term `x : R` of the scalar: the IR `real` with the value `x`;
* a natural number `n`: the IR `int` with the value `(n : Int)`;
* an index `t : I` of an index type: the IR `int` with the value `((toFin t).val : Int)`, its flat position. An
  index of a product `A × B` may also be kept as its two components (in the meta-program), and is made one
  position only where it is needed (`lin_pair`), so that `(i, j).1` costs nothing;
* a proposition `p` with an instance of `Decidable p`: the IR `bool` with the value `decide p`.

The position of the work item along the axes of a launch over an index type is `ItemComps.comps` (a class with an
instance for `Fin n` and for products): `gaxis_eval` says that the IR `gaxis r k` is the component `k` of the
work item's index.
-/

@[expose] public section

namespace NumLean.KernelLang.Compile

open NumLean.Tensor NumLean.IndexType

/-! ### The components of the work item's index -/

/-- The indices of `j : J` along the axes of the tensor shape of `J`, as natural numbers: the work item `j` of a
launch over `J` reads its component `k` as `Expr.gaxis r k` (`gaxis_eval`). -/
class ItemComps (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} (sh : Shape q) [TensorIndexType J nJ q sh] where
  comps : J → List Nat
  length_eq : ∀ j, (comps j).length = sh.toList.length
  lt : ∀ j k (h : k < (comps j).length) (h' : k < sh.toList.length), (comps j)[k] < sh.toList[k]
  flat_eq : ∀ j, (toFin j).val = Axes.flat sh.toList (comps j)

instance ItemComps.instFin (n : Nat) : ItemComps (Fin n) (.leaf n) where
  comps j := [j.val]
  length_eq _ := rfl
  lt j k h _ := by
    have : k = 0 := by simp at h; omega
    subst this; simp [HTuple.toList]
  flat_eq j := by simp [Axes.flat, HTuple.toList]; rfl

instance ItemComps.instProd {A B : Type} {nA nB : Nat} [IndexType A nA] [IndexType B nB] {p q : Rank}
    {shA : Shape p} {shB : Shape q} [TensorIndexType A nA p shA] [TensorIndexType B nB q shB]
    [ia : ItemComps A shA] [ib : ItemComps B shB] : ItemComps (A × B) (HTuple.prod shA shB) where
  comps j := ia.comps j.1 ++ ib.comps j.2
  length_eq j := by simp [ia.length_eq, ib.length_eq]
  lt j k h h' := by
    have hA := ia.length_eq j.1
    have hB := ib.length_eq j.2
    simp only [HTuple.toList] at h' ⊢
    simp only [List.length_append] at h h'
    rw [List.getElem_append, List.getElem_append]
    split_ifs with h1 h2 h2
    · exact ia.lt _ _ _ _
    · omega
    · omega
    · have e : k - (ia.comps j.1).length = k - shA.toList.length := by omega
      have := ib.lt j.2 (k - (ia.comps j.1).length) (by omega) (by omega)
      simpa [e] using this
  flat_eq j := by
    obtain ⟨a, b⟩ := j
    show (toFin b).val + nB * (toFin a).val = _
    simp only [HTuple.toList]
    rw [Axes.Lemmas.flat_append _ _ _ _ (ia.length_eq a).symm, ← ia.flat_eq, ← ib.flat_eq,
      ← HTuple.Lemmas.numel_eq_prod, ← TensorIndexTypeOfRank.card_eq_numel (I := B) (rank := q)]
    rw [Nat.add_comm, Nat.mul_comm]


/-! ### The step lemmas -/

section Steps

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}
  {c : Ctx R S} {ρ : Env R Γ}

/-! #### The scalar -/

theorem Lemmas.add {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .add a b).eval c ρ = x + y := by subst ha hb; rfl

theorem Lemmas.sub {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .sub a b).eval c ρ = x - y := by subst ha hb; rfl

theorem Lemmas.mul {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .mul a b).eval c ρ = x * y := by subst ha hb; rfl

theorem Lemmas.div {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .div a b).eval c ρ = x / y := by subst ha hb; rfl

theorem Lemmas.min {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .min a b).eval c ρ = ROps.min x y := by subst ha hb; rfl

theorem Lemmas.max {a b : Expr S Γ .real} {x y : R} (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.rbin .max a b).eval c ρ = ROps.max x y := by subst ha hb; rfl

theorem Lemmas.neg {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) : (Expr.runa .neg a).eval c ρ = -x := by
  subst ha; rfl

theorem Lemmas.abs {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .abs a).eval c ρ = ROps.abs x := by subst ha; rfl

theorem Lemmas.sqrt {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .sqrt a).eval c ρ = ROps.sqrt x := by subst ha; rfl

theorem Lemmas.exp {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .exp a).eval c ρ = ROps.exp x := by subst ha; rfl

theorem Lemmas.log {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .log a).eval c ρ = ROps.log x := by subst ha; rfl

theorem Lemmas.sin {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .sin a).eval c ρ = ROps.sin x := by subst ha; rfl

theorem Lemmas.cos {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa .cos a).eval c ρ = ROps.cos x := by subst ha; rfl

theorem Lemmas.npow (n : Nat) {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Expr.runa (.npow n) a).eval c ρ = x ^ n := by subst ha; rfl

theorem Lemmas.tanh {a : Expr S Γ .real} {x : R} (ha : a.eval c ρ = x) :
    (Lib.tanh.call (a, PUnit.unit)).eval c ρ = ROps.tanh x := by
  rw [Prim.Lemmas.eval_call]; subst ha; rfl

/-! #### Loads -/

/-- **A read of a captured tensor** `x[t]`: the load of its buffer at the flat position of `t`. -/
theorem Lemmas.load {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type} {nI : Nat} {q : Rank}
    {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh] (b : Var S.bufs .real) (x : Tensor R I)
    (hb : c.bufs.get b = (AnyBuf.ofTensor (flatT x)).view) {e : Expr S Γ .int} {t : I}
    (he : e.eval c ρ = ((toFin t).val : Int)) : (Expr.load b e).eval c ρ = x[t] := by
  show (c.bufs.get b).read (e.eval c ρ) = x[t]
  rw [hb, he, BufView.Lemmas.read_natCast _ _ (toFin t).isLt]
  show (if h : (toFin t).val < nI then (flatT x)[(⟨(toFin t).val, h⟩ : Fin nI)] else 0) = x[t]
  simp only [(toFin t).isLt, ↓reduceDIte]
  rfl

/-! #### Integers: indices and natural numbers -/

/-- The component `k` of the work item `j` of a launch over `J`. -/
theorem Lemmas.gaxis {J : Type} {nJ : Nat} {q : Rank} {sh : Shape q} [IndexType J nJ] [TensorIndexType J nJ q sh]
    [ic : ItemComps J sh] (params : Env R S.params) (bufs : Bufs R S.bufs) (j : J) (r k : Nat)
    (hr : sh.toList.length = r) (hk : k < r) :
    (Expr.gaxis r k : Expr S Γ .int).eval ⟨params, bufs, (toFin j).val, sh.toList⟩ ρ
      = (((ic.comps j)[k]'(by rw [ic.length_eq]; omega) : Nat) : Int) := by
  subst hr
  show ((axisIndex sh.toList (toFin j).val sh.toList.length k : Nat) : Int) = _
  rw [ic.flat_eq, Axes.Lemmas.axisIndex_flat _ _ (ic.length_eq j) (fun k h h' => ic.lt j k h' h) k hk]

/-- The flat position of a pair from the positions of its components. -/
theorem Lemmas.linPair {A B : Type} {nA nB : Nat} [IndexType A nA] [IndexType B nB] {ea eb en : Expr S Γ .int}
    {t : A × B} (ha : ea.eval c ρ = ((toFin t.1).val : Int)) (hb : eb.eval c ρ = ((toFin t.2).val : Int))
    (hn : en.eval c ρ = (nB : Int)) :
    (Expr.ibin .add eb (.ibin .mul en ea)).eval c ρ = ((toFin t).val : Int) := by
  show eb.eval c ρ + en.eval c ρ * ea.eval c ρ = _
  rw [ha, hb, hn]
  obtain ⟨a, b⟩ := t
  show _ = (((toFin b).val + nB * (toFin a).val : Nat) : Int)
  push_cast; rfl

/-- The first component of a pair from the flat position of the pair. -/
theorem Lemmas.fstOfPos {A B : Type} {nA nB : Nat} [IndexType A nA] [IndexType B nB] {e en : Expr S Γ .int}
    {t : A × B} (he : e.eval c ρ = ((toFin t).val : Int)) (hn : en.eval c ρ = (nB : Int)) :
    (Expr.ibin .div e en).eval c ρ = ((toFin t.1).val : Int) := by
  show (e.eval c ρ).tdiv (en.eval c ρ) = _
  rw [he, hn]
  obtain ⟨a, b⟩ := t
  have hb := (toFin b).isLt
  show (((toFin b).val + nB * (toFin a).val : Nat) : Int).tdiv (nB : Int) = ((toFin a).val : Int)
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.natCast_ediv, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- The second component of a pair from the flat position of the pair. -/
theorem Lemmas.sndOfPos {A B : Type} {nA nB : Nat} [IndexType A nA] [IndexType B nB] {e en : Expr S Γ .int}
    {t : A × B} (he : e.eval c ρ = ((toFin t).val : Int)) (hn : en.eval c ρ = (nB : Int)) :
    (Expr.ibin .mod e en).eval c ρ = ((toFin t.2).val : Int) := by
  show (e.eval c ρ).tmod (en.eval c ρ) = _
  rw [he, hn]
  obtain ⟨a, b⟩ := t
  have hb := (toFin b).isLt
  show (((toFin b).val + nB * (toFin a).val : Nat) : Int).tmod (nB : Int) = ((toFin b).val : Int)
  rw [Int.tmod_eq_emod_of_nonneg (by omega), ← Int.natCast_emod, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb]

theorem Lemmas.natAdd {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .add a b).eval c ρ = ((x + y : Nat) : Int) := by
  show a.eval c ρ + b.eval c ρ = _
  rw [ha, hb]; push_cast; rfl

theorem Lemmas.natMul {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .mul a b).eval c ρ = ((x * y : Nat) : Int) := by
  show a.eval c ρ * b.eval c ρ = _
  rw [ha, hb]; push_cast; rfl

/-- The truncated subtraction of natural numbers: `max (x - y) 0`. -/
theorem Lemmas.natSub {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .max (.ibin .sub a b) (.litInt 0)).eval c ρ = ((x - y : Nat) : Int) := by
  show IBin.eval .max (a.eval c ρ - b.eval c ρ) 0 = _
  rw [ha, hb]
  simp only [IBin.eval]
  split <;> omega

theorem Lemmas.natDiv {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .div a b).eval c ρ = ((x / y : Nat) : Int) := by
  show (a.eval c ρ).tdiv (b.eval c ρ) = _
  rw [ha, hb, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv]

theorem Lemmas.natMod {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .mod a b).eval c ρ = ((x % y : Nat) : Int) := by
  show (a.eval c ρ).tmod (b.eval c ρ) = _
  rw [ha, hb, Int.tmod_eq_emod_of_nonneg (by omega), Int.natCast_emod]

theorem Lemmas.natMin {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .min a b).eval c ρ = ((Nat.min x y : Nat) : Int) := by
  show IBin.eval .min (a.eval c ρ) (b.eval c ρ) = _
  rw [ha, hb]; simp only [IBin.eval, Nat.min_def]; split <;> split <;> omega

theorem Lemmas.natMax {a b : Expr S Γ .int} {x y : Nat} (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.ibin .max a b).eval c ρ = ((Nat.max x y : Nat) : Int) := by
  show IBin.eval .max (a.eval c ρ) (b.eval c ρ) = _
  rw [ha, hb]; simp only [IBin.eval, Nat.max_def]; split <;> split <;> omega

theorem Lemmas.finSucc {n : Nat} {a : Expr S Γ .int} {i : Fin n} (ha : a.eval c ρ = ((i : Nat) : Int)) :
    (Expr.ibin .add a (.litInt 1)).eval c ρ = ((i.succ : Nat) : Int) := by
  show a.eval c ρ + 1 = _
  rw [ha, Fin.val_succ]; push_cast; rfl

/-! #### Conditions -/

theorem Lemmas.natLt {a b : Expr S Γ .int} {x y : Nat} [inst : Decidable (x < y)] (ha : a.eval c ρ = (x : Int))
    (hb : b.eval c ρ = (y : Int)) : (Expr.icmp .lt a b).eval c ρ = @decide (x < y) inst := by
  show decide (a.eval c ρ < b.eval c ρ) = _
  rw [ha, hb]; exact decide_eq_decide.mpr Int.ofNat_lt

theorem Lemmas.natLe {a b : Expr S Γ .int} {x y : Nat} [inst : Decidable (x ≤ y)] (ha : a.eval c ρ = (x : Int))
    (hb : b.eval c ρ = (y : Int)) : (Expr.icmp .le a b).eval c ρ = @decide (x ≤ y) inst := by
  show decide (a.eval c ρ ≤ b.eval c ρ) = _
  rw [ha, hb]; exact decide_eq_decide.mpr Int.ofNat_le

theorem Lemmas.natEq {a b : Expr S Γ .int} {x y : Nat} [inst : Decidable (x = y)] (ha : a.eval c ρ = (x : Int))
    (hb : b.eval c ρ = (y : Int)) : (Expr.icmp .eq a b).eval c ρ = @decide (x = y) inst := by
  show (a.eval c ρ == b.eval c ρ) = _
  rw [ha, hb]
  by_cases h : x = y <;> simp [h]

theorem Lemmas.realLt {a b : Expr S Γ .real} {x y : R} [inst : Decidable (x < y)] (ha : a.eval c ρ = x)
    (hb : b.eval c ρ = y) : (Expr.rcmp .lt a b).eval c ρ = @decide (x < y) inst := by
  show decide (a.eval c ρ < b.eval c ρ) = _
  rw [ha, hb]; exact decide_eq_decide.mpr Iff.rfl

theorem Lemmas.realLe {a b : Expr S Γ .real} {x y : R} [inst : Decidable (x ≤ y)] (ha : a.eval c ρ = x)
    (hb : b.eval c ρ = y) : (Expr.rcmp .le a b).eval c ρ = @decide (x ≤ y) inst := by
  show decide (a.eval c ρ ≤ b.eval c ρ) = _
  rw [ha, hb]; exact decide_eq_decide.mpr Iff.rfl

/-- A condition with another instance of `Decidable`: the same value. -/
theorem Lemmas.decCongr {e : Expr S Γ .bool} {p q : Prop} [ip : Decidable p] (he : e.eval c ρ = @decide p ip)
    (h : p ↔ q) [iq : Decidable q] : e.eval c ρ = @decide q iq := by
  rw [he]; exact decide_eq_decide.mpr h

theorem Lemmas.not {a : Expr S Γ .bool} {p : Prop} [ip : Decidable p] [inst : Decidable (¬p)]
    (ha : a.eval c ρ = @decide p ip) : (Expr.not a).eval c ρ = @decide (¬p) inst := by
  show (!a.eval c ρ) = _
  rw [ha]; by_cases h : p <;> simp [h]

theorem Lemmas.and {a b : Expr S Γ .bool} {p q : Prop} [ip : Decidable p] [iq : Decidable q]
    [inst : Decidable (p ∧ q)] (ha : a.eval c ρ = @decide p ip) (hb : b.eval c ρ = @decide q iq) :
    (Expr.and a b).eval c ρ = @decide (p ∧ q) inst := by
  show (a.eval c ρ && b.eval c ρ) = _
  rw [ha, hb]; by_cases h : p <;> by_cases h' : q <;> simp [h, h']

theorem Lemmas.or {a b : Expr S Γ .bool} {p q : Prop} [ip : Decidable p] [iq : Decidable q]
    [inst : Decidable (p ∨ q)] (ha : a.eval c ρ = @decide p ip) (hb : b.eval c ρ = @decide q iq) :
    (Expr.or a b).eval c ρ = @decide (p ∨ q) inst := by
  show (a.eval c ρ || b.eval c ρ) = _
  rw [ha, hb]; by_cases h : p <;> by_cases h' : q <;> simp [h, h']

/-! #### Branches -/

theorem Lemmas.ite {τ : Ty} {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool} {a b : Expr S Γ τ}
    {x y : τ.denote R} (he : e.eval c ρ = @decide p inst) (ha : a.eval c ρ = x) (hb : b.eval c ρ = y) :
    (Expr.select e a b).eval c ρ = @_root_.ite _ p inst x y := by
  show (bif e.eval c ρ then a.eval c ρ else b.eval c ρ) = _
  rw [he, ha, hb]; cases inst <;> rfl

theorem Lemmas.dite {τ : Ty} {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool} {a b : Expr S Γ τ}
    {x : p → τ.denote R} {y : ¬p → τ.denote R} (he : e.eval c ρ = @decide p inst) (ha : ∀ h, a.eval c ρ = x h)
    (hb : ∀ h, b.eval c ρ = y h) : (Expr.select e a b).eval c ρ = @_root_.dite _ p inst x y := by
  show (bif e.eval c ρ then a.eval c ρ else b.eval c ρ) = _
  rw [he]; cases inst with
  | isFalse h => exact hb h
  | isTrue h => exact ha h

theorem Lemmas.iteNat {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool} {a b : Expr S Γ .int} {x y : Nat}
    (he : e.eval c ρ = @decide p inst) (ha : a.eval c ρ = (x : Int)) (hb : b.eval c ρ = (y : Int)) :
    (Expr.select e a b).eval c ρ = ((@_root_.ite _ p inst x y : Nat) : Int) := by
  rw [ite he ha hb]; cases inst <;> rfl

theorem Lemmas.diteNat {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool} {a b : Expr S Γ .int}
    {x : p → Nat} {y : ¬p → Nat} (he : e.eval c ρ = @decide p inst) (ha : ∀ h, a.eval c ρ = (x h : Int))
    (hb : ∀ h, b.eval c ρ = (y h : Int)) :
    (Expr.select e a b).eval c ρ = ((@_root_.dite _ p inst x y : Nat) : Int) := by
  rw [dite he ha hb]; cases inst <;> rfl

theorem Lemmas.iteIdx {I : Type} {n : Nat} [IndexType I n] {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool}
    {a b : Expr S Γ .int} {x y : I} (he : e.eval c ρ = @decide p inst) (ha : a.eval c ρ = ((toFin x).val : Int))
    (hb : b.eval c ρ = ((toFin y).val : Int)) :
    (Expr.select e a b).eval c ρ = ((toFin (@_root_.ite _ p inst x y)).val : Int) := by
  rw [ite he ha hb]; cases inst <;> rfl

theorem Lemmas.diteIdx {I : Type} {n : Nat} [IndexType I n] {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool}
    {a b : Expr S Γ .int} {x : p → I} {y : ¬p → I} (he : e.eval c ρ = @decide p inst)
    (ha : ∀ h, a.eval c ρ = ((toFin (x h)).val : Int)) (hb : ∀ h, b.eval c ρ = ((toFin (y h)).val : Int)) :
    (Expr.select e a b).eval c ρ = ((toFin (@_root_.dite _ p inst x y)).val : Int) := by
  rw [dite he ha hb]; cases inst <;> rfl

/-! #### Bodies -/

theorem Lemmas.ret {τ : Ty} {e : Expr S Γ τ} {x : τ.denote R} (he : e.eval c ρ = x) :
    (Body.ret e).eval c ρ = x := he

/-- **A `let`**: the body evaluated at the value of the bound expression. -/
theorem Lemmas.letMut {σ τ : Ty} {v : Expr S Γ σ} {B : Body S (σ :: Γ) τ} {x : σ.denote R}
    {F : σ.denote R → τ.denote R} (hv : v.eval c ρ = x) (hb : ∀ y, B.eval c (y, ρ) = F y) :
    (Body.letMut v B).eval c ρ = F x := by
  show B.eval c (v.eval c ρ, ρ) = _
  rw [hv, hb]

/-! #### Folds -/

omit [ROps R] in
/-- The loop of a fold: from `(init, ρ)`, `k ≤ n` iterations of `acc := g acc i` leave the fold of the first `k`
indices. -/
theorem Lemmas.forLoop_foldl {σ : Ty} {n : Nat} (g : σ.denote R → Fin n → σ.denote R)
    (step : Int → Env R (σ :: Γ) → Env R (σ :: Γ))
    (hs : ∀ (i : Fin n) (acc : σ.denote R), step ((i : Nat) : Int) (acc, ρ) = (g acc i, ρ)) (init : σ.denote R) :
    ∀ (k : Nat) (hk : k ≤ n),
      forLoop 0 k step (init, ρ) = (Fin.foldl k (fun acc (i : Fin k) => g acc (Fin.castLE hk i)) init, ρ)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [KernelLang.Lemmas.forLoop_succ, forLoop_foldl g step hs init k (by omega), Fin.foldl_succ_last]
    have := hs ⟨k, by omega⟩ (Fin.foldl k (fun acc (i : Fin k) => g acc (Fin.castLE (by omega) i)) init)
    simp only [Int.zero_add] at this ⊢
    rw [this]
    rfl

/-- The loop of a fold, with any statement as its body: an iteration sets the accumulator to `g acc i` and leaves
the rest of the environment. -/
theorem Lemmas.loopFold {σ : Ty} {n : Nat} {en : Expr S (σ :: Γ) .int} {body : Stmt S (.int :: σ :: Γ)}
    {init : σ.denote R} {g : σ.denote R → Fin n → σ.denote R} (hn : en.eval c (init, ρ) = (n : Int))
    (hG : ∀ (i : Fin n) (acc : σ.denote R), body.eval c (((i : Nat) : Int), (acc, ρ)) = (((i : Nat) : Int), (g acc i, ρ))) :
    (Stmt.forRange (.litInt 0) en body).eval c (init, ρ) = (Fin.foldl n g init, ρ) := by
  show forLoop (0 : Int) ((en.eval c (init, ρ)) - 0).toNat (fun i ρ' => (body.eval c (i, ρ')).2) (init, ρ) = _
  rw [hn, Int.sub_zero, Int.toNat_natCast,
    forLoop_foldl g _ (fun i acc => by show (body.eval c _).2 = _; rw [hG]) init n (Nat.le_refl n)]
  rfl

/-- **A fold `Fin.foldl n g init` of scalars**: `let mut acc := init; for i in [0:n] do …`, then the rest of the
body, with the fold as its innermost local. -/
theorem Lemmas.foldl {σ τ : Ty} {n : Nat} {v : Expr S Γ σ} {en : Expr S (σ :: Γ) .int}
    {body : Stmt S (.int :: σ :: Γ)} {B : Body S (σ :: Γ) τ} {init : σ.denote R}
    {g : σ.denote R → Fin n → σ.denote R}
    {F : σ.denote R → τ.denote R} (hv : v.eval c ρ = init) (hn : en.eval c (init, ρ) = (n : Int))
    (hG : ∀ (i : Fin n) (acc : σ.denote R), body.eval c (((i : Nat) : Int), (acc, ρ)) = (((i : Nat) : Int), (g acc i, ρ)))
    (hB : ∀ s, B.eval c (s, ρ) = F s) :
    (Body.letMut v (Body.seq (Stmt.forRange (.litInt 0) en body) B)).eval c ρ = F (Fin.foldl n g init) := by
  show B.eval c ((Stmt.forRange (.litInt 0) en body).eval c (v.eval c ρ, ρ)) = _
  rw [hv, loopFold hn hG, hB]

/-! #### Statements that compute a value into a variable

The body of a loop is a statement whose effect is to set the accumulator: `Stmt.eval c ρ s = Env.set v x ρ`. -/

/-- `v := e`. -/
theorem Lemmas.stmtRet {τ : Ty} (v : Var Γ τ) {e : Expr S Γ τ} {x : τ.denote R} (he : e.eval c ρ = x) :
    (Stmt.assign v e).eval c ρ = Env.set v x ρ := by
  show Env.set v (e.eval c ρ) ρ = _
  rw [he]

/-- `let y := e; s`, with `s` setting the variable. -/
theorem Lemmas.stmtLet {σ τ : Ty} {v : Var Γ τ} {e : Expr S Γ σ} {s : Stmt S (σ :: Γ)} {x : σ.denote R}
    {F : σ.denote R → τ.denote R} (he : e.eval c ρ = x) (hs : ∀ y, s.eval c (y, ρ) = Env.set (Var.there v) (F y) (y, ρ)) :
    (Stmt.letMut e s).eval c ρ = Env.set v (F x) ρ := by
  show (s.eval c (e.eval c ρ, ρ)).2 = _
  rw [he, hs]
  rfl

/-- `let s := Fin.foldl n g init; t`, with `t` setting the variable. -/
theorem Lemmas.stmtFold {σ τ : Ty} {v : Var Γ τ} {n : Nat} {e : Expr S Γ σ} {en : Expr S (σ :: Γ) .int}
    {body : Stmt S (.int :: σ :: Γ)} {t : Stmt S (σ :: Γ)} {init : σ.denote R}
    {g : σ.denote R → Fin n → σ.denote R}
    {F : σ.denote R → τ.denote R} (he : e.eval c ρ = init) (hn : en.eval c (init, ρ) = (n : Int))
    (hG : ∀ (i : Fin n) (acc : σ.denote R), body.eval c (((i : Nat) : Int), (acc, ρ)) = (((i : Nat) : Int), (g acc i, ρ)))
    (ht : ∀ y, t.eval c (y, ρ) = Env.set (Var.there v) (F y) (y, ρ)) :
    (Stmt.letMut e (Stmt.seq (Stmt.forRange (.litInt 0) en body) t)).eval c ρ = Env.set v (F (Fin.foldl n g init)) ρ := by
  show (t.eval c ((Stmt.forRange (.litInt 0) en body).eval c (e.eval c ρ, ρ))).2 = _
  rw [he, loopFold hn hG, ht]
  rfl

end Steps

/-! ### Small tensors, component by component

A small tensor `x : SmallTensor R s` of a body is kept as its components: one scalar node per position `k`, with
the value `x.getFlat k`. -/

section Small

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}
  {c : Ctx R S} {ρ : Env R Γ} {r : Rank} {s : Shape r}

open SmallTensor

theorem Lemmas.stAdd {a b : Expr S Γ .real} {x y : SmallTensor R s} {k : Fin s.numel}
    (ha : a.eval c ρ = x.getFlat k) (hb : b.eval c ρ = y.getFlat k) :
    (Expr.rbin .add a b).eval c ρ = (x + y).getFlat k := by
  rw [add ha hb]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]; rfl

theorem Lemmas.stSub {a b : Expr S Γ .real} {x y : SmallTensor R s} {k : Fin s.numel}
    (ha : a.eval c ρ = x.getFlat k) (hb : b.eval c ρ = y.getFlat k) :
    (Expr.rbin .sub a b).eval c ρ = (x - y).getFlat k := by
  rw [sub ha hb]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]; rfl

theorem Lemmas.stNeg {a : Expr S Γ .real} {x : SmallTensor R s} {k : Fin s.numel}
    (ha : a.eval c ρ = x.getFlat k) : (Expr.runa .neg a).eval c ρ = (-x).getFlat k := by
  rw [neg ha]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]; rfl

theorem Lemmas.stSMul {a b : Expr S Γ .real} {α : R} {x : SmallTensor R s} {k : Fin s.numel}
    (ha : a.eval c ρ = α) (hb : b.eval c ρ = x.getFlat k) :
    (Expr.rbin .mul a b).eval c ρ = (α • x).getFlat k := by
  rw [mul ha hb]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]; rfl

theorem Lemmas.stConst {a : Expr S Γ .real} {α : R} {k : Fin s.numel} (ha : a.eval c ρ = α) :
    a.eval c ρ = (SmallTensor.const α : SmallTensor R s).getFlat k := by
  rw [ha]
  show _ = SmallTensorOps.get (SmallTensorOps.const _) _
  rw [SmallTensorOps.get_const]

theorem Lemmas.stZero {a : Expr S Γ .real} {k : Fin s.numel} (ha : a.eval c ρ = 0) :
    a.eval c ρ = (0 : SmallTensor R s).getFlat k := stConst ha

theorem Lemmas.stOfFn1 {n : Nat} {a : Expr S Γ .real} {g : Fin n → R} (k : Nat) (hk : k < n)
    (ha : a.eval c ρ = g ⟨k, hk⟩) : a.eval c ρ = (ofFn1 g).getFlat ⟨k, hk⟩ := by
  rw [ha]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]; rfl

theorem Lemmas.stOfFn2 {m n : Nat} {a : Expr S Γ .real} {g : Fin m → Fin n → R} (i j : Nat) (hi : i < m)
    (hj : j < n) (hk : i * n + j < (h(m, n) : Shape _).numel) (ha : a.eval c ρ = g ⟨i, hi⟩ ⟨j, hj⟩) :
    a.eval c ρ = (ofFn2 g).getFlat ⟨i * n + j, hk⟩ := by
  rw [ha]
  show _ = SmallTensorOps.get (SmallTensorOps.ofFn _) _
  rw [SmallTensorOps.get_ofFn]
  have hu : (unflatten (⟨i * n + j, hk⟩ : Fin (h(m, n) : Shape _).numel) : FinHTuple h(m, n))
      = FinHTuple.ix2 ⟨i, hi⟩ ⟨j, hj⟩ := by
    rw [← Lemmas.unflatten_flatIndex (FinHTuple.ix2 ⟨i, hi⟩ ⟨j, hj⟩)]; rfl
  rw [hu]; rfl

theorem Lemmas.stIte {p : Prop} [inst : Decidable p] {e : Expr S Γ .bool} {a b : Expr S Γ .real}
    {x y : SmallTensor R s} {k : Fin s.numel} (he : e.eval c ρ = @decide p inst) (ha : a.eval c ρ = x.getFlat k)
    (hb : b.eval c ρ = y.getFlat k) :
    (Expr.select e a b).eval c ρ = (@_root_.ite _ p inst x y).getFlat k := by
  rw [ite he ha hb]; cases inst <;> rfl

/-- The dot product of vectors is the interpreter's sum of the products (`sumFn`), which unfolds at a literal
length to `x₀ y₀ + x₁ y₁ + …`. -/
theorem Lemmas.dot_eq_sumFn {n : Nat} (x y : R^⟦n⟧) : x.dot y = sumFn n (fun i => x[i] * y[i]) :=
  (KernelLang.Lemmas.sumFn_eq_unrolledSum n _).symm

/-- A component of a small local: `v[k]`. -/
theorem Lemmas.stVar {v : Var Γ (.arr s)} (k : Nat) (hk : k < s.numel) :
    (Expr.comp (Expr.var v) (.litInt k)).eval c ρ = (Env.get v ρ).getFlat ⟨k, hk⟩ :=
  KernelLang.Lemmas.vcomp_natCast _ k hk

/-- **A component of a small vector at an index computed by the kernel**: `comp` of its value. -/
theorem Lemmas.stComp1 {n : Nat} {a : Expr S Γ (.arr h(n))} {x : R^⟦n⟧} (ha : a.eval c ρ = x)
    {e : Expr S Γ .int} {i : Fin n} (he : e.eval c ρ = ((toFin i).val : Int)) :
    (Expr.comp a e).eval c ρ = x[i] := by
  show vcomp (a.eval c ρ) (e.eval c ρ) = _
  rw [ha, he, KernelLang.Lemmas.vcomp_natCast x (toFin i).val (toFin i).isLt]
  show x.get (unflatten _) = x.get (FinHTuple.ix1 i)
  rw [← Lemmas.unflatten_flatIndex (FinHTuple.ix1 i)]
  rfl

/-- **A component of an entry of a captured tensor of small tensors** `x[t]`: the load of the flat storage of `x`
(a buffer of reals, `Tensor.flat`) at `N * toFin t + k`. -/
theorem Lemmas.stLoad {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type} {nI : Nat} {q : Rank}
    {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh] (b : Var S.bufs .real)
    (x : Tensor (SmallTensor R s) I) (hb : c.bufs.get b = (AnyBuf.ofTensor (Tensor.flat (flatT x))).view)
    {e : Expr S Γ .int} {t : I} (he : e.eval c ρ = ((toFin t).val : Int)) (k : Nat) (hk : k < s.numel) :
    (Expr.load b (.ibin .add (.ibin .mul (.litInt (s.numel : Int)) e) (.litInt (k : Int)))).eval c ρ
      = (x[t]).getFlat ⟨k, hk⟩ := by
  have hpos : s.numel * (toFin t).val + k < nI * s.numel := Lemmas.scalarPos_lt (toFin t).isLt hk
  show (c.bufs.get b).read ((s.numel : Int) * e.eval c ρ + (k : Int)) = _
  rw [hb, he]
  have hcast : ((s.numel : Int) * ((toFin t).val : Int) + (k : Int)) = ((s.numel * (toFin t).val + k : Nat) : Int) := by
    push_cast; rfl
  rw [hcast, BufView.Lemmas.read_natCast _ _ hpos]
  show (if h : s.numel * (toFin t).val + k < nI * s.numel then
      (flatT (Tensor.flat (flatT x)))[(⟨_, h⟩ : Fin (nI * s.numel))] else 0) = _
  simp only [hpos, ↓reduceDIte]
  have := Lemmas.getFlat_getElem_ofFlat (Tensor.flat (flatT x)) (toFin t) ⟨k, hk⟩
  exact this.symm

/-- The components of a small result, from a list of scalar expressions (zero beyond its end). -/
def listExpr {S : Sig} {Γ : List Ty} (N : Nat) (l : List (Expr S Γ .real)) : Fin N → Expr S Γ .real :=
  fun k => l.getD k.val (.litNat 0)

/-- Every expression of `l` evaluates to the component of `x` at its position, counted from `i`. -/
def AllComp (c : Ctx R S) (ρ : Env R Γ) (x : SmallTensor R s) : Nat → List (Expr S Γ .real) → Prop
  | _, [] => True
  | i, e :: l => e.eval c ρ = (if h : i < s.numel then x.getFlat ⟨i, h⟩ else 0) ∧ AllComp c ρ x (i + 1) l

theorem Lemmas.allComp_getD {x : SmallTensor R s} :
    ∀ (l : List (Expr S Γ .real)) (i : Nat), AllComp c ρ x i l → ∀ j, j < l.length →
      (l.getD j (.litNat 0)).eval c ρ = (if h : i + j < s.numel then x.getFlat ⟨i + j, h⟩ else 0)
  | [], _, _, j, hj => by simp at hj
  | e :: l, i, ⟨he, hl⟩, j, hj => by
    cases j with
    | zero => simpa using he
    | succ j =>
      have := allComp_getD l (i + 1) hl j (by simp at hj; omega)
      simp only [List.getD_cons_succ]
      rw [this]
      simp only [Nat.add_assoc, Nat.add_comm 1 j]

/-- **A small result from its components.** -/
theorem Lemmas.vofFn {x : SmallTensor R s} (l : List (Expr S Γ .real)) (hl : l.length = s.numel)
    (h : AllComp c ρ x 0 l) : (Expr.vofFn (listExpr s.numel l)).eval c ρ = x := by
  show SmallTensor.ofFlat (fun j => (listExpr s.numel l j).eval c ρ) = x
  apply KernelLang.Lemmas.SmallTensor.ext_flat
  intro k
  rw [SmallTensor.Lemmas.getFlat_ofFlat]
  show (l.getD k.val (.litNat 0)).eval c ρ = _
  rw [allComp_getD l 0 h k.val (by rw [hl]; exact k.isLt)]
  simp [k.isLt]

end Small

/-! ### The launch -/

section Launch

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The flat output of a launch over the axes of `J` as a tensor over `J` (a view, no copy), as
`ElemKernel.run` makes it. -/
@[inline] def ofLaunch (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]
    (L : Tensor R (Fin (axesSize sh.toList * Ty.real.outWidth))) : Tensor R J :=
  L.reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- **A launch that computes the reference is the launch of the kernel**: `X.launch64 … = Kernel.evalTensorAt …`
(`@[kernel_extern]`) gives `ElemKernel.run`. -/
theorem Lemmas.ofLaunch_eq [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] (L : Tensor R (Fin (axesSize sh.toList * Ty.real.outWidth)))
    (hL : L = k.toKernel.evalTensorAt params ins sh.toList 0 (Tensor.ofFn fun _ => 0)) :
    ofLaunch J L = k.run params ins J := by
  unfold ofLaunch ElemKernel.run ElemKernel.runFlat
  rw [Kernel.Lemmas.run_eq, hL]
  rfl

/-- The flat output of a launch of a kernel of `real[s]` over the axes of `J` as a tensor of small tensors over
`J` (a view, no copy), as `ElemKernel.runArr` makes it. -/
@[inline] def ofLaunchArr (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] {r : Rank} {s : Shape r} (L : Tensor R (Fin (axesSize sh.toList * (Ty.arr s).outWidth))) :
    Tensor (SmallTensor R s) J :=
  Tensor.ofFlat (L.reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

/-- **A launch of a kernel of `real[s]` that computes the reference is the launch of the kernel.** -/
theorem Lemmas.ofLaunchArr_eq [KernelOps R] {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] (L : Tensor R (Fin (axesSize sh.toList * (Ty.arr s).outWidth)))
    (hL : L = k.toKernel.evalTensorAt params ins sh.toList 0 (Tensor.ofFn fun _ => 0)) :
    ofLaunchArr J L = k.runArr params ins J := by
  unfold ofLaunchArr ElemKernel.runArr ElemKernel.runFlat
  rw [Kernel.Lemmas.run_eq, hL]
  rfl

end Launch

end NumLean.KernelLang.Compile
