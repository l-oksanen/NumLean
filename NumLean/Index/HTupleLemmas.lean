/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple

/-!
# Lemmas on hierarchical tuples

The simp lemmas and small theorems of `HTuple.Profile` (`size_*`, `tmul_*`) and of the operations of
`NumLean/Index/HTuple.lean`: the leaf coercions, `map`, `map₂`, `toList`, `fst`, `snd`, `get`, `set`,
`ofFn`, `join` and `split`, and `joinEquiv`, the equivalence they give.
-/

@[expose] public section

namespace NumLean

namespace HTuple

namespace Profile

@[simp]
theorem Lemmas.size_unit : Profile.unit.size = 0 := rfl

open NumLean.HTuple.Profile.Lemmas

@[simp]
theorem Lemmas.size_leaf : Profile.leaf.size = 1 := rfl

@[simp]
theorem Lemmas.size_prod (left right : Profile) :
    (Profile.prod left right).size = left.size + right.size := rfl

@[simp]
theorem Lemmas.tmul_leaf (p : Profile) : p.tmul .leaf = p := rfl

@[simp]
theorem Lemmas.tmul_unit (p : Profile) : p.tmul .unit = .unit := rfl

@[simp]
theorem Lemmas.tmul_prod (p q r : Profile) : p.tmul (.prod q r) = .prod (p.tmul q) (p.tmul r) := rfl

@[simp]
theorem Lemmas.leaf_tmul (p : Profile) : (Profile.leaf).tmul p = p := by
  induction p with
  | unit => rfl
  | leaf => rfl
  | prod p q hp hq => simp [hp, hq]

end Profile

variable {α : Type u} {β : Type v} {γ : Type w}

@[simp]
theorem Lemmas.leaf_toScalar (a : α) : (HTuple.leaf a).toScalar = a := rfl

open NumLean.HTuple.Lemmas

@[simp]
theorem Lemmas.leaf_toScalar_eta (x : HTuple α .leaf) : HTuple.leaf x.toScalar = x := by
  cases x
  rfl

@[simp]
theorem Lemmas.coe_leaf (a : α) : ((HTuple.leaf a : HTuple α .leaf) : α) = a := rfl

@[simp]
theorem Lemmas.leaf_coe (x : HTuple α .leaf) : (HTuple.leaf (x : α) : HTuple α .leaf) = x := by
  cases x
  rfl

theorem Lemmas.toScalar_injective : Function.Injective (toScalar : HTuple α .leaf → α) := by
  intro x y h
  cases x
  cases y
  simp_all

/-- Normalize `getElem` from index type `HTuple idx .leaf` to `idx`. -/
@[simp]
theorem Lemmas.getElem_leaf [GetElem cont idx elem dom] (xs : cont) (i : HTuple idx .leaf) (h : dom xs i) :
  getElem xs i h = getElem xs i.toScalar h := rfl

/-- Normalize `getElem` from index type `HTuple idx .leaf` to `idx`. -/
@[simp]
theorem Lemmas.setElem_leaf [SetElem cont idx elem dom]
    (xs : cont) (i : HTuple idx .leaf) (x : elem) (h : dom xs i) :
  setElem xs i x h = setElem xs i.toScalar x h := rfl

@[simp]
theorem Lemmas.length_toList : {p : Profile} → (x : HTuple α p) → x.toList.length = p.size
  | .leaf, .leaf _ => rfl
  | .unit, .unit => rfl
  | .prod _ _, .prod fst snd => by
      simp [toList, length_toList fst, length_toList snd]

theorem Lemmas.toList_injective {p : Profile} :
    Function.Injective (fun x : HTuple α p => x.toList) := by
  induction p with
  | unit =>
      intro x y _
      cases x
      cases y
      rfl
  | leaf =>
      intro x y h
      cases x with | leaf x =>
      cases y with | leaf y =>
      simp [toList] at h
      exact congrArg HTuple.leaf h
  | prod p q hp hq =>
      intro x y h
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      have h₀ : x₀.toList = y₀.toList := by
        have ht := congrArg (fun xs : List α => xs.take p.size) h
        simpa [toList, length_toList x₀, length_toList y₀] using ht
      have h₁ : x₁.toList = y₁.toList := by
        have hd := congrArg (fun xs : List α => xs.drop p.size) h
        simpa [toList, length_toList x₀, length_toList y₀] using hd
      exact congrArg₂ HTuple.prod (hp h₀) (hq h₁)

@[simp]
theorem Lemmas.fst_prod {p q : Profile} (x : HTuple α p) (y : HTuple α q) :
    fst (.prod x y) = x := rfl

@[simp]
theorem Lemmas.snd_prod {p q : Profile} (x : HTuple α p) (y : HTuple α q) :
    snd (.prod x y) = y := rfl

@[simp]
theorem Lemmas.map_leaf (f : α → β) (value : α) :
    map f (.leaf value) = .leaf (f value) := rfl

@[simp]
theorem Lemmas.map_prod (f : α → β)
    {p q : Profile} (fst : HTuple α p) (snd : HTuple α q) :
    map f (.prod fst snd) = .prod (map f fst) (map f snd) := rfl

@[simp]
theorem Lemmas.map_map
    (g : β → γ) (f : α → β) {p : Profile} (x : HTuple α p) :
    map g (map f x) = map (fun a => g (f a)) x := by
  induction p with
  | unit =>
      cases x
      rfl
  | leaf =>
      cases x with | leaf value => rfl
  | prod p q hp hq =>
      cases x with | prod fst snd =>
      simp [hp, hq]

@[simp]
theorem Lemmas.map_id {p : Profile} (x : HTuple α p) :
    map id x = x := by
  induction p with
  | unit =>
      cases x
      rfl
  | leaf =>
      cases x with | leaf value => rfl
  | prod p q hp hq =>
      cases x with | prod fst snd =>
      simp [hp, hq]

@[simp]
theorem Lemmas.map_id_fun {p : Profile} (x : HTuple α p) :
    map (fun a => a) x = x := by
  change map id x = x
  exact map_id x

@[simp]
theorem Lemmas.map₂_leaf (f : α → β → γ) (a : α) (b : β) :
    map₂ f (.leaf a) (.leaf b) = .leaf (f a b) := rfl

@[simp]
theorem Lemmas.map₂_prod (f : α → β → γ)
    {p q : Profile} (a₀ : HTuple α p) (a₁ : HTuple α q) (b₀ : HTuple β p) (b₁ : HTuple β q) :
    map₂ f (.prod a₀ a₁) (.prod b₀ b₁) = .prod (map₂ f a₀ b₀) (map₂ f a₁ b₁) := rfl

@[simp]
theorem Lemmas.map_unit (f : α → β) :
    map f (HTuple.unit : HTuple α .unit) = HTuple.unit := rfl

@[simp]
theorem Lemmas.map₂_unit (f : α → β → γ) :
    map₂ f (HTuple.unit : HTuple α .unit) HTuple.unit = HTuple.unit := rfl

@[simp]
theorem Lemmas.toList_leaf (value : α) : toList (.leaf value) = [value] := rfl

@[simp]
theorem Lemmas.toList_unit : toList (HTuple.unit : HTuple α .unit) = [] := rfl

@[simp]
theorem Lemmas.toList_prod {p q : Profile} (fst : HTuple α p) (snd : HTuple α q) :
    toList (.prod fst snd) = fst.toList ++ snd.toList := rfl

@[simp]
theorem Lemmas.get_leaf (value : α) : get (.leaf value) .leaf = value := rfl

@[simp]
theorem Lemmas.get_prod_left {p q : Profile} (fst : HTuple α p) (snd : HTuple α q)
    (i : Index p) :
    get (.prod fst snd) (.left i) = fst.get i := rfl

@[simp]
theorem Lemmas.get_prod_right {p q : Profile} (fst : HTuple α p) (snd : HTuple α q)
    (i : Index q) :
    get (.prod fst snd) (.right i) = snd.get i := rfl

@[simp]
theorem Lemmas.get_map (f : α → β) {p : Profile}
    (x : HTuple α p) (i : Index p) :
    (map f x).get i = f (x.get i) := by
  induction p with
  | unit => exact nomatch i
  | leaf =>
      cases x with | leaf value =>
      cases i
      rfl
  | prod p q hp hq =>
      cases x with | prod fst snd =>
      cases i <;> simp [hp, hq]

@[simp]
theorem Lemmas.get_map₂ (f : α → β → γ) {p : Profile}
    (x : HTuple α p) (y : HTuple β p) (i : Index p) :
    (map₂ f x y).get i = f (x.get i) (y.get i) := by
  induction p with
  | unit => exact nomatch i
  | leaf =>
      cases x with | leaf a =>
      cases y with | leaf b =>
      cases i
      rfl
  | prod p q hp hq =>
      cases x with | prod a₀ a₁ =>
      cases y with | prod b₀ b₁ =>
      cases i <;> simp [hp, hq]

@[simp]
theorem Lemmas.set_leaf (old value : α) : set (.leaf old) .leaf value = .leaf value := rfl

@[simp]
theorem Lemmas.set_prod_left {p q : Profile} (fst : HTuple α p) (snd : HTuple α q)
    (i : Index p) (value : α) :
    set (.prod fst snd) (.left i) value = .prod (fst.set i value) snd := rfl

@[simp]
theorem Lemmas.set_prod_right {p q : Profile} (fst : HTuple α p) (snd : HTuple α q)
    (i : Index q) (value : α) :
    set (.prod fst snd) (.right i) value = .prod fst (snd.set i value) := rfl

@[simp]
theorem Lemmas.get_ofFn {p : Profile} (f : Index p → α) (i : Index p) :
    (ofFn f).get i = f i := by
  induction p with
  | unit => exact nomatch i
  | leaf => cases i; rfl
  | prod p q hp hq => cases i <;> simp [ofFn, hp, hq]

@[simp]
theorem Lemmas.ofFn_get {p : Profile} (x : HTuple α p) :
    ofFn (fun i => x.get i) = x := by
  induction p with
  | unit =>
      cases x
      rfl
  | leaf =>
      cases x with | leaf x => rfl
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      simp [ofFn, hp, hq]

@[simp]
theorem Lemmas.join_leaf {p : Profile} (x : HTuple α p) :
    join (.leaf x) = x := rfl

@[simp]
theorem Lemmas.join_prod {p q r : Profile}
    (x : HTuple (HTuple α p) q) (y : HTuple (HTuple α p) r) :
    join (.prod x y) = .prod x.join y.join := rfl

@[simp]
theorem Lemmas.split_leaf {p : Profile} (x : HTuple α p) :
    split (q := .leaf) x = .leaf x := rfl

@[simp]
theorem Lemmas.split_prod {p q r : Profile}
    (x : HTuple α (p.tmul q)) (y : HTuple α (p.tmul r)) :
    split (q := .prod q r) (.prod x y) = .prod x.split y.split := rfl

@[simp]
theorem Lemmas.join_split {p q : Profile} (x : HTuple α (p.tmul q)) :
    join (split (p := p) (q := q) x) = x := by
  induction q with
  | unit => cases x; rfl
  | leaf => rfl
  | prod q r hq hr =>
      cases x with | prod x y => simp [hq, hr]

@[simp]
theorem Lemmas.split_join {p q : Profile} (x : HTuple (HTuple α p) q) :
    split (join x) = x := by
  induction q with
  | unit => cases x; rfl
  | leaf => cases x with | leaf x => rfl
  | prod q r hq hr =>
      cases x with | prod x y => simp [hq, hr]

/-- Equivalence between nested tuples and tuples over product profiles. -/
@[simps! apply symm_apply]
def joinEquiv (p q : Profile) : HTuple (HTuple α p) q ≃ HTuple α (p.tmul q) where
  toFun := join
  invFun := split
  left_inv := split_join
  right_inv := join_split

end HTuple

end NumLean
