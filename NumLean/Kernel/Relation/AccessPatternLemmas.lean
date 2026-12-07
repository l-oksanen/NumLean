/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Relation.Internal.AccessPattern
public import NumLean.Kernel.Run.BuffersLemmas

/-!
# Access patterns: what is true about them

The theorems about `Relation/AccessPattern.lean`; the long proofs are in `Relation/Internal/AccessPattern.lean`.

**The instances compute their relations** (`AccessPattern.Lemmas`), in every model and every context whose
parameters and buffers hold the relation:

* `identity_computes`, `identity_readsOnly`;
* `shiftN_computes`, `shiftN_readsOnly`: the grid shift for any number of axes, for `Rel.shiftN` with the items
  and the sources numbered row-major (`Rel.encN`); `shift2_computes`, `shift2_readsOnly`: two axes, for
  `Rel.shift2` (`Rel.encPt`), the case of `shiftN_computes` (`Computes.relabel` along `Rel.pairEquiv`);
* `table_computes`, `table_readsOnly`: a table in three buffers that satisfy `Rel.TableOk`;
  `table_computes_of_check`: for the buffers of a `Table` that passes `Table.check`;
  `table_computes_of_slots`: the same for a pattern whose number of slots is a number of the program;
* `block_computes`, `block_readsOnly`: the block pattern, for `Rel.block`.

**On flat tensors and on tensors over an index type:**

* `Computes.relabel`: a pattern that computes a relation computes the renamed relation (`Rel.relabel`), with
  the numberings composed;
* `shift1D_computes`, `shift2Flat_computes`, `shiftNFlat_computes`: the grid shifts on row-major positions
  (`Rel.shift1D`, `Rel.shift2Flat`, `Rel.shiftNFlat`, between `Fin n` and `Fin m` numbered by themselves), with
  `Rel.Lemmas.encN_line`, `encPt_grid`, `encN_flat` (the row-major position of the multi-index of a position is
  the position);
* `Computes.onIndex`: a pattern that computes a relation on positions computes it between the index types of
  two tensors, numbered by `IndexType.toFin` (`Rel.onIndex`): `R^[ny, nx]`, any number of axes;
* `Rel.Lemmas.encPt_eq_toFin`: `Rel.encPt nx i = (IndexType.toFin i).val` for `i : Fin ny × Fin nx`, and
  `shift2_computes_toFin`: `shift2_computes` for `Rel.shift2` with that numbering (the index type of
  `R^[ny, nx]`).

**In another signature:** `Computes.lift`, `ReadsOnly.lift` for `AccessPattern.lift p σ`
(with `Subst.Lemmas.agree_front` for a signature with more parameters and buffers in front).

**What a program that is assembled from a pattern uses** (`AccessPattern.Lemmas.Computes`, for
`h : p.Computes r encI encJ c`):

* *the forward launch* (the work item of the item `i` loads its slots and stores one value per slot at
  `i * slots + k`): `h.eval_fcount`, `h.eval_fwd`, `read_fwd` (the load of a buffer of reals at the index of a
  slot is the forward term `Rel.fterm` of the relation), and `Rel.Lemmas.slotPos_inj` with `h.fcount_le` (the
  positions of the slots of the items are different);
* *the transposed gather* (the work item of the source `j` adds the entries of the slot buffer that its backward
  slots name): `h.eval_bcount`, `h.eval_bwd`, `read_bwd` (the load of the slot buffer at the position of a
  backward slot is the backward term `Rel.bterm`), so the sum of the loads is the sum that
  `Rel.Lemmas.Transposed.sum_eq` turns into the sum over the forward slots;
* *one launch that recomputes* (the work item of `j` evaluates the forward index of another item):
  `eval_bwd_some`, `slot_lt`, `Rel.Lemmas.encSlot_tdiv`, `encSlot_tmod` (the item and the slot from the
  position), `eval_fwd_of_bwd` (the forward index of the pair that a backward slot names is `j`).

**The loads** (`AccessPattern.Lemmas.ReadsOnly`): `loads_fcount`, `loads_fwd`, `loads_bcount`, `loads_bwd` give
`Expr.Loads P` of the expressions of a pattern from the buffers it reads, for the propositions about loads
(`Stmt.StepInPlace`, in bounds); `mono`.

**The building blocks** (`Expr.Lemmas`): `eval_slotCase`, `eval_shiftOk`, `eval_shiftVal`, `eval_shiftFlatN`;
and the arithmetic of the grid shift on row-major positions (`Rel.Lemmas`): `shiftFlatN_encN`, `encPt_pair`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Encodings -/

namespace Rel

variable {I J : Type}

/-- The index of a source. -/
@[simp] theorem Lemmas.encSrc_some (encJ : J → Nat) (j : J) : encSrc encJ (some j) = (encJ j : Int) := rfl

/-- The index of nothing. -/
@[simp] theorem Lemmas.encSrc_none (encJ : J → Nat) : encSrc encJ none = -1 := rfl

/-- The position of a pair in a slot buffer. -/
@[simp] theorem Lemmas.encSlot_some (encI : I → Nat) (s : Nat) (i : I) (k : Nat) :
    encSlot encI s (some (i, k)) = ((encI i * s + k : Nat) : Int) := rfl

/-- The position of nothing. -/
@[simp] theorem Lemmas.encSlot_none (encI : I → Nat) (s : Nat) : encSlot encI s none = -1 := rfl

/-- **The item of a position in a slot buffer**: the quotient by the number of slots. -/
theorem Lemmas.encSlot_tdiv (encI : I → Nat) (s : Nat) (i : I) (k : Nat) (hk : k < s) :
    (encSlot encI s (some (i, k))).tdiv (s : Int) = (encI i : Int) :=
  Internal.tdiv_mul_add (encI i) s k hk

/-- **The slot of a position in a slot buffer**: the remainder by the number of slots. -/
theorem Lemmas.encSlot_tmod (encI : I → Nat) (s : Nat) (i : I) (k : Nat) (hk : k < s) :
    (encSlot encI s (some (i, k))).tmod (s : Int) = (k : Int) :=
  Internal.tmod_mul_add (encI i) s k hk

/-- **The positions of the slots of the items are different**: a position in a slot buffer determines the item
and the slot. -/
theorem Lemmas.slotPos_inj {s a k a' k' : Nat} (hk : k < s) (hk' : k' < s) (h : a * s + k = a' * s + k') :
    a = a' ∧ k = k' := by
  have h1 : (a * s + k) / s = (a' * s + k') / s := by rw [h]
  have h2 : (a * s + k) % s = (a' * s + k') % s := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_comm,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk', Nat.zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hk'] at h2
  exact ⟨h1, h2⟩

/-- The identity relation is a relation with its transpose. -/
theorem Lemmas.identity_transposed (I : Type) : (identity I).Transposed :=
  Lemmas.ofSlots_transposed _ _ _ fun _ _ i j => by
    simp only [Option.some.injEq]
    exact eq_comm

/-- **The grid shift on row-major positions is the grid shift on multi-indices**, encoded: `Rel.shiftFlatN` at
the position of the multi-index `i` is the position of `i + off`, or `-1` when it is outside. -/
theorem Lemmas.shiftFlatN_encN {d : Nat} (n m : Fin d → Nat) (off : Fin d → Int) (i : (a : Fin d) → Fin (n a)) :
    shiftFlatN (fun a => (n a : Int)) (fun a => (m a : Int)) off (encN n i : Int)
      = encSrc (encN m) (shiftAxes m off fun a => (i a).val) :=
  Internal.shiftFlatN_encN n m off i

/-- The row-major position of a point of a grid with two axes is the row-major position of its multi-index. -/
theorem Lemmas.encPt_pair {ny : Nat} (nx : Nat) (i : Fin ny × Fin nx) :
    encPt nx i = encN (pair2 ny nx) (pairEquiv ny nx i) := by
  show i.1.val * nx + i.2.val = (0 * ny + i.1.val) * nx + i.2.val
  rw [Nat.zero_mul, Nat.zero_add]

/-- The row-major position of a point of a line is the point. -/
theorem Lemmas.encN_line (n : Nat) (i : Fin n) : encN (fun _ : Fin 1 => n) (lineEquiv n i) = i.val := by
  simp [encN, lineEquiv]

/-- The row-major position of the point of a row-major position is the position. -/
theorem Lemmas.encPt_grid (ny nx : Nat) (i : Fin (ny * nx)) : encPt nx (gridEquiv ny nx i) = i.val := by
  show (finProdFinEquiv.symm i).1.val * nx + (finProdFinEquiv.symm i).2.val = i.val
  simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
  exact Nat.div_add_mod' i.val nx

/-- **The row-major position of the multi-index of a row-major position is the position**, for any number of
axes: `Rel.flatEquivN` is the inverse of `Rel.encN`. -/
theorem Lemmas.encN_flat : ∀ {d : Nat} (n : Fin d → Nat) (i : Fin (sizeN n)), encN n (flatEquivN n i) = i.val
  | 0, _, i => (Nat.lt_one_iff.mp i.isLt).symm
  | d + 1, n, i => by
    have e1 : (fun a : Fin d => flatEquivN n i a.castSucc)
        = flatEquivN (fun a => n a.castSucc) (finProdFinEquiv.symm i).1 :=
      funext fun a => Fin.snoc_castSucc (α := fun a => Fin (n a)) _ _ a
    have e2 : flatEquivN n i (Fin.last d) = (finProdFinEquiv.symm i).2 :=
      Fin.snoc_last (α := fun a => Fin (n a)) _ _
    show encN (fun a => n a.castSucc) (fun a => flatEquivN n i a.castSucc) * n (Fin.last d)
      + (flatEquivN n i (Fin.last d)).val = i.val
    rw [e1, e2, Lemmas.encN_flat]
    exact Lemmas.encPt_grid (sizeN fun a => n a.castSucc) (n (Fin.last d)) i

/-- **The row-major position of a point of a grid is its position in the index type of `R^[ny, nx]`**
(`IndexType.toFin` of a pair is row-major). -/
theorem Lemmas.encPt_eq_toFin {ny : Nat} (nx : Nat) (i : Fin ny × Fin nx) :
    encPt nx i = (NumLean.IndexType.toFin i).val :=
  (NumLean.IndexType.val_toFin_pair i.1 i.2).symm

end Rel

section Model

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- A load at `-1` is zero: "nothing" reads nothing. -/
theorem Rel.Lemmas.read_neg_one {τ : Ty} (b : BufView R τ) : b.read (-1) = τ.zero := by
  unfold BufView.read
  exact ite_eq_right fun h => absurd h.1 (by decide)

/-- **A load at the index of an optional source**: the element at the source, or zero for nothing. -/
theorem Rel.Lemmas.read_encSrc {J : Type} {τ : Ty} (b : BufView R τ) (encJ : J → Nat) (o : Option J) :
    b.read (Rel.encSrc encJ o) = match o with
      | some j => b.read (encJ j : Int)
      | none => τ.zero := by
  cases o with
  | some j => rfl
  | none => exact Rel.Lemmas.read_neg_one b

/-- **A load at the position of an optional pair in a slot buffer**: the element of the pair, or zero for
nothing. -/
theorem Rel.Lemmas.read_encSlot {I : Type} {τ : Ty} (b : BufView R τ) (encI : I → Nat) (s : Nat)
    (o : Option (I × Nat)) :
    b.read (Rel.encSlot encI s o) = match o with
      | some p => b.read ((encI p.1 * s + p.2 : Nat) : Int)
      | none => τ.zero := by
  cases o with
  | some p => rfl
  | none => exact Rel.Lemmas.read_neg_one b

/-! ### The building blocks -/

/-- **The value chosen by a slot**: `f q` when the slot evaluates to `q < s`. -/
theorem Expr.Lemmas.eval_slotCase {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) (s : Nat) (f : Fin s → Expr S Γ .int)
    (k : Expr S Γ .int) (q : Fin s) (hk : k.eval c ρ = (q.val : Int)) :
    (Expr.slotCase s f k).eval c ρ = (f q).eval c ρ :=
  Expr.Internal.eval_slotCase c ρ s f k q hk

/-- The value of `Expr.shiftOk`: `Rel.shiftOkZ` of the values. -/
theorem Expr.Lemmas.eval_shiftOk {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) {d : Nat}
    (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int) :
    (Expr.shiftOk n m off g).eval c ρ
      = Rel.shiftOkZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ) (g.eval c ρ) :=
  Expr.Internal.eval_shiftOk c ρ n m off g

/-- The value of `Expr.shiftVal`: `Rel.shiftValZ` of the values. -/
theorem Expr.Lemmas.eval_shiftVal {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) {d : Nat}
    (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int) :
    (Expr.shiftVal n m off g).eval c ρ
      = Rel.shiftValZ (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ) (g.eval c ρ) :=
  Expr.Internal.eval_shiftVal c ρ n m off g

/-- **The value of `Expr.shiftFlatN`**: `Rel.shiftFlatN` of the values. -/
theorem Expr.Lemmas.eval_shiftFlatN {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) {d : Nat}
    (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int) :
    (Expr.shiftFlatN n m off g).eval c ρ
      = Rel.shiftFlatN (fun a => (n a).eval c ρ) (fun a => (m a).eval c ρ) (fun a => (off a).eval c ρ)
          (g.eval c ρ) :=
  Expr.Internal.eval_shiftFlatN c ρ n m off g

namespace AccessPattern

/-! ### The instances -/

/-- **The identity pattern computes the identity relation**, for every numbering `encI` of the items, in every
context. -/
theorem Lemmas.identity_computes {I : Type} (encI : I → Nat) (c : Ctx R S) :
    (identity S).Computes (Rel.identity I) encI encI c :=
  Internal.identity_computes encI c

/-- The identity pattern reads no buffer. -/
theorem Lemmas.identity_readsOnly : (identity S).ReadsOnly [] := Internal.identity_readsOnly

/-- **The grid shift pattern computes `Rel.shiftN`**, with the nodes of the two grids numbered row-major
(`Rel.encN`), in every context in which the extents and the offsets evaluate to those of the relation (among any
locals). -/
theorem Lemmas.shiftN_computes {d : Nat} (nE mE : Fin d → IntExpr S) (s : Nat) (offE : Fin s → Fin d → IntExpr S)
    (n m : Fin d → Nat) (off : Nat → Fin d → Int) (c : Ctx R S)
    (hn : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (nE a (Γ := Γ)).eval c ρ = (n a : Int))
    (hm : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (mE a (Γ := Γ)).eval c ρ = (m a : Int))
    (hoff : ∀ (q : Fin s) (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (offE q a (Γ := Γ)).eval c ρ = off q.val a) :
    (shiftN nE mE s offE).Computes (Rel.shiftN n m s off) (Rel.encN n) (Rel.encN m) c :=
  Internal.shiftN_computes nE mE s offE n m off c hn hm hoff

/-- The grid shift pattern reads no buffer, when its extents and offsets read none. -/
theorem Lemmas.shiftN_readsOnly {d : Nat} (nE mE : Fin d → IntExpr S) (s : Nat) (offE : Fin s → Fin d → IntExpr S)
    (hn : ∀ (a : Fin d) {Γ : List Ty}, (nE a (Γ := Γ)).loadBufs = [])
    (hm : ∀ (a : Fin d) {Γ : List Ty}, (mE a (Γ := Γ)).loadBufs = [])
    (hoff : ∀ (q : Fin s) (a : Fin d) {Γ : List Ty}, (offE q a (Γ := Γ)).loadBufs = []) :
    (shiftN nE mE s offE).ReadsOnly [] :=
  Internal.shiftN_readsOnly nE mE s offE hn hm hoff

/-- **The grid shift pattern with two axes computes `Rel.shift2`**, over the index types of NumLean's
`R^[ny, nx]` and `R^[my, mx]` with the points numbered row-major (`Rel.encPt`), in every context in which the
extents and the offsets evaluate to those of the relation. -/
theorem Lemmas.shift2_computes (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (ny nx my mx : Nat) (off : Nat → Int × Int) (c : Ctx R S)
    (hny : ∀ {Γ : List Ty} (ρ : Env R Γ), (nyE (Γ := Γ)).eval c ρ = (ny : Int))
    (hnx : ∀ {Γ : List Ty} (ρ : Env R Γ), (nxE (Γ := Γ)).eval c ρ = (nx : Int))
    (hmy : ∀ {Γ : List Ty} (ρ : Env R Γ), (myE (Γ := Γ)).eval c ρ = (my : Int))
    (hmx : ∀ {Γ : List Ty} (ρ : Env R Γ), (mxE (Γ := Γ)).eval c ρ = (mx : Int))
    (hdy : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dyE q (Γ := Γ)).eval c ρ = (off q.val).1)
    (hdx : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dxE q (Γ := Γ)).eval c ρ = (off q.val).2) :
    (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2 ny nx my mx s off) (Rel.encPt nx) (Rel.encPt mx) c :=
  Internal.computes_relabel
    (Lemmas.shiftN_computes (d := 2) _ _ s _ (Rel.pair2 ny nx) (Rel.pair2 my mx)
      (fun k => Rel.pair2 (off k).1 (off k).2) c
      (fun a {_} ρ => match a with | ⟨0, _⟩ => hny ρ | ⟨1, _⟩ => hnx ρ)
      (fun a {_} ρ => match a with | ⟨0, _⟩ => hmy ρ | ⟨1, _⟩ => hmx ρ)
      (fun q a {_} ρ => match a with | ⟨0, _⟩ => hdy q ρ | ⟨1, _⟩ => hdx q ρ))
    (Rel.pairEquiv ny nx) (Rel.pairEquiv my mx) (Rel.encPt nx) (Rel.encPt mx) (Rel.Lemmas.encPt_pair nx)
    (Rel.Lemmas.encPt_pair mx)

/-- The grid shift pattern with two axes reads no buffer, when its extents and offsets read none. -/
theorem Lemmas.shift2_readsOnly (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (hny : ∀ {Γ : List Ty}, (nyE (Γ := Γ)).loadBufs = []) (hnx : ∀ {Γ : List Ty}, (nxE (Γ := Γ)).loadBufs = [])
    (hmy : ∀ {Γ : List Ty}, (myE (Γ := Γ)).loadBufs = []) (hmx : ∀ {Γ : List Ty}, (mxE (Γ := Γ)).loadBufs = [])
    (hdy : ∀ (q : Fin s) {Γ : List Ty}, (dyE q (Γ := Γ)).loadBufs = [])
    (hdx : ∀ (q : Fin s) {Γ : List Ty}, (dxE q (Γ := Γ)).loadBufs = []) :
    (shift2 nyE nxE myE mxE s dyE dxE).ReadsOnly [] :=
  Internal.shift2_readsOnly nyE nxE myE mxE s dyE dxE hny hnx hmy hmx hdy hdx

/-- **The table pattern computes `Rel.table` of the contents of its three buffers**, with the items and the
sources numbered by themselves, in every context in which the buffers satisfy `Rel.TableOk` and the two numbers
evaluate to the numbers of items and of sources. -/
theorem Lemmas.table_computes (s : Nat) (mE nE : IntExpr S) (conn ptr items : Var S.bufs .int) (m n : Nat)
    (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (n : Int))
    (hok : Rel.TableOk m s n (fun p => (c.bufs.get conn).read (p : Int)) (fun j => (c.bufs.get ptr).read (j : Int))
      (fun q => (c.bufs.get items).read (q : Int))) :
    (table s mE nE conn ptr items).Computes
      (Rel.table m s n (fun p => (c.bufs.get conn).read (p : Int)) (fun j => (c.bufs.get ptr).read (j : Int))
        (fun q => (c.bufs.get items).read (q : Int))) Fin.val Fin.val c :=
  Internal.table_computes s mE nE conn ptr items m n c hm hn hok

/-- The table pattern reads its three buffers only, when the two numbers read none. -/
theorem Lemmas.table_readsOnly (s : Nat) (mE nE : IntExpr S) (conn ptr items : Var S.bufs .int)
    (hm : ∀ {Γ : List Ty}, (mE (Γ := Γ)).loadBufs = []) (hn : ∀ {Γ : List Ty}, (nE (Γ := Γ)).loadBufs = []) :
    (table s mE nE conn ptr items).ReadsOnly [conn.idx, ptr.idx, items.idx] :=
  Internal.table_readsOnly s mE nE conn ptr items hm hn

/-- **The table pattern computes the relation of a `Table` that passes its check**, in every context whose
three buffers are the buffers of the table (`Table.connBuf?`, `ptrBuf?`, `itemsBuf?`). -/
theorem Lemmas.table_computes_of_check {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (t : Table)
    (h : t.check = true) {connB ptrB itemsB : AnyBuf R .int} (hc : t.connBuf? = some connB)
    (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) (mE nE : IntExpr S)
    (conn ptr items : Var S.bufs .int) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (t.m : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (t.n : Int))
    (ec : c.bufs.get conn = connB.view) (ep : c.bufs.get ptr = ptrB.view) (ei : c.bufs.get items = itemsB.view) :
    (table t.s mE nE conn ptr items).Computes (Rel.table t.m t.s t.n connB.entry ptrB.entry itemsB.entry)
      Fin.val Fin.val c := by
  have hok := Table.Lemmas.tableOk_bufs t h hc hp hi
  have key := Lemmas.table_computes t.s mE nE conn ptr items t.m t.n c hm hn (by rw [ec, ep, ei]; exact hok)
  rw [ec, ep, ei] at key
  exact key

/-! ### Consequences of `Computes` -/

variable {I J : Type} {p : AccessPattern S} {r : Rel I J} {encI : I → Nat} {encJ : J → Nat} {c : Ctx R S}

/-- The slot of a pair that a backward slot names is a slot of the slot buffer. -/
theorem Lemmas.Computes.slot_lt (h : p.Computes r encI encJ c) {j : J} {k' : Nat} {i : I} {k : Nat}
    (hk' : k' < r.bcount j) (hb : r.bwd j k' = some (i, k)) : k < p.slots :=
  Nat.lt_of_lt_of_le (h.transposed.sound j k' i k hk' hb).1 (h.fcount_le i)

/-- **The position that a backward slot computes, when it names the pair `(i, k)`**: `encI i * slots + k`. -/
theorem Lemmas.Computes.eval_bwd_some (h : p.Computes r encI encJ c) {Γ : List Ty} (ρ : Env R Γ)
    (je ke : Expr S Γ .int) {j : J} {k' : Nat} {i : I} {k : Nat} (hj : je.eval c ρ = (encJ j : Int))
    (hk : ke.eval c ρ = (k' : Int)) (hk' : k' < r.bcount j) (hb : r.bwd j k' = some (i, k)) :
    (p.bwd je ke).eval c ρ = ((encI i * p.slots + k : Nat) : Int) := by
  rw [h.eval_bwd ρ je ke j k' hj hk hk', hb]
  rfl

/-- **The forward index of the pair that a backward slot of `j` names is `j`**: what a work item of the source
`j` gets when it evaluates the forward index of the item `i` and the slot `k` it found. -/
theorem Lemmas.Computes.eval_fwd_of_bwd (h : p.Computes r encI encJ c) {Γ : List Ty} (ρ : Env R Γ)
    (ie ke : Expr S Γ .int) {j : J} {k' : Nat} {i : I} {k : Nat} (hi : ie.eval c ρ = (encI i : Int))
    (hk : ke.eval c ρ = (k : Int)) (hk' : k' < r.bcount j) (hb : r.bwd j k' = some (i, k)) :
    (p.fwd ie ke).eval c ρ = (encJ j : Int) := by
  obtain ⟨hlt, hf⟩ := h.transposed.sound j k' i k hk' hb
  rw [h.eval_fwd ρ ie ke i k hi hk hlt, hf]
  rfl

/-- **The load of a buffer of reals at the index of a forward slot is the forward term of the relation**
(`Rel.fterm`): the entry at the source that the slot reads, zero for nothing. -/
theorem Lemmas.Computes.read_fwd (h : p.Computes r encI encJ c) (x : BufView R .real) {Γ : List Ty}
    (ρ : Env R Γ) (ie ke : Expr S Γ .int) (i : I) (k : Nat) (hi : ie.eval c ρ = (encI i : Int))
    (hk : ke.eval c ρ = (k : Int)) (hlt : k < r.fcount i) :
    x.read ((p.fwd ie ke).eval c ρ) = r.fterm (fun _ _ j => x.read (encJ j : Int)) i k := by
  rw [h.eval_fwd ρ ie ke i k hi hk hlt, Rel.Lemmas.read_encSrc]
  unfold Rel.fterm
  cases r.fwd i k <;> rfl

/-- **The load of a slot buffer of reals at the position of a backward slot is the backward term of the
relation** (`Rel.bterm`): the entry of the pair that the slot names, zero for nothing. -/
theorem Lemmas.Computes.read_bwd (h : p.Computes r encI encJ c) (w : BufView R .real) {Γ : List Ty}
    (ρ : Env R Γ) (je ke : Expr S Γ .int) (j : J) (k' : Nat) (hj : je.eval c ρ = (encJ j : Int))
    (hk : ke.eval c ρ = (k' : Int)) (hlt : k' < r.bcount j) :
    w.read ((p.bwd je ke).eval c ρ)
      = r.bterm (fun i k _ => w.read ((encI i * p.slots + k : Nat) : Int)) j k' := by
  rw [h.eval_bwd ρ je ke j k' hj hk hlt, Rel.Lemmas.read_encSlot]
  unfold Rel.bterm
  cases r.bwd j k' <;> rfl

/-! ### The loads of a pattern -/

/-- A pattern that reads some buffers only reads those of a longer list only. -/
theorem Lemmas.ReadsOnly.mono {bufs bufs' : List Nat} (h : p.ReadsOnly bufs) (hsub : ∀ b ∈ bufs, b ∈ bufs') :
    p.ReadsOnly bufs' where
  fcount i b hb := (h.fcount i b hb).imp_right (hsub b)
  fwd i k b hb := (h.fwd i k b hb).imp_right fun h' => h'.imp_right (hsub b)
  bcount j b hb := (h.bcount j b hb).imp_right (hsub b)
  bwd j k b hb := (h.bwd j k b hb).imp_right fun h' => h'.imp_right (hsub b)

/-- The loads of the number of slots satisfy a condition that holds of the buffers of the pattern and of its
argument. -/
theorem Lemmas.ReadsOnly.loads_fcount {bufs : List Nat} (h : p.ReadsOnly bufs)
    {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {Γ : List Ty} (ρ : Env R Γ) (i : Expr S Γ .int)
    (hP : ∀ {σ : Ty} (b : Var S.bufs σ) (x : Int), b.idx ∈ i.loadBufs ∨ b.idx ∈ bufs → P b x) :
    (p.fcount i).Loads P c ρ :=
  Expr.Lemmas.loads_of_mem ρ _ fun b x hm => hP b x (h.fcount i _ hm)

/-- **The loads of the forward index satisfy a condition that holds of the buffers of the pattern and of its
arguments.** -/
theorem Lemmas.ReadsOnly.loads_fwd {bufs : List Nat} (h : p.ReadsOnly bufs)
    {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {Γ : List Ty} (ρ : Env R Γ) (i k : Expr S Γ .int)
    (hP : ∀ {σ : Ty} (b : Var S.bufs σ) (x : Int), b.idx ∈ i.loadBufs ∨ b.idx ∈ k.loadBufs ∨ b.idx ∈ bufs → P b x) :
    (p.fwd i k).Loads P c ρ :=
  Expr.Lemmas.loads_of_mem ρ _ fun b x hm => hP b x (h.fwd i k _ hm)

/-- The loads of the number of backward slots satisfy a condition that holds of the buffers of the pattern and
of its argument. -/
theorem Lemmas.ReadsOnly.loads_bcount {bufs : List Nat} (h : p.ReadsOnly bufs)
    {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {Γ : List Ty} (ρ : Env R Γ) (j : Expr S Γ .int)
    (hP : ∀ {σ : Ty} (b : Var S.bufs σ) (x : Int), b.idx ∈ j.loadBufs ∨ b.idx ∈ bufs → P b x) :
    (p.bcount j).Loads P c ρ :=
  Expr.Lemmas.loads_of_mem ρ _ fun b x hm => hP b x (h.bcount j _ hm)

/-- **The loads of the backward position satisfy a condition that holds of the buffers of the pattern and of
its arguments.** -/
theorem Lemmas.ReadsOnly.loads_bwd {bufs : List Nat} (h : p.ReadsOnly bufs)
    {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {Γ : List Ty} (ρ : Env R Γ) (j k : Expr S Γ .int)
    (hP : ∀ {σ : Ty} (b : Var S.bufs σ) (x : Int), b.idx ∈ j.loadBufs ∨ b.idx ∈ k.loadBufs ∨ b.idx ∈ bufs → P b x) :
    (p.bwd j k).Loads P c ρ :=
  Expr.Lemmas.loads_of_mem ρ _ fun b x hm => hP b x (h.bwd j k _ hm)

end AccessPattern

/-! ### Flat tensors, tensors over an index type, another signature -/

namespace AccessPattern

/-- **A pattern that computes a relation computes the renamed relation**, with the items numbered by `encI` and
the sources by `encJ`, when these are the numberings of `r` after the renaming. -/
theorem Lemmas.Computes.relabel {I J I' J' : Type} {p : AccessPattern S} {r : KernelLang.Rel I' J'}
    {encI' : I' → Nat} {encJ' : J' → Nat} {c : Ctx R S} (h : p.Computes r encI' encJ' c) (eI : I ≃ I')
    (eJ : J ≃ J') (encI : I → Nat) (encJ : J → Nat) (hI : ∀ i, encI i = encI' (eI i))
    (hJ : ∀ j, encJ j = encJ' (eJ j)) : p.Computes (r.relabel eI eJ) encI encJ c :=
  Internal.computes_relabel h eI eJ encI encJ hI hJ

/-- **A pattern that computes a relation on flat positions computes it between the index types of two tensors**
(`Rel.onIndex`), numbered row-major by `IndexType.toFin`: the form for tensors `Tensor R I`, `Tensor R J`
(`R^[ny, nx]`, any number of axes) of the flat instances `shift1D_computes`, `shift2Flat_computes`,
`shiftNFlat_computes`, `table_computes_of_check`, `block_computes`. -/
theorem Lemmas.Computes.onIndex {nI nJ nI' nJ' : Nat} {p : AccessPattern S}
    {r : KernelLang.Rel (Fin nI') (Fin nJ')} {c : Ctx R S} (h : p.Computes r Fin.val Fin.val c) (I J : Type)
    [IndexType I nI] [IndexType J nJ] (hI : nI = nI') (hJ : nJ = nJ') :
    p.Computes (r.onIndex I J hI hJ) (fun i => (IndexType.toFin i).val) (fun j => (IndexType.toFin j).val) c :=
  Internal.computes_relabel h _ _ _ _ (fun _ => rfl) (fun _ => rfl)

/-- **The grid shift with one axis computes the stencil on a line**, with the points numbered by themselves:
the flat form of `shiftN_computes`. -/
theorem Lemmas.shift1D_computes (nE mE : IntExpr S) (s : Nat) (offE : Fin s → IntExpr S) (n m : Nat)
    (off : Nat → Int) (c : Ctx R S)
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (n : Int))
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (m : Int))
    (hoff : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (offE q (Γ := Γ)).eval c ρ = off q.val) :
    (shiftN (d := 1) (fun _ => nE) (fun _ => mE) s (fun q _ => offE q)).Computes (Rel.shift1D n m s off)
      Fin.val Fin.val c :=
  Lemmas.Computes.relabel
    (Lemmas.shiftN_computes (d := 1) (fun _ => nE) (fun _ => mE) s (fun q _ => offE q) (fun _ => n) (fun _ => m)
      (fun k _ => off k) c (fun _ _ ρ => hn ρ) (fun _ _ ρ => hm ρ) (fun q _ _ ρ => hoff q ρ))
    (Rel.lineEquiv n) (Rel.lineEquiv m) Fin.val Fin.val (fun i => (Rel.Lemmas.encN_line n i).symm)
    (fun j => (Rel.Lemmas.encN_line m j).symm)

/-- **The grid shift with two axes computes the stencil on row-major positions**: the flat form of
`shift2_computes`. -/
theorem Lemmas.shift2Flat_computes (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (ny nx my mx : Nat) (off : Nat → Int × Int) (c : Ctx R S)
    (hny : ∀ {Γ : List Ty} (ρ : Env R Γ), (nyE (Γ := Γ)).eval c ρ = (ny : Int))
    (hnx : ∀ {Γ : List Ty} (ρ : Env R Γ), (nxE (Γ := Γ)).eval c ρ = (nx : Int))
    (hmy : ∀ {Γ : List Ty} (ρ : Env R Γ), (myE (Γ := Γ)).eval c ρ = (my : Int))
    (hmx : ∀ {Γ : List Ty} (ρ : Env R Γ), (mxE (Γ := Γ)).eval c ρ = (mx : Int))
    (hdy : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dyE q (Γ := Γ)).eval c ρ = (off q.val).1)
    (hdx : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dxE q (Γ := Γ)).eval c ρ = (off q.val).2) :
    (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2Flat ny nx my mx s off) Fin.val Fin.val c :=
  Lemmas.Computes.relabel
    (Lemmas.shift2_computes nyE nxE myE mxE s dyE dxE ny nx my mx off c hny hnx hmy hmx hdy hdx)
    (Rel.gridEquiv ny nx) (Rel.gridEquiv my mx) Fin.val Fin.val (fun i => (Rel.Lemmas.encPt_grid ny nx i).symm)
    (fun j => (Rel.Lemmas.encPt_grid my mx j).symm)

/-- **The grid shift with any number of axes computes the stencil on row-major positions**
(`Rel.shiftNFlat`, between `Fin (Rel.sizeN n)` and `Fin (Rel.sizeN m)`): the flat form of `shiftN_computes`. -/
theorem Lemmas.shiftNFlat_computes {d : Nat} (nE mE : Fin d → IntExpr S) (s : Nat)
    (offE : Fin s → Fin d → IntExpr S) (n m : Fin d → Nat) (off : Nat → Fin d → Int) (c : Ctx R S)
    (hn : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (nE a (Γ := Γ)).eval c ρ = (n a : Int))
    (hm : ∀ (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (mE a (Γ := Γ)).eval c ρ = (m a : Int))
    (hoff : ∀ (q : Fin s) (a : Fin d) {Γ : List Ty} (ρ : Env R Γ), (offE q a (Γ := Γ)).eval c ρ = off q.val a) :
    (shiftN nE mE s offE).Computes (Rel.shiftNFlat n m s off) Fin.val Fin.val c :=
  Lemmas.Computes.relabel (Lemmas.shiftN_computes nE mE s offE n m off c hn hm hoff) (Rel.flatEquivN n)
    (Rel.flatEquivN m) Fin.val Fin.val (fun i => (Rel.Lemmas.encN_flat n i).symm)
    (fun j => (Rel.Lemmas.encN_flat m j).symm)

/-- **The grid shift pattern with two axes computes `Rel.shift2` between the index types of `R^[ny, nx]` and
`R^[my, mx]`**, numbered by `IndexType.toFin`: `shift2_computes` with the numbering of the tensors. -/
theorem Lemmas.shift2_computes_toFin (nyE nxE myE mxE : IntExpr S) (s : Nat) (dyE dxE : Fin s → IntExpr S)
    (ny nx my mx : Nat) (off : Nat → Int × Int) (c : Ctx R S)
    (hny : ∀ {Γ : List Ty} (ρ : Env R Γ), (nyE (Γ := Γ)).eval c ρ = (ny : Int))
    (hnx : ∀ {Γ : List Ty} (ρ : Env R Γ), (nxE (Γ := Γ)).eval c ρ = (nx : Int))
    (hmy : ∀ {Γ : List Ty} (ρ : Env R Γ), (myE (Γ := Γ)).eval c ρ = (my : Int))
    (hmx : ∀ {Γ : List Ty} (ρ : Env R Γ), (mxE (Γ := Γ)).eval c ρ = (mx : Int))
    (hdy : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dyE q (Γ := Γ)).eval c ρ = (off q.val).1)
    (hdx : ∀ (q : Fin s) {Γ : List Ty} (ρ : Env R Γ), (dxE q (Γ := Γ)).eval c ρ = (off q.val).2) :
    (shift2 nyE nxE myE mxE s dyE dxE).Computes (Rel.shift2 ny nx my mx s off)
      (fun i : Fin ny × Fin nx => (IndexType.toFin i).val) (fun j : Fin my × Fin mx => (IndexType.toFin j).val) c := by
  have key := Lemmas.shift2_computes nyE nxE myE mxE s dyE dxE ny nx my mx off c hny hnx hmy hmx hdy hdx
  have eI : Rel.encPt nx (ny := ny) = fun i => (IndexType.toFin i).val := funext (Rel.Lemmas.encPt_eq_toFin nx)
  have eJ : Rel.encPt mx (ny := my) = fun j => (IndexType.toFin j).val := funext (Rel.Lemmas.encPt_eq_toFin mx)
  rw [eI, eJ] at key
  exact key

/-- **The table pattern with `s` slots computes the relation of a checked `Table` with rows of `s` slots**:
`table_computes_of_check` for a pattern whose number of slots is a number of the program (the local function
has that many slot values), and a table that has it. -/
theorem Lemmas.table_computes_of_slots {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (t : Table)
    (h : t.check = true) (s : Nat) (hs : t.s = s) {connB ptrB itemsB : AnyBuf R .int} (hc : t.connBuf? = some connB)
    (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) (mE nE : IntExpr S)
    (conn ptr items : Var S.bufs .int) (c : Ctx R S)
    (hm : ∀ {Γ : List Ty} (ρ : Env R Γ), (mE (Γ := Γ)).eval c ρ = (t.m : Int))
    (hn : ∀ {Γ : List Ty} (ρ : Env R Γ), (nE (Γ := Γ)).eval c ρ = (t.n : Int))
    (ec : c.bufs.get conn = connB.view) (ep : c.bufs.get ptr = ptrB.view) (ei : c.bufs.get items = itemsB.view) :
    (table s mE nE conn ptr items).Computes (Rel.table t.m s t.n connB.entry ptrB.entry itemsB.entry)
      Fin.val Fin.val c := by
  subst hs
  exact Lemmas.table_computes_of_check t h hc hp hi mE nE conn ptr items c hm hn ec ep ei

/-- **The block pattern computes the block relation**, in every context. -/
theorem Lemmas.block_computes (m s : Nat) (c : Ctx R S) :
    (block S s).Computes (Rel.block m s) Fin.val Fin.val c :=
  Internal.block_computes m s c

/-- The block pattern reads no buffer. -/
theorem Lemmas.block_readsOnly (s : Nat) : (block S s).ReadsOnly [] where
  fcount _ _ hb := absurd hb List.not_mem_nil
  fwd i k _ hb := by
    rcases List.mem_append.mp hb with hb | hb
    · exact Or.inl ((List.append_nil i.loadBufs) ▸ hb)
    · exact Or.inr (Or.inl hb)
  bcount _ _ hb := absurd hb List.not_mem_nil
  bwd _ _ _ hb := Or.inl hb

/-- **A pattern in another signature computes what the pattern computes**: in a context `c'` that agrees with
`c` along the substitution (`Subst.Agree`; for a signature with more parameters and buffers in front:
`Subst.Lemmas.agree_front`), with the same relation and the same numberings. -/
theorem Lemmas.Computes.lift {I J : Type} {S' : Sig} {p : AccessPattern S} {r : KernelLang.Rel I J}
    {encI : I → Nat} {encJ : J → Nat} {c : Ctx R S} {c' : Ctx R S'} {σ : Subst S S' []}
    (h : p.Computes r encI encJ c) (ha : σ.Agree c c' ()) : (p.lift σ).Computes r encI encJ c' :=
  Internal.computes_lift h ha

omit [ROps R] [SmallTensorOps R Rt] in
/-- **A pattern in another signature loads from the renamed buffers of the pattern only**, and from the buffers
of the expressions of the parameters: `bufs'` has the position `(σ.buf b).idx` of every buffer `b` that the
pattern reads, and the buffers of the expressions of `σ` (`Subst.LoadsIn`; none for `Subst.front`,
`Subst.Lemmas.loadsIn_front`). -/
theorem Lemmas.ReadsOnly.lift {S' : Sig} {p : AccessPattern S} {bufs : List Nat} (h : p.ReadsOnly bufs)
    (σ : Subst S S' []) (bufs' : List Nat)
    (hbuf : ∀ {τ : Ty} (b : Var S.bufs τ), b.idx ∈ bufs → (σ.buf b).idx ∈ bufs')
    (hσ : σ.LoadsIn bufs') :
    (p.lift σ).ReadsOnly bufs' :=
  Internal.readsOnly_lift h σ bufs' hbuf hσ

end AccessPattern

end Model

end NumLean.KernelLang
