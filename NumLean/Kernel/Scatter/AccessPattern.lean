module

public import NumLean.Kernel.Scatter.Relation
public import NumLean.Kernel.IR.Subst

/-!
# Access patterns: the index maps of a relation as expressions

A relation `r : Rel I J` (`Scatter/Relation.lean`) is mathematics: `fcount`, `fwd`, `bcount`, `bwd` are Lean
functions. A program that reads its input through the relation, and the program that is its transpose, need the
four **as expressions of the kernel language**. An `AccessPattern S` is these four expressions, in the signature
`S`, with the item and the slot as argument expressions (not the position of the work item, not a loop variable):

* `fcount i`: the number of slots of the item `i`;
* `fwd i k`: the flat index that slot `k` of the item `i` reads, `-1` for nothing;
* `bcount j`: the number of backward slots of the source `j`;
* `bwd j k'`: the position `i * slots + k` in a buffer with `slots` entries per item of the pair `(i, k)` that
  the backward slot `k'` of `j` names, `-1` for nothing.

A load at `-1` is zero and a store at `-1` is dropped, so "nothing" needs no branch in a program.

**What the expressions compute** is `AccessPattern.Computes p r encI encJ c`: in the context `c`, for the flat
positions `encI i` and `encJ j` of the items and the sources, each expression evaluates to the field of `r`,
encoded (`Rel.encSrc`, `Rel.encSlot`); `r` is a relation with its transpose (`Rel.Transposed`); and an item has
at most `p.slots` slots. It is stated for one context because the relation may be data of the launch (a table in
buffers); the instances prove it for every context whose buffers and parameters hold the relation.
`AccessPattern.ReadsOnly p bufs` says, on the syntax, that the expressions load from the buffers `bufs` only
(and from what their arguments load).

Instances, with their theorems in `Scatter/AccessPatternLemmas.lean`:

* `AccessPattern.identity`: the item `i` reads the source `i` (`Rel.identity`);
* `AccessPattern.shiftN`: the grid shift for any number of axes (`Rel.shiftN`), with the extents of the two
  grids and the offsets of the slots given as expressions (literals, parameters, `Expr.dim`);
  `AccessPattern.shift2` is its case of two axes, for `Rel.shift2`;
* `AccessPattern.table`: a table in three buffers of integers, `conn`, `ptr` and `items` (`Rel.table`,
  `Table`);
* `AccessPattern.block`: the item `i` reads the `s` entries `i * s, …, i * s + s - 1` (`Rel.block`): a pattern
  written from its four expressions, as a user writes one.

**On flat tensors and on tensors over an index type.** The grid shifts compute relations over multi-indices and
points; `Rel.shift1D`, `Rel.shift2Flat`, `Rel.shiftNFlat` are the same relations on row-major positions
(`Fin n`, numbered by themselves: `shift1D_computes`, `shift2Flat_computes`, `shiftNFlat_computes`), and
`Rel.onIndex` moves a relation on positions to the index types of two tensors, numbered by `IndexType.toFin`
(`Computes.onIndex`; for `R^[ny, nx]` directly: `shift2_computes_toFin`).

**In another signature.** `AccessPattern.lift p σ` is the pattern `p` moved along a substitution
`σ : Subst S S' []` (more parameters and buffers in front: `Subst.front`): the pattern of a kernel in the
signatures of the programs that are assembled from it. `Computes.lift`, `ReadsOnly.lift`.

## A pattern of your own

Give the four expressions as functions of the argument expressions (they may mention any parameter or buffer of
`S`), and the number `slots`. The obligations are the fields of `AccessPattern.Computes`, for your relation `r`
and your flat numberings `encI`, `encJ`:

1. `transposed : r.Transposed` (for a relation given slot by slot: `Rel.Lemmas.ofSlots_transposed`);
2. `fcount_le : ∀ i, r.fcount i ≤ p.slots`;
3. `eval_fcount`, `eval_bcount`: the two counts evaluate to `r.fcount i` and `r.bcount j` when the argument
   evaluates to `encI i` and to `encJ j`;
4. `eval_fwd`: for `k < r.fcount i`, the value is `Rel.encSrc encJ (r.fwd i k)`: `encJ j` for `some j`, `-1` for
   nothing;
5. `eval_bwd`: for `k' < r.bcount j`, the value is `Rel.encSlot encI p.slots (r.bwd j k')`: `encI i * slots + k`
   for `some (i, k)`, `-1` for nothing.

The proofs are evaluations of your expressions (`simp [Expr.eval, …]`); `Expr.Lemmas.eval_slotCase`,
`eval_shiftOk`, `eval_shiftVal` evaluate the building blocks of this file. `AccessPattern.ReadsOnly` is proved by
`simp [Expr.loads]` on the expressions.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### Encodings -/

namespace Rel

variable {I J : Type}

/-- An optional source as a flat index: `-1` for nothing. -/
def encSrc (encJ : J → Nat) : Option J → Int
  | some j => (encJ j : Int)
  | none => -1

/-- An optional pair of an item and its slot as a position in a buffer with `s` entries per item:
`encI i * s + k`, and `-1` for nothing. -/
def encSlot (encI : I → Nat) (s : Nat) : Option (I × Nat) → Int
  | some (i, k) => ((encI i * s + k : Nat) : Int)
  | none => -1

/-- The row-major position of a multi-index in a grid with the extents `n` (the last axis runs fastest). -/
def encN : {d : Nat} → (n : Fin d → Nat) → ((a : Fin d) → Fin (n a)) → Nat
  | 0, _, _ => 0
  | d + 1, n, i =>
    encN (fun a => n a.castSucc) (fun a => i a.castSucc) * n (Fin.last d) + (i (Fin.last d)).val

/-- The row-major position of a point of a grid with rows of `nx` points. -/
def encPt (nx : Nat) {ny : Nat} (i : Fin ny × Fin nx) : Nat := i.1.val * nx + i.2.val

/-- **The identity relation**: the item `i` has one slot, which reads the source `i`. -/
def identity (I : Type) : Rel I I := ofSlots 1 (fun _ i => some i) (fun _ j => some j)

/-- The grid shift on row-major positions, whether the shifted point exists: `g` is a position in the grid with
the extents `n`; along every axis the index plus the offset is inside the extent `m`. -/
def shiftOkZ : {d : Nat} → (n m off : Fin d → Int) → Int → Bool
  | 0, _, _, _, _ => true
  | d + 1, n, m, off, g =>
    (decide (0 ≤ g.tmod (n (Fin.last d)) + off (Fin.last d)) &&
        decide (g.tmod (n (Fin.last d)) + off (Fin.last d) < m (Fin.last d))) &&
      shiftOkZ (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc) (g.tdiv (n (Fin.last d)))

/-- The grid shift on row-major positions, the position of the shifted point in the grid with the extents
`m`. -/
def shiftValZ : {d : Nat} → (n m off : Fin d → Int) → Int → Int
  | 0, _, _, _, _ => 0
  | d + 1, n, m, off, g =>
    shiftValZ (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc) (g.tdiv (n (Fin.last d)))
        * m (Fin.last d)
      + (g.tmod (n (Fin.last d)) + off (Fin.last d))

/-- **The grid shift on row-major positions, any number of axes**: the position in the grid with the extents `m`
of the point at the offset `off` from the point at the position `g` of the grid with the extents `n`, or `-1`
when that point is outside (or when `g` is negative: nothing stays nothing). `Rel.shiftFlat` is the case of two
axes. -/
def shiftFlatN {d : Nat} (n m off : Fin d → Int) (g : Int) : Int :=
  if 0 ≤ g ∧ shiftOkZ n m off g = true then shiftValZ n m off g else -1

end Rel

/-! ### The structure -/

/-- **An access pattern**: the index maps of a relation as expressions of the signature `S`, in both
directions. The item and the slot are argument expressions. See the module documentation. -/
structure AccessPattern (S : Sig) where
  /-- An item has at most `slots` slots: the position of the slot `k` of the item `i` in a slot buffer is
  `i * slots + k`. -/
  slots : Nat
  /-- The number of slots of the item `i`. -/
  fcount : {Γ : List Ty} → (i : Expr S Γ .int) → Expr S Γ .int
  /-- The flat index that slot `k` of the item `i` reads; `-1` for nothing. -/
  fwd : {Γ : List Ty} → (i k : Expr S Γ .int) → Expr S Γ .int
  /-- The number of backward slots of the source `j`. -/
  bcount : {Γ : List Ty} → (j : Expr S Γ .int) → Expr S Γ .int
  /-- The position `i * slots + k` of the pair `(i, k)` that the backward slot `k'` of the source `j` names;
  `-1` for nothing. -/
  bwd : {Γ : List Ty} → (j k' : Expr S Γ .int) → Expr S Γ .int

namespace AccessPattern

variable {S : Sig} {I J : Type}

/-- **The expressions of the pattern compute the relation `r`**, in the context `c`: with the items numbered by
`encI` and the sources by `encJ`, each expression evaluates to the field of `r`, encoded, when its arguments
evaluate to an item (a source) and a slot of it. `r` is a relation with its transpose, and an item has at most
`p.slots` slots. -/
structure Computes {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (p : AccessPattern S) (r : Rel I J) (encI : I → Nat) (encJ : J → Nat) (c : Ctx R S) : Prop where
  /-- The law of the relation. -/
  transposed : r.Transposed
  /-- An item has at most `p.slots` slots. -/
  fcount_le : ∀ i : I, r.fcount i ≤ p.slots
  /-- The number of slots of an item. -/
  eval_fcount : ∀ {Γ : List Ty} (ρ : Env R Γ) (ie : Expr S Γ .int) (i : I),
    ie.eval c ρ = (encI i : Int) → (p.fcount ie).eval c ρ = (r.fcount i : Int)
  /-- The index that a slot of an item reads. -/
  eval_fwd : ∀ {Γ : List Ty} (ρ : Env R Γ) (ie ke : Expr S Γ .int) (i : I) (k : Nat),
    ie.eval c ρ = (encI i : Int) → ke.eval c ρ = (k : Int) → k < r.fcount i →
      (p.fwd ie ke).eval c ρ = Rel.encSrc encJ (r.fwd i k)
  /-- The number of backward slots of a source. -/
  eval_bcount : ∀ {Γ : List Ty} (ρ : Env R Γ) (je : Expr S Γ .int) (j : J),
    je.eval c ρ = (encJ j : Int) → (p.bcount je).eval c ρ = (r.bcount j : Int)
  /-- The position of the pair that a backward slot of a source names. -/
  eval_bwd : ∀ {Γ : List Ty} (ρ : Env R Γ) (je ke : Expr S Γ .int) (j : J) (k' : Nat),
    je.eval c ρ = (encJ j : Int) → ke.eval c ρ = (k' : Int) → k' < r.bcount j →
      (p.bwd je ke).eval c ρ = Rel.encSlot encI p.slots (r.bwd j k')

/-- **The expressions of the pattern load from the buffers `bufs` only** (by position among the buffers of
`S`), and from what their arguments load. A statement about the syntax (`Expr.loads`): with
`Expr.Lemmas.loads_of_mem` it gives `Expr.Loads P` of the expressions for every condition `P` that holds of
these buffers and of the loads of the arguments. -/
structure ReadsOnly (p : AccessPattern S) (bufs : List Nat) : Prop where
  fcount : ∀ {Γ : List Ty} (i : Expr S Γ .int), ∀ b ∈ (p.fcount i).loads, b ∈ i.loads ∨ b ∈ bufs
  fwd : ∀ {Γ : List Ty} (i k : Expr S Γ .int), ∀ b ∈ (p.fwd i k).loads, b ∈ i.loads ∨ b ∈ k.loads ∨ b ∈ bufs
  bcount : ∀ {Γ : List Ty} (j : Expr S Γ .int), ∀ b ∈ (p.bcount j).loads, b ∈ j.loads ∨ b ∈ bufs
  bwd : ∀ {Γ : List Ty} (j k : Expr S Γ .int), ∀ b ∈ (p.bwd j k).loads, b ∈ j.loads ∨ b ∈ k.loads ∨ b ∈ bufs

end AccessPattern

/-! ### Building blocks -/

/-- An integer expression that is valid among any locals: a literal, a parameter, an extent of a buffer or of
the launch. The extents and offsets of a pattern are given in this form. -/
abbrev IntExpr (S : Sig) : Type 2 := {Γ : List Ty} → Expr S Γ .int

section Blocks

variable {S : Sig} {Γ : List Ty}

/-- **A value chosen by a slot**: `f k` for the slot `k < s` (an expression), as a chain of selections; `0` for
another `k`. The offsets of the slots of a stencil are chosen this way. -/
def Expr.slotCase (s : Nat) (f : Fin s → Expr S Γ .int) (k : Expr S Γ .int) : Expr S Γ .int :=
  (List.finRange s).foldr (fun a acc => .select (.icmp .eq k (.litInt (a.val : Int))) (f a) acc) (.litInt 0)

/-- Whether the grid shift of the row-major position `g` exists (`Rel.shiftOkZ`): the extents `n` of the grid of
`g`, the extents `m` of the other grid and the offsets `off`, per axis. -/
def Expr.shiftOk : {d : Nat} → (n m off : Fin d → Expr S Γ .int) → Expr S Γ .int → Expr S Γ .bool
  | 0, _, _, _, _ => .litBool true
  | d + 1, n, m, off, g =>
    .and
      (.and (.icmp .le (.litInt 0) (.ibin .add (.ibin .mod g (n (Fin.last d))) (off (Fin.last d))))
        (.icmp .lt (.ibin .add (.ibin .mod g (n (Fin.last d))) (off (Fin.last d))) (m (Fin.last d))))
      (Expr.shiftOk (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
        (.ibin .div g (n (Fin.last d))))

/-- The row-major position of the grid shift of the row-major position `g` (`Rel.shiftValZ`). -/
def Expr.shiftVal : {d : Nat} → (n m off : Fin d → Expr S Γ .int) → Expr S Γ .int → Expr S Γ .int
  | 0, _, _, _, _ => .litInt 0
  | d + 1, n, m, off, g =>
    .ibin .add
      (.ibin .mul
        (Expr.shiftVal (fun a => n a.castSucc) (fun a => m a.castSucc) (fun a => off a.castSucc)
          (.ibin .div g (n (Fin.last d))))
        (m (Fin.last d)))
      (.ibin .add (.ibin .mod g (n (Fin.last d))) (off (Fin.last d)))

/-- **The grid shift of a row-major position, any number of axes** (`Rel.shiftFlatN`): the position of the
point at the offsets `off` from the point at `g`, or `-1` when it is outside or `g` is negative. -/
def Expr.shiftFlatN {d : Nat} (n m off : Fin d → Expr S Γ .int) (g : Expr S Γ .int) : Expr S Γ .int :=
  .select (.and (.icmp .le (.litInt 0) g) (Expr.shiftOk n m off g)) (Expr.shiftVal n m off g) (.litInt (-1))

end Blocks

/-! ### Instances -/

namespace AccessPattern

variable {S : Sig}

/-- **The identity pattern**: the item `i` has one slot, which reads the source `i` (`Rel.identity`). -/
def identity (S : Sig) : AccessPattern S where
  slots := 1
  fcount _ := .litInt 1
  fwd i _ := i
  bcount _ := .litInt 1
  bwd j _ := j

/-- **The grid shift, any number of axes** (`Rel.shiftN`): slot `k < s` of the node at the row-major position `i`
of the grid with the extents `n` reads the node at the offset `off k` in the grid with the extents `m`; backward,
slot `k` of the node `j` of the second grid is read by the node at the offset `-off k` in the first, through its
slot `k`. The extents and the offsets are expressions that are valid among any locals. -/
def shiftN {d : Nat} (n m : Fin d → IntExpr S) (s : Nat) (off : Fin s → Fin d → IntExpr S) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k := Expr.shiftFlatN (fun a => n a) (fun a => m a) (fun a => Expr.slotCase s (fun q => off q a) k) i
  bcount _ := .litInt (s : Int)
  bwd j k :=
    .select
      (.and (.icmp .le (.litInt 0) j)
        (Expr.shiftOk (fun a => m a) (fun a => n a) (fun a => .ineg (Expr.slotCase s (fun q => off q a) k)) j))
      (.ibin .add
        (.ibin .mul
          (Expr.shiftVal (fun a => m a) (fun a => n a) (fun a => .ineg (Expr.slotCase s (fun q => off q a) k)) j)
          (.litInt (s : Int)))
        k)
      (.litInt (-1))

/-- The two extents or offsets of a grid with two axes, as a family over the axes. -/
def pair2 {α : Sort u} (y x : α) : Fin 2 → α
  | ⟨0, _⟩ => y
  | ⟨_ + 1, _⟩ => x

/-- **The grid shift, two axes** (`Rel.shift2`): the case of `shiftN` for the grids `ny x nx` and `my x mx` and
the offsets `(dy k, dx k)` of the slots. -/
def shift2 (ny nx my mx : IntExpr S) (s : Nat) (dy dx : Fin s → IntExpr S) : AccessPattern S :=
  shiftN (d := 2) (pair2 (α := IntExpr S) ny nx) (pair2 (α := IntExpr S) my mx) s
    (fun k => pair2 (α := IntExpr S) (dy k) (dx k))

/-- **A table** (`Rel.table`) in three buffers of integers: `conn` holds the source of slot `k < s` of the item
`i` at `i * s + k` (anything outside `[0, n)` is nothing), and its transpose is in CSR form: the backward slots
of the source `j` are the positions `ptr[j] ≤ q < ptr[j + 1]` of `items`, and `items[q] = i * s + k` is the
position in `conn` of a pair that reads `j`. `m` is the number of items and `n` the number of sources, as
expressions. -/
def table (s : Nat) (m n : IntExpr S) (conn ptr items : Var S.bufs .int) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k :=
    .select
      (.and (.icmp .le (.litInt 0) (.load conn (.ibin .add (.ibin .mul i (.litInt (s : Int))) k)))
        (.icmp .lt (.load conn (.ibin .add (.ibin .mul i (.litInt (s : Int))) k)) n))
      (.load conn (.ibin .add (.ibin .mul i (.litInt (s : Int))) k)) (.litInt (-1))
  bcount j := .ibin .max (.ibin .sub (.load ptr (.ibin .add j (.litInt 1))) (.load ptr j)) (.litInt 0)
  bwd j k :=
    .select
      (.and (.icmp .le (.litInt 0) (.load items (.ibin .add (.load ptr j) k)))
        (.icmp .lt (.load items (.ibin .add (.load ptr j) k)) (.ibin .mul (.litInt (s : Int)) m)))
      (.load items (.ibin .add (.load ptr j) k)) (.litInt (-1))

/-- **The block pattern** (`Rel.block`): the item `i` reads the `s` entries `i * s, …, i * s + s - 1` of the
input, and the entry `j` is read by one slot, whose position in the slot buffer is `j` itself (the values of a
matrix in ELL form, the coefficients of the cells of a mesh). -/
def block (S : Sig) (s : Nat) : AccessPattern S where
  slots := s
  fcount _ := .litInt (s : Int)
  fwd i k := .ibin .add (.ibin .mul i (.litInt (s : Int))) k
  bcount _ := .litInt 1
  bwd j _ := j

/-! ### A pattern in another signature -/

/-- The argument of an expression with one local: the local is the expression `i`. -/
def arg1 {Γ : List Ty} (i : Expr S Γ .int) : {τ : Ty} → Var [.int] τ → Expr S Γ τ
  | _, .here => i

/-- The arguments of an expression with two locals: the first local is `i`, the second is `k`. -/
def arg2 {Γ : List Ty} (i k : Expr S Γ .int) : {τ : Ty} → Var [.int, .int] τ → Expr S Γ τ
  | _, .here => i
  | _, .there .here => k

/-- **The pattern in another signature**: the four expressions of `p`, with the parameters of `S` replaced by
the expressions `σ.param` of the signature `S'` and the buffers renamed (`Expr.subst`), and applied to argument
expressions of `S'` (`Expr.inst`). For a signature with more parameters and buffers in front,
`σ` is `Subst.front S pp pb po []`. What `p` computes in a context, `p.lift σ` computes in the contexts that
agree with it along `σ` (`AccessPattern.Lemmas.Computes.lift`). -/
def lift {S' : Sig} (p : AccessPattern S) (σ : Subst S S' []) : AccessPattern S' where
  slots := p.slots
  fcount i := ((p.fcount (Γ := [.int]) (.var .here)).subst σ).inst (arg1 i)
  fwd i k := ((p.fwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).subst σ).inst (arg2 i k)
  bcount j := ((p.bcount (Γ := [.int]) (.var .here)).subst σ).inst (arg1 j)
  bwd j k := ((p.bwd (Γ := [.int, .int]) (.var .here) (.var (.there .here))).subst σ).inst (arg2 j k)

end AccessPattern

end NumLean.KernelLang
