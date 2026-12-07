/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Basic
public import NumLean.Mathlib.Data.Nat.Block
public import NumLean.SmallTensor.Internal.Packed
public meta import Lean.Elab.Command

/-!
# Generator of the per-shape representations of `SmallTensor`

The covered set `coveredShapes` (rank 1 with `1 ≤ n ≤ 16`, rank 2 with `1 ≤ m, n ≤ 4`: 32 shapes)
is the decided set of shapes that get a structure with one scalar field per component; every other
shape is the packed fallback `SmallTensor.Packed`. It is widened only here.

`generate_small_tensor_family ns (scalar := R) (storage := Ks)` generates, for the scalar `R` and the
fallback storage `Ks R` (`Ks` a type constructor, e.g. `Buffer`), in the absolute namespace `ns`:

* per covered shape a structure (`T6` for `h(6)` with fields `x0 … x5`, `T2x3` for `h(2, 3)` with
  fields `a00 … a12`, row-major); its component read `@[inline] T….get : Fin numel → R` on literal
  `Fin` patterns, with the explicit unreachable alternative `⟨_ + numel, h⟩ => absurd h (by omega)`
  (16 literal patterns alone fail the exhaustiveness check); its constructor `@[inline] T….ofFn`
  from a function of the multi-index, the structure constructor applied to
  `inline (f (FinHTuple.ix2 ⟨i, by decide⟩ ⟨j, by decide⟩))` per field; its constant
  `@[inline] T….const c`, the constructor applied to `c` at every field (no component function, so
  no marker); and the laws `T….get_ofFn` (the flat read of `T….ofFn f` at `i * n + j` is
  `f (ix2 i j)`, by a match on the literal indices) and `T….get_const`;
* `@[reducible] Rep : {r : Rank} → Shape r → Type`, a match on `r, s` with tuple patterns only
  (`_` for the profile, no catch-all, so it reduces under reducible transparency, also at symbolic
  fallback shapes): the structures at the covered shapes, `SmallTensor.Packed (Ks R) s.numel`
  elsewhere;
* `@[inline] get`, `@[inline] ofFn` and `@[inline] const`, dispatched with the same match, returning the reader (resp.
  the builder). Structure branches read one field (`T….get x ⟨i * n + j, _⟩`) and build with
  `T….ofFn`; fallback branches are the fields `get`, `ofFn` and `const` of
  `SmallTensor.packedOps (Ks R)` (`NumLean/SmallTensor/Internal/Packed.lean`: `Packed.read` at `rowMajorIndex`,
  `Packed.ofFn` at `rowMajorUnflatten`);
* the dispatched laws `get_ofFn`, `ofFn_get` and `get_const`, by a match with the same alternatives:
  covered branches by `T….get_ofFn` (resp. structure eta, `rfl`, `T….get_const`), fallback branches
  by the fields `get_ofFn` (resp. `ofFn_get`, `get_const`) of `SmallTensor.packedOps (Ks R)`;
* the structure `ns.ops : SmallTensorOps R @ns.Rep` with `get`, `ofFn`, `const` and the three laws. It is
  not an instance: the instance is declared in the public file `SmallTensor/Scalars.lean`, as `ns.ops`.

The generator code has two shared helpers: `literalFinAlts` builds the literal `Fin` alternatives
(`get`, `get_ofFn` at rank 1, `get_const`) and `dispatchAlts` the alternatives of the shape match
(`Rep`, `get`, `ofFn`, `const`, the laws and the flat writer).

`generate_small_tensor_flat_writer`, run once in `NumLean/SmallTensor/Internal/HasFlatRepr.lean`, generates the
straight-line flat writer `SmallTensor.writeFlatImpl` with the same alternatives, generic in the scalar
and the family (the instance `HasFlatRepr (SmallTensor R s)` is declared once, from `SmallTensorOps`, which
has no writer field): one `ArrayType.uset` per component at a covered shape, the `USize` loop of
`HasFlatRepr.writeFlatImpl` elsewhere.

`generate_unrolled_sums`, run once in `NumLean/SmallTensor/Internal/Sum.lean`, generates the sums over
`Fin n` `SmallTensor.unrolledSum` and `SmallTensor.unrolledAltSum` (`f 0 - f 1 + f 2 - …`), generic in the
scalar, left-associated, unrolled up to `maxVectorLength` (the longest covered vector) and a
`Fin.foldl` loop above.

The representation is a generated structure with one scalar field per component because `@[unbox]` has no
effect on structures with several fields: the compiler does not unbox them.

A new scalar is one module: import this file, an `ArrayType Ks R` storage and the scalar's `ByteRepr`, and
call `generate_small_tensor_family` for it (`Internal/Scalars/Float32.lean` is three lines). Everything
generic (the operations, the instances, the laws) applies to it at once; add the scalar to the IR tests if
its compiled code is to be checked. `coveredShapes` is the only place where the covered set is decided, and
`maxVectorLength` is the longest covered vector, the unrolling limit of the sums.

Do not raise the heartbeat limit for a generic definition: restructure it (as `ddot` goes through a row
vector).

All generated references to the scalar, the storage, the library and the generated declarations
are fully qualified, so no namespace or `open` of the call site captures them. Every application of
a component function is `inline (f …)`: without it the function, used several times, is
lambda-lifted and its index dispatch runs at run time. At one-component shapes `f` is applied once,
and the compiler rejects the marker on a trivial structure (one field, represented by the field),
so there it is left out. A constant is `const`, never `ofFn fun _ => c`: the compiler rejects an
`inline` marker on an application that has reduced to a parameter or constant, so `ofFn` of a
constant function does not compile at a covered shape.

It serves `Basic.lean` (the representations) and generates the code of `Internal/Scalars/Float64.lean`,
`Internal/Scalars/Float32.lean`, `Internal/HasFlatRepr.lean` and `Internal/Sum.lean`.
-/

@[expose] public section

namespace NumLean

namespace SmallTensor

namespace Generate

open Lean Elab Command

/-- The covered set: `[n]` for `1 ≤ n ≤ 16` and `[m, n]` for `1 ≤ m, n ≤ 4`
(32 shapes). Each gets a structure with one scalar field per component; every other shape is the
packed fallback. This is the one list to widen. Shapes are lists of extents of rank 1 or 2,
entries ≥ 1. -/
meta def coveredShapes : List (List Nat) :=
  (List.range 16).map (fun n => [n + 1]) ++
    (List.range 4).flatMap fun m => (List.range 4).map fun n => [m + 1, n + 1]

/-- The longest covered vector: the sums over `Fin n` are unrolled up to it. -/
meta def maxVectorLength : Nat :=
  (coveredShapes.filterMap fun | [n] => some n | _ => none).foldl max 0

/-- The structure of a covered shape, relative to the family's namespace: `T6` for `[6]`, `T2x3`
for `[2, 3]`. -/
meta def structName : List Nat → Name
  | [n] => .mkSimple s!"T{n}"
  | [m, n] => .mkSimple s!"T{m}x{n}"
  | _ => .anonymous

/-- The fields of a covered shape, row-major: `x0 …` at rank 1, `a00 …` at rank 2. -/
meta def fieldNames : List Nat → List Name
  | [n] => (List.range n).map fun i => .mkSimple s!"x{i}"
  | [m, n] => (List.range m).flatMap fun i => (List.range n).map fun j => .mkSimple s!"a{i}{j}"
  | _ => []

/-- The number of components of a shape. -/
meta def numelOf (s : List Nat) : Nat := s.foldl (· * ·) 1

/-- The shape as `h(…)` notation, for docstrings. -/
meta def shapeString (s : List Nat) : String :=
  "h(" ++ ", ".intercalate (s.map toString) ++ ")"

/-- A numeric literal as a term. -/
meta def natLit (n : Nat) : Term := Syntax.mkNumLit (toString n)

/-- A docstring as syntax. -/
meta def mkDoc (text : String) : TSyntax ``Lean.Parser.Command.docComment :=
  ⟨mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--",
    mkNode ``Lean.Parser.Command.commentBody #[mkAtom (" " ++ text ++ " "), mkAtom "-/"]]⟩

/-- The declaration name `ns.n`, absolute. -/
meta def declIdent (ns n : Name) : Ident := mkIdent (`_root_ ++ ns ++ n)

/-- The binders `r`, `s` of the generated dispatched declarations, without macro scopes, so that
the shape can be given as a named argument (`ofFn (s := h(3, 3)) f`). -/
meta def rId : Ident := mkIdent `r
meta def sId : Ident := mkIdent `s

/-- One alternative of the shape match: its pattern on the tuple and the covered shape if it is
one. -/
structure Alt where
  pat : Term
  covered : Option (List Nat)

meta def leafT (n : Term) : CommandElabM Term := `(NumLean.HTuple.leaf $n)
meta def prodT (a b : Term) : CommandElabM Term := `(NumLean.HTuple.prod $a $b)
meta def unitT : CommandElabM Term := `(NumLean.HTuple.unit)

/-- Complete, non-overlapping patterns on the shape tuple for the covered shapes, with no
catch-all (a catch-all, or a pattern on the profile, does not reduce under reducible transparency):
literal sizes up to the largest covered one, then an `n + k` pattern; the
rank-2 split is on the rows, then on the columns of the covered rows; the other profiles get one
constructor pattern each. -/
meta def alts (shapes : List (List Nat)) : CommandElabM (Array Alt) := do
  let r1 := shapes.filterMap fun | [n] => some n | _ => none
  let r2 := shapes.filterMap fun | [m, n] => some (m, n) | _ => none
  let n ← `(n)
  let m ← `(m)
  let a ← `(a)
  let b ← `(b)
  let t ← `(t)
  let mut out : Array Alt := #[]
  out := out.push ⟨← unitT, none⟩
  -- rank 1
  let k1 := r1.foldl max 0 + 1
  for i in List.range k1 do
    out := out.push ⟨← leafT (natLit i), if r1.contains i then some [i] else none⟩
  out := out.push ⟨← leafT (← `($n + $(natLit k1))), none⟩
  -- the other profiles
  out := out.push ⟨← prodT (← unitT) t, none⟩
  out := out.push ⟨← prodT (← prodT a b) t, none⟩
  out := out.push ⟨← prodT (← leafT m) (← unitT), none⟩
  out := out.push ⟨← prodT (← leafT m) (← prodT a b), none⟩
  -- rank 2
  let k2 := r2.foldl (fun acc (i, _) => max acc i) 0 + 1
  for i in List.range k2 do
    let cols := r2.filterMap fun (i', j) => if i' == i then some j else none
    if cols.isEmpty then
      out := out.push ⟨← prodT (← leafT (natLit i)) (← leafT n), none⟩
    else
      let kc := cols.foldl max 0 + 1
      for j in List.range kc do
        out := out.push ⟨← prodT (← leafT (natLit i)) (← leafT (natLit j)),
          if cols.contains j then some [i, j] else none⟩
      out := out.push ⟨← prodT (← leafT (natLit i)) (← leafT (← `($n + $(natLit kc)))), none⟩
  out := out.push ⟨← prodT (← leafT (← `($m + $(natLit k2)))) (← leafT n), none⟩
  return out

/-- The multi-index of row-major offset `k` of a covered shape, built with `ix1`/`ix2` from
`⟨i, by decide⟩` literals. -/
meta def literalIndex (s : List Nat) (k : Nat) : CommandElabM Term :=
  match s with
  | [_, n] => `(NumLean.FinHTuple.ix2 ⟨$(natLit (k / n)), by decide⟩ ⟨$(natLit (k % n)), by decide⟩)
  | _ => `(NumLean.FinHTuple.ix1 ⟨$(natLit k), by decide⟩)

/-- The term of a covered shape: `HTuple.leaf 5`, `HTuple.prod (HTuple.leaf 3) (HTuple.leaf 3)`. -/
meta def shapeTerm (s : List Nat) : CommandElabM Term :=
  match s with
  | [m, n] => do prodT (← leafT (natLit m)) (← leafT (natLit n))
  | _ => leafT (natLit (numelOf s))

/-- The alternatives of a function out of `Fin k` on literal patterns: `| ⟨i, _⟩ => rhs i` for
`i < k`, then the explicit unreachable `| ⟨_ + k, h⟩ => absurd h (by omega)` (with 16 literal
patterns alone the exhaustiveness check fails). -/
meta def literalFinAlts (k : Nat) (rhs : Nat → CommandElabM Term) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.matchAlt)) := do
  let mut ms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for i in List.range k do
    ms := ms.push (← `(Lean.Parser.Term.matchAltExpr| | ⟨$(natLit i), _⟩ => $(← rhs i)))
  ms.push <$> `(Lean.Parser.Term.matchAltExpr| | ⟨_ + $(natLit k), h⟩ => absurd h (by omega))

/-- The alternatives of the match on the shape `r, s` of a dispatched declaration: `| _, pat => rhs`
for every alternative of `Rep` (`alts`), `rhs` the branch given the alternative. -/
meta def dispatchAlts (as : Array Alt) (rhs : Alt → CommandElabM Term) :
    CommandElabM (Array (TSyntax ``Lean.Parser.Term.matchAlt)) :=
  as.mapM fun a => do `(Lean.Parser.Term.matchAltExpr| | _, $(a.pat) => $(← rhs a))

/-- `SmallTensor.packedOps (storage scalar)`, the family of the fallback shapes: the fallback branch of
every dispatched declaration is its field. -/
meta def packedOpsT (scalar storage : Ident) : CommandElabM Term :=
  `(NumLean.SmallTensor.packedOps ($storage $scalar))

/-- The row-major offset `i * n + j` (rank 2) or `i` (rank 1) of the covered multi-index `idx`, as a
`Fin` of the numel of the shape, with the bound from `hs`, the bounds of the components of `idx`. -/
meta def flatFin (s : List Nat) (idx hs : Array Term) : CommandElabM Term :=
  match s with
  | [_, n] =>
    `(⟨$(idx[0]!) * $(natLit n) + $(idx[1]!),
      Nat.mul_add_lt_mul_of_lt_of_lt_right $(hs[0]!) $(hs[1]!)⟩)
  | _ => `(⟨$(idx[0]!), $(hs[0]!)⟩)

/-- The destructuring of the multi-index `scrut` of a covered shape: `match scrut with
| ⟨leaf i, h⟩ => …` at rank 1, `| ⟨prod (leaf i) (leaf j), h⟩ => …` at rank 2. `rhs` gets the
components `#[i]` or `#[i, j]` and their bounds `#[h]` or `#[h.1, h.2]`. -/
meta def coveredIndexMatch (s : List Nat) (scrut : Term)
    (rhs : Array Term → Array Term → CommandElabM Term) : CommandElabM Term := do
  let i ← `(i)
  let j ← `(j)
  let h ← `(h)
  match s with
  | [_, _] =>
    `(match $scrut:term with
      | ⟨NumLean.HTuple.prod (NumLean.HTuple.leaf $i) (NumLean.HTuple.leaf $j), $h⟩ =>
        $(← rhs #[i, j] #[← `(h.1), ← `(h.2)]))
  | _ => `(match $scrut:term with | ⟨NumLean.HTuple.leaf $i, $h⟩ => $(← rhs #[i] #[h]))

/-- The structure of a covered shape, its component read `get` on literal `Fin` patterns and its
constructor `ofFn` from a function of the multi-index. -/
meta def genStructure (ns : Name) (scalar : Ident) (scalarName : Name) (s : List Nat) :
    CommandElabM Unit := do
  let tName := ns ++ structName s
  let fields := (fieldNames s).toArray
  let k := numelOf s
  let doc := mkDoc s!"The `{scalarName}` small tensor of shape `{shapeString s}`: one field per \
    component, row-major."
  elabCommand (← `($doc:docComment
    structure $(declIdent ns (structName s)) where
      ($(fields.map mkIdent)* : $scalar)))
  let xId := mkIdent `x
  let getAlts ← literalFinAlts k fun i => `($(mkCIdent (tName ++ fields[i]!)) $xId)
  let doc := mkDoc s!"The component at row-major offset `k` of a `{shapeString s}` tensor."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns (structName s ++ `get)) ($xId : $(mkCIdent tName)) :
        Fin $(natLit k) → $scalar
      $getAlts:matchAlt*))
  -- a one-field structure is trivial (represented by its field) and the compiler rejects an
  -- `inline` marker there; the component function is applied once, so it needs none
  let args ← (List.range k).toArray.mapM fun i => do
    let ix ← literalIndex s i
    if k == 1 then `(f $ix) else `(inline (f $ix))
  let doc := mkDoc s!"The `{shapeString s}` tensor with components `f i`, the component function \
    inlined at every literal multi-index."
  let shape ← shapeTerm s
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns (structName s ++ `ofFn))
        (f : NumLean.FinHTuple $shape → $scalar) : $(mkCIdent tName) :=
      $(mkCIdent (tName ++ `mk)) $args*))
  let cId := mkIdent `c
  let cargs := (List.range k).toArray.map fun _ => (cId : Term)
  let doc := mkDoc s!"The `{shapeString s}` tensor with every component `c`."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns (structName s ++ `const)) ($cId : $scalar) : $(mkCIdent tName) :=
      $(mkCIdent (tName ++ `mk)) $cargs*))

/-- Per covered shape, `T….get_ofFn` and then `T….get_const`: the flat read of the generated
constructor `T….ofFn f` at offset `i * n + j` is `f` at that index, and the flat read of
`T….const c` is `c`. Proved by a match on the literal indices, `rfl` per case and `omega` for the
out-of-range alternatives. At rank 1 both lemmas are the flat match `rflAlts`. -/
meta def genShapeLemma (ns : Name) (scalar : Ident) (s : List Nat) : CommandElabM Unit := do
  let tName := ns ++ structName s
  let shape ← shapeTerm s
  let k := numelOf s
  let tOfFn := mkCIdent (tName ++ `ofFn)
  let tGet := mkCIdent (tName ++ `get)
  let lemmaId := declIdent ns (structName s ++ `get_ofFn)
  let rflAlts ← literalFinAlts k fun _ => `(rfl)
  match s with
  | [m, n] =>
    let mut ms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for i in List.range m do
      for j in List.range n do
        ms := ms.push (← `(Lean.Parser.Term.matchAltExpr|
          | ⟨$(natLit i), _⟩, ⟨$(natLit j), _⟩ => rfl))
    ms := ms.push (← `(Lean.Parser.Term.matchAltExpr|
      | ⟨_ + $(natLit m), h⟩, _ => absurd h (by omega)))
    ms := ms.push (← `(Lean.Parser.Term.matchAltExpr|
      | _, ⟨_ + $(natLit n), h⟩ => absurd h (by omega)))
    let doc := mkDoc s!"The flat read of `ofFn f` (shape `{shapeString s}`) at offset \
      `i * {n} + j` is `f (ix2 i j)`."
    elabCommand (← `($doc:docComment
      theorem $lemmaId (f : NumLean.FinHTuple $shape → $scalar) :
          ∀ (i : Fin $(natLit m)) (j : Fin $(natLit n)),
            $tGet ($tOfFn f) ⟨i.val * $(natLit n) + j.val, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 j.2⟩ =
              f (NumLean.FinHTuple.ix2 i j)
        $ms:matchAlt*))
  | _ =>
    let doc := mkDoc s!"The flat read of `ofFn f` (shape `{shapeString s}`) at offset `i` is \
      `f (ix1 i)`."
    elabCommand (← `($doc:docComment
      theorem $lemmaId (f : NumLean.FinHTuple $shape → $scalar) :
          ∀ i : Fin $(natLit k), $tGet ($tOfFn f) i = f (NumLean.FinHTuple.ix1 i)
        $rflAlts:matchAlt*))
  let doc := mkDoc s!"The flat read of `const c` (shape `{shapeString s}`) is `c`."
  elabCommand (← `($doc:docComment
    theorem $(declIdent ns (structName s ++ `get_const)) (c : $scalar) :
        ∀ i : Fin $(natLit k), $tGet ($(mkCIdent (tName ++ `const)) c) i = c
      $rflAlts:matchAlt*))

/-- The representation family: the structures at the covered shapes, the packed fallback
elsewhere. -/
meta def genRep (ns : Name) (scalar storage : Ident) (as : Array Alt) : CommandElabM Unit := do
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s => pure (mkCIdent (ns ++ structName s) : Term)
    | none => `(NumLean.SmallTensor.Packed ($storage $scalar) (NumLean.HTuple.numel $(a.pat)))
  let doc := mkDoc s!"The representation of the small tensors of shape `s`: a structure with one \
    field per component at the covered shapes, `SmallTensor.Packed` of `numel s` scalars elsewhere."
  elabCommand (← `($doc:docComment
    @[reducible] def $(declIdent ns `Rep) {$rId : NumLean.Tensor.Rank}
        ($sId : NumLean.Tensor.Shape $rId) : Type :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- The component read, dispatched with the patterns of `Rep`; the match is on `r, s` and returns
the reader, the index is destructured inside the branch. -/
meta def genGet (ns : Name) (scalar storage : Ident) (as : Array Alt) : CommandElabM Unit := do
  let x ← `(x)
  let i ← `(i)
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s =>
      `(fun $x $i => $(← coveredIndexMatch s i fun idx hs => do
          `($(mkCIdent (ns ++ structName s ++ `get)) $x $(← flatFin s idx hs))))
    | none => `(fun x i => $(← packedOpsT scalar storage).get x i)
  let doc := mkDoc "The component at a multi-index: one field read at the covered shapes, one \
    load at the row-major offset elsewhere."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns `get) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        $(mkCIdent (ns ++ `Rep)) $sId → NumLean.FinHTuple $sId → $scalar :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- The construction from a function of the multi-index, dispatched like `get`. -/
meta def genOfFn (ns : Name) (scalar storage : Ident) (as : Array Alt) : CommandElabM Unit := do
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s => `(fun f => $(mkCIdent (ns ++ structName s ++ `ofFn)) f)
    | none => `(fun f => $(← packedOpsT scalar storage).ofFn f)
  let doc := mkDoc "The small tensor with components `f i`: the structure's `ofFn` (the constructor \
    applied to every component) at the covered shapes, a packed buffer built in row-major order \
    elsewhere."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns `ofFn) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        (NumLean.FinHTuple $sId → $scalar) → $(mkCIdent (ns ++ `Rep)) $sId :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- The small tensor with every component `c`, dispatched like `get`: the structure's `const` at the
covered shapes, a packed buffer of `c` elsewhere. No component function is involved. -/
meta def genConst (ns : Name) (scalar storage : Ident) (as : Array Alt) : CommandElabM Unit := do
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s => `(fun c => $(mkCIdent (ns ++ structName s ++ `const)) c)
    | none => `(fun c => $(← packedOpsT scalar storage).const c)
  let doc := mkDoc "The small tensor with every component `c`: the structure's `const` (the \
    constructor applied to `c` at every field) at the covered shapes, a packed buffer of `c` \
    elsewhere."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent ns `const) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        $scalar → $(mkCIdent (ns ++ `Rep)) $sId :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- The dispatched laws `get_ofFn`, `ofFn_get` and `get_const`, by a match with the alternatives of
`Rep`: covered branches by the per-shape lemma (resp. structure eta), fallback branches by the
row-major laws of `Packed`. -/
meta def genLaws (ns : Name) (scalar storage : Ident) (as : Array Alt) : CommandElabM Unit := do
  let get := mkCIdent (ns ++ `get)
  let ofFn := mkCIdent (ns ++ `ofFn)
  let i ← `(i)
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s =>
      `(fun f $i => $(← coveredIndexMatch s i fun idx hs => do
          let lemmaId := mkCIdent (ns ++ structName s ++ `get_ofFn)
          let args ← idx.mapIdxM fun k ik => `(⟨$ik, $(hs[k]!)⟩)
          `($lemmaId f $args*)))
    | none => `(fun f i => $(← packedOpsT scalar storage).get_ofFn f i)
  let doc := mkDoc "Reading the small tensor built from `f` gives `f`."
  elabCommand (← `($doc:docComment
    theorem $(declIdent ns `get_ofFn) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        ∀ (f : NumLean.FinHTuple $sId → $scalar) (i : NumLean.FinHTuple $sId),
          $get ($ofFn f) i = f i :=
      match $rId:term, $sId:term with $ms:matchAlt*))
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some _ => `(fun _ => rfl)
    | none => `(fun x => $(← packedOpsT scalar storage).ofFn_get x)
  let doc := mkDoc "Building the small tensor from its components gives it back."
  elabCommand (← `($doc:docComment
    theorem $(declIdent ns `ofFn_get) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        ∀ x : $(mkCIdent (ns ++ `Rep)) $sId, $ofFn ($get x) = x :=
      match $rId:term, $sId:term with $ms:matchAlt*))
  let const := mkCIdent (ns ++ `const)
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s =>
      `(fun c $i => $(← coveredIndexMatch s i fun idx hs => do
          `($(mkCIdent (ns ++ structName s ++ `get_const)) c $(← flatFin s idx hs))))
    | none => `(fun c i => $(← packedOpsT scalar storage).get_const c i)
  let doc := mkDoc "Reading the constant small tensor gives the constant."
  elabCommand (← `($doc:docComment
    theorem $(declIdent ns `get_const) {$rId : NumLean.Tensor.Rank}
        {$sId : NumLean.Tensor.Shape $rId} :
        ∀ (c : $scalar) (i : NumLean.FinHTuple $sId),
          $get ($const c : $(mkCIdent (ns ++ `Rep)) $sId) i = c :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- The structure `ns.ops : SmallTensorOps R @ns.Rep`: `get`, `ofFn`, `const` and their three laws. The
instance that uses it is declared in `SmallTensor/Scalars.lean`. -/
meta def genInstance (ns : Name) (scalar : Ident) (scalarName : Name) : CommandElabM Unit := do
  let doc := mkDoc s!"The small tensors of `{scalarName}`: the generated structures at the covered \
    shapes, `SmallTensor.Packed` elsewhere."
  elabCommand (← `($doc:docComment
    @[instance_reducible] def $(declIdent ns `ops):ident :
        NumLean.SmallTensorOps $scalar @$(mkCIdent (ns ++ `Rep)) where
      get := $(mkCIdent (ns ++ `get))
      ofFn := $(mkCIdent (ns ++ `ofFn))
      const := $(mkCIdent (ns ++ `const))
      get_ofFn := $(mkCIdent (ns ++ `get_ofFn))
      ofFn_get := $(mkCIdent (ns ++ `ofFn_get))
      get_const := $(mkCIdent (ns ++ `get_const))))

/-- `generate_small_tensor_family ns (scalar := R) (storage := Ks)`: the per-shape structures of the
covered set with their `get`, `ofFn`, `const` and laws, the family `ns.Rep` with fallback
`SmallTensor.Packed (Ks R) s.numel`, the dispatched `ns.get`, `ns.ofFn`, `ns.const`, their laws
`ns.get_ofFn`, `ns.ofFn_get` and `ns.get_const`, and the structure `ns.ops` (declare the instance from it). `ns` is absolute. -/
syntax (name := generateSmallTensorFamily) "generate_small_tensor_family " ident
  " (" &"scalar" " := " ident ")" " (" &"storage" " := " ident ")" : command

@[command_elab generateSmallTensorFamily] meta def elabGenerateSmallTensorFamily : CommandElab
  | `(generate_small_tensor_family $ns:ident (scalar := $scalar) (storage := $storage)) => do
    let scalarName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo scalar
    let storageName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo storage
    let scalarId := mkCIdent scalarName
    let storageId := mkCIdent storageName
    let ns := ns.getId
    for s in coveredShapes do
      genStructure ns scalarId scalarName s
      genShapeLemma ns scalarId s
    let as ← alts coveredShapes
    genRep ns scalarId storageId as
    genGet ns scalarId storageId as
    genOfFn ns scalarId storageId as
    genConst ns scalarId storageId as
    genLaws ns scalarId storageId as
    genInstance ns scalarId scalarName
  | _ => throwUnsupportedSyntax

/-- The straight-line flat writer `NumLean.SmallTensor.writeFlatImpl`, generic in the scalar and the
storage, dispatched with the alternatives of `Rep`: at a covered shape, in the branch on `fitsWord`,
one `ArrayType.uset ks (base + k) (x.get ix) lcProof` per component, `ix` the literal multi-index of
the row-major offset `k` and `base` the `USize` offset (converted once), and the logical body
`HasFlatRepr.writeFlatNat` in the other; elsewhere `HasFlatRepr.writeFlatImpl` of the flat view
`SmallTensor.getFlat x`. The block is in range by the hypothesis of `SmallTensor.writeFlat`. -/
meta def genFlatWriter (as : Array Alt) : CommandElabM Unit := do
  let ksId := mkIdent `ks
  let offId := mkIdent `off
  let xId := mkIdent `x
  let baseId := mkIdent `base
  let ms ← dispatchAlts as fun a => do
    match a.covered with
    | some s =>
      let mut body : Term := ksId
      for k in (List.range (numelOf s)).reverse do
        let v ← `(NumLean.SmallTensor.get $xId $(← literalIndex s k))
        body ← `(let $ksId:ident := NumLean.ArrayType.uset $ksId ($baseId + $(natLit k)) $v lcProof;
          $body)
      `(fun $ksId $offId $xId _ =>
          if $(mkCIdent `NumLean.fitsWord) $ksId then
            let $baseId:ident := Nat.toUSize $offId
            $body
          else
            $(mkCIdent `NumLean.HasFlatRepr.writeFlatNat) ($(mkCIdent `NumLean.SmallTensor.getFlat) $xId)
              $ksId $offId $(natLit (numelOf s)))
    | none =>
      `(fun $ksId $offId $xId _ =>
          $(mkCIdent `NumLean.HasFlatRepr.writeFlatImpl) ($(mkCIdent `NumLean.SmallTensor.getFlat) $xId)
            $ksId $offId (NumLean.HTuple.numel $(a.pat)))
  let doc := mkDoc "Run-time body of `SmallTensor.writeFlat`: at the covered shapes one \
    `ArrayType.uset` per component at `off + k`, straight-line, reading `x` at the literal \
    multi-index of the row-major offset `k`, in the branch on `fitsWord`; at the other shapes \
    `HasFlatRepr.writeFlatImpl` of `getFlat x`.\n\n\
    Logical definition: `SmallTensor.writeFlat ks off x`, i.e. \
    `HasFlatRepr.writeFlat (getFlat x) ks off s.numel`. Sound because the straight-line writes \
    run only when the block `off, …, off + numel s - 1` lies in range (the hypothesis) and `fitsWord ks` \
    (the constant `true` at run time, under the assumption stated there), so the size of `ks` is \
    below `USize.size / 2`; otherwise the logical body `HasFlatRepr.writeFlatNat` runs. Then \
    `base + k` is the `Nat` offset `off + k` and `lcProof` discharges the bounds of `uset`; \
    component `k` is `getFlat x k`, the component at `unflatten k`, which is the literal \
    multi-index written here."
  elabCommand (← `($doc:docComment
    @[inline] unsafe def $(declIdent `NumLean.SmallTensor `writeFlatImpl) {R : Type}
        {Rs : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
        [NumLean.SmallTensorOps R Rs] {$rId : NumLean.Tensor.Rank} {$sId : NumLean.Tensor.Shape $rId}
        {Ks : Type} [NumLean.ArrayType Ks R] :
        (ks : Ks) → (off : Nat) → NumLean.SmallTensor R $sId →
          off + NumLean.HTuple.numel $sId ≤ NumLean.ArrayType.size ks → Ks :=
      match $rId:term, $sId:term with $ms:matchAlt*))

/-- `generate_small_tensor_flat_writer`: the straight-line flat writer `NumLean.SmallTensor.writeFlatImpl`
(see `genFlatWriter`), emitted once for every family (it is generic in the scalar and in
`SmallTensorOps`), with the alternatives of `Rep` over `coveredShapes`. Run once, in
`NumLean/SmallTensor/Internal/HasFlatRepr.lean`, after `SmallTensor.getFlat`. -/
syntax (name := generateSmallTensorFlatWriter) "generate_small_tensor_flat_writer" : command

@[command_elab generateSmallTensorFlatWriter] meta def elabGenerateSmallTensorFlatWriter : CommandElab
  | `(generate_small_tensor_flat_writer) => do genFlatWriter (← alts coveredShapes)
  | _ => throwUnsupportedSyntax

/-- The match alternatives of an unrolled sum over `Fin n`, for `n` up to `maxVectorLength`, then a
loop. `sign i` says whether the term `i` is subtracted (the alternating sum) instead of added;
`loop` is the loop for `n + (maxVectorLength + 1)` and `zero` the empty sum. Every application of `f`
is `inline (f …)` (without it the function, used several times, is lambda-lifted and its index
dispatch runs at run time) except at `n = 1`, where it is applied once and the compiler rejects the
marker on an application that reduces to a parameter. There is no leading `0 +`. -/
meta def unrolledAlts (sign : Nat → Bool) (loop : Term) : CommandElabM (Array (TSyntax
    ``Lean.Parser.Term.matchAlt)) := do
  let k := maxVectorLength
  let mut ms : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  ms := ms.push (← `(Lean.Parser.Term.matchAltExpr| | 0, _ => 0))
  ms := ms.push (← `(Lean.Parser.Term.matchAltExpr| | 1, f => f ⟨0, by decide⟩))
  for n in (List.range (k - 1)).map (· + 2) do
    let terms ← (List.range n).toArray.mapM fun i => `(inline (f ⟨$(natLit i), by decide⟩))
    let mut body := terms[0]!
    for i in List.range (n - 1) do
      body ← if sign (i + 1) then `($body - $(terms[i + 1]!)) else `($body + $(terms[i + 1]!))
    ms := ms.push (← `(Lean.Parser.Term.matchAltExpr| | $(natLit n), f => $body))
  ms := ms.push (← `(Lean.Parser.Term.matchAltExpr| | n + $(natLit (k + 1)), f => $loop))
  return ms

/-- `generate_unrolled_sums`: `NumLean.SmallTensor.unrolledSum` and `NumLean.SmallTensor.unrolledAltSum`,
the sum `f 0 + f 1 + …` and the alternating sum `f 0 - f 1 + f 2 - …` over `Fin n`, both
left-associated, unrolled for `n` up to `maxVectorLength` and a loop above. Run once, in
`NumLean/SmallTensor/Internal/Sum.lean`. -/
syntax (name := generateUnrolledSums) "generate_unrolled_sums" : command

@[command_elab generateUnrolledSums] meta def elabGenerateUnrolledSums : CommandElab := fun _ => do
  let k := maxVectorLength
  let ms ← unrolledAlts (fun _ => false)
    (← `(Fin.foldl (n + $(natLit (k + 1))) (fun acc i => acc + f i) 0))
  let doc := mkDoc s!"The sum `f 0 + f 1 + …` over `Fin n`, left-associated: for `n ≤ {k}` unrolled \
    (`n - 1` additions, every application of `f` inlined at a literal index, no `0 +`), for larger \
    `n` a `Fin.foldl` loop from `0`. At `Float64` the evaluation order is the one of the code; the \
    law `unrolledSum_eq_sum` holds in any `AddCommMonoid`."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent `NumLean.SmallTensor `unrolledSum) {R : Type} [Add R] [Zero R]
        {n : Nat} (f : Fin n → R) : R :=
      match n, f with $ms:matchAlt*))
  let ms ← unrolledAlts (fun i => i % 2 == 1)
    (← `(Fin.foldl (n + $(natLit (k + 1)))
      (fun acc i => if i.val % 2 == 0 then acc + f i else acc - f i) 0))
  let doc := mkDoc s!"The alternating sum `f 0 - f 1 + f 2 - …` over `Fin n`, left-associated, so \
    `((f 0 - f 1) + f 2) - …`: for `n ≤ {k}` unrolled (`n - 1` additions and subtractions, no sign \
    multiplications or negations, no `0 +`), for larger `n` a `Fin.foldl` loop from `0` that adds \
    the terms of even index and subtracts the others. The law `unrolledAltSum_eq_sum` holds in \
    any `CommRing`."
  elabCommand (← `($doc:docComment
    @[inline] def $(declIdent `NumLean.SmallTensor `unrolledAltSum) {R : Type} [Add R] [Sub R] [Zero R]
        {n : Nat} (f : Fin n → R) : R :=
      match n, f with $ms:matchAlt*))

end Generate

end SmallTensor

end NumLean
