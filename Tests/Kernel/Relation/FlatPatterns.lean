/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public import Tests.Kernel.Relation.AccessPatterns
public meta import Tests.Kernel.Relation.AccessPatterns

/-!
# Access patterns on flat tensors, on tensors over an index type, and in another signature

The gather of `Tests/Kernel/Relation/AccessPatterns.lean` (`gatherN p x`), launched on tensors:

* `gather2_getElem`: for the grid shift with two axes, **the launch over `Fin ny × Fin nx` is the gather of
  `Rel.shift2` at every index** (`ElemKernel.Lemmas.getElem_run`, `AccessPattern.Lemmas.shift2_computes_toFin`:
  the numbering of a pattern is the numbering of the tensor);
* `gather3_getElem`: the same for three axes, over `Fin 3 × Fin 4 × Fin 2` and `Fin 2 × Fin 5 × Fin 3`, through
  the relation on row-major positions (`Rel.shiftNFlat`, `Rel.onIndex`, `Computes.onIndex`);
* `lifted_computes`, `lifted_readsOnly`: a pattern whose extents are parameters, **in a signature with one more
  parameter and one more buffer in front** (`AccessPattern.lift`, `Subst.front`, `Computes.lift`,
  `ReadsOnly.lift`), computes the stencil on a line (`shift1D_computes`);
* `block_evalAt`: the gather through the block pattern.

`run` launches them on host tensors and compares with the relations in plain Lean.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.FlatPatterns

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang NumLean.Tests.KernelLang.AccessPatterns

/-! ### Two axes: the index type of `R^[ny, nx]` -/

/-- The offsets of a five-point stencil. -/
def offs2 (k : Nat) : Int × Int := #[((0 : Int), (0 : Int)), (-1, 0), (1, 0), (0, -1), (0, 2)][k]!

/-- The grid shift with two axes, with literal extents. -/
def p2 (ny nx my mx : Nat) : AccessPattern tsig :=
  AccessPattern.shift2 (lit (ny : Nat)) (lit (nx : Nat)) (lit (my : Nat)) (lit (mx : Nat)) 5
    (fun k => lit (offs2 k.val).1) (fun k => lit (offs2 k.val).2)

/-! ### Three axes -/

/-- The extents of the grid of the items. -/
def n3 : Fin 3 → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 2

/-- The extents of the grid of the sources. -/
def m3 : Fin 3 → Nat
  | 0 => 2
  | 1 => 5
  | 2 => 3

/-- The offsets of four slots. -/
def offs3 (k : Nat) (a : Fin 3) : Int :=
  (#[#[(0 : Int), 0, 0], #[1, -1, 0], #[-1, 2, 1], #[0, 1, -1]][k]!)[a.val]!

/-- The grid shift with three axes, with literal extents. -/
def p3 : AccessPattern tsig :=
  AccessPattern.shiftN (fun a => lit (n3 a)) (fun a => lit (m3 a)) 4 (fun k a => lit (offs3 k.val a))

/-- The relation of `p3` between the index types of `R^[3, 4, 2]` and `R^[2, 5, 3]`. -/
def r3 : KernelLang.Rel (Fin 3 × Fin 4 × Fin 2) (Fin 2 × Fin 5 × Fin 3) :=
  (Rel.shiftNFlat n3 m3 4 offs3).onIndex (Fin 3 × Fin 4 × Fin 2) (Fin 2 × Fin 5 × Fin 3) rfl rfl

/-! ### A pattern in a signature with more in front -/

/-- The signature of a pattern whose extents are parameters. -/
abbrev bsig : Sig := { params := [.int, .int], bufs := [] }

/-- The stencil on a line with three slots; the numbers of points of the two lines are the parameters. -/
def pLine : AccessPattern bsig :=
  AccessPattern.shiftN (d := 1) (fun _ => fun {_} => .param .here) (fun _ => fun {_} => .param (.there .here)) 3
    (fun q _ => fun {_} => .litInt ((q.val : Int) - 1))

/-- The signature of a program assembled around the pattern: a real parameter and the gathered buffer in front. -/
abbrev fsig : Sig := { params := [.real] ++ bsig.params, bufs := [.real] ++ bsig.bufs, outs := [] ++ bsig.outs }

/-- The pattern in the signature of the program. -/
def pLifted : AccessPattern fsig := pLine.lift (Subst.front bsig [.real] [.real] [] [])

/-- A program assembled around the pattern: the gather, scaled by the parameter in front. -/
def scaledGather : ElemKernel .real where
  sig := fsig
  body :=
    .letMut (.litNat 0)
      (.seq
        (.forRange (.litInt 0) (pLifted.fcount .gid)
          (.assign (.there .here)
            (.rbin .add (.var (.there .here)) (.load .here (pLifted.fwd .gid (.var .here))))))
        (.ret (.rbin .mul (.param .here) (.var .here))))

section Theorems

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The launch of the gather over `Fin ny × Fin nx` is the gather of the stencil at every index**: the sum of
the forward terms of `Rel.shift2`, with the sources read at their positions in a tensor over `Fin my × Fin mx`. -/
theorem gather2_getElem {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (ny nx my mx : Nat)
    (ins : Ins R tsig.bufs) (i : Fin ny × Fin nx) :
    ((gatherN (p2 ny nx my mx) .here).run () ins (Fin ny × Fin nx))[i]
      = accSum 0 ((Rel.shift2 ny nx my mx 5 offs2).fterm
          (fun _ _ j => ((Ins.views tsig.bufs ins).get (.here : Var tsig.bufs .real)).read
            ((IndexType.toFin j).val : Int)) i)
          ((Rel.shift2 ny nx my mx 5 offs2).fcount i) := by
  refine (ElemKernel.Lemmas.getElem_run (gatherN (p2 ny nx my mx) .here) () ins (Fin ny × Fin nx) i).trans ?_
  exact gatherK_evalAt (p2 ny nx my mx) .here (Rel.shift2 ny nx my mx 5 offs2)
    (fun i : Fin ny × Fin nx => (IndexType.toFin i).val) (fun j : Fin my × Fin mx => (IndexType.toFin j).val) ()
    (Ins.views tsig.bufs ins) _ i
    (AccessPattern.Lemmas.shift2_computes_toFin _ _ _ _ 5 _ _ ny nx my mx offs2 _ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ {_} _ => rfl) (fun _ {_} _ => rfl))

/-- **Three axes**: the launch over `Fin 3 × Fin 4 × Fin 2` is the gather of the stencil between the index
types, from the relation on row-major positions. -/
theorem gather3_getElem {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]
    (ins : Ins R tsig.bufs) (i : Fin 3 × Fin 4 × Fin 2) :
    ((gatherN p3 .here).run () ins (Fin 3 × Fin 4 × Fin 2))[i]
      = accSum 0 (r3.fterm
          (fun _ _ j => ((Ins.views tsig.bufs ins).get (.here : Var tsig.bufs .real)).read
            ((IndexType.toFin j).val : Int)) i) (r3.fcount i) := by
  refine (ElemKernel.Lemmas.getElem_run (gatherN p3 .here) () ins (Fin 3 × Fin 4 × Fin 2) i).trans ?_
  exact gatherK_evalAt p3 .here r3 (fun i => (IndexType.toFin i).val) (fun j => (IndexType.toFin j).val) ()
    (Ins.views tsig.bufs ins) _ i
    (AccessPattern.Lemmas.Computes.onIndex
      (AccessPattern.Lemmas.shiftNFlat_computes _ _ 4 _ n3 m3 offs3 _ (fun _ {_} _ => rfl) (fun _ {_} _ => rfl)
        (fun _ _ {_} _ => rfl)) _ _ rfl rfl)

/-- **The pattern in the signature of the program computes the stencil on a line**, in every context of the
program whose two integer parameters are the numbers of points. -/
theorem lifted_computes (n m : Nat) (a : R) (x : BufView R .real) (g : Nat) (od : List Nat) :
    pLifted.Computes (Rel.shift1D n m 3 fun k => (k : Int) - 1) Fin.val Fin.val
      ({ params := (a, (n : Int), (m : Int), ()), bufs := (x, ()), gid := g, odims := od } : Ctx R fsig) :=
  AccessPattern.Lemmas.Computes.lift
    (c := ({ params := ((n : Int), (m : Int), ()), bufs := (), gid := g, odims := od } : Ctx R bsig))
    (AccessPattern.Lemmas.shift1D_computes _ _ 3 _ n m (fun k => (k : Int) - 1) _ (fun _ => rfl) (fun _ => rfl)
      (fun _ {_} _ => rfl))
    (Subst.Lemmas.agree_front (Δ := []) (pp := [.real]) (pb := [.real]) []
      ({ params := ((n : Int), (m : Int), ()), bufs := (), gid := g, odims := od } : Ctx R bsig) (a, ()) (x, ()) ())

/-- The pattern in the signature of the program reads no buffer. -/
theorem lifted_readsOnly : pLifted.ReadsOnly [] :=
  AccessPattern.Lemmas.ReadsOnly.lift
    (AccessPattern.Lemmas.shiftN_readsOnly _ _ 3 _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) _ []
    (fun _ h => absurd h List.not_mem_nil) (Subst.Lemmas.loadsIn_front _ _)

/-- **The gather through the block pattern**: the sum of the `s` entries of the item, in order. -/
theorem block_evalAt (m s : Nat) (bufs : Bufs R tsig.bufs) (od : List Nat) (i : Fin m) :
    (gatherN (AccessPattern.block tsig s) .here).evalAt () bufs i.val od
      = accSum 0 ((Rel.block m s).fterm
          (fun _ _ j => (bufs.get (.here : Var tsig.bufs .real)).read (j.val : Int)) i) s :=
  gatherK_evalAt (AccessPattern.block tsig s) .here (Rel.block m s) Fin.val Fin.val () bufs od i
    (AccessPattern.Lemmas.block_computes m s _)

end Theorems

/--
info: 'NumLean.Tests.KernelLang.FlatPatterns.gather3_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms gather3_getElem

/--
info: 'NumLean.Tests.KernelLang.FlatPatterns.lifted_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lifted_computes

def run : IO Unit := do
  let noInt : AnyBuf Float64 .int := AnyBuf.ofInt32 (Tensor.ofFn fun _ : Fin 1 => (0 : Int32))
  -- two axes: tensors over `Fin ny × Fin nx` and `Fin my × Fin mx`
  let ny : Nat := 5
  let nx : Nat := 6
  let my : Nat := 4
  let mx : Nat := 7
  let x : Tensor Float64 (Fin my × Fin mx) := Tensor.ofFn fun j => Util.g64 3 (IndexType.toFin j).val
  let ins : Ins Float64 tsig.bufs := (AnyBuf.ofTensor x, noInt, noInt, noInt, ())
  let y : Tensor Float64 (Fin ny × Fin nx) := (gatherN (p2 ny nx my mx) .here).run () ins (Fin ny × Fin nx)
  for iy in List.finRange ny do
    for ix in List.finRange nx do
      let ref := refFwd (Rel.shift2 ny nx my mx 5 offs2) (fun j => (IndexType.toFin j).val) x.data.toArray (iy, ix)
      check (y[(iy, ix)].toBits == ref.toBits) s!"FlatPatterns: two axes at {iy}, {ix}: {y[(iy, ix)]} and {ref}"
  -- the same relation on row-major positions
  for g in List.finRange (ny * nx) do
    let ref := refFwd (Rel.shift2Flat ny nx my mx 5 offs2) Fin.val x.data.toArray g
    check (y.data.toArray[g.val]!.toBits == ref.toBits) s!"FlatPatterns: two axes, flat, at {g}"
  -- three axes
  let x3 : Tensor Float64 (Fin 2 × Fin 5 × Fin 3) := Tensor.ofFn fun j => Util.g64 7 (IndexType.toFin j).val
  let ins3 : Ins Float64 tsig.bufs := (AnyBuf.ofTensor x3, noInt, noInt, noInt, ())
  let y3 : Tensor Float64 (Fin 3 × Fin 4 × Fin 2) := (gatherN p3 .here).run () ins3 (Fin 3 × Fin 4 × Fin 2)
  let mut nonzero := 0
  for a in List.finRange 3 do
    for b in List.finRange 4 do
      for c in List.finRange 2 do
        let ref := refFwd r3 (fun j => (IndexType.toFin j).val) x3.data.toArray (a, b, c)
        if y3[(a, b, c)] != 0 then nonzero := nonzero + 1
        check (y3[(a, b, c)].toBits == ref.toBits) s!"FlatPatterns: three axes at {a}, {b}, {c}: {y3[(a, b, c)]} and {ref}"
  check (nonzero > 12) s!"FlatPatterns: three axes, only {nonzero} entries are not zero"
  -- the pattern in the signature of a program: the stencil on a line, scaled
  let n : Nat := 9
  let m : Nat := 11
  let a : Float64 := 0.75
  let xl : Float64^[m] := Tensor.ofFn fun j => Util.g64 5 j.val
  let yl : Float64^[n] := scaledGather.run (a, (n : Int), (m : Int), ()) (AnyBuf.ofTensor xl, ()) (Fin n)
  for i in List.finRange n do
    let ref := a * refFwd (Rel.shift1D n m 3 fun k => (k : Int) - 1) Fin.val xl.data.toArray i
    check (yl[i].toBits == ref.toBits) s!"FlatPatterns: lifted pattern at {i}: {yl[i]} and {ref}"
  -- the block
  let mb : Nat := 6
  let sb : Nat := 4
  let xb : Float64^[mb * sb] := Tensor.ofFn fun j => Util.g64 9 j.val
  let insB : Ins Float64 tsig.bufs := (AnyBuf.ofTensor xb, noInt, noInt, noInt, ())
  let yb : Float64^[mb] := (gatherN (AccessPattern.block tsig sb) .here).run () insB (Fin mb)
  for i in List.finRange mb do
    let ref := refFwd (Rel.block mb sb) Fin.val xb.data.toArray i
    check (yb[i].toBits == ref.toBits) s!"FlatPatterns: block at {i}: {yb[i]} and {ref}"

#eval run

end NumLean.Tests.KernelLang.FlatPatterns
