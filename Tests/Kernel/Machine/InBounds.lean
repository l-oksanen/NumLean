module

public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Lib.Blas
public meta import NumLean.Kernel.Lib.Blas
public import NumLean.Kernel.Lib.Gemm
public meta import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Lib.Gemv
public meta import NumLean.Kernel.Lib.Gemv
public import NumLean.Kernel.Lib.Reduce
public meta import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.UpdateN
public meta import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Lib.GemmBatch
public meta import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.Gather
public meta import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GerN
public meta import NumLean.Kernel.Lib.GerN
public import NumLean.Kernel.Lib.ReduceN
public meta import NumLean.Kernel.Lib.ReduceN
public import NumLean.Kernel.Lib.ScatterN
public meta import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Lib.Slice
public meta import NumLean.Kernel.Lib.Slice
public import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float32
public import NumLean.Kernel.Run.StoreKernel
public meta import NumLean.Kernel.Run.StoreKernel

/-!
# Loads and stores in bounds: the conditions of the kernels of `Lib/` and the test of a launch

Checks of `Kernel.boundsWhen` and `Kernel.inBounds` (`NumLean/Kernel/Machine/InBounds.lean`), by evaluation:

* the conditions found for `axpyK`, `gemv` (per-element kernels, through `ElemKernel.toKernel`), `axpyS`,
  `axpyN r` (store kernels, through `StoreKernel.toKernel`), `sumLanes`, `gemmTiled`, `gemmReg` (work-group
  programs), as text: `p j` is the parameter `j` (which must be non-negative), `size b` the number of elements of
  the buffer `b`, `osize j` of the output `j`, `groups` the number of groups, `gdim k` the extent of the axis `k`
  of the grid, and `gaxis0_r` the number of indices along the first of `r` axes (the extent of the first axis
  for a grid of at most `r` axes);
* for each, launches in which the conditions hold and launches in which they fail, compared with a **brute-force
  check through the semantics** (`brute`): every group of the launch is run, and every load that is performed and
  every store is tested against the size of its buffer. `brute` is the specification of the soundness theorems
  (`Prog.GLoadsInBounds`, `Prog.StoresInBounds`) written as a program; it is not proved equal to it;
* on every launch tried the test accepts only what the brute-force check accepts (the theorem), and for the
  kernels whose indices are sums of a position times a stride it accepts exactly those;
* a kernel that loads its indices from a buffer of integers: the range of the elements decides.

The launches are described by their numbers only (`BufView`s with a size and no data, except the index buffer).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.MachineInBounds

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.SBound

/-- An atom as text. -/
def showAtom : Bound.Atom → String
  | .groups => "groups"
  | .gdim k => s!"gdim{k}"
  | .gaxis0 r => s!"gaxis0_{r}"
  | .size b => s!"size{b}"
  | .dim b k => s!"dim{b}_{k}"
  | .osize j => s!"osize{j}"
  | .param j => s!"p{j}"
  | .erange b => s!"erange{b}"

/-- A polynomial with natural coefficients as text. -/
def showPoly (p : Bound.Poly) : String :=
  if p.terms.isEmpty then "0" else
  " + ".intercalate (p.terms.map fun (m, c) =>
    if m.isEmpty then toString c
    else (if c = 1 then "" else s!"{c} ") ++ " ".intercalate (m.map showAtom))

/-- A condition as text: `a ≤ b` for the polynomial `b - a`. -/
def showSPoly (p : SPoly) : String := s!"{showPoly p.neg} ≤ {showPoly p.pos}"

/-- A condition as text. -/
def showCond : Cond → String
  | .any [p] => showSPoly p
  | .any ps => "(" ++ " or ".intercalate (ps.map showSPoly) ++ ")"
  | .param j => s!"p{j} ≥ 0"
  | .elems b => s!"elems{b} ≥ 0"

/-- The conditions of a kernel as text. -/
def conds (k : Kernel) (lz : Bool := false) : Option (List String) := (k.boundsWhen lz).map (·.map showCond)

/-! ### The conditions found -/

-- `a x + y`: the buffers and the output have an element for every work item
#guard conds axpyK.toKernel = some ["groups ≤ size0", "groups ≤ size1", "groups ≤ osize0"]

-- `gemv`, parameter `K`, buffers `A`, `x`: `rows K ≤ size A`, `K ≤ size x`
#guard conds gemv.toKernel = some ["p0 ≥ 0", "groups p0 ≤ size0", "p0 ≤ size1", "groups ≤ osize0"]

-- `axpyS`, parameters `a xo xs yo ys`, buffers `y`, `x`: `xo + (n - 1) xs < size x`, and the same for `y`, read and
-- stored to
#guard conds axpyS.toKernel = some
  ["p3 ≥ 0", "p4 ≥ 0", "p1 ≥ 0", "p2 ≥ 0", "1 + groups p2 + p1 ≤ size1 + p2", "1 + groups p4 + p3 ≤ size0 + p4",
    "1 + groups p4 + p3 ≤ osize0 + p4"]

-- `axpyN r`: an offset and a stride per axis: `off + Σ (extent_a - 1) stride_a < size`
#guard conds (axpyN 0).toKernel = some ["p2 ≥ 0", "p1 ≥ 0", "1 + p1 ≤ size1", "1 + p2 ≤ size0", "1 + p2 ≤ osize0"]
#guard conds (axpyN 1).toKernel = some
  ["p3 ≥ 0", "p4 ≥ 0", "p1 ≥ 0", "p2 ≥ 0", "1 + gaxis0_1 p2 + p1 ≤ size1 + p2", "1 + gaxis0_1 p4 + p3 ≤ size0 + p4",
    "1 + gaxis0_1 p4 + p3 ≤ osize0 + p4"]
#guard conds (axpyN 2).toKernel = some
  ["p4 ≥ 0", "p5 ≥ 0", "p6 ≥ 0", "p1 ≥ 0", "p2 ≥ 0", "p3 ≥ 0", "1 + gdim1 p3 + gaxis0_2 p2 + p1 ≤ size1 + p2 + p3",
    "1 + gdim1 p6 + gaxis0_2 p5 + p4 ≤ size0 + p5 + p6", "1 + gdim1 p6 + gaxis0_2 p5 + p4 ≤ osize0 + p5 + p6"]

-- `sumLanes 2`, parameters `n P`: conditions are found, but for the index `p + j P` they are those of the largest
-- `p` with the largest `j`, which the launch of a sum (`P = 4 groups`, `size x = n`) does not meet. The loads and
-- the stores of the shared array are decided (no condition)
#guard conds (sumLanes 2) = some
  ["p0 ≥ 0", "p1 ≥ 0", "4 gaxis0_1 ≤ p0 + p1", "4 gaxis0_1 + p0 p1 + p1 p1 ≤ size0 + 2 p1", "gaxis0_1 ≤ osize0"]
#guard conds (sumLanes 2) true = conds (sumLanes 2)

-- `gemmTiled 4`, parameters `I J K`, buffers `A`, `B`, output `C`. With lazy guards: `I K ≤ size A`,
-- `K J ≤ size B`, `I J ≤ size C` (the first alternative of each; the others are the bounds from the grid)
#guard conds (gemmTiled 4) true = some
  ["p2 ≥ 0", "p0 ≥ 0", "(p0 p2 ≤ size0 or 12 + p0 p2 + 3 p2 ≤ size0 or 4 gaxis0_2 p2 ≤ size0)", "p1 ≥ 0",
    "(p1 p2 ≤ size1 or 4 gdim1 + p1 p2 ≤ size1 + p1 or 12 p1 + 4 p1 p2 ≤ size1)",
    "(p0 p1 ≤ osize0 or 4 gdim1 + p0 p1 ≤ osize0 + p1 or 4 gaxis0_2 p1 ≤ osize0)"]
-- every load counted (the loads of `select(i < I && k < K, A[i K + k], 0)` too): the buffers must hold the whole
-- tiles of the grid
#guard conds (gemmTiled 4) = some
  ["p2 ≥ 0", "p0 ≥ 0", "12 + 4 gaxis0_2 p2 + 3 p2 ≤ size0", "p1 ≥ 0", "4 gdim1 + 11 p1 + 4 p1 p2 ≤ size1",
    "(p0 p1 ≤ osize0 or 4 gdim1 + p0 p1 ≤ osize0 + p1 or 4 gaxis0_2 p1 ≤ osize0)"]

-- `gemmReg` with lazy guards: the same three conditions, with scalar loads (`v = 1`) and with vector loads
-- (`v = 2`: the vector load at `row (K / 2) + k / 2` is inside `I K` scalars)
#guard conds (gemmReg 2 2 2 2 2) true = some
  ["p2 ≥ 0", "p0 ≥ 0", "(p0 p2 ≤ size0 or 2 + p0 p2 + p2 ≤ size0 or 8 + p0 p2 + p2 ≤ size0)", "p1 ≥ 0",
    "(p1 p2 ≤ size1 or 4 gdim1 + p1 p2 ≤ size1 + p1 or 4 + 4 gdim1 + p1 p2 ≤ size1 + p1)",
    "(p0 p1 ≤ osize0 or 4 gdim1 + p0 p1 ≤ osize0 + p1 or 4 gaxis0_2 p1 ≤ osize0)"]
#guard conds (gemmReg 2 2 2 2 2 (v := 2)) true = some
  ["p2 ≥ 0", "p0 ≥ 0", "(p0 p2 ≤ size0 or 11 + p0 p2 + 3 p2 ≤ size0 or 39 + p0 p2 + 3 p2 ≤ size0)", "p1 ≥ 0",
    "(p1 p2 ≤ size1 or 8 gdim1 + p1 p2 ≤ size1 + p1 or 24 + 8 gdim1 + p1 p2 ≤ size1 + p1)",
    "(p0 p1 ≤ osize0 or 8 gdim1 + p0 p1 ≤ osize0 + p1 or 8 gaxis0_2 p1 ≤ osize0)"]
#guard (conds (gemmReg 2 2 2 2 2)).isSome

/-! ### The other kernels of `Lib/` have conditions -/

#guard [vecMat.toKernel, outerK.toKernel, gemmBatch.toKernel, sliceK.toKernel, (gatherN 2).toKernel,
  scalS.toKernel, mulS.toKernel, axpySelfS.toKernel, gemvS.toKernel, gerS.toKernel, placeS.toKernel,
  (gerN 2).toKernel, (scatterN 2).toKernel, (scatterAddN 2).toKernel, dotLanes 2, sumLanesN 2 1].all
    fun k => (k.boundsWhen).isSome && (k.boundsWhen true).isSome

/-! ### A brute-force check through the semantics -/

section Brute

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- Whether the index is inside the buffer (`Ctx.InBuf`, decided). -/
def inBuf (c : Ctx R S) {σ : Ty} (b : Var S.bufs σ) (i : Int) : Bool :=
  decide (0 ≤ i) && decide (i < ((c.bufs.get b).size : Int))

/-- Whether every load that the evaluation of `e` performs is inside its buffer: `Expr.GLoads lz` with
`Ctx.InBuf`, decided by evaluating the expression. -/
def exprOK (lz : Bool) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) : {τ : Ty} → Expr S Γ τ → Bool
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => true
  | _, .load b i => exprOK lz c ρ i && inBuf c b (i.eval c ρ)
  | _, .loadv b n i =>
    exprOK lz c ρ i && (List.range n).all fun k => inBuf c b ((n : Int) * i.eval c ρ + (k : Int))
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => exprOK lz c ρ a
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b
  | _, .vbin _ a b | _, .dot a b => exprOK lz c ρ a && exprOK lz c ρ b
  | _, .and a b => exprOK lz c ρ a && ((lz && !a.eval c ρ) || exprOK lz c ρ b)
  | _, .or a b => exprOK lz c ρ a && ((lz && a.eval c ρ) || exprOK lz c ρ b)
  | _, .comp a k => exprOK lz c ρ a && exprOK lz c ρ k
  | _, .select k a b =>
    exprOK lz c ρ k && ((lz && !k.eval c ρ) || exprOK lz c ρ a) && ((lz && k.eval c ρ) || exprOK lz c ρ b)
  | _, .vofFn f => (List.finRange _).all fun j => exprOK lz c ρ (f j)
  | _, .call _ xs => (List.finRange _).all fun j => exprOK lz c ρ (xs j)

/-- Whether every load that the run of the statement performs is inside its buffer (`Stmt.GLoads lz` with
`Ctx.InBuf`) and every store it issues inside the buffer it goes to, of `osz` elements: decided by running the
statement. -/
def stmtOK (lz : Bool) (c : Ctx R S) (osz : Nat → Nat) : {Γ : List Ty} → Stmt S Γ → Env R Γ → Bool
  | _, .skip, _ => true
  | _, .seq a b, ρ => stmtOK lz c osz a ρ && stmtOK lz c osz b (a.eval c ρ)
  | _, .assign _ e, ρ => exprOK lz c ρ e
  | _, .setComp _ k e, ρ => exprOK lz c ρ k && exprOK lz c ρ e
  | _, .letMut e rest, ρ => exprOK lz c ρ e && stmtOK lz c osz rest (e.eval c ρ, ρ)
  | _, .ite k t e, ρ => exprOK lz c ρ k && (bif k.eval c ρ then stmtOK lz c osz t ρ else stmtOK lz c osz e ρ)
  | _, .forRange lo hi body, ρ =>
    let l : Int := lo.eval c ρ
    let h : Int := hi.eval c ρ
    exprOK lz c ρ lo && exprOK lz c ρ hi &&
      (forLoop l (h - l).toNat
        (fun i (st : Env R _ × Bool) => ((body.eval c (i, st.1)).2, st.2 && stmtOK lz c osz body (i, st.1)))
        (ρ, true)).2
  | _, .store b i e, ρ =>
    exprOK lz c ρ i && exprOK lz c ρ e && decide (0 ≤ i.eval c ρ) && decide (i.eval c ρ < (osz b.idx : Int))

variable {shared : List Ty}

/-- Whether every load of the run of a program is inside its buffer and every store inside the buffer it goes to
(`Prog.GLoadsInBounds lz` and `Prog.StoresInBounds`): decided by running the group. -/
def progOK (lz : Bool) (ssize osizes : List Nat) (lsize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Bool
  | _, _, .skip, _, _ => true
  | _, _, .seq a b, δ, st =>
    progOK lz ssize osizes lsize gdims params bufs g a δ st &&
      progOK lz ssize osizes lsize gdims params bufs g b δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    (List.finRange lsize).all fun lid =>
      stmtOK lz (wctx gdims params bufs g δ st.sh lid.val) (storeSize shared ssize osizes) s st.pv[lid]
  | _, _, .letMut e rest, δ, st =>
    ((List.finRange lsize).all fun lid => exprOK lz (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] e) &&
      progOK lz ssize osizes lsize gdims params bufs g rest δ
        { st with pv := Vector.ofFn fun lid : Fin lsize =>
            (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    exprOK lz (uctx gdims params bufs g δ) () lo && exprOK lz (uctx gdims params bufs g δ) () hi &&
      (forLoop l (h - l).toNat
        (fun i (p : GroupState R shared S.outs lsize _ × Bool) =>
          (body.eval lsize gdims params bufs g (i, δ) p.1,
            p.2 && progOK lz ssize osizes lsize gdims params bufs g body (i, δ) p.1))
        (st, true)).2

/-- **The brute-force check of a launch**: every group is run, and every load that is performed (with lazy guards
or without) and every store is tested against the size of its buffer. -/
def brute (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat)
    (lz : Bool := false) : Bool :=
  (List.range (axesSize gdims)).all fun g =>
    progOK lz k.ssize osizes k.lsize gdims params bufs g k.body () k.initState

end Brute

/-- A buffer of `n` reals, as the test of a launch sees it: its size. -/
def rbuf (n : Nat) : BufView Float32 .real := { size := n, get := fun _ => 0 }

/-- The test accepts only launches that the brute-force check accepts. -/
def sound (l : List (Bool × Bool)) : Bool := l.all fun r => !r.1 || r.2

/-- The test and the brute-force check agree. -/
def agree (l : List (Bool × Bool)) : Bool := l.all fun r => r.1 == r.2

/-- The number of launches the test accepts. -/
def accepted (l : List (Bool × Bool)) : Nat := (l.filter (·.1)).length

/-- The integers `lo, …, lo + n - 1`. -/
def ints (lo : Int) (n : Nat) : List Int := (List.range n).map fun i => lo + (i : Int)

/-! ### `axpyK` -/

/-- `axpyK` over `n` elements with buffers of `sx` and `sy` and an output of `so` elements: the test and the
brute-force check. -/
def axpyL (n sx sy so : Nat) : Bool × Bool :=
  (axpyK.toKernel.inBounds (R := Float32) ((1.0 : Float32), ()) (rbuf sx, rbuf sy, ()) [n] [so] [],
    brute axpyK.toKernel (R := Float32) ((1.0 : Float32), ()) (rbuf sx, rbuf sy, ()) [n] [so])

/-- All launches of `axpyK` with numbers below 4. -/
def axpyAll : List (Bool × Bool) :=
  (List.range 4).flatMap fun n => (List.range 4).flatMap fun sx => (List.range 4).flatMap fun sy =>
    (List.range 4).map fun so => axpyL n sx sy so

-- 256 launches: the test accepts exactly the launches in which nothing is out of bounds, 100 of them
#guard axpyAll.length = 256 && agree axpyAll && accepted axpyAll = 100
#guard axpyL 3 3 3 3 = (true, true)
#guard axpyL 3 2 3 3 = (false, false)
#guard axpyL 3 3 3 2 = (false, false)

/-! ### `gemv` -/

/-- `gemv` with `m` rows of `K`, buffers `A` of `sa` and `x` of `sx` elements, an output of `so`: the test and the
brute-force check. -/
def gemvL (m : Nat) (K : Int) (sa sx so : Nat) : Bool × Bool :=
  (gemv.toKernel.inBounds (R := Float32) (K, ()) (rbuf sa, rbuf sx, ()) [m] [so] [],
    brute gemv.toKernel (R := Float32) (K, ()) (rbuf sa, rbuf sx, ()) [m] [so])

/-- The launches of `gemv` with the rows `ms`, the row lengths `Ks` and small buffers. -/
def gemvAll (ms : List Nat) (Ks : List Int) : List (Bool × Bool) :=
  ms.flatMap fun m => Ks.flatMap fun K => (List.range 10).flatMap fun sa =>
    (List.range 4).flatMap fun sx => (List.range 4).map fun so => gemvL m K sa sx so

-- 3200 launches, with `K = -1` and without rows among them: the test accepts only launches in bounds
#guard (gemvAll [0, 1, 2, 3] (ints (-1) 5)).length = 3200 && sound (gemvAll [0, 1, 2, 3] (ints (-1) 5))
-- with a row and `K ≥ 0` it accepts exactly the launches in bounds, 500 of them
#guard agree (gemvAll [1, 2, 3] (ints 0 4)) && accepted (gemvAll [1, 2, 3] (ints 0 4)) = 500
#guard gemvL 3 3 9 3 3 = (true, true)
#guard gemvL 3 3 8 3 3 = (false, false)
#guard gemvL 3 3 9 2 3 = (false, false)
-- no loop runs for `K = -1`: nothing is loaded, and the test refuses (a negative parameter)
#guard gemvL 3 (-1) 0 0 3 = (false, true)

/-! ### `axpyS` -/

/-- `axpyS` over `n` elements, `y[yo + i ys] += a x[xo + i xs]`, with `x` of `sx` and `y` of `sy` elements and an
output of `so`: the test and the brute-force check. -/
def axpySL (n : Nat) (xo xs yo ys : Int) (sx sy so : Nat) : Bool × Bool :=
  (axpyS.toKernel.inBounds (R := Float32) ((1.0 : Float32), xo, xs, yo, ys, ()) (rbuf sy, rbuf sx, ()) [n] [so] [],
    brute axpyS.toKernel (R := Float32) ((1.0 : Float32), xo, xs, yo, ys, ()) (rbuf sy, rbuf sx, ()) [n] [so])

/-- The launches of `axpyS` over the numbers of elements `ns`, with offsets and strides from `lo` on. -/
def axpySAll (ns : List Nat) (lo : Int) : List (Bool × Bool) :=
  ns.flatMap fun n => (ints lo 3).flatMap fun xo => (ints lo 3).flatMap fun xs => (ints 0 2).flatMap fun yo =>
    (ints lo 3).flatMap fun ys => [0, 2, 4, 6].flatMap fun sx => [0, 3, 5].flatMap fun sy => [3, 5].map fun so =>
      axpySL n xo xs yo ys sx sy so

-- 5184 launches, with negative offsets and strides among them: the test accepts only launches in bounds
#guard (axpySAll [0, 1, 2, 3] (-1)).length = 5184 && sound (axpySAll [0, 1, 2, 3] (-1))
-- with an element and no negative number it accepts exactly the launches in bounds
#guard agree (axpySAll [1, 2, 3] 0) && accepted (axpySAll [1, 2, 3] 0) = 1206
-- `x[1 + 2 i]` for `i < 3` needs 6 elements, `y[2 i]` needs 5
#guard axpySL 3 1 2 0 2 6 5 5 = (true, true)
#guard axpySL 3 1 2 0 2 5 5 5 = (false, false)
#guard axpySL 3 1 2 0 2 6 5 4 = (false, false)

/-! ### `axpyN` -/

/-- `axpyN 1` over a grid of one axis: the test and the brute-force check. -/
def axpyN1L (n : Nat) (xo xs yo ys : Int) (sx sy so : Nat) : Bool × Bool :=
  ((axpyN 1).toKernel.inBounds (R := Float32) ((1.0 : Float32), xo, xs, yo, ys, ()) (rbuf sy, rbuf sx, ()) [n] [so] [],
    brute (axpyN 1).toKernel (R := Float32) ((1.0 : Float32), xo, xs, yo, ys, ()) (rbuf sy, rbuf sx, ()) [n] [so])

/-- The launches of `axpyN 1` over the numbers of elements `ns`, with offsets and strides from `lo` on. -/
def axpyN1All (ns : List Nat) (lo : Int) : List (Bool × Bool) :=
  ns.flatMap fun n => (ints lo 3).flatMap fun xo => (ints lo 3).flatMap fun xs => (ints 0 2).flatMap fun yo =>
    (ints lo 3).flatMap fun ys => [0, 2, 4, 6].flatMap fun sx => [0, 3, 5].flatMap fun sy => [3, 5].map fun so =>
      axpyN1L n xo xs yo ys sx sy so

#guard (axpyN1All [0, 1, 2, 3] (-1)).length = 5184 && sound (axpyN1All [0, 1, 2, 3] (-1))
#guard agree (axpyN1All [1, 2, 3] 0) && accepted (axpyN1All [1, 2, 3] 0) = 1206

/-- `axpyN 2` over an `a x b` grid, with the offset and the two strides of `x` and of `y`: the test and the
brute-force check. -/
def axpyN2L (a b : Nat) (xo x0 x1 yo y0 y1 : Int) (sx sy so : Nat) : Bool × Bool :=
  ((axpyN 2).toKernel.inBounds (R := Float32) ((1.0 : Float32), xo, x0, x1, yo, y0, y1, ()) (rbuf sy, rbuf sx, ())
      [a, b] [so] [],
    brute (axpyN 2).toKernel (R := Float32) ((1.0 : Float32), xo, x0, x1, yo, y0, y1, ()) (rbuf sy, rbuf sx, ())
      [a, b] [so])

/-- Launches of `axpyN 2` over small grids, with small strides and buffers. -/
def axpyN2All : List (Bool × Bool) :=
  [1, 2, 3].flatMap fun a => [1, 2].flatMap fun b => (ints 0 2).flatMap fun xo => (ints 0 3).flatMap fun x0 =>
    (ints 0 2).flatMap fun x1 => (ints 0 3).flatMap fun y0 => (ints 0 2).flatMap fun y1 =>
      [3, 6, 8].flatMap fun sx => [4, 6].map fun sy => axpyN2L a b xo x0 x1 0 y0 y1 sx sy sy

-- 2592 launches over grids of two axes: exactly the launches in bounds
#guard axpyN2All.length = 2592 && agree axpyN2All && accepted axpyN2All = 2236
-- a `3 x 2` grid, `x` row-major with rows of 2, `y` transposed (strides `1` and `3`): 6 elements each
#guard axpyN2L 3 2 0 2 1 0 1 3 6 6 6 = (true, true)
#guard axpyN2L 3 2 0 2 1 0 1 3 5 6 6 = (false, false)
#guard axpyN2L 3 2 0 2 1 0 1 3 6 6 5 = (false, false)

/-! ### `sumLanes` -/

/-- `sumLanes lg` over `G` groups with the parameters `n` and `P`, a buffer of `sx` elements and an output of `so`:
the test and the brute-force check. -/
def sumL (lg G : Nat) (n P : Int) (sx so : Nat) : Bool × Bool :=
  ((sumLanes lg).inBounds (R := Float32) (n, P, ()) (rbuf sx, ()) [G] [so] [],
    brute (sumLanes lg) (R := Float32) (n, P, ()) (rbuf sx, ()) [G] [so])

/-- Launches of `sumLanes 2` with small numbers. -/
def sumAll : List (Bool × Bool) :=
  [0, 1, 2].flatMap fun G => (ints 0 7).flatMap fun n => (ints 0 10).flatMap fun P =>
    [0, 3, 6, 9, 40].flatMap fun sx => [1, 2].map fun so => sumL 2 G n P sx so

-- 2100 launches: the test accepts only launches in bounds (191 of them), but not all of them
#guard sumAll.length = 2100 && sound sumAll && accepted sumAll = 191 && !agree sumAll
-- the launch of a sum (`P` lanes, `P = 4 groups`, a buffer of `n`): in bounds, and not accepted. The index
-- `p + j P` is bounded by the bounds of `p` and of `j` taken apart
#guard sumL 2 2 30 8 30 2 = (false, true)
#guard sumL 2 2 30 8 100 2 = (false, true)
-- accepted with room to spare
#guard sumL 2 1 6 1 9 1 = (true, true)

/-! ### `gemmTiled` -/

/-- `gemmTiled ts` for `I x K` times `K x J`. -/
def tiledL (ts I J K sa sb so : Nat) (lz : Bool) : Bool × Bool :=
  ((gemmTiled ts).inBounds (R := Float32) ((I : Int), (J : Int), (K : Int), ()) (rbuf sa, rbuf sb, ())
      [(I + ts - 1) / ts, (J + ts - 1) / ts] [so] [] [] lz,
    brute (gemmTiled ts) (R := Float32) ((I : Int), (J : Int), (K : Int), ()) (rbuf sa, rbuf sb, ())
      [(I + ts - 1) / ts, (J + ts - 1) / ts] [so] lz)

/-- The launches of `gemmTiled 2` for matrices with extents up to 3, with buffers of the sizes of the matrices or
one element short. -/
def tiledAll (lz : Bool) : List (Bool × Bool) :=
  [1, 2, 3].flatMap fun I => [1, 2, 3].flatMap fun J => [1, 2, 3].flatMap fun K =>
    [0, 1].flatMap fun da => [0, 1].flatMap fun db => [0, 1].map fun dc =>
      tiledL 2 I J K (I * K - da) (K * J - db) (I * J - dc) lz

-- lazy guards: 216 launches with buffers of the sizes of the matrices or one element short; the test accepts
-- exactly the launches in which no load that is performed and no store is out of bounds, the 27 with whole buffers
#guard (tiledAll true).length = 216 && agree (tiledAll true) && accepted (tiledAll true) = 27
-- every load counted: the loads of the tiles beyond the matrices are out of bounds in all but one of these
-- launches, and the test accepts none
#guard sound (tiledAll false) && accepted (tiledAll false) = 0 && ((tiledAll false).filter (·.2)).length = 1
#guard tiledL 2 3 3 3 9 9 9 true = (true, true)
#guard tiledL 2 3 3 3 9 9 9 false = (false, false)
-- with buffers that hold the whole tiles, also without the guards
#guard tiledL 2 3 3 3 100 100 9 false = (true, true)

/-! ### `gemmReg` -/

/-- `gemmReg` for `I x K` times `K x J` over its grid of tiles, with buffers of `sa`, `sb` and `so` elements: the
test and the brute-force check. -/
def regL (wy wx gm gn kv v I J K sa sb so : Nat) (lz : Bool) : Bool × Bool :=
  let bm := wy * (gm * v)
  let bn := wx * (gn * v)
  ((gemmReg wy wx gm gn kv v).inBounds (R := Float32) ((I : Int), (J : Int), (K : Int), ()) (rbuf sa, rbuf sb, ())
      [(I + bm - 1) / bm, (J + bn - 1) / bn] [so] [] [] lz,
    brute (gemmReg wy wx gm gn kv v) (R := Float32) ((I : Int), (J : Int), (K : Int), ()) (rbuf sa, rbuf sb, ())
      [(I + bm - 1) / bm, (J + bn - 1) / bn] [so] lz)

/-- The launches of `gemmReg` for matrices with extents up to 3 (and `K` up to 4), with buffers of the sizes of
the matrices or one element short. -/
def regAll (wy wx gm gn kv v : Nat) (lz : Bool) : List (Bool × Bool) :=
  [1, 2, 3].flatMap fun I => [1, 2, 3].flatMap fun J => [1, 2, 3, 4].flatMap fun K =>
    [0, 1].flatMap fun da => [0, 1].flatMap fun db => [0, 1].map fun dc =>
      regL wy wx gm gn kv v I J K (I * K - da) (K * J - db) (I * J - dc) lz

-- lazy guards, scalar loads (`v = 1`): 288 launches, exactly the 36 with whole buffers
#guard (regAll 2 2 1 1 2 1 true).length = 288 && agree (regAll 2 2 1 1 2 1 true) && accepted (regAll 2 2 1 1 2 1 true) = 36
-- lazy guards, vector loads of two (`v = 2`): the same
#guard agree (regAll 1 2 1 1 1 2 true) && accepted (regAll 1 2 1 1 1 2 true) = 36
-- every load counted: none of these launches is in bounds, and none is accepted
#guard sound (regAll 1 2 1 1 1 2 false) && accepted (regAll 1 2 1 1 1 2 false) = 0 &&
  ((regAll 1 2 1 1 1 2 false).filter (·.2)).length = 0
#guard regL 2 2 1 1 2 1 3 3 4 12 12 9 true = (true, true)
#guard regL 2 2 1 1 2 1 3 3 4 11 12 9 true = (false, false)
#guard regL 1 2 1 1 1 2 3 3 4 12 12 9 true = (true, true)
#guard regL 1 2 1 1 1 2 3 3 4 12 11 9 true = (false, false)
#guard regL 1 2 1 1 1 2 3 3 4 12 12 8 true = (false, false)

/-! ### Indices loaded from a buffer of integers -/

/-- `y[gid] = x[idx[gid]]`: the buffers are `idx` (integers) and `x`. -/
def gatherIdx : ElemKernel .real where
  sig := { params := [], bufs := [.int, .real] }
  body := .ret (.load (.there .here) (.load .here .gid))

-- the elements of `idx` are non-negative (a condition) and at most `erange0`, their proved magnitude
#guard conds gatherIdx.toKernel = some ["groups ≤ size0", "elems0 ≥ 0", "1 + erange0 ≤ size1", "groups ≤ osize0"]

/-- A buffer of integers with the given elements. -/
def ibuf (l : List Int) : BufView Float32 .int := { size := l.length, get := fun i => l.getD i 0 }

/-- `gatherIdx` over `n` elements with the indices `idx`, a buffer `x` of `sx` elements, the magnitude `mag` of
the indices and whether they are known to be non-negative. -/
def gatherL (n : Nat) (idx : List Int) (sx mag : Nat) (nonneg : Bool) : Bool × Bool :=
  (gatherIdx.toKernel.inBounds (R := Float32) () (ibuf idx, rbuf sx, ()) [n] [n] [mag] [nonneg],
    brute gatherIdx.toKernel (R := Float32) () (ibuf idx, rbuf sx, ()) [n] [n])

#guard gatherL 3 [4, 0, 2] 5 4 true = (true, true)
-- the magnitude of the indices is not below the size of `x`
#guard gatherL 3 [4, 0, 2] 4 4 true = (false, false)
-- in bounds, but the indices are not known to be non-negative, or are only known to be below 9
#guard gatherL 3 [4, 0, 2] 5 4 false = (false, true)
#guard gatherL 3 [4, 0, 2] 5 9 true = (false, true)

end NumLean.Tests.KernelLang.MachineInBounds
