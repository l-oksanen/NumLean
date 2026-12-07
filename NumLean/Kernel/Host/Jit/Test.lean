/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Test

/-!
# The test of a launch, compiled with the JIT text

`Host.Plan.test` interprets the plan of a kernel at every launch: 3 to 4 µs for `updN .axpy 1`, most of the fixed
cost of a launch through the JIT. A precompiled kernel has the test as straight-line Lean that the kernel of Lean
checks (`Host.testText`, `Host/Extern/TestText.lean`); a kernel compiled at run time cannot have new Lean code, so
here **the arithmetic of the test is C**, printed into the text of the kernel (`Host.Jit.text`) and compiled with
it:

* **the leaves** of the plan (`leaves`): the numbers of a launch that are no products, quotients or sizes of the
  output (`Bound.Atom.groups`, `gdim`, `gaxis0`, `size`, `dim`, `param`, `erange`), and the conditions that are no
  polynomials (`InBounds.Cond.param`, `elems`). Lean reads them at every launch with the functions `Plan.test`
  reads them with (`Host.atom`, `Host.condOK`; `testInputs` lists them), as 64-bit words written after the slots
  of the context of the launch (`Host.Jit.fillLeaves`, `Prepared.launchImpl`), a number from `2^64 - 1` on as
  `2^64 - 1` (`sat64`);
* **the C** (`testText`): `uint8_t numlean_jit_test(const uint64_t* in, uint64_t m, uint64_t o)`, the bound and
  the conditions of the plan as `Host.polyVal`, `Host.condsOK` compute them, in 128-bit unsigned integers with one
  value `HK_SAT` for "unknown". **The invariant: every value that is not `HK_SAT` is exact** (the value of
  `Plan.test`). An input of `2^64 - 1` is `HK_SAT`; a sum, product or quotient with an `HK_SAT` operand is
  `HK_SAT` unless the result does not depend on it (`0 * x = 0`, `cdiv a c = 1` for `a ≤ 1`); an overflow of 128
  bits is `HK_SAT`. A bound that is `HK_SAT` gives the semantics; a comparison of a condition with an `HK_SAT`
  side is false (the verdict is then the code with bounds tests). It returns `0`
  (the semantics), `1` (`Verdict.i64`) or `2` (`Verdict.i64In`): the JIT runs the text with 64-bit integers only
  (`Verdict.to64`).

The first test of `Plan.test` (a kernel that calls a primitive with a precondition, without `proved`) and the test
of the grid and of the storage of the buffers stay in Lean (`Host.Jit.Prepared.test`, `Host/Jit/Launch.lean`).
That the C computes `Plan.test` of the plan is **trusted** (`Host.Jit.Prepared.test`); it is tested against
`Plan.test` (`Tests/Kernel/Host/Jit.lean`).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open _root_.NumLean.KernelLang.Bound

/-- The leaves of an atom, added to `acc` (each once). -/
def leavesAtom (acc : Array Atom) : Atom → Array Atom
  | .mul a b => leavesAtom (leavesAtom acc a) b
  | .cdiv a c => leavesAtom (leavesAtom acc c) a
  | .osize _ => acc
  | a => if acc.contains a then acc else acc.push a

/-- The leaves of the terms of a polynomial. -/
def leavesPoly (acc : Array Atom) (ts : List (Mono × Nat)) : Array Atom :=
  ts.foldl (fun acc t => t.1.foldl leavesAtom acc) acc

/-- The conditions of a plan. -/
def conds (p : Plan) : List InBounds.Cond := p.conds.getD []

/-- **The leaves of a plan**: the atoms that Lean reads, in the order of the inputs of the C test. -/
def leaves (p : Plan) : Array Atom :=
  let acc := match p.bound with
    | some q => leavesPoly #[] q.terms
    | none => #[]
  (conds p).foldl (fun acc c => match c with
    | .any alts => alts.foldl (fun acc s => leavesPoly (leavesPoly acc s.neg.terms) s.pos.terms) acc
    | _ => acc) acc

/-- The conditions of a plan that are no polynomials, in the order of the inputs after the leaves. -/
def flagConds (p : Plan) : Array InBounds.Cond :=
  ((conds p).filter fun c => match c with
    | .any _ => false
    | _ => true).toArray

variable {R Rs : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
  [NumLean.SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The inputs of the C test** of a launch: the values of the leaves (`Host.atom`), then the flags of the
conditions that are no polynomials (`Host.condOK`, `1` or `0`). The C reads a number that is no scalar of the
runtime (one of at least `2^63`) as saturated (`numlean_jit_run_test`, `c/numlean_jit.c`). -/
def testInputs (lv : Array Atom) (fc : Array InBounds.Cond) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (o : Nat) : Array Nat :=
  let ng := axesSize gdims
  let b := lv.foldl (fun b a => b.push (atom k params ins gdims ng o 0 a)) (Array.emptyWithCapacity (lv.size + fc.size))
  fc.foldl (fun b c => b.push (if condOK (fun _ => 0) k.sig.params params k.sig.bufs ins c then 1 else 0)) b

/-! ### The C text -/

/-- The C of an atom, with the leaves `lv` read from `hk_in`; `n` the text of the elements of the output. -/
def atomC (lv : Array Atom) (n : String) : Atom → String
  | .mul a b => s!"hk_mul({atomC lv n a}, {atomC lv n b})"
  | .cdiv a c => s!"hk_cdiv({atomC lv n a}, {atomC lv n c})"
  | .osize j => s!"(hk_o == {j} ? {n} : (hk_n)0)"
  | a => match lv.idxOf? a with
    | some i => s!"hk_ld(hk_in[{i}])"
    | none => "(hk_n)0"

/-- The C of a monomial, as `Host.monoVal` associates it. -/
def monoC (lv : Array Atom) (n : String) : Mono → String
  | [] => "(hk_n)1"
  | [a] => atomC lv n a
  | a :: m => s!"hk_mul({atomC lv n a}, {monoC lv n m})"

/-- The C of a polynomial, as `Host.polyVal` associates it. -/
def polyC (lv : Array Atom) (n : String) : List (Mono × Nat) → String
  | [] => "(hk_n)0"
  | [t] => termC t
  | t :: ts => s!"hk_add({termC t}, {polyC lv n ts})"
where
  /-- A term, as `Host.termVal`. -/
  termC (t : Mono × Nat) : String :=
    match t.1 with
    | [] => s!"(hk_n){t.2}u"
    | m => if t.2 = 1 then monoC lv n m else s!"hk_mul((hk_n){t.2}u, {monoC lv n m})"

/-- The C of a condition, as `Host.condOK`; `fc` the conditions read by Lean (after the `nl` leaves). -/
def condC (lv : Array Atom) (fc : Array InBounds.Cond) (c : InBounds.Cond) : String :=
  match c with
  | .any alts =>
    let xs := alts.map fun s => s!"hk_ble({polyC lv "nD" s.neg.terms}, {polyC lv "nD" s.pos.terms})"
    if xs.isEmpty then "0" else " || ".intercalate (xs.map (s!"({·})"))
  | c => match fc.idxOf? c with
    | some i => s!"(hk_in[{lv.size + i}] != 0)"
    | none => "0"

/-- **The C test of a plan** (see the module documentation). -/
def testText (p : Plan) : String :=
  let lv := leaves p
  let fc := flagConds p
  let ws := ", ".intercalate (p.owidths.map fun w => s!"{w}u")
  let nw := p.owidths.length
  let helpers :=
    "typedef unsigned __int128 hk_n;\n" ++
    "#define HK_SAT (~(hk_n)0)\n" ++
    "static inline hk_n hk_ld(uint64_t x) { return x == ~(uint64_t)0 ? HK_SAT : (hk_n)x; }\n" ++
    "static inline hk_n hk_add(hk_n a, hk_n b) { hk_n r; if (a == HK_SAT || b == HK_SAT || " ++
      "__builtin_add_overflow(a, b, &r)) return HK_SAT; return r; }\n" ++
    "static inline hk_n hk_mul(hk_n a, hk_n b) { hk_n r; if (a == 0 || b == 0) return 0; " ++
      "if (a == HK_SAT || b == HK_SAT || __builtin_mul_overflow(a, b, &r)) return HK_SAT; return r; }\n" ++
    "static inline hk_n hk_cdiv(hk_n a, hk_n c) { if (a == HK_SAT || c == HK_SAT) return a <= 1 ? 1 : HK_SAT; " ++
      "hk_n a1 = a == 0 ? 0 : a - 1; return (c == 0 ? 0 : a1 / c) + 1; }\n" ++
    "static inline int hk_below(hk_n b, int s) { return b != HK_SAT && (b >> s) == 0; }\n" ++
    "static inline int hk_ble(hk_n x, hk_n y) { return x != HK_SAT && y != HK_SAT && x <= y; }\n"
  let head :=
    "__attribute__((visibility(\"default\"))) uint8_t numlean_jit_test(const uint64_t* hk_in, uint64_t hk_m, " ++
      "uint64_t hk_o) {\n" ++
    "  (void)hk_in; (void)hk_o;\n" ++
    (if nw = 0 then "  hk_n wd = 1;\n"
     else s!"  static const uint64_t hk_w[{nw}] = \{{ws}};\n  hk_n wd = hk_o < {nw} ? hk_w[hk_o] : 1;\n") ++
    "  hk_n m = hk_ld(hk_m);\n" ++
    "  hk_n nU = wd == 1 || m == HK_SAT ? m : wd == 0 ? 0 : (m + wd - 1) / wd;\n" ++
    "  hk_n nD = wd == 1 || m == HK_SAT ? m : wd == 0 ? 0 : m / wd;\n" ++
    "  (void)nU; (void)nD;\n"
  match p.bound with
  | none => helpers ++ head ++ "  return 0;\n}\n"
  | some q =>
    let allIn := match p.conds with
      | none => "0"
      | some [] => "1"
      | some cs => " && ".intercalate (cs.map fun c => s!"({condC lv fc c})")
    helpers ++ head ++
      s!"  hk_n b = {polyC lv "nU" q.terms};\n" ++
      "  if (!(hk_below(b, 63) && hk_below(m, 63))) return 0;\n" ++
      s!"  int allIn = {allIn};\n" ++
      "  return allIn ? 2 : 1;\n}\n"

end NumLean.KernelLang.Host.Jit
