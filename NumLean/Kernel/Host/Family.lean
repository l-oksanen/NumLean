module

public import NumLean.Kernel.Host.Compiled

/-!
# The compiled code of a given kernel, and of a family of kernels

`Host.Compiled R` holds its kernel. Here the kernel is in the type:

* `Host.Code k R`: a compiled kernel whose kernel is `k`. `@[kernel_extern]` on a constant `X` that is a kernel
  declares `X.host32 : Host.Code X Float32` and `X.host64 : Host.Code X Float64`. Its launches take the
  arguments of the launches of `k`: `Code.run`, `Code.runInPlace` and
  `Code.runAt` (one output, no proof);
* `Host.Family fam R`: **a family of kernels `fam : Nat → Kernel` with a table of compiled members**: for a
  number `r`, the compiled code of `fam r` or nothing. `@[kernel_extern (members := n)]` on a constant
  `X : Nat → …` declares `X.host32`, `X.host64` with the members `0, …, n` compiled (`Family.nil`,
  `Family.cons`). A kernel that depends on a number of the launch (the number of normalised axes of two
  layouts) is launched through its family: `Family.run F r …`, `Family.runInPlace F r …`. The member `r` runs
  its compiled code if it has one, and **the semantics otherwise** (`Host.semantics`: a stop of the program unless `NUMLEAN_ALLOW_SEMANTICS=1`).

The kernel `fam r` is in the type of a launch only: a launch of a compiled member does not build it. (The
functions here are `@[inline]`, so that the compiler sees that the kernel, an argument of `Code.run`, is not
used.)

The theorems (every launch is the launch of the kernel) are in `Host/FamilyLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

/-- **The compiled code of the kernel `k`** for the host tensors of the scalar `R`. -/
abbrev Code (k : Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Type 2 :=
  { c : Compiled R // c.k = k }

namespace Code

variable {k : Kernel}

/-- **The launch of the compiled kernel `k`**: `Kernel.run k` (`Code.Lemmas.run_eq`). `team`: the team word
(`Host.Compiled.run`; the result does not depend on it). -/
@[inline] def run (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (team : Nat := 1) : Tensor R (Fin m) :=
  match k, c, params, ins, h with
  | _, ⟨c, rfl⟩, params, ins, h => c.run params ins gdims init h team

/-- **The output number `o` of a launch of the compiled kernel `k`**, from its contents `init`:
`Kernel.evalTensorAt k` (`Code.Lemmas.runAt_eq`). It takes no proof: one pass of a kernel with several outputs. -/
@[inline] def runAt (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => c.runAt params ins gdims o init

/-- **The update in place of the compiled kernel `k`**: `Kernel.runInPlace k` (`Code.Lemmas.runInPlace_eq`). -/
@[inline] def runInPlace (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (j : Var k.sig.bufs .real) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) (team : Nat := 1) :
    Tensor R (Fin (ins.get j).size) :=
  match k, c, params, ins, j, h, hs with
  | _, ⟨c, rfl⟩, params, ins, j, h, hs => c.runInPlace params ins gdims j h hs team

end Code

/-- **A family of kernels with a table of compiled members**: the compiled code of `fam r`, for the numbers `r`
that have one. -/
abbrev Family (fam : Nat → Kernel) (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Type 2 :=
  (r : Nat) → Option (Code (fam r) R)

namespace Family

variable {fam : Nat → Kernel}

/-- The family without a compiled member. -/
def nil : Family fam R := fun _ => none

/-- The family `F` with the compiled code `c` for the member `i`. -/
def cons (i : Nat) (c : Code (fam i) R) (F : Family fam R) : Family fam R :=
  fun r => if h : i = r then some (h ▸ c) else F r

/-- **The launch of a member without compiled code**: the reference of `fam r` for the output that starts as
`init`, through `Host.semantics` (a stop of the program unless `NUMLEAN_ALLOW_SEMANTICS=1`). A function of its own, not inlined: the kernel `fam r` is built
here only. -/
@[noinline] def slow (fam : Nat → Kernel) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  semantics (fun _ => s!"the member {r} of a family of compiled kernels")
    (fun _ => s!"the family has no compiled code for the member {r} (`@[kernel_extern]` compiles the members " ++
      "`0, …, n` of its option `members`; the families of the library compile 0 to 6, and a launch through a " ++
      s!"layout of {r} axes asks for the member {r})")
    fun _ => (fam r).evalTensor params ins gdims init

/-- **The launch of the member `r` of a family**: `Kernel.run (fam r)` (`Family.Lemmas.run_eq`). The compiled
code of the member if the table has it, the semantics otherwise. `team`: the team word of a compiled member
(`Host.Code.run`; the result does not depend on it). -/
@[inline] def run (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) (team : Nat := 1) : Tensor R (Fin m) :=
  match F r with
  | some c => c.run params ins gdims init h team
  | none => slow fam r params ins gdims init

/-- **The update in place of the member `r` of a family**: `Kernel.runInPlace (fam r)`
(`Family.Lemmas.runInPlace_eq`). -/
@[inline] def runInPlace (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size) (team : Nat := 1) :
    Tensor R (Fin (ins.get j).size) :=
  match F r with
  | some c => c.runInPlace params ins gdims j h hs team
  | none => slow fam r params ins gdims (ins.get j).tensor

end Family

end Host

end NumLean.KernelLang
