module

public import NumLean.SmallTensor
public import NumLean.Tensor

/-!
# The kernel IR

A small first-order language for per-element kernels. The IR mentions **no scalar type**: `Ty.real` is a symbol
that each model interprets (`Ty.denote R`), so one tree has a meaning at `ℝ`, at `Float32`, at `Float64`, and is
the text that a backend prints. `int` is the **mathematical integers** (`Int`) in every model: no theorem about a
kernel needs a bound on a size or an index. A backend chooses a machine width per launch (the bound of a kernel,
`Kernel/Machine/`: 32 bits when every integer of the launch fits, else 64 bits, else it runs the semantics itself).

* `Var Γ τ` is a typed de Bruijn index into the context `Γ` (the innermost variable is `here`); `Var.inl`,
  `Var.inr`, `Var.split` are the variables of two contexts one after the other, `Var.cons` a function on the
  variables of `σ :: Γ`.
* `Expr S Γ τ` is an expression of type `τ` over the kernel signature `S` (the scalar parameters and the input
  buffers) and the local variables `Γ`. Expressions have no effects.
* `Stmt S Γ` is a statement over the mutable locals `Γ`: assignment, a scoped declaration, `if`, and a `for`
  loop over an integer range whose bounds are evaluated once.
* `Body S Γ τ` is a statement list that ends in the returned expression.
* `ElemKernel` is a signature and a body that computes the output element of the work item `gid`.

There are no theorems about the IR itself; the ones about its semantics are in `IR/EvalLemmas.lean`. Proof
obligation kept here: `Range.Lemmas.InR.none` (the default proof of `Prim.range_sound`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The types of the language. `real` is the model's scalar; `int` is an integer without a bound; `vec n` is a
small vector of `n` reals, held in registers. The dimension `n` is a Lean number: it may be a variable of the Lean
function that builds the kernel, so a kernel is written once for every dimension and each dimension is its own
tree. -/
inductive Ty where
  | real
  | int
  | bool
  /-- A small array of reals with the shape `s`: a vector `real[n]` is `arr h(n)` (`Ty.vec n`), a matrix
  `real[m, n]` is `arr h(m, n)` (`Ty.mat m n`). Its values are NumLean's `SmallTensor R s`. -/
  | arr {r : Rank} (s : Shape r)
  /-- An unsigned machine integer with modular arithmetic: `u32` (`uint false`, Lean's `UInt32`) or `u64`
  (`uint true`, `UInt64`). Unlike `int`, its width is part of the type and its arithmetic wraps. -/
  | uint (bits64 : Bool)
  /-- A small array of integers with the shape `s` (`int[n]` is `iarr h(n)`): NumLean's `SmallTensor Int s`. As
  for `int`, the components are the mathematical integers, and a backend may use machine integers for a launch in
  which every component fits. -/
  | iarr {r : Rank} (s : Shape r)
  deriving Inhabited

/-- A small vector of `n` reals. -/
abbrev Ty.vec (n : Nat) : Ty := .arr h(n)

/-- A small vector of `n` integers. -/
abbrev Ty.ivec (n : Nat) : Ty := .iarr h(n)

/-- A small matrix of `m x n` reals. -/
abbrev Ty.mat (m n : Nat) : Ty := .arr h(m, n)

/-- The values of a type in the model with real scalar `R`: a small array is a `SmallTensor R s`. -/
@[reducible] def Ty.denote (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : Ty → Type
  | .real => R
  | .int => Int
  | .bool => Bool
  | .arr s => SmallTensor R s
  | .uint false => UInt32
  | .uint true => UInt64
  | .iarr s => SmallTensor Int s

/-- The number of scalars of a value of the type in a buffer: the number of components of a small array, else
`1`. -/
def Ty.width : Ty → Nat
  | .arr s => s.numel
  | .iarr s => s.numel
  | _ => 1

/-- The values of the variables of a context: a nested tuple. -/
@[reducible] def Env (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : List Ty → Type
  | [] => Unit
  | τ :: Γ => τ.denote R × Env R Γ

/-- The values of a list of types from one value per position. -/
def Env.ofFn {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    (ts : List Ty) → ((i : Fin ts.length) → (ts.get i).denote R) → Env R ts
  | [], _ => ()
  | _ :: ts, f => (f ⟨0, Nat.succ_pos _⟩, Env.ofFn ts fun i => f i.succ)

namespace Range

/-- A closed interval of integers. -/
structure Itv where
  lo : Int
  hi : Int
  deriving Repr

/-- An integer value lies in its range when the range is known; nothing is claimed otherwise, or for a value of
another type. -/
def InR {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] :
    (τ : Ty) → Option Itv → τ.denote R → Prop
  | .int, some i, x => i.lo ≤ (x : Int) ∧ (x : Int) ≤ i.hi
  | .iarr s, some i, x => ∀ k : Fin s.numel, i.lo ≤ (x : SmallTensor Int s).getFlat k ∧ (x : SmallTensor Int s).getFlat k ≤ i.hi
  | _, _, _ => True

/-- Proof obligation of `Prim` (the default of its field `range_sound`): no range holds of every value. -/
theorem Lemmas.InR.none {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (τ : Ty) (x : τ.denote R) :
    InR τ none x := by
  cases τ <;> trivial

end Range

/-- A variable of type `τ` in the context `Γ`: a typed de Bruijn index. -/
inductive Var : List Ty → Ty → Type where
  | here {τ : Ty} {Γ : List Ty} : Var (τ :: Γ) τ
  | there {τ σ : Ty} {Γ : List Ty} : Var Γ τ → Var (σ :: Γ) τ

/-- The de Bruijn index: `0` for the innermost variable. -/
def Var.idx {Γ : List Ty} {τ : Ty} : Var Γ τ → Nat
  | .here => 0
  | .there v => v.idx + 1

/-- A variable of the first of two lists. -/
def Var.inl : {Γ Δ : List Ty} → {τ : Ty} → Var Γ τ → Var (Γ ++ Δ) τ
  | _ :: _, _, _, .here => .here
  | _ :: _, _, _, .there v => .there (Var.inl v)

/-- A variable of the second of two lists. -/
def Var.inr : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var Δ τ → Var (Γ ++ Δ) τ
  | [], _, _, v => v
  | _ :: Γ, _, _, v => .there (Var.inr Γ v)

/-- A variable of two lists, one after the other, as a variable of one of them. -/
def Var.split : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var (Γ ++ Δ) τ → Var Γ τ ⊕ Var Δ τ
  | [], _, _, v => .inr v
  | _ :: _, _, _, .here => .inl .here
  | _ :: Γ, _, _, .there v =>
    match Var.split Γ v with
    | .inl u => .inl (.there u)
    | .inr u => .inr u

/-- A function on the variables of `σ :: Γ` from its value at the first variable and a function on the variables
of `Γ`. -/
def Var.cons {σ : Ty} {Γ : List Ty} {motive : Ty → Type 2} (head : motive σ)
    (tail : {τ : Ty} → Var Γ τ → motive τ) : {τ : Ty} → Var (σ :: Γ) τ → motive τ
  | _, .here => head
  | _, .there v => tail v

/-- The signature of a kernel: the types of its parameters, the element types of the buffers it reads, and the
element types of the buffers it may store to (none for a per-element kernel, whose only output is its result). -/
structure Sig where
  params : List Ty
  bufs : List Ty
  outs : List Ty := []

/-- Unary real operations. -/
inductive RUn where
  | neg | abs | sqrt | exp | log | sin | cos
  deriving DecidableEq, Repr

/-- Binary real operations; `min` and `max` are the model's (`ROps.min`, `ROps.max`: NaN-propagating on floats). -/
inductive RBin where
  | add | sub | mul | div | min | max
  deriving DecidableEq, Repr

/-- Binary integer operations. `div` and `mod` are `Int.tdiv` and `Int.tmod`: the quotient rounds toward zero and
the remainder has the sign of the dividend, as in C; moreover `a / 0 = 0` and `a % 0 = a`. -/
inductive IBin where
  | add | sub | mul | div | mod | min | max
  deriving DecidableEq, Repr

/-- Comparisons (`>` and `≥` are written by swapping the operands). -/
inductive Cmp where
  | lt | le | eq | ne
  deriving DecidableEq, Repr

/-! ### Primitives

A primitive is a function that a kernel calls and that the IR does not define: its meaning is a Lean function,
and a backend prints its call. **A backend prints only the primitives of NumLean's library**, the closed set
`LibOp`: the code generator takes the text of a call from `LibOp.tag`, and a primitive that is one of them carries
the proof that its meaning is that operation's (`Prim.lib_spec`). A primitive made by a user (`lib := none`) has a
meaning and no text: a kernel that calls it runs the semantics (`Kernel.codegenIssues` names it, and
`@[kernel_extern]` refuses such a kernel). So no text a user writes reaches compiled code.

**A primitive may have a precondition** (`Prim.pre?`, a predicate on the argument values in every model): the
meaning stays total (`Expr.eval` is `f.spec` for every argument), and what depends on the precondition is the
range rule (`Prim.range_sound`) and the text of the library operation (`LibOp.Pre`, `Prim.lib_pre`). A launch of
compiled code needs a proof that every call of the launch satisfies its precondition (`Kernel.CallsPre`,
`Machine/CallsPre.lean`). -/

/-- The value of the small array of integers `v` at the component `k` (row-major), `0` out of bounds. -/
def icomp {r : Rank} {s : Shape r} (v : SmallTensor Int s) (k : Int) : Int :=
  if h : 0 ≤ k ∧ k.toNat < s.numel then v.getFlat ⟨k.toNat, h.2⟩ else 0

/-- `v` with component `k` replaced by `x`; `v` when `k` is out of bounds. -/
def isetc {r : Rank} {s : Shape r} (v : SmallTensor Int s) (k : Int) (x : Int) : SmallTensor Int s :=
  if 0 ≤ k ∧ k.toNat < s.numel then SmallTensor.ofFlat fun j => if j.val = k.toNat then x else v.getFlat j
  else v

/-- The natural literal `n` in the model: `0` and `1` are the model's `0` and `1` (so they are the `0` and `1` of
NumLean's definitions in every model, by definition), the others are the casts `(n : R)`. -/
def litNatVal {R : Type} [ROps R] : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ((n + 2 : Nat) : R)

/-- The binary operations of unsigned integers, modulo the width. -/
inductive UBin where
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving DecidableEq, Repr

/-- A binary operation on `UInt32`. -/
def UBin.eval32 : UBin → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- A binary operation on `UInt64`. -/
def UBin.eval64 : UBin → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- The C text of a binary operation of unsigned integers of 32 bits (`false`) or 64 bits (`true`). -/
def UBin.tag : UBin → Bool → String
  | .add, _ => "({0} + {1})"
  | .sub, _ => "({0} - {1})"
  | .mul, _ => "({0} * {1})"
  | .div, _ => "(({1}) == 0 ? ({1}) : ({0}) / ({1}))"
  | .mod, _ => "(({1}) == 0 ? ({0}) : ({0}) % ({1}))"
  | .and, _ => "({0} & {1})"
  | .or, _ => "({0} | {1})"
  | .xor, _ => "({0} ^ {1})"
  | .shl, false => "({0} << (({1}) & 31u))"
  | .shl, true => "({0} << (({1}) & 63ul))"
  | .shr, false => "({0} >> (({1}) & 31u))"
  | .shr, true => "({0} >> (({1}) & 63ul))"

/-- The comparisons of unsigned integers. -/
inductive UCmp where
  | lt | le | eq | ne
  deriving DecidableEq, Repr

/-- A comparison of `UInt32`. -/
def UCmp.eval32 : UCmp → UInt32 → UInt32 → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => a == b
  | .ne, a, b => a != b

/-- A comparison of `UInt64`. -/
def UCmp.eval64 : UCmp → UInt64 → UInt64 → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .eq, a, b => a == b
  | .ne, a, b => a != b

/-- The C text of a comparison of unsigned integers. -/
def UCmp.tag : UCmp → String
  | .lt => "({0} < {1})"
  | .le => "({0} <= {1})"
  | .eq => "({0} == {1})"
  | .ne => "({0} != {1})"

/-- The componentwise operations of small arrays of integers. -/
inductive IVBin where
  | add | sub | mul
  deriving DecidableEq, Repr

/-- A componentwise operation on one component. -/
def IVBin.eval : IVBin → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- The C text of a componentwise operation (on the component being computed, in the unsigned type). -/
def IVBin.tag : IVBin → String
  | .add => "(I)((U)({0@}) + (U)({1@}))"
  | .sub => "(I)((U)({0@}) - (U)({1@}))"
  | .mul => "(I)((U)({0@}) * (U)({1@}))"

/-- **The primitives that a backend prints**: the closed set of NumLean's library (`Lib/Prim.lean`,
`Lib/UInt.lean`, `Lib/IVec.lean`, the literals `Expr.ulit` and `Expr.izero`). Each has a meaning (`LibOp.spec`) and
a text (`LibOp.tag`, a template of `Codegen.primC`), and the text of every one of them is trusted to compute its
meaning (the trusted base of the code generator, `Codegen/Lower.lean`). -/
inductive LibOp : List Ty → Ty → Type where
  /-- `ROps.fma a x y`. -/
  | fma : LibOp [.real, .real, .real] .real
  /-- `ROps.tanh x`. -/
  | tanh : LibOp [.real] .real
  /-- `ROps.isNaN x`: `x != x` (IEEE comparisons; no header needed). -/
  | isNaN : LibOp [.real] .bool
  /-- `ROps.isInf x`: `x - x` is `NaN` and `x` is not (an infinity minus itself is `NaN`). -/
  | isInf : LibOp [.real] .bool
  /-- A binary operation of unsigned integers. -/
  | ubin (op : UBin) (b : Bool) : LibOp [.uint b, .uint b] (.uint b)
  /-- A comparison of unsigned integers. -/
  | ucmp (op : UCmp) (b : Bool) : LibOp [.uint b, .uint b] .bool
  /-- The integer modulo `2 ^ 32`. -/
  | u32 : LibOp [.int] (.uint false)
  /-- The integer modulo `2 ^ 64`. -/
  | u64 : LibOp [.int] (.uint true)
  /-- The unsigned integer as an integer. -/
  | toInt (b : Bool) : LibOp [.uint b] .int
  /-- The unsigned integer as a real. -/
  | ureal (b : Bool) : LibOp [.uint b] .real
  /-- A `u32` as a `u64`. -/
  | widen : LibOp [.uint false] (.uint true)
  /-- A `u64` modulo `2 ^ 32`. -/
  | narrow : LibOp [.uint true] (.uint false)
  /-- The unsigned literal `n` modulo the width. -/
  | ulit (b : Bool) (n : Nat) : LibOp [] (.uint b)
  /-- The component `k` of a small array of integers. -/
  | igetAt {r : Rank} (s : Shape r) (k : Nat) : LibOp [.iarr s] .int
  /-- The component at a computed index. -/
  | iget {r : Rank} (s : Shape r) : LibOp [.iarr s, .int] .int
  /-- The array with the component `k` replaced. -/
  | isetAt {r : Rank} (s : Shape r) (k : Nat) : LibOp [.iarr s, .int] (.iarr s)
  /-- The array with the component at a computed index replaced. -/
  | iset {r : Rank} (s : Shape r) : LibOp [.iarr s, .int, .int] (.iarr s)
  /-- A componentwise operation. -/
  | ibin (op : IVBin) {r : Rank} (s : Shape r) : LibOp [.iarr s, .iarr s] (.iarr s)
  /-- The array of zeros. -/
  | izero {r : Rank} (s : Shape r) : LibOp [] (.iarr s)
  /-- `ROps.floorInt x` for a finite `x` with `0 ≤ ⌊x⌋ < 2^31`: a truncating conversion to `int` (`LibOp.Pre`). -/
  | truncI32 : LibOp [.real] .int
  /-- `ROps.floorInt x` for a finite `x` with `-2^31 ≤ ⌊x⌋ < 2^31`: a truncating conversion to `int` and a
  correction by one for a negative non-integer (`LibOp.Pre`). -/
  | floorI32 : LibOp [.real] .int

/-- **The meaning of a library primitive**, in every model. -/
def LibOp.spec : {args : List Ty} → {ret : Ty} → LibOp args ret → {R : Type} → [ROps R] →
    {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → Env R args → ret.denote R
  | _, _, .fma, _, _, _, _, xs => ROps.fma xs.1 xs.2.1 xs.2.2.1
  | _, _, .tanh, _, _, _, _, xs => ROps.tanh xs.1
  | _, _, .isNaN, _, _, _, _, xs => ROps.isNaN xs.1
  | _, _, .isInf, _, _, _, _, xs => ROps.isInf xs.1
  | _, _, .ubin op false, _, _, _, _, xs => op.eval32 xs.1 xs.2.1
  | _, _, .ubin op true, _, _, _, _, xs => op.eval64 xs.1 xs.2.1
  | _, _, .ucmp op false, _, _, _, _, xs => op.eval32 xs.1 xs.2.1
  | _, _, .ucmp op true, _, _, _, _, xs => op.eval64 xs.1 xs.2.1
  | _, _, .u32, _, _, _, _, xs => UInt32.ofNat ((xs.1 : Int) % 4294967296).toNat
  | _, _, .u64, _, _, _, _, xs => UInt64.ofNat ((xs.1 : Int) % 18446744073709551616).toNat
  | _, _, .toInt false, _, _, _, _, xs => ((xs.1 : UInt32).toNat : Int)
  | _, _, .toInt true, _, _, _, _, xs => ((xs.1 : UInt64).toNat : Int)
  | _, _, .ureal false, _, _, _, _, xs => litNatVal (xs.1 : UInt32).toNat
  | _, _, .ureal true, _, _, _, _, xs => litNatVal (xs.1 : UInt64).toNat
  | _, _, .widen, _, _, _, _, xs => (xs.1 : UInt32).toUInt64
  | _, _, .narrow, _, _, _, _, xs => (xs.1 : UInt64).toUInt32
  | _, _, .ulit false n, _, _, _, _, _ => UInt32.ofNat n
  | _, _, .ulit true n, _, _, _, _, _ => UInt64.ofNat n
  | _, _, .igetAt _ k, _, _, _, _, xs => icomp xs.1 (k : Int)
  | _, _, .iget _, _, _, _, _, xs => icomp xs.1 xs.2.1
  | _, _, .isetAt _ k, _, _, _, _, xs => isetc xs.1 (k : Int) xs.2.1
  | _, _, .iset _, _, _, _, _, xs => isetc xs.1 xs.2.1 xs.2.2.1
  | _, _, .ibin op _, _, _, _, _, xs =>
    SmallTensor.ofFlat fun k => op.eval ((xs.1 : SmallTensor Int _).getFlat k) ((xs.2.1 : SmallTensor Int _).getFlat k)
  | _, _, .izero s, _, _, _, _, _ => (0 : SmallTensor Int s)
  | _, _, .truncI32, _, _, _, _, xs => ROps.floorInt xs.1
  | _, _, .floorI32, _, _, _, _, xs => ROps.floorInt xs.1

/-- **The text that a backend prints for a call of a library primitive**: a template of `Codegen.primC`. The
templates use the type names `T`, `I`, `U`, `uint`, `ulong`, which every dialect defines. -/
def LibOp.tag : {args : List Ty} → {ret : Ty} → LibOp args ret → String
  | _, _, .fma => "fma"
  | _, _, .tanh => "tanh"
  | _, _, .isNaN => "(({0}) != ({0}))"
  | _, _, .isInf => "((({0}) - ({0})) != (({0}) - ({0})) && ({0}) == ({0}))"
  | _, _, .ubin op b => op.tag b
  | _, _, .ucmp op _ => op.tag
  | _, _, .u32 => "((uint)({0}))"
  | _, _, .u64 => "((ulong)({0}))"
  | _, _, .toInt _ => "((I)({0}))"
  | _, _, .ureal _ => "((T)({0}))"
  | _, _, .widen => "((ulong)({0}))"
  | _, _, .narrow => "((uint)({0}))"
  | _, _, .ulit false n => s!"{n % 2 ^ 32}u"
  | _, _, .ulit true n => s!"{n % 2 ^ 64}ul"
  | _, _, .igetAt _ k => s!"\{0@{k}}"
  | _, _, .iget s => (List.range s.numel).foldr (fun c rest => s!"((\{1}) == {c} ? \{0@{c}} : {rest})") "((I)0)"
  | _, _, .isetAt _ k => s!"#set:{k}"
  | _, _, .iset _ => "#setd"
  | _, _, .ibin op _ => op.tag
  | _, _, .izero _ => "((I)0)"
  | _, _, .truncI32 => "((I)(int)({0}))"
  | _, _, .floorI32 => "#floor32"

/-- **The condition under which the text of a library primitive computes its meaning** (`LibOp.tag` computes
`LibOp.spec` for the argument values `xs` that satisfy it). A primitive that is the operation implies it from its
own precondition (`Prim.lib_pre`). It is `True` for every operation whose text is right for every argument, and
for the conversions to `int`:

* `truncI32`: `x` is finite and `0 ≤ ⌊x⌋ < 2^31`. Then `x ≥ 0` or `x = -0`, where truncation toward zero is the
  floor, and `x < 2^31`, so the C conversion `(int)x` of a `double` or a `float` is defined (C11 6.3.1.4: undefined
  only when the truncated value is not representable; in OpenCL C a cast rounds toward zero) and is `⌊x⌋`;
* `floorI32`: `x` is finite and `-2^31 ≤ ⌊x⌋ < 2^31`. Then `t = (int)x` (truncation) is in `[-2^31, 2^31)`,
  `(T)t` is exact (`t` is `x` itself when `|x| ≥ 2^23`, at `float`), and `x < t` exactly when `x` is a negative
  non-integer, where `⌊x⌋ = t - 1`.

NaN, `±∞` and values out of range are undefined or implementation-defined in C: that is why the condition excludes
them, and why a launch of a kernel that calls such a primitive needs a proof (`Kernel.CallsPre`). The conversion
does not depend on the rounding mode (it truncates) nor on flushing subnormals (a subnormal truncates to `0`
either way). -/
def LibOp.Pre : {args : List Ty} → {ret : Ty} → LibOp args ret → {R : Type} → [ROps R] →
    {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → Env R args → Prop
  | _, _, .truncI32, _, _, _, _, xs =>
    ROps.IsFinite xs.1 ∧ 0 ≤ ROps.floorInt xs.1 ∧ ROps.floorInt xs.1 < 2 ^ 31
  | _, _, .floorI32, _, _, _, _, xs =>
    ROps.IsFinite xs.1 ∧ -2 ^ 31 ≤ ROps.floorInt xs.1 ∧ ROps.floorInt xs.1 < 2 ^ 31
  | _, _, _, _, _, _, _, _ => True

/-- `spec` is the meaning of the library primitive `op`, in every model. -/
def LibOp.Means {args : List Ty} {ret : Ty} (op : LibOp args ret)
    (spec : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] →
      Env R args → ret.denote R) : Prop :=
  ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (xs : Env R args),
    spec xs = op.spec xs

/-- **The type of a precondition of a primitive**: a predicate on the argument values, in every model. -/
abbrev PrimPre (args : List Ty) : Type 1 :=
  {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → Env R args → Prop

/-- The precondition `p` holds of the argument values `xs`: `True` for `none`. -/
def Prim.PreOf {args : List Ty} (p : Option (PrimPre args)) {R : Type} [ROps R]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (xs : Env R args) : Prop :=
  match p with
  | none => True
  | some q => q xs

/-- **A primitive of the kernel language**: a name, its meaning (a function on the values of every model), and,
for a primitive of NumLean's library, the library operation it is (`lib`) with the proof that its meaning is that
operation's (`lib_spec`); a backend prints that operation's text (`Prim.tag`). `Expr.call f xs` means `f.spec` of
the values of `xs`; `Prim.call` (`IR/KFun.lean`) builds it from a tuple of arguments. A primitive with
`lib := none` (the default: any primitive a user makes) is printed by no backend, and a kernel that calls it runs
the semantics. A primitive may have a precondition (`pre?`): the meaning is total, the range rule and the text
are sound under the precondition. Library functions are not in the IR: a call of one is ordinary statements
(`KFun`). -/
structure Prim (args : List Ty) (ret : Ty) : Type 2 where
  name : String
  spec : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] →
    Env R args → ret.denote R
  /-- The precondition of a call; `none` (the default) is `True`. An `Option`, so that "the kernel calls a
  primitive with a precondition" is decided on the syntax of the kernel (`Kernel.hasPre`). -/
  pre? : Option (PrimPre args) := none
  /-- For a primitive with an `int` result: the range of the result from the ranges of the arguments (`none`:
  unknown, and a launch that uses the result runs the semantics). The integer analysis uses it to choose the
  machine integers of a launch. The backend's code for the primitive must compute the result exactly whenever the
  arguments and this range fit its integers. -/
  range : ((i : Fin args.length) → Option Range.Itv) → Option Range.Itv := fun _ => none
  /-- The range rule is sound for the specification **under the precondition**: the one proof obligation of an
  integer primitive. -/
  range_sound : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (v : (i : Fin args.length) → (args.get i).denote R) (rs : (i : Fin args.length) → Option Range.Itv),
    (∀ i, Range.InR (args.get i) (rs i) (v i)) → Prim.PreOf pre? (Env.ofFn args v) →
      Range.InR ret (range rs) (spec (Env.ofFn args v)) := by
      intros; exact Range.Lemmas.InR.none _ _
  /-- The library operation that the primitive is, which a backend prints; `none` for a primitive that no
  backend prints. -/
  lib : Option (LibOp args ret) := none
  /-- The meaning of the primitive is that of its library operation. -/
  lib_spec : ∀ op, lib = some op → op.Means spec := by
    intro op h; cases h <;> intro _ _ _ _ _ <;> rfl
  /-- The precondition implies the condition of the library operation (`LibOp.Pre`), under which its text is
  trusted to compute its meaning. -/
  lib_pre : ∀ op, lib = some op → ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
      (xs : Env R args), Prim.PreOf pre? xs → op.Pre xs := by
    intro op h; cases h <;> intros <;> trivial

/-- **The precondition of a call** of `f` holds of the argument values `xs` (`True` for a primitive without
one). -/
def Prim.Pre {args : List Ty} {ret : Ty} (f : Prim args ret) {R : Type} [ROps R]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (xs : Env R args) : Prop :=
  Prim.PreOf f.pre? xs

/-- The primitive has a precondition (`pre? ≠ none`). -/
def Prim.hasPre {args : List Ty} {ret : Ty} (f : Prim args ret) : Bool := f.pre?.isSome

/-- The text that a backend prints for a call (a template, see `Codegen.primC`): the text of the library
operation; empty for a primitive that no backend prints. -/
def Prim.tag {args : List Ty} {ret : Ty} (f : Prim args ret) : String :=
  match f.lib with
  | some op => op.tag
  | none => ""

/-- The primitive is one of NumLean's library, which a backend prints. -/
def Prim.isLib {args : List Ty} {ret : Ty} (f : Prim args ret) : Bool := f.lib.isSome

/-- The primitive of a library operation whose text is right for every argument (`hpre`: its `LibOp.Pre` always
holds): its meaning is the operation's, without a precondition. -/
def Prim.ofLib {args : List Ty} {ret : Ty} (name : String) (op : LibOp args ret)
    (hpre : ∀ {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (xs : Env R args),
      op.Pre xs := by intros; trivial) : Prim args ret where
  name := name
  spec := op.spec
  lib := some op
  lib_spec := by intro o h; cases h; intro _ _ _ _ _; rfl
  lib_pre := by intro o h; cases h; intros; exact hpre _

/-- Expressions of type `τ` over the signature `S` and the locals `Γ`. -/
inductive Expr (S : Sig) (Γ : List Ty) : Ty → Type 2 where
  /-- A local variable. -/
  | var {τ : Ty} (v : Var Γ τ) : Expr S Γ τ
  /-- A scalar parameter of the kernel. -/
  | param {τ : Ty} (v : Var S.params τ) : Expr S Γ τ
  /-- The index of the work item, which is the index of the output element it computes. -/
  | gid : Expr S Γ .int
  /-- The number of elements of the input buffer `b`. -/
  | len {τ : Ty} (b : Var S.bufs τ) : Expr S Γ .int
  /-- The extent of axis `k` of the tensor behind the input buffer `b` (`1` for an axis it does not have). -/
  | dim {τ : Ty} (b : Var S.bufs τ) (k : Nat) : Expr S Γ .int
  /-- The extent of axis `k` of the launch: of the index type of the output tensor (`1` for an axis it does not
  have). -/
  | odim (k : Nat) : Expr S Γ .int
  /-- **A vector load**: the `n` consecutive elements `b[n i], …, b[n i + n - 1]` of a buffer of reals, as a
  vector. The index counts vectors, so the position of the first element is a multiple of `n`: a device reads the
  vector with one aligned load. An element outside the buffer is zero, as for `load`. -/
  | loadv (b : Var S.bufs .real) (n : Nat) (i : Expr S Γ .int) : Expr S Γ (.vec n)
  /-- Index `k` of the work item of a launch with `r` axes (`gid` is its row-major position, the last axis runs
  fastest). A device launched over `r` dimensions reads it from the launch; elsewhere it is computed from `gid`
  and the extents of the launch. -/
  | gaxis (r k : Nat) : Expr S Γ .int
  /-- Element `i` of the input buffer `b`; zero when `i` is out of bounds. -/
  | load {τ : Ty} (b : Var S.bufs τ) (i : Expr S Γ .int) : Expr S Γ τ
  /-- An integer literal. -/
  | litInt (n : Int) : Expr S Γ .int
  /-- A natural literal as a real: the model's `(n : R)`. -/
  | litNat (n : Nat) : Expr S Γ .real
  /-- A decimal literal as a real: the model's `OfScientific.ofScientific m s e`. -/
  | litSci (m : Nat) (s : Bool) (e : Nat) : Expr S Γ .real
  | litBool (b : Bool) : Expr S Γ .bool
  | runa (op : RUn) (a : Expr S Γ .real) : Expr S Γ .real
  | rbin (op : RBin) (a b : Expr S Γ .real) : Expr S Γ .real
  | ineg (a : Expr S Γ .int) : Expr S Γ .int
  | ibin (op : IBin) (a b : Expr S Γ .int) : Expr S Γ .int
  | rcmp (op : Cmp) (a b : Expr S Γ .real) : Expr S Γ .bool
  | icmp (op : Cmp) (a b : Expr S Γ .int) : Expr S Γ .bool
  | not (a : Expr S Γ .bool) : Expr S Γ .bool
  | and (a b : Expr S Γ .bool) : Expr S Γ .bool
  | or (a b : Expr S Γ .bool) : Expr S Γ .bool
  /-- `a` if `c`, else `b`; both are evaluated (expressions have no effects). -/
  | select {τ : Ty} (c : Expr S Γ .bool) (a b : Expr S Γ τ) : Expr S Γ τ
  /-- The integer as a real: the model's `((a : Int) : R)`. -/
  | toReal (a : Expr S Γ .int) : Expr S Γ .real
  /-- The small array with the given components, in row-major order. -/
  | vofFn {r : Rank} {s : Shape r} (f : Fin s.numel → Expr S Γ .real) : Expr S Γ (.arr s)
  /-- The small array with every component `a`. -/
  | vconst {r : Rank} {s : Shape r} (a : Expr S Γ .real) : Expr S Γ (.arr s)
  /-- A unary operation on every component. -/
  | vuna {r : Rank} {s : Shape r} (op : RUn) (a : Expr S Γ (.arr s)) : Expr S Γ (.arr s)
  /-- A binary operation component by component. -/
  | vbin {r : Rank} {s : Shape r} (op : RBin) (a b : Expr S Γ (.arr s)) : Expr S Γ (.arr s)
  /-- Component `k` of `a` in row-major order; `0` when `k` is out of bounds. -/
  | comp {r : Rank} {s : Shape r} (a : Expr S Γ (.arr s)) (k : Expr S Γ .int) : Expr S Γ .real
  /-- A call of a primitive: its value is `f.spec` of the values of the arguments, and the backend prints it (by
  `f.tag`). -/
  | call {args : List Ty} {ret : Ty} (f : Prim args ret) (xs : (i : Fin args.length) → Expr S Γ (args.get i)) :
      Expr S Γ ret
  /-- The sum of the products of the components, in row-major order: NumLean's `unrolledSum` (`x₀ y₀ + x₁ y₁ + …`,
  left-associated). On vectors this is `SmallTensor.dot`. -/
  | dot {r : Rank} {s : Shape r} (a b : Expr S Γ (.arr s)) : Expr S Γ .real

/-- An unsigned literal: `n` modulo the width. It is a primitive without arguments whose tag is the C literal. -/
def Expr.ulit {S : Sig} {Γ : List Ty} : (b : Bool) → Nat → Expr S Γ (.uint b)
  | false, n =>
    .call (args := []) { name := "u32", spec := fun _ => UInt32.ofNat n, lib := some (.ulit false n) }
      (fun i => i.elim0)
  | true, n =>
    .call (args := []) { name := "u64", spec := fun _ => UInt64.ofNat n, lib := some (.ulit true n) }
      (fun i => i.elim0)

/-- The small array of integers with every component `0`: a primitive without arguments (its range is `[0, 0]`). -/
def Expr.izero {S : Sig} {Γ : List Ty} {r : Rank} {s : Shape r} : Expr S Γ (.iarr s) :=
  .call (args := [])
    { name := "izero", spec := fun _ => (0 : SmallTensor Int s), lib := some (.izero s)
      range := fun _ => some ⟨0, 0⟩
      range_sound := by
        intro R _ Rt _ v rs _ _ k
        have h : SmallTensor.getFlat (0 : SmallTensor Int s) k = 0 := by simp [SmallTensor.getFlat]
        show (0 : Int) ≤ SmallTensor.getFlat (0 : SmallTensor Int s) k ∧ SmallTensor.getFlat (0 : SmallTensor Int s) k ≤ 0
        rw [h]
        exact ⟨Int.le_refl _, Int.le_refl _⟩ }
    (fun i => i.elim0)

/-- Statements over the mutable locals `Γ`. -/
inductive Stmt (S : Sig) : List Ty → Type 2 where
  | skip {Γ : List Ty} : Stmt S Γ
  | seq {Γ : List Ty} (a b : Stmt S Γ) : Stmt S Γ
  | assign {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (e : Expr S Γ τ) : Stmt S Γ
  /-- `v[k] := e` for a small array local (`k` in row-major order); nothing when `k` is out of bounds. -/
  | setComp {Γ : List Ty} {r : Rank} {s : Shape r} (v : Var Γ (.arr s)) (k : Expr S Γ .int) (e : Expr S Γ .real) : Stmt S Γ
  /-- `let mut x := e`, in scope in `rest` only. -/
  | letMut {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) (rest : Stmt S (τ :: Γ)) : Stmt S Γ
  | ite {Γ : List Ty} (c : Expr S Γ .bool) (t e : Stmt S Γ) : Stmt S Γ
  /-- `for i in [lo:hi] do body`: `lo` and `hi` are evaluated once, and `i` takes the values `lo, lo + 1, …,
  hi - 1` (none when `hi ≤ lo`). The loop variable is the innermost local of `body`; it is set at the start of
  every iteration. -/
  | forRange {Γ : List Ty} (lo hi : Expr S Γ .int) (body : Stmt S (.int :: Γ)) : Stmt S Γ
  /-- `b[i] := e` for a buffer the kernel may store to: **the store is issued, not done**. It does not change
  what the statement computes next (`Stmt.eval` ignores it); the stores a statement issues are `Stmt.writes`, and
  the kernel shape says when they take effect. Nothing when `i` is outside the buffer. -/
  | store {Γ : List Ty} {τ : Ty} (b : Var S.outs τ) (i : Expr S Γ .int) (e : Expr S Γ τ) : Stmt S Γ

/-- The statements of a list in order. The list is an ordinary Lean value: a **staged loop** is
`Stmt.seqOf (List.ofFn fun a : Fin d => …)`, unrolled when the kernel is built, with `d` any Lean number. -/
def Stmt.seqOf {S : Sig} {Γ : List Ty} : List (Stmt S Γ) → Stmt S Γ
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.seqOf ss)

/-- **A loop shared by the work items of a group**: the iterations `p = 0, …, n - 1` of `body`, each run by one
work item of a group of `L`: the work item with the local index `lid` runs the `p` that are `lid` modulo `L`
(`p = lid + q L`), so every `p` below `n` is run exactly once in the group, for every `n` and `L`. It is the staged
statement of `⌈n / L⌉` guarded iterations, an ordinary statement: `lid` is the expression of the local index. -/
def Stmt.groupFor {S : Sig} {Γ : List Ty} (lid : Expr S Γ .int) (L n : Nat) (body : Stmt S (.int :: Γ)) : Stmt S Γ :=
  Stmt.seqOf (List.ofFn fun q : Fin ((n + L - 1) / L) =>
    .letMut (.ibin .add lid (.litInt ((q.val * L : Nat) : Int)))
      (.ite (.icmp .lt (.var .here) (.litInt (n : Int))) body .skip))

/-- A statement list that ends in the returned expression of type `τ`. -/
inductive Body (S : Sig) : List Ty → Ty → Type 2 where
  | ret {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Body S Γ τ
  | letMut {Γ : List Ty} {σ τ : Ty} (e : Expr S Γ σ) (rest : Body S (σ :: Γ) τ) : Body S Γ τ
  | seq {Γ : List Ty} {τ : Ty} (s : Stmt S Γ) (rest : Body S Γ τ) : Body S Γ τ

/-! ### The axis extents a kernel reads

`dim b k` and `odim k` are kernel arguments, one per pair that occurs: a backend passes exactly these. -/

/-- The extents an expression reads: `(some b, k)` for axis `k` of the buffer number `b`, `(none, k)` for axis `k`
of the launch. -/
def Expr.dimUses {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List (Option Nat × Nat)
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ => []
  | _, .dim b k => [(some b.idx, k)]
  | _, .odim k => [(none, k)]
  -- the index along an axis is found from the extents of all the axes of the launch
  | _, .gaxis r _ => (List.range r).map fun l => (none, l)
  | _, .load _ i => i.dimUses
  | _, .loadv _ _ i => i.dimUses
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.dimUses
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.dimUses ++ b.dimUses
  | _, .comp a k => a.dimUses ++ k.dimUses
  | _, .select c a b => c.dimUses ++ a.dimUses ++ b.dimUses
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).dimUses
  -- a backend computes the implementation of a library call, and the arguments of a primitive
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).dimUses

def Stmt.dimUses {S : Sig} : {Γ : List Ty} → Stmt S Γ → List (Option Nat × Nat)
  | _, .skip => []
  | _, .seq a b => a.dimUses ++ b.dimUses
  | _, .assign _ e => e.dimUses
  | _, .setComp _ k e => k.dimUses ++ e.dimUses
  | _, .letMut e rest => e.dimUses ++ rest.dimUses
  | _, .ite c t e => c.dimUses ++ t.dimUses ++ e.dimUses
  | _, .forRange lo hi body => lo.dimUses ++ hi.dimUses ++ body.dimUses
  | _, .store _ i e => i.dimUses ++ e.dimUses

def Body.dimUses {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List (Option Nat × Nat)
  | _, _, .ret e => e.dimUses
  | _, _, .letMut e rest => e.dimUses ++ rest.dimUses
  | _, _, .seq s rest => s.dimUses ++ rest.dimUses

/-! ### The primitives a kernel calls that no backend prints -/

/-- The names of the primitives that an expression calls and that are not of NumLean's library (`Prim.isLib`). -/
def Expr.userPrims {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List String
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => []
  | _, .load _ i => i.userPrims
  | _, .loadv _ _ i => i.userPrims
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.userPrims
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.userPrims ++ b.userPrims
  | _, .comp a k => a.userPrims ++ k.userPrims
  | _, .select c a b => c.userPrims ++ a.userPrims ++ b.userPrims
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).userPrims
  | _, .call f xs => (if f.isLib then [] else [f.name]) ++ (List.finRange _).flatMap fun j => (xs j).userPrims

/-- The names of the primitives that a statement calls and that are not of NumLean's library. -/
def Stmt.userPrims {S : Sig} : {Γ : List Ty} → Stmt S Γ → List String
  | _, .skip => []
  | _, .seq a b => a.userPrims ++ b.userPrims
  | _, .assign _ e => e.userPrims
  | _, .setComp _ k e => k.userPrims ++ e.userPrims
  | _, .letMut e rest => e.userPrims ++ rest.userPrims
  | _, .ite c t e => c.userPrims ++ t.userPrims ++ e.userPrims
  | _, .forRange lo hi body => lo.userPrims ++ hi.userPrims ++ body.userPrims
  | _, .store _ i e => i.userPrims ++ e.userPrims

/-- The names of the primitives that a body calls and that are not of NumLean's library. -/
def Body.userPrims {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List String
  | _, _, .ret e => e.userPrims
  | _, _, .letMut e rest => e.userPrims ++ rest.userPrims
  | _, _, .seq s rest => s.userPrims ++ rest.userPrims

/-! ### The launch axes a kernel reads its position on -/

/-- The numbers of axes `r` of the indices `gaxis r k` that an expression reads. -/
def Expr.axisRanks {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List Nat
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ => []
  | _, .gaxis r _ => [r]
  | _, .load _ i => i.axisRanks
  | _, .loadv _ _ i => i.axisRanks
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.axisRanks
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.axisRanks ++ b.axisRanks
  | _, .comp a k => a.axisRanks ++ k.axisRanks
  | _, .select c a b => c.axisRanks ++ a.axisRanks ++ b.axisRanks
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).axisRanks
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).axisRanks

def Stmt.axisRanks {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip => []
  | _, .seq a b => a.axisRanks ++ b.axisRanks
  | _, .assign _ e => e.axisRanks
  | _, .setComp _ k e => k.axisRanks ++ e.axisRanks
  | _, .letMut e rest => e.axisRanks ++ rest.axisRanks
  | _, .ite c t e => c.axisRanks ++ t.axisRanks ++ e.axisRanks
  | _, .forRange lo hi body => lo.axisRanks ++ hi.axisRanks ++ body.axisRanks
  | _, .store _ i e => i.axisRanks ++ e.axisRanks

def Body.axisRanks {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List Nat
  | _, _, .ret e => e.axisRanks
  | _, _, .letMut e rest => e.axisRanks ++ rest.axisRanks
  | _, _, .seq s rest => s.axisRanks ++ rest.axisRanks

/-! ### The buffers a statement reads and stores to -/

/-- The readable buffers (by position) whose elements an expression loads. -/
def Expr.loadBufs {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List Nat
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => []
  | _, .load b i => b.idx :: i.loadBufs
  | _, .loadv b _ i => b.idx :: i.loadBufs
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.loadBufs
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.loadBufs ++ b.loadBufs
  | _, .comp a k => a.loadBufs ++ k.loadBufs
  | _, .select c a b => c.loadBufs ++ a.loadBufs ++ b.loadBufs
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).loadBufs
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).loadBufs

/-- The readable buffers (by position) a statement loads from. -/
def Stmt.loadBufs {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip => []
  | _, .seq a b => a.loadBufs ++ b.loadBufs
  | _, .assign _ e => e.loadBufs
  | _, .setComp _ k e => k.loadBufs ++ e.loadBufs
  | _, .letMut e rest => e.loadBufs ++ rest.loadBufs
  | _, .ite c t e => c.loadBufs ++ t.loadBufs ++ e.loadBufs
  | _, .forRange lo hi body => lo.loadBufs ++ hi.loadBufs ++ body.loadBufs
  | _, .store _ i e => i.loadBufs ++ e.loadBufs

/-- The writable buffers (by position) a statement stores to. -/
def Stmt.storesTo {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip | _, .assign _ _ | _, .setComp _ _ _ => []
  | _, .seq a b => a.storesTo ++ b.storesTo
  | _, .letMut _ rest => rest.storesTo
  | _, .ite _ t e => t.storesTo ++ e.storesTo
  | _, .forRange _ _ body => body.storesTo
  | _, .store b _ _ => [b.idx]

/-- The statement assigns to no local that is declared outside it: it only declares locals, stores and branches.
Such a statement leaves the locals as they are (`Stmt.Lemmas.eval_of_noAssign`). -/
def Stmt.noAssign {S : Sig} : {Γ : List Ty} → Stmt S Γ → Bool
  | _, .skip | _, .store _ _ _ => true
  | _, .assign _ _ | _, .setComp _ _ _ => false
  | _, .seq a b => a.noAssign && b.noAssign
  | _, .letMut _ rest => rest.noAssign
  | _, .ite _ t e => t.noAssign && e.noAssign
  | _, .forRange _ _ body => body.noAssign

/-- A per-element kernel with output elements of type `out` (`real` or `vec n`): the work item `gid` computes the
output element `gid` from the parameters and the input buffers. Every work item writes only its own element, so
there is no race by construction. -/
structure ElemKernel (out : Ty) where
  sig : Sig
  body : Body sig [] out

/-- The axis extents the kernel reads, each once: the extra integer arguments of the printed kernel, in order. -/
def ElemKernel.dimArgs {out : Ty} (k : ElemKernel out) : List (Option Nat × Nat) := k.body.dimUses.eraseDups

end NumLean.KernelLang
