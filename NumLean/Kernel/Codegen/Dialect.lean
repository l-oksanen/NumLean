/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Codegen.C

/-!
# Dialects of C

A `Dialect` is what differs between the targets of the printer (`Codegen/Print.lean`) in spelling: the names of
the types, the qualifiers of the address spaces, the barrier, how the position of a work item is read, how every
helper (`C.Helper`) is written, and whether helper functions can be defined before the kernel (a prelude).

* `Dialect.openCL`: OpenCL C. The helpers are functions of a prelude (`k_min`, `k_idiv`, `k_load`, …), the
  position comes from `get_global_id`, `get_group_id`, `get_local_id`, the shared arrays are `__local`.
* `Dialect.hostC`: GNU C that can be spliced into a function body, for the inline `extern` of a Lean function.
  **No `#`** (the placeholder character of an inline `extern`: the one preprocessor test, of the flags the text is
  compiled with, `Dialect.hostGuards`, is spelled with the digraph `%:`) and **no function outside the text**: the fixed-width integers are the compiler's own names (`__INT64_TYPE__`, …), a function of the C
  library is the compiler's built-in at the precision (`__builtin_sqrtf`, `__builtin_fma`), and every other
  helper is a statement expression in place, which evaluates each argument once.

Both dialects define the type names `T` (the real), `I` and `U` (the integer of the launch and its unsigned
type), `P` on the host (the integer of the index arithmetic of the code without bounds tests: `ptrdiff_t`),
`uint` and `ulong`: the templates of the primitives of `Lib/` are written with them.

`Dialect.Piece` is a piece of the text of a helper: verbatim text, or the argument number `i`. There are no
theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- A piece of a text with arguments. -/
inductive Dialect.Piece where
  | text (s : String)
  /-- The argument number `i`. -/
  | arg (i : Nat)
  deriving Repr, Inhabited

/-- A dialect of C: the spelling of what the C tree leaves open. -/
structure Dialect where
  name : String
  /-- The machine name of the real scalar. -/
  real : Prec → String
  /-- The machine name of the signed integer of 32 (`false`) or 64 (`true`) bits. -/
  sint : Bool → String
  /-- The machine name of the unsigned integer of 32 or 64 bits. -/
  uint : Bool → String
  /-- Lines at the start of the body of every function, before its declarations: on the host the pragmas that
  keep the floating-point semantics of the text whatever the flags of the compilation (`-ffast-math`,
  `-ffp-contract=fast`, …). -/
  bodyPragmas : List String := []
  /-- Lines after the type names at the start of the body of every function: on the host the checks that the
  text is compiled and run as IEEE 754 arithmetic (`hostGuards`). -/
  guards : List String := []
  /-- The machine name of the integer of the index arithmetic of the code without bounds tests (`P`), for the
  integers of the launch of 32 (`false`) or 64 (`true`) bits. -/
  pdiff : Bool → String
  bool : String
  /-- The literals of `bool`. -/
  litTrue : String
  litFalse : String
  /-- The device vector of `n` reals (no meaning in a dialect without one). -/
  rvec : Prec → Nat → String
  /-- Positive infinity and a NaN as real constants. -/
  inf : Prec → String
  nan : Prec → String
  /-- The qualifier of an address space, with the space after it; empty when the dialect has none. -/
  space : C.Space → String
  /-- The qualifier of a pointer that nothing else aliases, with the space before it. -/
  restrict : String
  /-- The attribute of an array aligned for the widest device vector, with the space before it. -/
  aligned : String
  /-- The statement of a barrier; empty in a sequential dialect. -/
  barrier : String
  /-- What precedes the name of the function: the qualifiers, the attribute of the work-group size (by device
  dimension) and the result type. -/
  fnHead : Option (List Nat) → String
  /-- Helper functions can be defined before the kernel, and `prelude` is their text; otherwise the type names
  are defined at the start of the body by `typedefs`, and the function is declared with the machine names. -/
  hasPrelude : Bool
  prelude : Prec → IntW → String
  typedefs : Prec → IntW → List String
  /-- **The text of a helper** applied to `arity` arguments. -/
  helper : Prec → C.Helper → (arity : Nat) → List Dialect.Piece

namespace Dialect

open C

/-- The arguments `0, …, n - 1` separated by commas. -/
def argList (n : Nat) : List Piece :=
  ((List.range n).flatMap fun i => [Piece.text ", ", Piece.arg i]).drop 1

/-- The call `name(arg 0, …, arg (n - 1))`. -/
def callOf (name : String) (n : Nat) : List Piece :=
  [.text s!"{name}("] ++ argList n ++ [.text ")"]

/-- The name of a storage type inside the names of the load functions; `none` for the real scalar. -/
def elemTag : C.Ty → Option String
  | .real => none
  | .sint false => some "i32"
  | .sint true => some "i64"
  | .uint false => some "u32"
  | .uint true => some "u64"
  | .int => some "int"
  | _ => some "x"

/-- The name of the tested load function of OpenCL for scalars of the type `elem` in the address space `space`:
`k_load`, `k_loadv` (one component) for reals, `k_ld_<t>`, `k_ldv_<t>` for integers of the storage type `t`; with
`l` appended to the stem for work-group memory (`k_loadl`, `k_loadvl`, `k_ldl_<t>`, `k_ldvl_<t>`). -/
def loadName (space : C.Space) (elem : C.Ty) (comp : Bool) : String :=
  let l := if space == .global then "" else "l"
  let v := if comp then "v" else ""
  match elemTag elem with
  | none => s!"k_load{v}{l}"
  | some t => s!"k_ld{v}{l}_{t}"

/-! ### OpenCL C -/

/-- The type names of OpenCL C. -/
def openCLTy (elem : C.Ty) : String :=
  match elem with
  | .real => "T"
  | .sint false => "int"
  | .sint true => "long"
  | .uint false => "uint"
  | .uint true => "ulong"
  | .int => "I"
  | _ => "T"

/-- The tested load functions of the prelude of OpenCL C: for both address spaces and every storage type, the
element `i` (`0` outside the buffer) and the component `c` of the element `i` of `dim` scalars. -/
def openCLLoads : String :=
  String.join <| [C.Space.global, C.Space.wgroup].flatMap fun space =>
    [C.Ty.real, .sint false, .sint true, .uint false, .uint true, .int].flatMap fun elem =>
      let e := openCLTy elem
      let q := if space == .global then "__global" else "__local"
      [s!"static {e} {loadName space elem false}({q} const {e}* b, I n, I i) \{ return (i >= 0 && i < n) ? b[i] : ({e})0; }\n",
       s!"static {e} {loadName space elem true}({q} const {e}* b, I n, I i, I dim, I c) \{ return (i >= 0 && i < n) ? b[i * dim + c] : ({e})0; }\n"]

/-- **OpenCL C.** The source of a kernel is the prelude (the pragma that forbids contraction, the type names and
the helper functions) followed by the kernel. -/
def openCL : Dialect where
  name := "OpenCL C"
  real
    | .f32 => "float"
    | .f64 => "double"
  sint b := if b then "long" else "int"
  uint b := if b then "ulong" else "uint"
  -- not used: a device keeps the wrap of the integers (`Cfg.pidx`)
  pdiff b := if b then "long" else "int"
  bool := "bool"
  litTrue := "true"
  litFalse := "false"
  rvec p n := (match p with | .f32 => "float" | .f64 => "double") ++ toString n
  inf _ := "INFINITY"
  nan _ := "NAN"
  space
    | .global => "__global "
    | .wgroup => "__local "
    | .priv => ""
  restrict := " restrict"
  aligned := " __attribute__((aligned(128)))"
  barrier := "barrier(CLK_LOCAL_MEM_FENCE);"
  fnHead
    | none => "__kernel void"
    | some wg => s!"__kernel __attribute__((reqd_work_group_size({", ".intercalate (wg.map toString)}))) void"
  hasPrelude := true
  prelude p w :=
    let (i, u) := match w with
      | .i32 => ("int", "uint")
      | .i64 => ("long", "ulong")
    s!"#pragma OPENCL FP_CONTRACT OFF
typedef {match p with | .f32 => "float" | .f64 => "double"} T;
typedef {i} I;
typedef {u} U;
static T k_opq(T x) \{ volatile T v = x; return v; }
static T k_max(T a, T b) \{ return isnan(b) ? b : (a < b ? b : a); }
static T k_min(T a, T b) \{ return isnan(b) ? b : (b < a ? b : a); }
static I k_imax(I a, I b) \{ return a < b ? b : a; }
static I k_imin(I a, I b) \{ return b < a ? b : a; }
static I k_idiv(I a, I b) \{ return b == 0 ? (I)0 : (b == -1 ? (I)((U)0 - (U)a) : a / b); }
static I k_imod(I a, I b) \{ return b == 0 ? a : (b == -1 ? (I)0 : a % b); }
" ++ openCLLoads
  typedefs _ _ := []
  helper _ h n :=
    match h with
    | .rmin => callOf "k_min" n
    | .rmax => callOf "k_max" n
    | .imin => callOf "k_imin" n
    | .imax => callOf "k_imax" n
    | .idiv => callOf "k_idiv" n
    | .imod => callOf "k_imod" n
    | .load space elem => callOf (loadName space elem false) n
    | .loadv space elem => callOf (loadName space elem true) n
    | .lib name => callOf name n
    | .globalId => callOf "get_global_id" n
    -- the clamp is the identity (the attribute of the kernel fixes the extent of the group); it tells the
    -- device compiler that the index is below the extent
    | .localId => [.text "(I)min(get_local_id(", .arg 0, .text "), (size_t)", .arg 1, .text ")"]
    | .groupId => callOf "get_group_id" n
    | .numGroups => callOf "get_num_groups" n
    | .opaque => callOf "k_opq" n

/-! ### GNU C for the host -/

/-- The type names of the host inside a body, where `T`, `I`, `uint`, `ulong` are defined. -/
def hostTy (elem : C.Ty) : String :=
  match elem with
  | .real => "T"
  | .sint false => "__INT32_TYPE__"
  | .sint true => "__INT64_TYPE__"
  | .uint false => "uint"
  | .uint true => "ulong"
  | .int => "I"
  | _ => "T"

/-- The functions of the C library that the host prints as built-ins of the compiler at the precision. -/
def hostBuiltins : List String := ["fabs", "sqrt", "fma", "exp", "log", "sin", "cos", "tanh", "pow"]

/-- Those of `hostBuiltins` that IEEE arithmetic determines: every compiler and library gives the same bits. -/
def hostExact : List String := ["fabs", "sqrt", "fma"]

/-- **The call of an elementary function `f` of the C library with `n` arguments** (`exp`, `pow`, …): every argument
and the result go through an `asm` without instructions, so the compiler knows nothing of them. Without the arguments
hidden clang computes `__builtin_cosf(0.85f)` itself (in double precision, with another last bit than the library)
and writes `x * x` for `pow(x, 2.0)`. Under `-fveclib=… -fno-math-errno` it also calls a vector library for a loop of calls,
and for neighbouring calls outside a loop (`vec(exp(v[0]), exp(v[1]), …)`): the vectoriser of straight-line code starts at
the uses of the results and takes any arguments, so the results are hidden too. The semantics is the function of the
C library, whose last bit is its own. The `asm` costs nothing at run time (`"x"`: an SSE register, where the numbers are
anyway). -/
def hostElementary (f : String) (n : Nat) : List Dialect.Piece :=
  let a (i : Nat) : String := s!"a{i}_"
  (List.range n).flatMap (fun i => [.text (if i = 0 then s!"(\{ T {a i} = " else s!"; T {a i} = "), .arg i]) ++
    [.text (s!"; __asm__(\"\" : " ++ ", ".intercalate ((List.range n).map fun i => s!"\"+x\"({a i})") ++
      s!"); T r_ = {f}({", ".intercalate ((List.range n).map a)}); __asm__(\"\" : \"+x\"(r_)); r_; })")]

/-- **The checks of the host text that its floating-point operations compute what they say.** The text is
compiled with the flags of the package that tags the kernel, by the C compiler that Lean is given, and the pragmas of `hostC` (clang's) do not cover everything: GCC ignores them, clang lets
`-ffp-contract=fast` fuse `a * b + c` whatever a pragma says, and `-ffinite-math-only` folds the tests for a NaN.

* **When the text is compiled** (a preprocessor test, spelled with the digraph `%:`, since `#` is the placeholder
  of an inline `extern`): the flags that the compiler announces, `-ffast-math` (`__FAST_MATH__`),
  `-ffinite-math-only` (`__FINITE_MATH_ONLY__`, also set by `-ffast-math`) and excess precision
  (`__FLT_EVAL_METHOD__`), stop the compilation with an error that names them.
* **When the function first runs** (the flags that no macro announces: `-ffp-contract=fast`, which is GCC's
  default for GNU C, `-funsafe-math-optimizations`, `-fassociative-math`, `-freciprocal-math`,
  `-fno-signed-zeros`, `-fno-honor-nans`, and an FPU that flushes subnormals, as a program linked with
  `-ffast-math` sets it): a probe compiled with the text, in the same function and under the same pragmas,
  computes one operation of each kind on operands it reads from `static const volatile` arrays (so that nothing
  is folded, and nothing is on the stack of the function) at both
  precisions, `a * a + c` that a fused multiply-add rounds otherwise, `n != n` of a NaN, `inf - inf`,
  `-0 + 0` (its bits, as an integer, behind an `asm` without instructions: GCC under `-fno-signed-zeros` folds a
  `signbit` of the sum too), `(1 + 2^53) - 2^53`, `3 / 10` against `3 * 0.1`, a subnormal plus itself. If one result is not the
  IEEE one the program stops (`lean_internal_panic`) before the kernel runs. The answer is kept in a `static`
  of the function, so a call after the first costs one load and one branch. Tasks may make the first calls at
  the same time: the flag is read and written with relaxed atomics (`__atomic_load_n`, `__atomic_store_n`; the
  probe is idempotent, so two tasks that both see 0 both run it, and no ordering is needed), which is no data
  race in the C memory model and compiles to the same plain load and store on x86-64 and AArch64.

The probe runs once per function and process, not per call. The FPU state it reads (rounding mode, flush to
zero, denormals are zero) is per thread: the compiled kernels assume every thread that calls them is in the IEEE
default state, round to nearest with subnormals kept, which is the state of every thread Lean starts. The probe
catches a process-wide misconfiguration (a library linked with `-ffast-math`, which sets FTZ/DAZ at startup); a
thread whose state is changed afterwards by native code (one's own `@[extern]` or FFI calling `fesetround` or
writing MXCSR) is outside what NumLean checks, and its results are that code's responsibility.

A probe shows what the compiler did to the probe, not to the kernel; it is the same function, the same flags and
the same pragmas, and each of these transformations is applied by the compilers wherever its pattern occurs
(clang 18 and 23, GCC 13: `Tests/Kernel/Codegen/HostCheck.lean` compiles the kernels under each of these flags,
and each compilation is refused or agrees bit for bit). -/
def hostGuards : List String :=
  [ "%:if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__ || __FLT_EVAL_METHOD__ != 0",
    "%:error \"NumLean: the C of a kernel is compiled with -ffast-math or -ffinite-math-only (or with excess precision), which change what its floating-point operations compute; compile it with NumLean's flags, -mfma -ffp-contract=off, and without these\"",
    "%:endif",
    "static int hk_ieee = 0;",
    "if (__builtin_expect(__atomic_load_n(&hk_ieee, __ATOMIC_RELAXED) == 0, 0)) {",
    "  static const volatile double hk_d[8] = { 0x1.0000002p0, -0x1.0000004p0, __builtin_nan(\"\"), __builtin_inf(), -0.0, 0x1p53, 0x1p-1074, 3.0 };",
    "  static const volatile float hk_f[8] = { 0x1.001p0f, -0x1.002p0f, __builtin_nanf(\"\"), __builtin_inff(), -0.0f, 0x1p24f, 0x1p-149f, 9.0f };",
    "  double a = hk_d[0], c = hk_d[1], n = hk_d[2], i = hk_d[3], z = hk_d[4], b = hk_d[5], s = hk_d[6], t = hk_d[7];",
    "  float af = hk_f[0], cf = hk_f[1], nf = hk_f[2], jf = hk_f[3], zf = hk_f[4], bf = hk_f[5], sf = hk_f[6], tf = hk_f[7];",
    "  double p = z + 0.0; float pf = zf + 0.0f; __asm__(\"\" : \"+x\"(p), \"+x\"(pf));",
    "  __UINT64_TYPE__ q; __UINT32_TYPE__ qf; __builtin_memcpy(&q, &p, 8); __builtin_memcpy(&qf, &pf, 4);",
    "  if (!(a * a + c == 0.0 && n != n && (i - i) != (i - i) && q == 0 && (1.0 + b) - b == 0.0 &&",
    "        t / 10.0 != t * 0.1 && s + s != 0.0 && af * af + cf == 0.0f && nf != nf && (jf - jf) != (jf - jf) &&",
    "        qf == 0 && (1.0f + bf) - bf == 0.0f && tf / 10.0f != tf * 0.1f && sf + sf != 0.0f))",
    "    lean_internal_panic(\"NumLean: the C of a kernel does not compute IEEE 754 arithmetic as it is written: it was compiled with flags that change it (-ffp-contract=fast, which is GCC's default, -funsafe-math-optimizations, -fassociative-math, -freciprocal-math, -fno-signed-zeros, -fno-honor-nans) or runs with subnormals flushed to zero (a program linked with -ffast-math); compile it with NumLean's flags, -mfma -ffp-contract=off\");",
    "  __atomic_store_n(&hk_ieee, 1, __ATOMIC_RELAXED);",
    "}" ]

/-- **GNU C for the host**: text for a function body, without preprocessor lines and without helper functions.
A helper is a statement expression that evaluates every argument once; the names it declares (`a_`, `b_`, `i_`)
are local to it, and an argument is evaluated before they are in scope or is a variable or a literal. -/
def hostC : Dialect where
  name := "GNU C"
  real
    | .f32 => "float"
    | .f64 => "double"
  sint b := if b then "__INT64_TYPE__" else "__INT32_TYPE__"
  uint b := if b then "__UINT64_TYPE__" else "__UINT32_TYPE__"
  -- the host computes indices in `ptrdiff_t`: no conversion between the index and the address
  pdiff _ := "__PTRDIFF_TYPE__"
  -- the text is compiled with the flags of the package that tags the kernel: these pragmas of clang (the C compiler
  -- of Lean) keep IEEE semantics in the body (no contraction, no reassociation, signed zeros as written, exact
  -- library functions) under the flags that they cover
  bodyPragmas := ["_Pragma(\"float_control(precise, on)\")", "_Pragma(\"clang fp contract(off)\")",
    "_Pragma(\"clang fp reassociate(off)\")"]
  -- and what the pragmas do not cover (GCC, `-ffp-contract=fast`, `-ffinite-math-only`) is refused
  guards := hostGuards
  bool := "_Bool"
  litTrue := "1"
  litFalse := "0"
  rvec _ _ := "T"
  inf
    | .f32 => "__builtin_inff()"
    | .f64 => "__builtin_inf()"
  nan
    | .f32 => "__builtin_nanf(\"\")"
    | .f64 => "__builtin_nan(\"\")"
  space _ := ""
  restrict := " restrict"
  aligned := ""
  barrier := ""
  fnHead _ := "static void"
  hasPrelude := false
  prelude _ _ := ""
  typedefs p w :=
    let (i, u) := match w with
      | .i32 => ("__INT32_TYPE__", "__UINT32_TYPE__")
      | .i64 => ("__INT64_TYPE__", "__UINT64_TYPE__")
    -- a kernel need not use every name
    let unused := " __attribute__((unused))"
    [s!"typedef {match p with | .f32 => "float" | .f64 => "double"} T{unused};", s!"typedef {i} I{unused};",
     s!"typedef {u} U{unused};", s!"typedef __PTRDIFF_TYPE__ P{unused};", s!"typedef __UINT32_TYPE__ uint{unused};",
     s!"typedef __UINT64_TYPE__ ulong{unused};"]
  helper p h n :=
    let two (ty res : String) : List Piece :=
      [.text s!"(\{ const {ty} a_ = ", .arg 0, .text s!"; const {ty} b_ = ", .arg 1, .text s!"; {res}; })"]
    match h with
    | .rmax => two "T" "(b_ != b_) ? b_ : (a_ < b_ ? b_ : a_)"
    | .rmin => two "T" "(b_ != b_) ? b_ : (b_ < a_ ? b_ : a_)"
    | .imax => two "I" "a_ < b_ ? b_ : a_"
    | .imin => two "I" "b_ < a_ ? b_ : a_"
    | .idiv => two "I" "b_ == 0 ? (I)0 : (b_ == -1 ? (I)((U)0 - (U)a_) : a_ / b_)"
    | .imod => two "I" "b_ == 0 ? a_ : (b_ == -1 ? (I)0 : a_ % b_)"
    | .load _ elem =>
      [.text "({ const I i_ = ", .arg 2, .text "; (i_ >= 0 && i_ < ", .arg 1, .text ") ? ", .arg 0,
       .text s!"[i_] : ({hostTy elem})0; })"]
    | .loadv _ elem =>
      [.text "({ const I i_ = ", .arg 2, .text "; (i_ >= 0 && i_ < ", .arg 1, .text ") ? ", .arg 0,
       .text "[i_ * ", .arg 3, .text " + ", .arg 4, .text s!"] : ({hostTy elem})0; })"]
    | .lib name =>
      if hostBuiltins.contains name then
        let f := s!"__builtin_{name}{match p with | .f32 => "f" | .f64 => ""}"
        if hostExact.contains name then callOf f n else hostElementary f n
      else callOf name n
    -- the host has no device: the sequential schedule never asks for a position
    | .globalId | .localId | .groupId | .numGroups => [.text "0"]
    -- nothing to do: the call of an elementary function hides its operands and its result (`hostElementary`)
    | .opaque => [.text "(", .arg 0, .text ")"]

end Dialect

end NumLean.KernelLang
