/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The entry of a kernel: the C text that reads the tuples of a launch itself

Prototype (`docs/design/kernel-launch.md`). `Entry.text k p t` is a stand-alone JIT text of the kernel `k` as
`Host.Jit.text`, whose exported function `numlean_jit_body` is not the body but **the entry**: a function that reads
the parameters, the buffers and the grid of a launch from Lean's objects, with the positions known from the signature
of the kernel, so that the launch in Lean passes three pointers and builds nothing.

The text is made of two *pieces*, each a C statement expression with the holes `#1`, `#2`, `#3`:

* `Entry.bodyPiece k p`: `Host.bodyText k p`, the groups `#2, …, #3 - 1` of the launch of the context `#1`;
* `Entry.entryPiece k p b`: the entry, `b` the C name of the function of the body.

The same pieces are the inline `extern`s of a module (`LaunchProto/Precompile.lean`); only the prelude differs (the
JIT text has no `lean.h`: its elementary functions are pointers, `Host.Jit.prelude`). So a piece uses no header and
defines nothing at the level of the file.

**The entry** has three word arguments: `#1` the address of an array of words, `#2` the phase.

* Phase `0` (`prepare`), words `ctx, params, ins, gdims, m, o`: writes `ctx[0] := ng`, the arguments of the launch from
  `ctx[3]` on (`Kernel.launchSig k`; `ctx[1]` and `ctx[2]` are the caller's), and returns the verdict of the test of the launch: `0` the launch is not run by
  this code, `1` with bounds tests, `2` without. It reads only.
* Phase `1` (`finish`), words `ctx, out, inp, flag, o`: writes what depends on the storage of the output, and returns
  the address of the function of the body.

**The layout of the objects** is that of the runtime of Lean (`lean.h`): a constructor object has its fields from the
byte `8` on and its scalars after them, its tag at the byte `7`; an array of scalars has its size at the byte `8` and
its data at the byte `24`; a small `Nat`, `Int`, `UInt32`, `Bool` is `2 x + 1`. An integer that is not small gives the
verdict `0` (the launch of `Host.Jit` then reads it with the functions of Lean).

**The test** is `Host.Jit.testText` in 64-bit integers that saturate: no helper of the C compiler for 128-bit
division, and a verdict that is the same or safer (a number of at least `2^64` fails the test).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto.Entry

open NumLean.KernelLang NumLean.KernelLang.Host NumLean.KernelLang.Bound

/-! ### Reading the objects -/

/-- The field `i` of the constructor object `o`. -/
def fld (o : String) (i : Nat) : String := s!"(*(const char* const*)({o} + {8 + 8 * i}))"

/-- `o` is a small number. -/
def isSmall (o : String) : String := s!"((size_t){o} & 1)"

/-- The value of the small natural number `o`. -/
def smallNat (o : String) : String := s!"((uint64_t)(size_t){o} >> 1)"

/-- The value of the small integer `o`. -/
def smallInt (o : String) : String := s!"((int64_t)(int32_t)(uint32_t)((size_t){o} >> 1))"

/-- The C type of the scalars of a precision. -/
def cReal : Prec → String
  | .f32 => "float"
  | .f64 => "double"

/-- **Why the entry cannot read the arguments of the kernel** (empty: it can): a parameter that is a small array,
whose representation is that of the scalar's instance. -/
def issues (k : Kernel) : List String :=
  (k.sig.params.filterMap fun
    | .arr _ => some "a parameter that is a small array of reals"
    | .iarr _ => some "a parameter that is a small array of integers"
    | _ => none) ++ textIssues k

/-- The statements that walk the tuple `root` of the types `tys`: `pre<i>` is the component `i`. -/
def walk (root pre : String) (n : Nat) : String :=
  String.join <| (List.range n).map fun i =>
    let t := if i = 0 then root else s!"{pre}t{i}"
    s!"const char* {pre}{i} = {fld t 0}; const char* {pre}t{i + 1} = {fld t 1}; (void){pre}t{i + 1};\n"

/-- The value of the parameter `i` as the bits of a slot, and the check that it is small. -/
def paramStmt (p : Prec) (i : Nat) (ty : Ty) : String :=
  let v := s!"hk_q{i}"
  match ty with
  | .real => s!"uint64_t hk_v{i} = 0; __builtin_memcpy(&hk_v{i}, hk_q{i} + 8, sizeof({cReal p}));\n"
  | .int => s!"hk_ok &= {isSmall v}; uint64_t hk_v{i} = (uint64_t){smallInt v};\n"
  | .uint true => s!"uint64_t hk_v{i}; __builtin_memcpy(&hk_v{i}, hk_q{i} + 8, 8);\n"
  | _ => s!"uint64_t hk_v{i} = (uint32_t){smallNat v};\n"

/-- The storage `hk_x<i>`, the number of elements `hk_z<i>` and the extents `hk_d<i>` of the buffer `i`, and for a
buffer of integers its range `hk_l<i>`, `hk_h<i>`. -/
def bufStmt (i : Nat) (ty : Ty) : String :=
  let b := s!"hk_b{i}"
  let ints (tag width : Nat) : String :=
    s!"const char* hk_s{i} = {fld b 0}; const char* hk_d{i} = {fld b 1};\n" ++
    s!"const char* hk_x{i} = 0; uint64_t hk_z{i} = 0;\n" ++
    s!"if (hk_s{i}[7] != 0) hk_ok = 0; else \{ const char* hk_c = {fld s!"hk_s{i}" 0}; if (hk_c[7] != {tag}) hk_ok = 0; " ++
      s!"else \{ hk_x{i} = {fld "hk_c" 0}; hk_z{i} = *(const size_t*)(hk_x{i} + 8) / {width}; } }\n"
  match ty with
  | .arr _ =>
    s!"const char* hk_x{i} = {fld b 4}; const char* hk_d{i} = {fld b 3}; hk_ok &= {isSmall (fld b 0)}; " ++
      s!"uint64_t hk_z{i} = {smallNat (fld b 0)};\n"
  | .int | .iarr _ =>
    ints 0 4 ++ s!"const char* hk_r{i} = {fld b 2}; hk_ok &= {isSmall (fld s!"hk_r{i}" 0)} & {isSmall (fld s!"hk_r{i}" 1)};\n" ++
      s!"int64_t hk_l{i} = {smallInt (fld s!"hk_r{i}" 0)}, hk_h{i} = {smallInt (fld s!"hk_r{i}" 1)}; (void)hk_l{i}; (void)hk_h{i};\n"
  | .uint false => ints 2 4
  | .uint true => ints 3 8
  | _ =>
    s!"const char* hk_x{i} = {fld b 2}; const char* hk_d{i} = {fld b 1}; hk_ok &= {isSmall (fld b 0)}; " ++
      s!"uint64_t hk_z{i} = {smallNat (fld b 0)};\n"

/-- The extents of the grid: `hk_g`, their number `hk_gn` (at most `8`), their product `hk_ng`. -/
def gridStmts : String :=
  "uint64_t hk_g[8] = {1, 1, 1, 1, 1, 1, 1, 1}; uint64_t hk_gn = 0, hk_ng = 1;\n" ++
  s!"for (const char* hk_l = (const char*)hk_a[3]; !{isSmall "hk_l"}; hk_l = {fld "hk_l" 1}) \{\n" ++
  s!"  const char* hk_e = {fld "hk_l" 0}; if (!{isSmall "hk_e"} || hk_gn == 8) \{ hk_ok = 0; break; }\n" ++
  s!"  hk_g[hk_gn++] = {smallNat "hk_e"}; if (__builtin_mul_overflow(hk_ng, {smallNat "hk_e"}, &hk_ng)) \{ hk_ok = 0; break; }\n}\n"

/-- The extent of the axis `a` of the buffer `i` (`1` for an axis it does not have). -/
def dimC (i a : Nat) : String :=
  s!"(\{ const char* hk_l = hk_d{i}; for (int hk_k = 0; hk_k < {a} && !{isSmall "hk_l"}; hk_k++) hk_l = {fld "hk_l" 1}; " ++
    s!"uint64_t hk_e = 1; if (!{isSmall "hk_l"}) \{ const char* hk_y = {fld "hk_l" 0}; hk_ok &= {isSmall "hk_y"}; hk_e = {smallNat "hk_y"}; } hk_e; })"

/-! ### The test -/

/-- The saturated number of the test. -/
def sat : String := "(~(uint64_t)0)"

/-- The sum, saturated. -/
def addC (a b : String) : String := s!"(\{ uint64_t hk_r; __builtin_add_overflow({a}, {b}, &hk_r) ? {sat} : hk_r; })"

/-- The product, saturated (`0` when a factor is `0`). -/
def mulC (a b : String) : String :=
  s!"(\{ uint64_t hk_x = {a}, hk_y = {b}, hk_r; (hk_x == 0 || hk_y == 0) ? 0 : (hk_x == {sat} || hk_y == {sat} || " ++
    s!"__builtin_mul_overflow(hk_x, hk_y, &hk_r)) ? {sat} : hk_r; })"

/-- The quotient rounded up, `(a - 1) / c + 1` with the operations of the natural numbers. -/
def cdivC (a c : String) : String :=
  s!"(\{ uint64_t hk_x = {a}, hk_y = {c}; hk_x <= 1 || hk_y == 0 ? 1 : (hk_x == {sat} || hk_y == {sat}) ? {sat} : " ++
    "(hk_x - 1) / hk_y + 1; })"

/-- The magnitude of a signed 64-bit integer that is a small integer. -/
def absC (a : String) : String := s!"(\{ int64_t hk_x = (int64_t){a}; (uint64_t)(hk_x < 0 ? -hk_x : hk_x); })"

/-- The value of an atom; `n` the text of the elements of the output. -/
def atomC (n : String) : Atom → String
  | .groups => "hk_ng"
  | .gdim j => if j < 8 then s!"hk_g[{j}]" else "1"
  | .gaxis0 r =>
    let s := ((List.range' 1 (r - 1)).filter (· < 8)).foldl (fun acc j => mulC acc s!"hk_g[{j}]") "(uint64_t)1"
    s!"(\{ uint64_t hk_u = {s}; hk_ng == 0 || hk_u == 0 ? 1 : (hk_ng - 1) / hk_u + 1; })"
  | .size b => s!"hk_z{b}"
  | .dim b a => dimC b a
  | .osize j => s!"(hk_o == {j} ? {n} : 0)"
  | .param j => absC s!"hk_v{j}"
  | .erange b => s!"(\{ uint64_t hk_p = {absC s!"hk_l{b}"}, hk_q = {absC s!"hk_h{b}"}; hk_p > hk_q ? hk_p : hk_q; })"
  | .loc _ | .gix _ _ => "0"
  | .mul a b => mulC (atomC n a) (atomC n b)
  | .cdiv a c => cdivC (atomC n a) (atomC n c)

/-- The value of a monomial. -/
def monoC (n : String) : Mono → String
  | [] => "(uint64_t)1"
  | [a] => atomC n a
  | a :: m => mulC (atomC n a) (monoC n m)

/-- The value of a polynomial. -/
def polyC (n : String) : List (Mono × Nat) → String
  | [] => "(uint64_t)0"
  | [t] => termC t
  | t :: ts => addC (termC t) (polyC n ts)
where
  /-- A term. -/
  termC (t : Mono × Nat) : String :=
    if t.2 = 1 then monoC n t.1 else mulC s!"(uint64_t){t.2}u" (monoC n t.1)

/-- A condition. -/
def condC : InBounds.Cond → String
  | .any alts =>
    let xs := alts.map fun s =>
      s!"(\{ uint64_t hk_i = {polyC "hk_nD" s.neg.terms}, hk_j = {polyC "hk_nD" s.pos.terms}; " ++
        s!"hk_i != {sat} && hk_j != {sat} && hk_i <= hk_j; })"
    if xs.isEmpty then "0" else "(" ++ " || ".intercalate xs ++ ")"
  | .param j => s!"((int64_t)hk_v{j} >= 0)"
  | .elems b => s!"(hk_l{b} >= 0)"

/-- **The statements of the test of a launch**: they return the verdict `hk_res`. `bits`: the width of the integers of
the body less one. -/
def testStmts (k : Kernel) (bits : Nat) : String :=
  let pl := Plan.of k
  let ws := ", ".intercalate (pl.owidths.map fun w => s!"{w}u")
  let nw := pl.owidths.length
  let grid := match pl.grid with
    | some r => s!"hk_gn <= {r}"
    | none => "1"
  (if nw = 0 then "uint64_t hk_wd = 1;\n"
    else s!"static const uint64_t hk_w[{nw}] = \{{ws}}; uint64_t hk_wd = hk_o < {nw} ? hk_w[hk_o] : 1;\n") ++
  "uint64_t hk_nU = hk_wd == 1 ? hk_m : hk_wd == 0 ? 0 : (hk_m + hk_wd - 1) / hk_wd;\n" ++
  "uint64_t hk_nD = hk_wd == 1 ? hk_m : hk_wd == 0 ? 0 : hk_m / hk_wd; (void)hk_nU; (void)hk_nD;\n" ++
  match pl.bound with
  | none => "hk_res = 0;\n"
  | some q =>
    let allIn := match pl.conds with
      | none => "0"
      | some cs => " && ".intercalate ("1" :: cs.map condC)
    s!"if ({grid} && ({polyC "hk_nU" q.terms}) >> {bits} == 0 && hk_m >> {bits} == 0) hk_res = ({allIn}) ? 2 : 1;\n"

/-! ### The pieces -/

/-- **The body**: the groups of the launch of the context array at `#1`. For a grid of one axis it is `Host.bodyText`,
the groups `#2, …, #3 - 1`. For a grid of several axes it runs the whole launch, in the nested loops of
`Kernel.toHostC`: the range text has one loop with indices carried from group to group, which the C compiler does not
vectorize (`docs/design/kernel-launch.md`); a launch by several threads needs a range text in nested loops. -/
def bodyPiece (k : Kernel) (p : Prec) (w : IntW := .i64) : String :=
  if ((Codegen.gridRank k).getD 1) ≤ 1 then bodyText k p w else
  let x : PrintCfg := { d := .hostC, prec := p, w := w }
  "({\n" ++ s!"const uint64_t* hk_ctx = (const uint64_t*){hole 1}; (void){hole 2}; (void){hole 3};\n" ++
  String.join (k.launchSig.args.zipIdx.map fun (a, i) =>
    s!"{C.Param.print x { ty := a.ty, name := a.name }}; __builtin_memcpy(&{a.name}, &hk_ctx[{i}], sizeof {a.name});\n") ++
  k.toHostC p w ++ "(uint8_t)0;\n})"

/-- The word of an argument of the launch that does not depend on the output's storage. -/
def slotC (k : Kernel) (a : LaunchArg) : String :=
  match a.role with
  | .output _ | .inBounds => "0"
  | .outputSize j => s!"hk_o == {j} ? hk_m : 0"
  | .input i => s!"(uint64_t)(size_t)(hk_x{i} + 24)"
  | .inputSize i => s!"hk_z{i}"
  | .inputDim i a => dimC i a
  | .groups => "hk_ng"
  | .gridDim a => if a < 8 then s!"hk_g[{a}]" else "1"
  | .param i _ => if i < k.sig.params.length then s!"hk_v{i}" else "0"

/-- **The entry** of the kernel (module documentation); `b` is the C name of the function of the body. -/
def entryPiece (k : Kernel) (p : Prec) (b : String) (w : IntW := .i64) : String :=
  let args := k.launchSig.args
  let bits := match w with
    | .i32 => 31
    | .i64 => 63
  "({\nconst uint64_t* hk_a = (const uint64_t*)#1; uint64_t* hk_c = (uint64_t*)hk_a[0]; size_t hk_res = 0;\n" ++
  "if (#2 == 0) {\n" ++
  "const char* hk_pt = (const char*)hk_a[1]; const char* hk_bt = (const char*)hk_a[2]; (void)hk_pt; (void)hk_bt;\n" ++
  "uint64_t hk_m = hk_a[4], hk_o = hk_a[5]; size_t hk_ok = 1;\n" ++
  walk "hk_pt" "hk_q" k.sig.params.length ++
  String.join (k.sig.params.zipIdx.map fun (ty, i) => paramStmt p i ty) ++
  walk "hk_bt" "hk_b" k.sig.bufs.length ++
  String.join (k.sig.bufs.zipIdx.map fun (ty, i) => bufStmt i ty) ++
  gridStmts ++ "hk_c[0] = hk_ng;\n" ++
  String.join (args.zipIdx.map fun (a, i) => s!"hk_c[{i + 3}] = {slotC k a};\n") ++
  testStmts k bits ++ "if (!hk_ok) hk_res = 0;\n} else {\n" ++
  "uint64_t hk_w = hk_a[1], hk_inp = hk_a[2], hk_f = hk_a[3], hk_o = hk_a[4]; (void)hk_inp;\n" ++
  String.join (args.zipIdx.map fun (a, i) => match a.role with
    | .input j => s!"if (hk_inp == {j}) hk_c[{i + 3}] = hk_w;\n"
    | .output j => s!"hk_c[{i + 3}] = hk_o == {j} ? hk_w : 0;\n"
    | .inBounds => s!"hk_c[{i + 3}] = hk_f;\n"
    | _ => "") ++
  s!"extern uint8_t {b}(size_t, size_t, size_t); hk_res = (size_t)&{b};\n}\nhk_res;\n})"

/-- The number of bytes of the context of a launch. -/
def ctxBytes (k : Kernel) : Nat := 8 * (k.launchSig.args.length + 3)

/-- The bytes of `s` from `i` on, appended to `out`, with `#1`, `#2`, `#3` replaced by the arguments of a C function and
`@` (no other use in a text) by `sym`. -/
def bindFrom (s sym : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i < s.size then
    let c := s[i]
    let d := if h' : i + 1 < s.size then s[i + 1] else 0
    if c == 35 && 49 ≤ d && d ≤ 51 then
      bindFrom s sym (i + 2) (((((out.push 104).push 107).push 95).push 97).push d)
    else if c == 64 then bindFrom s sym (i + 1) (out ++ sym)
    else bindFrom s sym (i + 1) (out.push c)
  else out
termination_by s.size - i

/-- The text with the placeholders bound to the arguments of a C function, and `symHole` to the name `sym`, in one
pass: `String.replace` takes about 100 ns a byte and was most of the time of a first launch. -/
def bindHoles (s : String) (sym : String := "") : String :=
  let out := bindFrom s.toUTF8 sym.toUTF8 0 (ByteArray.emptyWithCapacity (s.utf8ByteSize + s.utf8ByteSize / 8))
  (String.fromUTF8? out).getD ""

/-- A piece of an entry for the function `sym` of the body; the arguments stay `#1`, `#2`, `#3`. -/
def bindSym (s sym : String) : String := sym.intercalate (s.splitToList (· == '@'))

/-- The C name of the function of the body in the stand-alone text: from the hash of the body and the target. -/
def bodyName (body t : String) : String := "numlean_pb_" ++ Jit.hashText (body ++ Jit.targetChars t)

/-- The place (one character) of the name of the function of the body in a piece of an entry that is made once for two names. -/
def symHole : String := "@"

/-- The stand-alone text from its pieces (`entry` with `symHole` for the name of the function of the body). -/
def textOf (body entry t : String) : String :=
  let b := bodyName body t
  let t := Jit.targetChars t
  Jit.prelude ++
  (if t.isEmpty then "" else
    s!"#pragma clang attribute push(__attribute__((target(\"{t}\"))), apply_to=function)\n") ++
  s!"static uint8_t {b}(size_t hk_a1, size_t hk_a2, size_t hk_a3) \{\n  return {bindHoles body};\n}\n" ++
  (if t.isEmpty then "" else "#pragma clang attribute pop\n") ++
  "__attribute__((visibility(\"default\"))) size_t numlean_jit_body(size_t hk_a1, size_t hk_a2, size_t hk_a3) {\n" ++
  s!"  (void)hk_a3; return {bindHoles entry b};\n}\n"

/-- **The stand-alone text** of the kernel `k` at the precision `p`, its body compiled for the target `t`: the prelude
of the JIT, the function of the body, and the entry under the name that the JIT loads. -/
def text (k : Kernel) (p : Prec) (t : String := "") (w : IntW := .i64) : String :=
  textOf (bodyPiece k p w) (entryPiece k p symHole w) t

/-- What a module that compiles the entry needs (`LaunchProto/Precompile.lean`), each piece made once: the text, its
piece of the body, its piece of the entry for the body `sym`, and the reasons why it has none. -/
@[noinline] def pieces (k : Kernel) (p : Prec) (t sym : String) : List String :=
  let body := bodyPiece k p
  let entry := entryPiece k p symHole
  [textOf body entry t, body, bindSym entry sym, "; ".intercalate (issues k)]

end NumLean.Benchmarks.Host.LaunchProto.Entry
