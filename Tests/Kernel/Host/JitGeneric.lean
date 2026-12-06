module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Host.JitCore
public meta import Tests.Kernel.Host.JitCore

/-!
# Code generic in the scalar reaches compiled code at the host scalars

Functions written once for every scalar, `{R Rs : Type} [RealModelOps R Rs]` and no other binder:

* `sqG`: a `Tensor.ofFnK` without annotation (its typed launches go to the JIT at both host scalars);
* `sqA`: the same with `@[jit_precompile Float64]` (precompiled at `Float64`, the JIT at `Float32`);
* `mapG`, `zipG`: `Tensor.map`, `Tensor.zipWith` (the instance of `TensorKernelOps` of the scalar: the kernel of
  the tree by the JIT from the floor of the tuning keys `map`, `zip` on);
* `foldD`: a `Tensor.ofFnK` whose loop has the length `d`, with `@[jit_precompile Float64 (d := 2, 3)]`: no
  compilation at `d = 2, 3`, one at `d = 4` (and `5`: the same generic kernel);
* `runG`: `ElemKernel.run` of a kernel of a user through `KernelOps R` (the host's `KernelOps` of generic code,
  `instKernelOpsHost`).

**Statements** about them are proved once, from `[LawfulRealModelOps R]`, and apply at `ℝ` (`mapG_getElem`,
`sqG_eq`, and their instances at `ℝ` below); **the logical definitions do not mention the certificate**: the
constants that the values of `sqG`, `sqA`, `mapG` and their call sites mention, transitively through the
definitions of this module and of the call sites, include no `HostScalar` and no `TensorKernelOps.hostScalar`
(`#guard` below).

`run` (the group `KernelLang.Host.JitGeneric`) runs them at `Float64` and `Float32` in a child process with a fresh
cache (`Tests/Kernel/Host/JitCore.lean`), bit for bit against the launches at the concrete scalars.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitGeneric

open NumLean.KernelLang NumLean NumLean.Tensor
open NumLean.Tests.KernelLang.Host.JitCore (vecF vecF32 bits64 bits32 same counts since)

variable {R Rs : Type} [RealModelOps R Rs]

/-- A per-element kernel, generic in the scalar, without annotation. -/
def sqG {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] + x[i]

/-- The same, precompiled at `Float64`. -/
@[jit_precompile Float64]
def sqA {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * x[i] + x[i]

/-- A map, generic in the scalar. -/
def mapG {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * v + v

/-- A zip, generic in the scalar. -/
def zipG {n : Nat} (x y : R^[n]) : R^[n] := Tensor.zipWith (fun a b => a * b + a) x y

/-- The kernel of a user, launched through `KernelOps R` from generic code. -/
def runG {n : Nat} (x : R^[n]) : R^[n] :=
  JitCore.sq64.ofFnK_1.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-- A kernel whose loop has the length `d`, precompiled at `Float64` for `d = 2, 3` (the site translated again with
the literal), the generic kernel (`d` a parameter of the launch) by the JIT at the other values. -/
@[jit_precompile Float64 (d := 2, 3)]
def foldD (d : Nat) {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => Fin.foldl d (fun s _ => s * x[i] + x[i]) 0

/-- The same at `Float64`, by Lean's `Fin.foldl` (the reference bits). -/
def foldRef (d : Nat) {n : Nat} (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => Fin.foldl d (fun s _ => s * x[i] + x[i]) 0

/-- The same at `Float32`. -/
def foldRef32 (d : Nat) {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => Fin.foldl d (fun s _ => s * x[i] + x[i]) 0

/-! ### Statements, proved once, at `ℝ` -/

/-- **The map is the function entry by entry**, at every lawful scalar. -/
theorem mapG_getElem [ToReal R] [LawfulRealModelOps R] {n : Nat} (x : R^[n]) (i : Fin n) :
    (mapG x)[i] = x[i] * x[i] + x[i] := by
  simp only [mapG, Tensor.Lemmas.getElem_map]

/-- **The per-element kernel is the function**, entry by entry, at every scalar. -/
theorem sqG_eq {n : Nat} (x : R^[n]) (i : Fin n) : (sqG x)[i] = x[i] * x[i] + x[i] := by
  unfold sqG
  rw [Tensor.Lemmas.getElem_ofFnK]

/-- At `ℝ`. -/
example (x : ℝ^[3]) (i : Fin 3) : (mapG x)[i] = x[i] * x[i] + x[i] := mapG_getElem x i

/-- At `ℝ`. -/
example (x : ℝ^[3]) (i : Fin 3) : (sqG x)[i] = x[i] * x[i] + x[i] := sqG_eq x i

/-! ### The logical definitions do not mention the certificate -/

open Lean in
/-- The constants that the value of `c` mentions, and the values of the constants of this module and of the call
sites that it mentions, transitively. -/
meta partial def mentions (env : Environment) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[c]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    let ours := (`NumLean.Tests.KernelLang.Host.JitGeneric).isPrefixOf n
    if ours || n == c then
      for m in d.value.getUsedConstants do todo := todo.push m
  return seen

open Lean in
/-- No constant about the certificate in the logical definitions of the generic functions. -/
meta def noCertificate (env : Environment) (c : Name) : Bool :=
  (mentions env c).toList.all fun n =>
    !(`NumLean.HostScalar).isPrefixOf n && n != `NumLean.TensorKernelOps.hostScalar &&
      n != `NumLean.hostScalar64 && n != `NumLean.hostScalar32

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for c in [``sqG, ``sqA, ``mapG, ``zipG, ``runG] do
    unless noCertificate env c do throwError "the logical definition of {c} mentions the certificate"

/-! ### The run -/

/-- At `Float64` and `Float32`, bit for bit against the concrete launches; the kernels compiled. -/
def caseGeneric : IO Unit := do
  let base ← counts
  -- above the floor of the tuning keys `map` and `zip` (4096 in the default table), so that they launch the JIT
  let n := 5000
  let x : Float^[n] := vecF 1
  let y : Float^[n] := vecF 2
  let x32 : Float32^[n] := vecF32 1
  let y32 : Float32^[n] := vecF32 2
  let sq64 : Float^[n] := Tensor.ofFn fun i => x[i] * x[i] + x[i]
  let sq32 : Float32^[n] := Tensor.ofFn fun i => x32[i] * x32[i] + x32[i]
  same "ofFnK generic 64" (bits64 (sqG x)) (bits64 sq64)
  same "ofFnK generic 32" (bits32 (sqG x32)) (bits32 sq32)
  same "ofFnK annotated 64" (bits64 (sqA x)) (bits64 sq64)
  same "ofFnK annotated 32" (bits32 (sqA x32)) (bits32 sq32)
  same "map generic 64" (bits64 (mapG x)) (bits64 sq64)
  same "map generic 32" (bits32 (mapG x32)) (bits32 sq32)
  same "zip generic 64" (bits64 (zipG x y)) (bits64 (Tensor.ofFn fun i => x[i] * y[i] + x[i] : Float^[n]))
  same "zip generic 32" (bits32 (zipG x32 y32)) (bits32 (Tensor.ofFn fun i => x32[i] * y32[i] + x32[i] : Float32^[n]))
  same "run generic 64" (bits64 (runG x)) (bits64 (JitCore.sq64 x))
  let (c, l) ← since base
  IO.println s!"jit generic: compiled {c}, loaded {l}"
  -- sqG at both scalars (sqA has the text of sqG: the body of the table), the map and the zip at both, the kernel
  -- of the user at Float64
  unless c == 7 do throw <| IO.userError s!"jit generic: compiled {c}, expected 7"
  -- the dimension: precompiled at `d = 2, 3` (no compilation), the generic kernel by the JIT at `d = 4` (one)
  let x1 : Float^[64] := vecF 3
  let base ← counts
  same "fold d=2" (bits64 (foldD 2 x1)) (bits64 (foldRef 2 x1))
  same "fold d=3" (bits64 (foldD 3 x1)) (bits64 (foldRef 3 x1))
  let (c, _) ← since base
  IO.println s!"jit generic: d = 2, 3 at Float64 compiled {c}"
  unless c == 0 do throw <| IO.userError s!"jit generic: d = 2, 3 compiled {c}, expected 0"
  let base ← counts
  same "fold d=4" (bits64 (foldD 4 x1)) (bits64 (foldRef 4 x1))
  same "fold d=5" (bits64 (foldD 5 x1)) (bits64 (foldRef 5 x1))
  let (c, _) ← since base
  IO.println s!"jit generic: d = 4, 5 at Float64 compiled {c}"
  unless c == 1 do throw <| IO.userError s!"jit generic: d = 4, 5 compiled {c}, expected 1"
  let y1 : Float32^[64] := vecF32 3
  same "fold d=2 32" (bits32 (foldD 2 y1)) (bits32 (foldRef32 2 y1))
  same "fold d=4 32" (bits32 (foldD 4 y1)) (bits32 (foldRef32 4 y1))

/-- **The group**: `caseGeneric` in a child process with a fresh cache. -/
def run : IO Unit := do
  let base ← IO.FS.createTempDir
  try
    discard <| JitCore.runCase "generic" (base / "a")
  finally
    IO.FS.removeDirAll base

end NumLean.Tests.KernelLang.Host.JitGeneric
