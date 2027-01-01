/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import NumLean.Meta.CodegenCheck
public meta import Lean.Meta.Instances

/-!
# The IR checks of a width dispatch

`checkDispatch` reads the IR of a `@[noinline]` caller of a `withStorage` operation and asserts the shape
of the template (`NumLean/Storage/Internal/IndexArray/WithStorage.lean`): the size test, the formula once in the
cold branch, one specialised kernel per storage, no closure and no instance object, and loops that read the
packed words with no `box`. Shared by the IR tests of the operations that take or return an `IndexArray`.

`checkNestedDispatch` is the same for an operation on two arrays (nested `withStorage`, one size test per
array, nine kernel copies); `checkNestedShape` is its shape without the loops, which the negative tests of
`CompressedIR.lean` use on toy dispatches.
-/

namespace NumLean.Tests.DispatchCheck

open NumLean.CodegenCheck

/-- The cold instruction of the wrappers: `Buffer.size`, the byte size shifted right by 2 or 3, once
before the loop. -/
public meta def coldSize : List String := ["Nat.shiftRight"]

/-- The specialised declarations of the family of `decl`: the `_spec` copies of a loop, and of the
kernels around them. -/
public meta def loopsOf (decl : Lean.Name) : Lean.CoreM (Array Lean.IR.Decl) := do
  let ds ← irDeclsOfFamily decl (boxed := false) (closed := false)
  return ds.filter fun d => containsStr d.name.toString ".spec_"


/-- The functions that `b` calls (`fap` and `pap`), in order, through every branch and join point. -/
public meta partial def calleesOf (b : Lean.IR.FnBody) : Array Lean.Name :=
  match b with
  | .vdecl _ _ (.fap c _ _) b => #[c] ++ calleesOf b
  | .vdecl _ _ (.pap c _ _) b => #[c] ++ calleesOf b
  | .jdecl _ _ v b => calleesOf v ++ calleesOf b
  | .case _ _ _ cs => cs.flatMap fun alt => calleesOf alt.body
  | b => if b.isTerminal then #[] else calleesOf b.body

/-- The body of the IR declaration `decl`. -/
public meta def bodyOf (decl : Lean.Name) : Lean.CoreM Lean.IR.FnBody := do
  match Lean.IR.findEnvDecl (← Lean.getEnv) decl with
  | some (.fdecl (body := b) ..) => return b
  | _ => throwError "no IR body for {decl}"

/-- The declaration that holds the body of `decl`: its `_redArg` copy when the compiler made one (which
drops the erased arguments), otherwise `decl`. -/
public meta def bodyDecl (decl : Lean.Name) : Lean.CoreM Lean.Name := do
  let r := decl.str "_redArg"
  return if (Lean.IR.findEnvDecl (← Lean.getEnv) r).isSome then r else decl

/-- The alternatives of the first `case` of `b`, after the leading constants and the test. -/
public meta partial def firstCaseAlts (b : Lean.IR.FnBody) : Option (Array Lean.IR.Alt) :=
  match b with
  | .case _ _ _ alts => some alts
  | b => if b.isTerminal then none else firstCaseAlts b.body

/-- The declarations reachable from `decl` through calls of specialised copies (`_spec`), `decl` first: a
kernel and its loops. -/
public meta partial def reachableSpecs (decl : Lean.Name) (seen : Array Lean.Name := #[])
    (skip : Lean.Name → Bool := fun _ => false) : Lean.CoreM (Array Lean.Name) := do
  if seen.contains decl then return seen
  let mut seen := seen.push decl
  for c in calleesOf (← bodyOf decl) do
    if containsStr c.toString ".spec_" && !containsStr c.toString "._closed_" && !skip c then
      seen ← reachableSpecs c seen skip
  return seen

/-- Whether `n` is the specialised copy of one of the formulas `formulas` (the cold branch of a dispatch that the
kernel under test calls, such as the gather of its sort passes): not part of the kernel, not read. -/
public meta def isColdCopy (formulas : List Lean.Name) (n : Lean.Name) : Bool :=
  formulas.any fun f => containsStr n.toString f.toString

/-- The loops of the width dispatch `decl` (a `withStorage` call, in the current module): one specialised
kernel per width, the 32-bit and 64-bit ones reading their packed words, the third the `Array Nat`; the
32-bit and 64-bit loops pass the hot-path preset with only `allow` exempted (the `Nat` operations of the
function that the caller passes, for `foldl` and `map`; the cold instructions before the loop of a
predicate), and have no `box` or `unbox`. -/
public meta def checkDispatchLoops (decl : Lean.Name) (allow : List String := coldSize)
    (formula : Option Lean.Name := none) (coldFormulas : List Lean.Name := []) : Lean.CoreM Unit := do
  -- a formula that is generic in the entry type is specialised too, and its copy is in the family: it is the
  -- cold branch, not a kernel, and is not read
  let isFormula (n : Lean.Name) : Bool := isColdCopy coldFormulas n || match formula with
    | some f => containsStr n.toString f.toString
    | none => false
  -- the kernels that `decl` calls, which the specialisation cache may have compiled for an earlier
  -- declaration of the module (`bounded32` for `boundedCaller`), so their families are read as well
  -- and the specialised declarations that those call in turn: a kernel that calls its loop may use a copy
  -- of the loop that the cache made for another caller (the scatter kernel of `toDense` of a vector and of a
  -- CSC matrix share `ArrayType.Internal.blocksLoop`), which is not in the family of `decl` by name
  let direct := (calleesOf (← bodyOf (← bodyDecl decl))).filter fun c =>
    containsStr c.toString ".spec_" && !isFormula c
  let mut kernels : Array Lean.Name := #[]
  for c in direct do
    kernels := (← reachableSpecs c kernels isFormula)
  kernels := kernels.filter fun c => !isFormula c
  let mut loops := (← loopsOf decl).filter fun d => !isFormula d.name
  for k in kernels do
    -- the loops are named after the kernel without its `_redArg` copy
    let base := if k.getString! == "_redArg" then k.getPrefix else k
    for d in ← loopsOf base do
      unless loops.any (·.name == d.name) || isFormula d.name do loops := loops.push d
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let loops32 := loops.filter fun d => containsStr (text d) "ureadUInt32"
  let loops64 := loops.filter fun d => containsStr (text d) "ureadUInt64"
  let loopsNat := loops.filter fun d => containsStr (text d) "Array.uget"
  unless loops32.size ≥ 1 && loops64.size ≥ 1 && loopsNat.size ≥ 1 do
    throwError "{decl}: expected a specialised loop per width, found {loops.map (·.name)}"
  for d in loops32 ++ loops64 do
    assertHotPath d.name (allow := allow) (family := false)
    assertIRLacks d.name ["box ", "unbox "]

/-- The shape of the width dispatch `decl` (a `withStorage` call whose cold formula is `formula`), which
may be an imported definition: no closure and no instance object anywhere in its family, the `Nat` branch
included.

The size rule adds exactly two things, checked here and nothing more: the dispatch compares `n` with
`USize.size` once (`Nat.decLt` against a `_closed_` constant, computed once at initialization, so no
`Nat.pow` runs per call), and its only other call besides the kernels is `formula`, once, in the cold
branch where the comparison fails. The cold branch may also read the closed constants of the arguments it
passes (a closure for `f`); the branch that runs reads none. `sizeCalls` are the calls that compute the size
`n` of the array before the comparison (`Nat.add` for `n = nOuter + 1`). For a literal size the test is folded
into a closed constant at compile time, which is accepted as the one test. -/
public meta def checkDispatchShape (decl formula : Lean.Name) (passesFunction : Bool := false)
    (sizeCalls : List Lean.Name := []) (coldInstances : Bool := false) : Lean.CoreM Unit := do
  let needles := ["app ", "IndexInteger.mk"] ++ if passesFunction then [] else ["pap "]
  if coldInstances then
    -- a formula that is not specialised (`@[nospecialize]`) takes the instance objects of the entry type
    -- in the cold branch; they are closed constants, built once at initialization, and are not read here
    for d in ← irDeclsOfFamily decl (boxed := false) (closed := false) do
      for s in needles do
        if containsStr (toString (Lean.format d)) s then
          throwError "IR of {d.name} mentions `{s}`:\n{Lean.format d}"
  else
    assertIRLacks decl needles (family := true) (boxed := false)
  -- the dispatch itself is one `case` on the storage with a call per branch
  let target ← bodyDecl decl
  let main ← irOf target
  let redArg := main
  for ctor in ["Storage.u32", "Storage.u64", "Storage.nat"] do
    unless containsStr redArg ctor do
      throwError "{decl}: the dispatch has no branch {ctor}:\n{redArg}"
  -- the size rule: one `Nat.decLt` against a closed constant, no `Nat.pow` per call
  let calls := calleesOf (← bodyOf target)
  let isMap (c : Lean.Name) : Bool := containsStr c.toString ".spec_"
  let isClosed (c : Lean.Name) : Bool := containsStr c.toString "._closed_"
  -- a formula that is generic in the entry type is called through its specialised copy; a closed constant
  -- is not a call of it, even when it was extracted from a copy of the formula (the compiler shares closed
  -- constants between the probes of one file, and the name of the constant then names the first probe)
  let isFormula (c : Lean.Name) : Bool :=
    !isClosed c &&
      (c == formula || c == formula.str "_redArg" || containsStr c.toString (formula.toString ++ "._at_"))
  -- a size known at compile time folds the test into a closed constant (`Nat.decLt` of the literal against
  -- the closed `USize.size`, computed once at initialization), which is the same test, with no call at all
  let decLts := (calls.filter (· == ``Nat.decLt)).size
  assertIRLacks decl ["Nat.pow"]
  let mut sizeConstants := 0
  let mut foldedTests := 0
  for c in calls.filter isClosed do
    let ir ← irOf c
    if containsStr ir "System.Platform.numBits" then sizeConstants := sizeConstants + 1
    else if containsStr ir "Nat.decLt" then foldedTests := foldedTests + 1
  unless (decLts == 1 && sizeConstants == 1 && foldedTests == 0) ||
      (decLts == 0 && sizeConstants == 0 && foldedTests == 1) do
    throwError "{decl}: expected one `Nat.decLt` against `USize.size` as one closed constant (or the folded test of a literal size), found the calls {calls}"
  -- the cold branch: the formula, called once; nothing else outside the kernels
  unless (calls.filter isFormula).size == 1 do
    throwError "{decl}: expected one call of {formula} (the cold branch), found the calls {calls}"
  -- with `coldInstances`, the instance constants of the entry type that the cold branch passes to the formula
  let env ← Lean.getEnv
  -- (an instance, or the definition that an instance is declared as: a constant whose type is a class)
  let isClassConstant (c : Lean.Name) : Bool :=
    match env.find? c with
    | some info =>
      match info.type.getForallBody.getAppFn with
      | .const n _ => Lean.isClass env n
      | _ => false
    | none => false
  let isColdInstance (c : Lean.Name) : Bool :=
    coldInstances && (Lean.Meta.isInstanceCore env c || isClassConstant c)
  for c in calls do
    unless c == ``Nat.decLt || isClosed c || isMap c || isFormula c || sizeCalls.contains c ||
        isColdInstance c do
      throwError "{decl}: unexpected call {c}:\n{main}"
  match firstCaseAlts (← bodyOf target) with
  | some alts =>
    for alt in alts do
      match alt with
      | .ctor info b =>
        let cs := calleesOf b
        if info.name == ``Bool.false then
          let open_ := cs.filter fun c => !isClosed c
          unless open_.size == 1 && open_.all isFormula do
            throwError "{decl}: the cold branch calls {cs}, not only {formula}"
        else
          if cs.any isFormula then
            throwError "{decl}: {formula} is called outside the cold branch:\n{main}"
          if cs.any isClosed then
            throwError "{decl}: the branch that runs reads a closed constant:\n{main}"
      | .default _ => throwError "{decl}: unexpected default branch of the size test:\n{main}"
  | none => throwError "{decl}: the dispatch has no size test:\n{main}"

/-- `checkDispatchLoops` and `checkDispatchShape`. -/
public meta def checkDispatch (decl formula : Lean.Name) (allow : List String := coldSize)
    (passesFunction : Bool := false) (coldInstances : Bool := false) (coldFormulas : List Lean.Name := []) :
    Lean.CoreM Unit := do
  checkDispatchLoops decl allow (some formula) coldFormulas
  checkDispatchShape decl formula passesFunction (coldInstances := coldInstances)

/-- The storage branches of the dispatch `decl`: for each alternative of the match on the storage (in the
branch of the size test that runs), the constructor and the calls that the branch makes, closed constants
excepted. -/
public meta def storageBranches (decl : Lean.Name) :
    Lean.CoreM (Array (Lean.Name × Array Lean.Name)) := do
  let some alts := firstCaseAlts (← bodyOf (← bodyDecl decl))
    | throwError "{decl}: the dispatch has no size test"
  let mut running : Option Lean.IR.FnBody := none
  for alt in alts do
    match alt with
    | .ctor info b => if info.name == ``Bool.true then running := some b
    | .default _ => pure ()
  let some b := running | throwError "{decl}: the size test has no branch that runs"
  let some branches := firstCaseAlts b | throwError "{decl}: no match on the storage"
  branches.mapM fun alt => match alt with
    | .ctor info b =>
      pure (info.name, (calleesOf b).filter fun c => !containsStr c.toString "._closed_")
    | .default _ => throwError "{decl}: unexpected default branch of the match on the storage"

/-- The callees of the branches of the dispatch `decl`, one per storage `u32`, `u64`, `nat`, in this order,
each a call of its own specialised declaration: the branches are those three, with exactly one call each,
and the three callees are different (no branch shares a kernel with another). -/
public meta def storageCallees (decl : Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let branches ← storageBranches decl
  let ctors := #[`NumLean.IndexArray.Storage.u32, `NumLean.IndexArray.Storage.u64,
    `NumLean.IndexArray.Storage.nat]
  unless branches.map (·.1) == ctors do
    throwError "{decl}: expected one branch per storage (u32, u64, nat), found {branches.map (·.1)}"
  let mut callees := #[]
  for (ctor, cs) in branches do
    unless cs.size == 1 && containsStr cs[0]!.toString ".spec_" do
      throwError "{decl}: the branch {ctor} is not one call of a specialised declaration: {cs}"
    callees := callees.push cs[0]!
  unless callees.toList.eraseDups.length == 3 do
    throwError "{decl}: the storages share a kernel: {callees}"
  return callees

/-- One kernel copy of a nested dispatch, specialised to the storages `ctors` of its input arrays. Its loops
(the declarations reachable from it that call themselves) read each array at the width of its storage and
nothing else: `ureadUInt32` for `u32`, `ureadUInt64` for `u64`, `Array.uget` for `nat`. A loop that reads
packed words has no `box`/`unbox` and passes the hot-path preset with only `allow` exempted. The rest of the
copy (what is not a loop: its set-up, the test of the result, the fall back to `formula`) is cold, runs once
per call before the first loop, and is not held to the preset. `formula` is called once, by the fall back; a
formula that is generic in the entry type is called through its specialised copy (`formula._at_…`), which is
the cold branch and is not walked as a part of the kernel.

`coldFormulas`: the cold formulas of other dispatches that the kernel calls (the gather of the passes of its sort);
their specialised copies are the cold branches of those dispatches, not part of the kernel, and are not walked. `ownReads`: the reads of tables that the kernel builds itself, at a fixed width whatever the storages of its
inputs (the 64-bit selection and rank tables of the submatrix kernel read with `ureadUInt64`). Such a read is
not taken for the read of an input of that storage: the check that no loop reads a width that no input has
skips it. The reads of the inputs are still required. -/
public meta def checkKernelCopy (kernel formula : Lean.Name) (ctors : List Lean.Name)
    (allow : List String := []) (ownReads : List String := []) (coldFormulas : List Lean.Name := []) :
    Lean.CoreM Unit := do
  let isFormula (c : Lean.Name) : Bool :=
    c == formula || c == formula.str "_redArg" || containsStr c.toString (formula.toString ++ "._at_")
  let isCold (c : Lean.Name) : Bool := isFormula c || isColdCopy coldFormulas c
  -- the kernel and the specialised declarations that it reaches, the formula's copy and its callees excepted
  let mut decls := #[kernel]
  for c in calleesOf (← bodyOf kernel) do
    if containsStr c.toString ".spec_" && !containsStr c.toString "._closed_" && !isCold c then
      decls ← reachableSpecs c decls isCold
  let mut loops := #[]
  for d in decls do
    if (calleesOf (← bodyOf d)).contains d then loops := loops.push d
  if loops.isEmpty then throwError "{kernel}: no loop found among {decls}"
  let mut text := ""
  for d in loops do text := text ++ (← irOf d)
  let reads (c : Lean.Name) : String :=
    if c == `NumLean.IndexArray.Storage.u32 then "ureadUInt32"
    else if c == `NumLean.IndexArray.Storage.u64 then "ureadUInt64" else "Array.uget"
  for c in [`NumLean.IndexArray.Storage.u32, `NumLean.IndexArray.Storage.u64,
      `NumLean.IndexArray.Storage.nat] do
    if ctors.contains c then
      unless containsStr text (reads c) do
        throwError "{kernel}: the loops of the storage {c} do not read `{reads c}`:\n{text}"
    else
      if containsStr text (reads c) && !ownReads.contains (reads c) then
        throwError "{kernel}: the loops read `{reads c}` but no array has the storage {c}:\n{text}"
  for d in loops do
    if containsStr (← irOf d) "ureadUInt" then
      assertHotPath d (allow := allow) (family := false)
      assertIRLacks d ["box ", "unbox "]
  let fallbacks := (calleesOf (← bodyOf kernel)).filter isFormula
  unless fallbacks.size == 1 do
    throwError "{kernel}: expected one call of {formula} (the fall back)"

/-- The shape of a nested width dispatch `decl`: an operation on two `IndexArray`s that applies
`withStorage` to the first, whose function is one call of a specialised inner dispatch, that applies
`withStorage` to the second, whose function is one call of a specialised kernel. `formula` is the cold
formula of both levels and of the kernels' fall back. Returns the nine kernel copies with the storages of
the first and the second array.

* The outer dispatch has the shape of `checkDispatchShape`: one size test of the first array (`sizeCalls`
  are the calls that compute its size), `formula` once in the cold branch, one branch per storage with one
  call of a specialised inner dispatch, no closure and no instance object.
* Each of the three inner dispatches has the same shape, with its own size test, so there is one test per
  input array and no more, and its three branches call three different kernels: nine kernel copies, one per
  pair of storages, none shared. -/
public meta def checkNestedShape (decl formula : Lean.Name) (sizeCalls : List Lean.Name := [``Nat.add])
    (coldInstances : Bool := false) : Lean.CoreM (Array (Lean.Name × Lean.Name × Lean.Name)) := do
  checkDispatchShape decl formula (sizeCalls := sizeCalls) (coldInstances := coldInstances)
  let inners ← storageCallees decl
  let storages := #[`NumLean.IndexArray.Storage.u32, `NumLean.IndexArray.Storage.u64,
    `NumLean.IndexArray.Storage.nat]
  let mut copies := #[]
  for (inner, outerCtor) in inners.zip storages do
    checkDispatchShape inner formula (coldInstances := coldInstances)
    for (kernel, innerCtor) in (← storageCallees inner).zip storages do
      copies := copies.push (kernel, outerCtor, innerCtor)
  unless (copies.map (·.1)).toList.eraseDups.length == 9 do
    throwError "{decl}: the nine pairs of storages share kernels: {copies.map (·.1)}"
  return copies

/-- The IR of a nested width dispatch `decl`: `checkNestedShape`, and in each of the nine kernel copies
`checkKernelCopy`: the loops read packed words at the width of their storage, with no `box`/`unbox`, and pass
the hot-path preset with only `allow` exempted. What is allowed outside the loops is the cold set-up of the
kernel (the validity test of its input, the size of the output, its one allocation, the test of the result and
the fall back to `formula`): it runs once per call, before the first loop, and the loops, which do the work,
are the only part that the preset has to bound.

`coldInstances`: the formula is not specialised (`@[nospecialize]`, as the block products' formula is, because
`SmallTensor.matVecMul` at a concrete scalar and a symbolic shape does not compile), so the cold branch passes it the instance objects of
the entry type, as closed constants built once at initialization; the closure check skips the closed
constants. `ownReads`: the reads of the kernel's own fixed-width tables (`checkKernelCopy`). -/
public meta def checkNestedDispatch (decl formula : Lean.Name) (sizeCalls : List Lean.Name := [``Nat.add])
    (allow : List String := []) (coldInstances : Bool := false) (ownReads : List String := [])
    (coldFormulas : List Lean.Name := []) : Lean.CoreM Unit := do
  for (kernel, outerCtor, innerCtor) in ← checkNestedShape decl formula sizeCalls coldInstances do
    checkKernelCopy kernel formula [outerCtor, innerCtor] allow ownReads coldFormulas

end NumLean.Tests.DispatchCheck
