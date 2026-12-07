/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the `IndexInteger` loops and of `withStorage`

The loops of `NumLean/Storage/IndexInteger.lean`, instantiated at `UInt32` and at
`UInt64` in `@[noinline]` wrappers with borrowed stores, compile to loops on unboxed integers: no
boxing, no closure, no allocation, no `Nat` arithmetic. The wrappers themselves compute the end of the
range once, before the loop: `Buffer.size` is the byte size divided by the word size, a `Nat.shiftRight`
(`IndexInteger.usize` is `(size s).toUSize`). That is the one cold
instruction that is allowed, and only outside the loops: every loop declaration (a `_spec` copy) is checked on its own
with nothing allowed.

`sumImpl` and `increasingImpl` are the template of a compiled operation (the safe `withStorage` of
`NumLean/Storage/Internal/IndexArray/WithStorage.lean`, a named cold formula over `x[i]` and a kernel written
once over `[IndexInteger ι]`, with the obligation that the kernel is the formula proved from the
`IndexInteger` laws and loop lemmas): the size test `n < USize.size`, one match on the storage, and each
branch calls a copy of the kernel specialised to its width, with no closure and no instance object; the
formula is called only where the size test fails.
-/

namespace NumLean.Tests.IndexArrayIR

open NumLean NumLean.IndexInteger NumLean.CodegenCheck NumLean.Tests.DispatchCheck

/-! ### The loops at `UInt32` and `UInt64` -/

@[noinline] def sum32 (s : @& Buffer UInt32) : UInt64 :=
  foldRange (ι := UInt32) s 0 (usize (ι := UInt32) s) (toNat_usize_le (ι := UInt32) s) 0
    fun acc x => acc + x.toUInt64

@[noinline] def sum64 (s : @& Buffer UInt64) : UInt64 :=
  foldRange (ι := UInt64) s 0 (usize (ι := UInt64) s) (toNat_usize_le (ι := UInt64) s) 0
    fun acc x => acc + x

@[noinline] def below32 (s : @& Buffer UInt32) (m : UInt32) : Bool :=
  allRcoNative ((0 : USize)...usize (ι := UInt32) s) fun k hk =>
    uget (ι := UInt32) s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2)
      (toNat_usize_le (ι := UInt32) s)) < m

@[noinline] def below64 (s : @& Buffer UInt64) (m : UInt64) : Bool :=
  allRcoNative ((0 : USize)...usize (ι := UInt64) s) fun k hk =>
    uget (ι := UInt64) s k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2)
      (toNat_usize_le (ι := UInt64) s)) < m

@[noinline] def increasing32 (s : @& Buffer UInt32) : Bool :=
  allAdjacent (ι := UInt32) s 0 (usize (ι := UInt32) s) (toNat_usize_le (ι := UInt32) s) (· < ·)

@[noinline] def increasing64 (s : @& Buffer UInt64) : Bool :=
  allAdjacent (ι := UInt64) s 0 (usize (ι := UInt64) s) (toNat_usize_le (ι := UInt64) s) (· < ·)

/-- A strict subrange `1 ≤ k < stop`, to check that the range bounds stay `USize`. -/
@[noinline] def increasingFrom1 (s : @& Buffer UInt32) (stop : USize)
    (h : stop.toNat ≤ (s.size : Nat)) : Bool :=
  allAdjacent (ι := UInt32) s 1 stop h (· < ·)

@[noinline] def widen32 (s : @& Buffer UInt32) : Buffer UInt64 :=
  map (ι := UInt32) (κ := UInt64) s fun x => x.toUInt64

@[noinline] def narrow64 (s : @& Buffer UInt64) : Buffer UInt32 :=
  map (ι := UInt64) (κ := UInt32) s fun x => x.toUInt32

/-- One write through `IndexInteger.uset`. -/
@[noinline] def uset32 (s : Buffer UInt32) (k : USize) (h : k.toNat < s.size) (x : UInt32) :
    Buffer UInt32 :=
  uset (ι := UInt32) s k h x

@[noinline] def uset64 (s : Buffer UInt64) (k : USize) (h : k.toNat < s.size) (x : UInt64) :
    Buffer UInt64 :=
  uset (ι := UInt64) s k h x

/-! ### The predicate kernels at `UInt32` and `UInt64` -/

@[noinline] def bounded32 (s : @& Buffer UInt32) (m : @& Nat) : Bool :=
  IndexArray.Internal.boundedKernel (ι := UInt32) s m

@[noinline] def bounded64 (s : @& Buffer UInt64) (m : @& Nat) : Bool :=
  IndexArray.Internal.boundedKernel (ι := UInt64) s m

@[noinline] def sorted32 (s : @& Buffer UInt32) (start stop : @& Nat) : Bool :=
  IndexArray.Internal.sortedKernel (ι := UInt32) s start stop

@[noinline] def sorted64 (s : @& Buffer UInt64) (start stop : @& Nat) : Bool :=
  IndexArray.Internal.sortedKernel (ι := UInt64) s start stop

@[noinline] def search32 (s : @& Buffer UInt32) (start stop v : @& Nat) : Option (Fin s.size) :=
  IndexArray.Internal.findSortedKernel (ι := UInt32) s rfl start stop v

@[noinline] def search64 (s : @& Buffer UInt64) (start stop v : @& Nat) : Option (Fin s.size) :=
  IndexArray.Internal.findSortedKernel (ι := UInt64) s rfl start stop v

@[noinline] def offsets32 (s : @& Buffer UInt32) (nValues : @& Nat) : Bool :=
  IndexArray.Internal.offsetsValidKernel (ι := UInt32) s nValues

@[noinline] def offsets64 (s : @& Buffer UInt64) (nValues : @& Nat) : Bool :=
  IndexArray.Internal.offsetsValidKernel (ι := UInt64) s nValues

/-! ### The width dispatch -/

/-- The sum of the entries modulo `2 ^ 64`, written once. -/
@[specialize] def sumKernel {ι : Type} [IndexInteger ι] (s : Store ι) : UInt64 :=
  foldRange s 0 (usize s) (toNat_usize_le s) 0 fun acc x => acc + (toUSize x).toUInt64

/-- The entries are strictly increasing, written once; `<` is the one of the class. -/
@[specialize] def increasingKernel {ι : Type} [IndexInteger ι] (s : Store ι) : Bool :=
  allAdjacent s 0 (usize s) (toNat_usize_le s) (· < ·)

/-- The meaning of `sumImpl`: the sum of the entries, each truncated to a `USize`, modulo `2 ^ 64`. The
cold formula of the size rule. -/
@[noinline] def sumFormula {n : Nat} (x : @& IndexArray n) : UInt64 :=
  Fin.foldl n (fun acc i => acc + x[i].toUSize.toUInt64) 0

/-- The meaning of `increasingImpl`: every entry is below the next one. The cold formula of the size
rule. -/
@[noinline] def increasingFormula {n : Nat} (x : @& IndexArray n) : Bool :=
  Nat.all (n - 1) fun i hi => decide (x[i]'(by omega) < x[i + 1]'(by omega))

section Obligations

open IndexArray.Internal

variable {n : Nat} {ι : Type} [IndexInteger ι]

/-- The obligation of `sumImpl`: the kernel on a store linked to `x` is the formula. -/
theorem sumKernel_eq (x : IndexArray n) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) : sumKernel s = sumFormula x := by
  have hs : size s < USize.size := h ▸ hn
  unfold sumKernel sumFormula
  rw [foldRange_full_eq_foldl s hs, Fin.foldl_eq_foldl_finRange]
  subst h
  congr 1
  funext acc k
  rw [toUSize_eq, toNat_uget_eq_entry hx]
  congr 4
  exact Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hs))

/-- The obligation of `increasingImpl`: the kernel on a store linked to `x` is the formula. -/
theorem increasingKernel_eq (x : IndexArray n) (s : Store ι) (h : size s = n) (hn : n < USize.size)
    (hx : Quot.mk _ (wrap s h) = x) : increasingKernel s = increasingFormula x := by
  have hs : size s < USize.size := h ▸ hn
  unfold increasingKernel increasingFormula
  apply Bool.eq_iff_iff.mpr
  rw [allAdjacent_eq_true_iff,
    Nat.all_eq_true_iff_forall_fin (fun i : Fin (n - 1) => x[i.1]'(by omega) < x[i.1 + 1]'(by omega))]
  subst h
  have hu := toNat_usize s hs
  have he (j : Nat) (hj : j < size s) (hk : j.toUSize.toNat < size s) :
      toNat (uget s j.toUSize hk) = x[j] := by
    rw [toNat_uget_eq_entry hx]
    exact congrArg (entry x) (Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans hj hs)))
  constructor
  · intro hall i
    have := hall i (by omega) (Nat.zero_le _)
    rwa [decide_eq_true_eq, lt_iff_toNat_lt, he _ (by omega), he _ (by omega)] at this
  · intro hall j hj _
    rw [decide_eq_true_eq, lt_iff_toNat_lt, he _ (by omega), he _ (by omega)]
    exact hall ⟨j, by omega⟩

end Obligations

/-- The template: the size rule, one match on the storage, the kernel specialised per width. -/
@[noinline] def sumImpl {n : Nat} (x : @& IndexArray n) : UInt64 :=
  IndexArray.Internal.withStorage x (fun _ => sumFormula x) (fun s _ _ _ => sumKernel s)
    (fun s h hn hx => sumKernel_eq x s h hn hx)

/-- The template, at a `Bool`. -/
@[noinline] def increasingImpl {n : Nat} (x : @& IndexArray n) : Bool :=
  IndexArray.Internal.withStorage x (fun _ => increasingFormula x)
    (fun s _ _ _ => increasingKernel s) (fun s h hn hx => increasingKernel_eq x s h hn hx)

/-! ### The checks -/

/-- The cold instructions of `map`: the byte size of the result (`Nat.mul`) and its one uninitialised
allocation, before the loop. -/
meta def coldMap : List String := coldSize ++ ["Nat.mul", "NumLean.Bytes.allocUninit"]

/-- The `_spec` copies of a loop alone (`foldRcoNativeCore` is the loop of a fold), without the specialised
kernels around them (which run the cold set-up of the range once). -/
meta def pureLoopsOf (decl : Lean.Name) : Lean.CoreM (Array Lean.IR.Decl) := do
  return (← loopsOf decl).filter fun d =>
    containsStr d.name.toString "loop" || containsStr d.name.toString "Loop" ||
      containsStr d.name.toString "foldRcoNativeCore"

/-- `decl` passes the hot-path preset with only `allow` exempted, has no `box`/`unbox` at all (so no
boxed index integer), and every loop of its family (at least `minLoops` of them) passes the preset with
nothing exempted. -/
meta def checkLoop (decl : Lean.Name) (allow : List String) (minLoops : Nat := 1) :
    Lean.CoreM Unit := do
  assertHotPath decl (allow := allow) (family := true)
  assertIRLacks decl ["box ", "unbox "] (family := true) (boxed := false)
  let loops ← pureLoopsOf decl
  unless loops.size ≥ minLoops do
    throwError "{decl}: expected at least {minLoops} specialised loops, found {loops.map (·.name)}"
  for d in loops do
    assertHotPath d.name (family := false)

run_meta do
  for decl in [``sum32, ``sum64, ``below32, ``below64, ``increasing32, ``increasing64] do
    checkLoop decl coldSize
  -- the subrange shares the loop specialised for `increasing32` (the specialisation cache), so its
  -- own family has no loop: it must call that one, and has no cold instruction at all
  checkLoop ``increasingFrom1 [] (minLoops := 0)
  assertIRHas ``increasingFrom1 ["allAdjacent.loop._at_", "increasing32.spec_"] (family := true)
  -- one word write: no box, no closure, no `Nat` operation
  for decl in [``uset32, ``uset64] do
    assertHotPath decl (family := true)
    assertIRLacks decl ["box ", "unbox ", "pap "] (family := true) (boxed := false)
  assertIRHas ``uset32 ["NumLean.Bytes.uwriteUInt32"] (family := true)
  assertIRHas ``uset64 ["NumLean.Bytes.uwriteUInt64"] (family := true)
  checkLoop ``widen32 coldMap
  checkLoop ``narrow64 coldMap
  -- the loops read the packed words directly
  assertIRHas ``sum32 ["NumLean.Bytes.ureadUInt32", "UInt64.add"] (family := true)
  assertIRHas ``sum64 ["NumLean.Bytes.ureadUInt64", "UInt64.add"] (family := true)
  assertIRHas ``below32 ["UInt32.decLt"] (family := true)
  assertIRHas ``below64 ["UInt64.decLt"] (family := true)
  assertIRHas ``increasing32 ["UInt32.decLt"] (family := true)
  assertIRHas ``increasing64 ["UInt64.decLt"] (family := true)
  assertIRHas ``widen32 ["NumLean.Bytes.uwriteUInt64"] (family := true)
  assertIRHas ``narrow64 ["NumLean.Bytes.uwriteUInt32"] (family := true)

/-- The cold instructions of the predicate kernels, all before the loop: the size of the store, the
bound or range as `Nat`s and their conversion to the machine integers. -/
meta def coldPredicate : List String :=
  coldSize ++ ["Nat.decEq", "Nat.decLt", "Nat.decLe", "Nat.add", "UInt32.ofNat", "UInt64.ofNat",
    "UInt32.toNat", "UInt64.toNat", "USize.ofNat"]

run_meta do
  for decl in [``bounded32, ``bounded64, ``sorted32, ``sorted64] do
    checkLoop decl coldPredicate
  for decl in [``offsets32, ``offsets64] do
    checkLoop decl coldPredicate
  assertIRHas ``offsets32 ["NumLean.Bytes.ureadUInt32"] (family := true)
  assertIRHas ``offsets64 ["NumLean.Bytes.ureadUInt64"] (family := true)
  assertIRHas ``bounded32 ["NumLean.Bytes.ureadUInt32"] (family := true)
  assertIRHas ``bounded64 ["NumLean.Bytes.ureadUInt64"] (family := true)
  assertIRHas ``sorted32 ["NumLean.Bytes.ureadUInt32"] (family := true)
  assertIRHas ``sorted64 ["NumLean.Bytes.ureadUInt64"] (family := true)
  for decl in [``search32, ``search64] do
    checkLoop decl (coldPredicate ++ ["Nat.min", "Option.some"])
  assertIRHas ``search32 ["NumLean.Bytes.ureadUInt32", "USize.shiftRight"] (family := true)
  assertIRHas ``search64 ["NumLean.Bytes.ureadUInt64", "USize.shiftRight"] (family := true)

/-! ### The six operations of `IndexArray`

`foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid` and `findSorted` are one-line calls of
`IndexArray.Internal.<op>` (`@[inline]`), a single `withStorage` call, so each is checked here through a
`@[noinline]` caller whose dispatch and loops are compiled in this module exactly as in the definition.
(The module system gives an importer only the signature of the IR of `IndexArray.isBounded` and the others,
not their body, so the tier-1 definitions themselves cannot be read from here; their body is that of
`Internal.<op>`.) `checkDispatch` asserts the size test, the formula once in the cold branch, one specialised
kernel per storage, no closure and no instance object, and loops that read the packed words with no `box`.
The cache of the specialiser may have compiled a kernel for an earlier declaration of the module (`bounded32`
for `boundedCaller`), so the loops are read from the kernels that the caller calls.

`foldl` is checked with `Nat` addition and `map` with a literal bound (one output type, so one
`withStorage`: with a variable bound there are three, one per output type, and three size tests); the loops
of these two have the `Nat` operations of the function that the caller passes, and nothing else. -/

@[noinline] def boundedCaller {n : Nat} (x : @& IndexArray n) (m : @& Nat) : Bool :=
  IndexArray.Internal.isBounded x m

@[noinline] def sortedCaller {n : Nat} (x : @& IndexArray n) (start stop : @& Nat) : Bool :=
  IndexArray.Internal.isSorted x start stop

@[noinline] def offsetsCaller {n : Nat} (x : @& IndexArray n) (nValues : @& Nat) : Bool :=
  IndexArray.Internal.isOffsetsValid x nValues

@[noinline] def searchCaller {n : Nat} (x : @& IndexArray n) (start stop v : @& Nat) : Option (Fin n) :=
  IndexArray.Internal.findSorted x start stop v

@[noinline] def foldlCaller {n : Nat} (x : @& IndexArray n) : Nat := x.foldl (fun a b => a + b) 0

@[noinline] def mapCaller {n : Nat} (x : @& IndexArray n) (h : ∀ i : Fin n, x[i] % 5 < 5) :
    IndexArray n :=
  x.map 5 (fun v => v % 5) h

/-- A dispatch whose function is two instructions (`kernel s + 1`), which the compiler makes a join point
shared by the three branches: the kernel is compiled once, with the instance as a run-time object. The check
must reject it (the first version of `map` was of this shape). -/
@[noinline] def sharedKernel {n : Nat} (x : @& IndexArray n) : Nat :=
  IndexArray.Internal.withStorage x (fun _ => IndexArray.Internal.foldlFormula x (· + ·) 0 + 1)
    (fun s _ _ _ => (IndexArray.Internal.foldlKernel s (· + ·) 0) + 1)
    (fun s h hn hx => by rw [IndexArray.Internal.foldlKernel_eq x s h hn hx])

run_meta do
  checkDispatch ``sumImpl ``sumFormula
  checkDispatch ``increasingImpl ``increasingFormula
  checkDispatch ``boundedCaller ``IndexArray.Internal.boundedFormula coldPredicate
  checkDispatch ``sortedCaller ``IndexArray.Internal.sortedFormula coldPredicate
  checkDispatch ``offsetsCaller ``IndexArray.Internal.offsetsFormula coldPredicate
  checkDispatch ``searchCaller ``IndexArray.Internal.findSortedFormula
    (coldPredicate ++ ["Nat.min", "Option.some"])
  checkDispatch ``foldlCaller ``IndexArray.Internal.foldlFormula (coldSize ++ ["Nat.add"]) true
  checkDispatch ``mapCaller ``IndexArray.Internal.mapFormula (coldSize ++ ["Nat.mod"]) true
  -- the check is not vacuous: the shared kernel is rejected
  let rejected ← try
      checkDispatch ``sharedKernel ``IndexArray.Internal.foldlFormula (coldSize ++ ["Nat.add"]) true
      pure false
    catch _ => pure true
  unless rejected do
    throwError "checkDispatch accepted a kernel shared by the three storages"

end NumLean.Tests.IndexArrayIR
