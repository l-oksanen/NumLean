module

public import NumLean.Loop.ForAll
public import NumLean.Loop.Internal.ForAllRcoNative
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Index.IdxMachineLemmas
public import NumLean.Tactic.IdxBounds

/-!
# Loops over integer index ranges

`for_all (i : Idx64 lo hi) in lo...hi do body` (and `for_all_fast`, and `Idx32`) is a loop with a machine
counter that hands out the machine-integer index `i : Idx64 lo hi`:

* the loop runs over the `Int64` range `IdxOf.rcoInt64 lo hi` (`Fold.fold` or `ForAllIn'.forAllIn'` over
  `Std.Rco Int64`, lawful by the `RcoNativeStep Int64` instance), so the counter is an `Int64`; the bounds are
  converted to `Int64` once, before the loop;
* the proof that the range fits the width, `hfits : -2^63 ≤ lo ∧ hi < 2^63` (`-2^31`, `2^31` for `Idx32`),
  is found statically by `omega`: from the literals of the bounds, or from a hypothesis in scope such as
  `hn : n < 2^63`. There is no run-time check and no fallback: if `omega` fails, the loop is rejected with a
  message that names the missing hypothesis;
* the body sees `hfits` (the name is visible), the membership proof of the counter (named `h` if the loop is
  written `for_all h : (i : Idx64 lo hi) in …`), and `i := ⟨j, IdxOf.mem_rcoInt64 hfits h⟩`. From `hfits`
  and the size hypotheses in scope, the bounds of `x[i - 1]`, `x[i + 1]` and `x[n.toInt64 - 1 - i]` are
  proved by `get_elem_tactic` (`idx_bounds`), so the body has no proof term (a read at `i + 2` on
  `Float^[n + 2]` needs `n + 2 < 2^63`, which `hfits` does not give).

The expansion is a `macro_rules` for the syntax kind `NumLean.Meta.ForAll.doForAll`, declared after
`expandDoForAll` and therefore tried before it; any other binder is left to `expandDoForAll`.

The range `IdxOf.rcoInt64 lo hi` is `Int64.ofInt lo...Int64.ofInt (max lo hi)`: the upper bound is clamped, so
that a range with `hi < lo` is empty even when `lo` does not fit the width (only `-2^63 ≤ lo` and
`hi < 2^63` are required, not `lo ≤ hi`); `IdxOf.mem_rcoInt64` is the membership in `[lo, hi)`.

The binder `(i : Idx lo hi)` (over `Int`) is not handled here.
-/

@[expose] public section

namespace NumLean

namespace IdxOf

/-- The `Int64` range of the integers `[lo, hi)`: `Int64.ofInt lo...Int64.ofInt (max lo hi)`. The upper bound
is clamped to `lo`, so the range is empty when `hi ≤ lo`. When `-2^63 ≤ lo` and `hi < 2^63`, its members are
the `Int64` values in `[lo, hi)` (`IdxOf.mem_rcoInt64`). -/
@[inline] def rcoInt64 (lo hi : Int) : Std.Rco Int64 :=
  Int64.ofInt lo...Int64.ofInt (max lo hi)

/-- The `Int32` range of the integers `[lo, hi)`: `Int32.ofInt lo...Int32.ofInt (max lo hi)`, empty when
`hi ≤ lo`. -/
@[inline] def rcoInt32 (lo hi : Int) : Std.Rco Int32 :=
  Int32.ofInt lo...Int32.ofInt (max lo hi)

/-- A member `j` of `rcoInt64 lo hi` is in `[lo, hi)`, when the range fits the width of `Int64`. -/
theorem mem_rcoInt64 {lo hi : Int} (h : -2^63 ≤ lo ∧ hi < 2^63) {j : Int64}
    (hj : j ∈ rcoInt64 lo hi) : lo ≤ j.toInt ∧ j.toInt < hi := by
  obtain ⟨hlo, hhi⟩ : Int64.ofInt lo ≤ j ∧ j < Int64.ofInt (max lo hi) := hj
  rw [Int64.le_iff_toInt_le] at hlo
  rw [Int64.lt_iff_toInt_lt] at hhi
  by_cases hle : lo ≤ hi
  · rw [Int.max_eq_right hle] at hhi
    rw [Int64.toInt_ofInt_of_le (by omega) (by omega)] at hlo hhi
    omega
  · rw [Int.max_eq_left (by omega)] at hhi
    omega

/-- A member `j` of `rcoInt32 lo hi` is in `[lo, hi)`, when the range fits the width of `Int32`. -/
theorem mem_rcoInt32 {lo hi : Int} (h : -2^31 ≤ lo ∧ hi < 2^31) {j : Int32}
    (hj : j ∈ rcoInt32 lo hi) : lo ≤ j.toInt ∧ j.toInt < hi := by
  obtain ⟨hlo, hhi⟩ : Int32.ofInt lo ≤ j ∧ j < Int32.ofInt (max lo hi) := hj
  rw [Int32.le_iff_toInt_le] at hlo
  rw [Int32.lt_iff_toInt_lt] at hhi
  by_cases hle : lo ≤ hi
  · rw [Int.max_eq_right hle] at hhi
    rw [Int32.toInt_ofInt_of_le (by omega) (by omega)] at hlo hhi
    omega
  · rw [Int.max_eq_left (by omega)] at hhi
    omega

end IdxOf

namespace Meta.ForAll

open Lean

/-- The binders `(i : Idx64 lo hi)` and `(i : Idx32 lo hi)` of `for_all`/`for_all_fast` over `a...b`: the
loop over the machine range `IdxOf.rcoInt64 a b` (`rcoInt32`) with the counter `j`, whose body starts with
the fits proof `hfits` (by `omega`, no run-time check) and `let i := ⟨j, IdxOf.mem_rcoInt64 hfits h⟩`. Declared
after `expandDoForAll`, so it is tried first; any other binder falls through to it. -/
macro_rules
  | `(doForAll| $kw:forAllKeyword $[$h? : ]? ($i:ident : $t) in $xs do $body) => do
      -- `$a...$b` is matched on its own: as a `termBeforeDo` inside the loop pattern it does not match.
      let `($a...$b) := xs | Macro.throwUnsupported
      let (rco, mem, name, width) ← match t with
        | `(Idx64 $_ $_) => pure (mkIdent ``IdxOf.rcoInt64, mkIdent ``IdxOf.mem_rcoInt64, "Idx64", 63)
        | `(Idx32 $_ $_) => pure (mkIdent ``IdxOf.rcoInt32, mkIdent ``IdxOf.mem_rcoInt32, "Idx32", 31)
        | _ => Macro.throwUnsupported
      let w := Syntax.mkNumLit (toString width)
      let msg := Syntax.mkStrLit s!"the range of the `{name}` loop must fit the width: add a hypothesis that \
        bounds it, such as `hn : n < 2^{width}` for the range `0...n`"
      let j : Ident := ⟨← `(j)⟩
      let h' : Ident ← match h? with
        | some h => pure h
        | none => pure ⟨← `(h)⟩
      let hfits := mkIdent `hfits
      `(doElem| $kw:forAllKeyword $h' : $j:ident in $rco:ident $a $b do
          have $hfits:ident : -2^$w ≤ ($a : Int) ∧ ($b : Int) < 2^$w := by
            first
              | omega
              | fail $msg
          let $i:ident : $t := ⟨$j, $mem:ident $hfits $h'⟩
          do $body)

end Meta.ForAll

end NumLean
