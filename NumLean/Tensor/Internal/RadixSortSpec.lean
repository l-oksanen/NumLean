module

public import NumLean.Mathlib.Data.UInt
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Tensor.Internal.RadixSort

/-!
# What the radix sort computes

`Tensor.StableSortOf key σ` (`Tensor/Indirect.lean`) says that the permutation `σ` reads the keys `key` in non-decreasing
order and keeps the source order of equal keys. It is the specification of `radixSortAt?` and of each pass of the radix
loop in `Internal/RadixSort.lean`.

* `stableSortOf_bucketPass`: the table returned by one `bucketPass` (one call of `bucket?`)
  is a stable sort of the keys it was given, read from the certificate of `Bucketed`.
* `sortPlan_spec`: the facts of the pass plan (`bits`, `passes`): at least one pass, the passes cover the
  bit length of `bound`, `bits ≤ 64`, and on the word path every shift is below the word size.
* `getNat!_passDigits`: the digit law. Word `k` of the digit keys of pass `t` is
  `x / 2 ^ (bits * t) % 2 ^ bits` for the entry `x` at `k`, on the word path and on the `Nat` path.
* `radixLoop_spec`: the invariant of the radix loop, the order after `t` passes sorts the keys modulo
  `2 ^ (bits * t)` (the step is `StableSortOf.comp`, the composition of the tables is `LookupMap.get_comp`).
* `radixSortAt?_spec`: the kernel returns a stable sort permutation of the entries below `bound`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open NumLean.Tensor.Lemmas


/-! ### The law of one `bucket?` pass -/

/-- The `Bucketed` returned by `bucket?` has the input buffer as its `keys`. -/
theorem bucket?_keys {nBuckets : Nat} {keys : Buffer UInt64} {bucketed : Bucketed nBuckets keys.size}
    (h : bucket? nBuckets keys = some bucketed) : bucketed.keys = keys := by
  unfold bucket? at h
  split at h
  · simp only [Bucketed.mkLinear?] at h
    split at h
    · cases h; rfl
    · cases h
  · cases h

/-- One pass of the radix loop is a stable sort of the keys it was given: `sorted position ↦ source
position`, the keys read by `getNat!`. -/
theorem stableSortOf_bucketPass {n : Nat} (keys : Buffer UInt64) (hk : keys.size = n)
    (nBuckets : Nat) {step : LookupMap n n} (h : bucketPass keys hk nBuckets = some step) :
    StableSortOf (fun i => keys.getNat! i) step.get := by
  unfold bucketPass at h
  split at h
  next bucketed hb =>
    have hstep : step = hk ▸ bucketed.sourceMap := (Option.some.inj h).symm
    have hget : ∀ p : Fin n, (step.get p).1 = bucketed.permutation.getNat! p := by
      subst hstep
      subst hk
      intro p
      exact (IndexArray.Lemmas.getNat!_eq_getElem bucketed.permutation
        bucketed.valid.permutation_size p).symm
    have hkeys := bucket?_keys hb
    have hv := bucketed.valid
    subst hk
    refine ⟨fun p q hpq => ?_, fun p q hpq => ?_, fun p q hpq he => ?_⟩
    · apply Fin.ext
      have := congrArg Fin.val hpq
      have h1 := hv.inverse_permutation p
      have h2 := hv.inverse_permutation q
      rw [hget, hget] at this
      unfold Bucketed.sourceAt at h1 h2
      rw [this] at h1
      omega
    · have := hv.sorted p q hpq
      show keys.getNat! (step.get p).1 ≤ keys.getNat! (step.get q).1
      rw [hget, hget]
      simpa [Bucketed.keyAt, Bucketed.sourceAt, hkeys] using this
    · have he' : keys.getNat! (step.get p).1 = keys.getNat! (step.get q).1 := he
      rw [hget, hget] at he'
      have := hv.stable p q hpq (by simpa [Bucketed.keyAt, Bucketed.sourceAt, hkeys] using he')
      show (step.get p).1 < (step.get q).1
      rw [hget, hget]
      exact this
  next => cases h

/-! ### Reads of the radix loop -/

/-- The `getNat!` read of a digit tensor gathered through `perm`: entry `i` is the digit of the source
position `perm.get i`. -/
theorem getNat!_gather_data {n : Nat} (digits : Tensor UInt64 (Fin n)) (perm : LookupMap n n)
    (i : Fin n) :
    (Tensor.gather digits perm).data.getNat! i = digits.data.getNat! (perm.get i) := by
  rw [Tensor.Lemmas.getNat!_data_eq, Tensor.Lemmas.getElem_gather, ← Tensor.Lemmas.getNat!_data_eq]

/-! ### The pass plan -/

/-- The ceiling division `(a + d - 1) / d` times `d` is at least `a` and at most `a + d - 1`. -/
private theorem ceilDiv_mul_bounds (a d : Nat) (hd : 0 < d) :
    a ≤ (a + d - 1) / d * d ∧ (a + d - 1) / d * d ≤ a + d - 1 := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  rw [Nat.mul_comm] at h1
  constructor <;> omega

/-- The entries below `bound` are below `2 ^ boundBits bound`. -/
theorem le_two_pow_boundBits (bound : Nat) : bound ≤ 2 ^ boundBits bound := by
  unfold boundBits
  split
  · simp; omega
  · have := @Nat.lt_log2_self (bound - 1); omega

/-- The bit length of the entries below `bound ≤ 2 ^ m` is at most `m`. -/
theorem boundBits_le {bound m : Nat} (h : bound ≤ 2 ^ m) : boundBits bound ≤ m := by
  unfold boundBits
  split
  · exact Nat.zero_le _
  · have := (Nat.log2_lt (n := bound - 1) (k := m) (by omega)).2 (by omega); omega

/-- The plan of several passes, `P = ⌈L / b₀⌉` passes of `B = ⌈L / P⌉` bits for `L ≥ 1` and `b₀ ≥ 8`:
`P ≥ 1`, the passes cover the `L` bits, `B ≤ b₀`, `B ≤ L`, and for `L ≤ 64` the shift of the last pass
is below `L` (since `P ≤ 8`, so `P * (P - 1) ≤ b₀ * (P - 1) < L`, so `P ≤ B`). -/
private theorem multiPass_facts (L b₀ P B : Nat) (hL : 0 < L) (hb₀ : 8 ≤ b₀)
    (hP : P = (L + b₀ - 1) / b₀) (hB : B = (L + P - 1) / P) :
    1 ≤ P ∧ L ≤ B * P ∧ B ≤ b₀ ∧ B ≤ L ∧ (L ≤ 64 → B * (P - 1) < L) := by
  obtain ⟨hP1, hP2⟩ := ceilDiv_mul_bounds L b₀ (by omega)
  rw [← hP] at hP1 hP2
  have hP0 : 1 ≤ P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h] at hP1; omega
    · exact h
  obtain ⟨hB1, hB2⟩ := ceilDiv_mul_bounds L P hP0
  rw [← hB] at hB1 hB2
  refine ⟨hP0, hB1, ?_, ?_, fun h64 => ?_⟩
  · rw [hB]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP0).2 (by
      rw [Nat.succ_mul, Nat.mul_comm b₀]; omega))
  · rw [hB]
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP0).2 (by
      have : L ≤ L * P := Nat.le_mul_of_pos_right L hP0
      rw [Nat.succ_mul]; omega))
  · have h8 : 8 * P ≤ P * b₀ := by rw [Nat.mul_comm 8]; exact Nat.mul_le_mul_left P hb₀
    have hb : 8 * (P - 1) ≤ b₀ * (P - 1) := Nat.mul_le_mul_right _ hb₀
    have hb' : b₀ * (P - 1) = P * b₀ - b₀ := by rw [Nat.mul_sub_one, Nat.mul_comm]
    have hP8 : P ≤ 8 := by omega
    have hsq : P * (P - 1) ≤ 8 * (P - 1) := Nat.mul_le_mul_right _ hP8
    have hpp : P * (P - 1) = P * P - P := Nat.mul_sub_one P P
    have hPP : P ≤ P * P := Nat.le_mul_of_pos_left P hP0
    have hPB : P ≤ B := by rw [hB]; exact (Nat.le_div_iff_mul_le hP0).2 (by omega)
    have : B * (P - 1) = B * P - B := Nat.mul_sub_one B P
    omega

/-- The facts of `sortPlan n bound = (bits, passes)` for `n < 2 ^ 63` that the digits need: at least one
pass, the passes cover the bit length `L` of the entries, `bits ≤ 64`, `bits ≤ L`, and for `L ≤ 64` the
shift `bits * pass` of every pass is `0` or below `L`. -/
theorem sortPlan_spec (n bound : Nat) (hn : n < 2 ^ 63) :
    1 ≤ (sortPlan n bound).2 ∧
    boundBits bound ≤ (sortPlan n bound).1 * (sortPlan n bound).2 ∧
    (sortPlan n bound).1 ≤ 64 ∧ (sortPlan n bound).1 ≤ boundBits bound ∧
    (boundBits bound ≤ 64 → ∀ pass < (sortPlan n bound).2,
      (sortPlan n bound).1 * pass = 0 ∨ (sortPlan n bound).1 * pass < boundBits bound) := by
  unfold sortPlan
  split
  · next hb =>
    have : boundBits bound ≤ 64 := boundBits_le (Nat.le_trans hb (by
      rw [Nat.max_le]; constructor <;> omega))
    refine ⟨Nat.le_refl 1, by simp, this, Nat.le_refl _, fun _ pass hp => Or.inl ?_⟩
    simp only at hp
    rw [show pass = 0 by omega, Nat.mul_zero]
  · next hb =>
    have hL : 0 < boundBits bound := by
      rcases Nat.eq_zero_or_pos (boundBits bound) with h | h
      · have := le_two_pow_boundBits bound
        rw [h] at this
        omega
      · exact h
    obtain ⟨h1, h2, h3, h4, h5⟩ := multiPass_facts (boundBits bound) (min 16 (max 8 n.log2)) _ _ hL
      (by omega) rfl rfl
    refine ⟨h1, h2, by simp only; omega, h4, fun h64 pass hp => Or.inr ?_⟩
    simp only at hp ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (h5 h64)

/-! ### The digits of a pass -/

variable {ι : Type} [IndexInteger ι] {n : Nat}

open IndexInteger

/-- Word `k` of a `UInt64` store built by `IndexInteger.map` is the image of entry `k`. -/
theorem getNat!_map_uint64 (s : IndexInteger.Store ι) (f : ι → UInt64) (k : USize) (hk : k.toNat < IndexInteger.size s) :
    (IndexInteger.map (κ := UInt64) s f : Buffer UInt64).getNat! k.toNat = (f (IndexInteger.uget s k hk)).toNat := by
  have hk' : k.toNat < (IndexInteger.map (κ := UInt64) s f : Buffer UInt64).size :=
    lt_of_lt_of_eq hk (IndexInteger.size_map (κ := UInt64) s f).symm
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ hk', ← Buffer.Lemmas.uget_eq_get]
  exact congrArg UInt64.toNat (IndexInteger.uget_ofUFn (IndexInteger.size s) (fun k hk => f (IndexInteger.uget s k hk)) k hk)

/-- The digit law of a pass: for an entry `x` below `2 ^ (bits * passes)`, word `k` of the digit keys of
pass `pass < passes` is the digit `x / 2 ^ (bits * pass) % 2 ^ bits`, the mask in the masked passes and
the unmasked top digit (already below `2 ^ bits`) in the last one. `bits ≤ 64` makes the `UInt64` exact;
on the word path (`word`) the entry fits a `USize` and the mask and the shift fit the word size. -/
theorem getNat!_passDigits (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (word : Bool) (bits passes pass : Nat)
    (hpass : pass < passes) (hbits : bits ≤ 64) (k : USize) (hk : k.toNat < IndexInteger.size s)
    (hx : IndexInteger.toNat (IndexInteger.uget s k hk) < 2 ^ (bits * passes))
    (hword : word = true → IndexInteger.toNat (IndexInteger.uget s k hk) < USize.size ∧ bits ≤ System.Platform.numBits ∧
      bits * pass < System.Platform.numBits) :
    (passDigits s hs word bits passes pass).1.getNat! k.toNat =
      IndexInteger.toNat (IndexInteger.uget s k hk) / 2 ^ (bits * pass) % 2 ^ bits := by
  have h64 : 2 ^ bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hbits
  have hlt : pass + 1 = passes → IndexInteger.toNat (IndexInteger.uget s k hk) / 2 ^ (bits * pass) < 2 ^ bits := by
    intro htop
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    subst htop
    rwa [Nat.mul_succ, Nat.add_comm] at hx
  have hmod := Nat.mod_lt (IndexInteger.toNat (IndexInteger.uget s k hk) / 2 ^ (bits * pass)) (Nat.two_pow_pos bits)
  cases word with
  | false =>
    unfold passDigits natDigits
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [getNat!_map_uint64 s _ k hk, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.shiftRight_eq_div_pow]
    split
    · next htop =>
      have := hlt htop
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt this]
    · rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
  | true =>
    obtain ⟨hxu, hbw, hsh⟩ := hword rfl
    have hU := USize.size_eq_two_pow
    have hnb : System.Platform.numBits < USize.size := hU ▸ Nat.lt_two_pow_self
    have hbU : 2 ^ bits ≤ USize.size := hU ▸ Nat.pow_le_pow_right (by omega) hbw
    unfold passDigits wordDigits
    simp only [↓reduceIte]
    rw [getNat!_map_uint64 s _ k hk, USize.toNat_toUInt64, USize.toNat_and, USize.toNat_shiftRight,
      IndexInteger.toNat_toUSize _ hxu, USize.toNat_toUSize_of_lt _ (by omega),
      Nat.mod_eq_of_lt hsh, Nat.shiftRight_eq_div_pow]
    split
    · next htop =>
      have := hlt htop
      rw [USize.toNat_toUSize_of_lt _ (by omega), hU, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (by rw [← hU]; omega), Nat.mod_eq_of_lt this]
    · rw [Nat.one_shiftLeft, USize.toNat_toUSize_of_lt _ (by omega),
        Nat.and_two_pow_sub_one_eq_mod]

/-! ### The radix loop -/

/-- The key modulo `2 ^ (b * (t + 1))` is digit `t` above the key modulo `2 ^ (b * t)`: the key of the
LSD step `StableSortOf.comp` with `M = 2 ^ (b * t)`. -/
private theorem mod_two_pow_mul_succ (x b t : Nat) :
    x % 2 ^ (b * (t + 1)) = x / 2 ^ (b * t) % 2 ^ b * 2 ^ (b * t) + x % 2 ^ (b * t) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

/-- The invariant of `radixLoop`: if `perm` sorts the keys modulo `2 ^ (bits * pass)` and the digit keys
of each pass are the digits of the keys (`hdig`), the remaining `fuel` passes, `pass + fuel = passes`,
sort the keys modulo `2 ^ (bits * passes)`. -/
theorem radixLoop_spec (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (word : Bool) (bound bits passes : Nat)
    (key : Fin n → Nat)
    (hdig : ∀ pass < passes, ∀ k : Fin n,
      (passDigits s hs word bits passes pass).1.getNat! k = key k / 2 ^ (bits * pass) % 2 ^ bits)
    (pass fuel : Nat) (hpf : pass + fuel = passes) (perm : LookupMap n n)
    (hperm : StableSortOf (fun k => key k % 2 ^ (bits * pass)) perm.get) {result : LookupMap n n}
    (h : radixLoop s hs word bound bits passes pass fuel perm = some result) :
    StableSortOf (fun k => key k % 2 ^ (bits * passes)) result.get := by
  induction fuel generalizing pass perm with
  | zero =>
    simp only [radixLoop, Option.some.injEq] at h
    subst h
    simpa [← hpf] using hperm
  | succ fuel ih =>
    unfold radixLoop at h
    dsimp only at h
    split at h
    next step hstep =>
      refine ih (pass + 1) (by omega) _ ?_ h
      have hτ := stableSortOf_bucketPass _ _ _ hstep
      have hcomp := StableSortOf.comp hperm
        (d := fun k => key k / 2 ^ (bits * pass) % 2 ^ bits) (M := 2 ^ (bits * pass))
        (Tensor.Lemmas.StableSortOf.congr hτ fun p => by
          rw [getNat!_gather_data]
          exact hdig pass (by omega) _)
        (fun k => Nat.mod_lt _ (Nat.two_pow_pos _))
      have hget : (perm.comp step).get = perm.get ∘ step.get :=
        funext (LookupMap.get_comp perm step)
      rw [hget]
      exact (Tensor.Lemmas.StableSortOf.congr hcomp) fun k => (mod_two_pow_mul_succ (key k) bits pass).symm
    next => cases h

/-! ### The kernel -/

/-- The passes of `radixSortAt?` for a plan of `passes ≥ 1` passes of `bits` bits that covers the keys
(`hcover`), the digit keys of each pass being the digits of the keys (`hdig`): the first `bucketPass`,
then `radixLoop` from pass `1`. -/
theorem sortPasses_spec (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (word : Bool) (bound bits passes : Nat)
    (key : Fin n → Nat)
    (hdig : ∀ pass < passes, ∀ k : Fin n,
      (passDigits s hs word bits passes pass).1.getNat! k = key k / 2 ^ (bits * pass) % 2 ^ bits)
    (hp1 : 1 ≤ passes) (hcover : ∀ k, key k < 2 ^ (bits * passes)) {perm : LookupMap n n}
    (h : (match bucketPass (passDigits s hs word bits passes 0).1 (passDigits s hs word bits passes 0).2
        (passBuckets bound bits passes 0) with
      | some first => radixLoop s hs word bound bits passes 1 (passes - 1) first
      | none => none) = some perm) :
    StableSortOf key perm.get := by
  split at h
  next first hfirst =>
    have h0 := stableSortOf_bucketPass _ _ _ hfirst
    have hres := radixLoop_spec s hs _ bound bits passes key hdig 1 (passes - 1) (by omega) first
      (Tensor.Lemmas.StableSortOf.congr h0 fun k => by rw [hdig 0 hp1 k]; simp) h
    exact (Tensor.Lemmas.StableSortOf.congr hres) fun k => Nat.mod_eq_of_lt (hcover k)
  next => cases h

/-- The digit keys of a pass of `radixSortAt?` are the digits of the keys: `getNat!_passDigits` at
the plan of `sortPlan`, read at the position `k` of the keys. -/
theorem passDigits_sortPlan (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (bound : Nat) (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), key ⟨k.toNat, hs ▸ hk⟩ = IndexInteger.toNat (IndexInteger.uget s k hk))
    (hb : ∀ k, key k < bound) (hn : n < USize.size ∧ n < 2 ^ 63) (pass : Nat)
    (hpass : pass < (sortPlan n bound).2) (k : Fin n) :
    (passDigits s hs (decide (bound ≤ USize.size)) (sortPlan n bound).1 (sortPlan n bound).2
        pass).1.getNat! k =
      key k / 2 ^ ((sortPlan n bound).1 * pass) % 2 ^ (sortPlan n bound).1 := by
  obtain ⟨hp1, hL, hbits, hbL, hsh⟩ := sortPlan_spec n bound hn.2
  have hku : (k.1.toUSize).toNat = k.1 := USize.toNat_toUSize_of_lt _ (by omega)
  have hk : (k.1.toUSize).toNat < IndexInteger.size s := by rw [hku, hs]; exact k.2
  have hkey' : key k = IndexInteger.toNat (IndexInteger.uget s _ hk) := by
    rw [← hkey _ hk]; congr 1; exact Fin.ext hku.symm
  have hcover : key k < 2 ^ ((sortPlan n bound).1 * (sortPlan n bound).2) :=
    Nat.lt_of_lt_of_le (hb k) (Nat.le_trans (le_two_pow_boundBits bound)
      (Nat.pow_le_pow_right (by omega) hL))
  calc (passDigits s hs (decide (bound ≤ USize.size)) (sortPlan n bound).1 (sortPlan n bound).2
        pass).1.getNat! k
      = (passDigits s hs (decide (bound ≤ USize.size)) (sortPlan n bound).1 (sortPlan n bound).2
          pass).1.getNat! (k.1.toUSize).toNat := by rw [hku]
    _ = key k / 2 ^ ((sortPlan n bound).1 * pass) % 2 ^ (sortPlan n bound).1 := by
      rw [hkey']
      refine getNat!_passDigits s hs _ _ _ pass hpass hbits _ hk (hkey' ▸ hcover) fun hw => ?_
      have hbU : bound ≤ USize.size := of_decide_eq_true hw
      have hLw : boundBits bound ≤ System.Platform.numBits :=
        boundBits_le (USize.size_eq_two_pow ▸ hbU)
      have h32 : 32 ≤ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> omega
      have h64 : System.Platform.numBits ≤ 64 := by
        rcases System.Platform.numBits_eq with e | e <;> omega
      refine ⟨by rw [← hkey']; have := hb k; omega, by omega, ?_⟩
      rcases hsh (by omega) pass hpass with e | e <;> omega

/-- `radixSortAt?` is a stable sort of the entries: for keys `key` that are the entries of `s`
(`hkey`) and below `bound` (`hb`), the permutation it returns sorts them stably. -/
theorem radixSortAt?_spec (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (bound : Nat) (key : Fin n → Nat)
    (hkey : ∀ (k : USize) (hk : k.toNat < IndexInteger.size s), key ⟨k.toNat, hs ▸ hk⟩ = IndexInteger.toNat (IndexInteger.uget s k hk))
    (hb : ∀ k, key k < bound) {perm : LookupMap n n} (h : radixSortAt? s hs bound = some perm) :
    StableSortOf key perm.get := by
  unfold radixSortAt? at h
  split at h
  next hn =>
    obtain ⟨hp1, hL, -, -, -⟩ := sortPlan_spec n bound hn.2
    exact sortPasses_spec s hs _ bound _ _ key (passDigits_sortPlan s hs bound key hkey hb hn) hp1
      (fun k => Nat.lt_of_lt_of_le (hb k) (Nat.le_trans (le_two_pow_boundBits bound)
        (Nat.pow_le_pow_right (by omega) hL))) h
  next => cases h

end Tensor.Internal

end NumLean
