module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30InverseDoublingPause

/-!
# Nine-Step Spatial-Period Quadrupling Bound (Inverse Period-Growth Exponent ≤ 2/9 < 1/4)

This module refines the three-step spatial-period doubling bound of
`Rule30InverseDoublingPause` (`triple_ancestor`, exponent `1/3`) to an unconditional,
all-period **nine-step quadrupling bound** (`period_nine_step`, `nine_step_ancestor`,
exponent `2/9 = 0.2222... < 1/4`) for every nonconstant Rule 30 row whose period does not
divide four. Contributed by bair82 with Gemini and ChatGPT:

1. **Paired-Lane Classification of Short Doubling Gaps (`k3_in_C3`, `k4_in_C4`):**
   - Any `010`-free `2p`-periodic row `z` whose 3-step image `evol z 3` is `p`-periodic while
     `evol z 2` is not (`gap = 3`) lies in a unique 50-state self-conjugate SCC `C3` (out of
     `37² = 1,369` valid `010`-free 6-bit pairs), homomorphic to a 28-state `z`-emitter `Qz3`
     and a 13-state `Y0`-emitter `Qy3`.
   - Any `010`-free `2p`-periodic row `z` whose 4-step image `evol z 4` is `p`-periodic while
     `evol z 3` is not (`gap = 4`) lies in a unique 904-state self-conjugate SCC `C4` (out of
     `114² = 12,996` valid `010`-free 8-bit pairs), homomorphic to a 194-state `z`-emitter `Qz4`
     and a 106-state `Y0`-emitter `Qy4`.

2. **Exhaustive Exclusion of All Six Consecutive Doubling-Gap Pairs with `d₁ + d₂ ≤ 8`
   (`no_gap_3_3`, `no_gap_3_4`, `no_gap_4_3`, `no_gap_4_4`, `no_gap_3_5`, `no_gap_5_3`):**
   - For `(3,3)`, `(3,4)`, `(4,3)`, `(4,4)`, and `(3,5)`, a unified well-founded
     forward/backward/swap elimination certificate (`die_cert_contradiction`) proves that no
     bi-infinite matching orbit exists. Notably, `(3,5)` fails already at the single-lane level:
     no `C3` orbit admits ANY 5-step `010`-free preimage at all.
   - For `(5,3)`, an 11-step word-mask deduction on the 13-state emitter `Qy3` restricts every
     11-bit factor to 54 valid words (`45` 10-bit prefixes), whose `45² = 2,025`-state paired
     graph has zero self-conjugate period-gaining SCCs.

3. **Universal Nine-Step Quadrupling & Exponent `≤ 2/9 < 1/4`
   (`period_nine_step`, `nine_step_ancestor`):**
   - Combining with `Rule30InverseDoublingPause.marker_preserves_period` and
     `marker_free_gain_has_period_eight` proves that outside period `4`, every two consecutive
     doubling gaps satisfy `d₁ + d₂ ≥ 9`, hence `Period (evol z 9) p → Period z (4 * p)`
     (`period_nine_step`) and `Period (evol x (9 * k)) p → Period x (4 ^ k * p)`
     (`nine_step_ancestor`).
   - Combined with the vacuum-gap period-lock theorem (`Rule30VacuumGapPeriodLocks`), this
     strengthens the universal logarithmic vacuum-deficit coefficient from `6` to `9`
     (`2m - Z_m ≥ 9 log₂(p_m / p₀) - O(1)`), unconditionally excluding sparse-pulse schedules
     of curvature slope `a < 9` (including the slope-8 schedule `h_j = 8(3·2^j + j + 1)`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30NineStepQuadruple

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30InverseSpatialPeriod (Period Nonconstant period_predecessor nonconstant_before)
open Ruliology.CellularAutomata.Rule30InverseDoublingPause
  (IsolatedBlack marker_preserves_period isolated_black_of_period_gain marker_free_gain_has_period_eight)

/-! ## Section 1: Packed Window Soundness & Rule 30 Bitwise Evolution -/

/-- Pack `L` consecutive cells `x i, x (i+1), ..., x (i+L-1)` LSB-first into an `L`-bit `Nat`. -/
def packBits (x : Int → Bool) (i : Int) : Nat → Nat
  | 0 => 0
  | L + 1 => packBits x i L + (if x (i + (L : Int)) then 2 ^ L else 0)

private theorem packBits_lt (x : Int → Bool) (i : Int) (L : Nat) :
    packBits x i L < 2 ^ L := by
  induction L with
  | zero => unfold packBits; decide
  | succ L ih =>
    unfold packBits
    rw [Nat.pow_succ]
    cases x (i + (L : Int)) <;> simp <;> omega

private theorem testBit_packBits_ge (x : Int → Bool) (i : Int) (L j : Nat) (hj : L ≤ j) :
    (packBits x i L).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (packBits_lt x i L) (Nat.pow_le_pow_right (by decide) hj)

private theorem testBit_packBits (x : Int → Bool) (i : Int) (L j : Nat) (hj : j < L) :
    (packBits x i L).testBit j = x (i + (j : Int)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    unfold packBits
    have hlt := packBits_lt x i L
    by_cases hjL : j = L
    · subst j
      cases hx : x (i + (L : Int))
      · simp [testBit_packBits_ge x i L L (Nat.le_refl L)]
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hlt]
        rfl
    · have hjlt : j < L := by omega
      cases hx : x (i + (L : Int))
      · simp [ih hjlt]
      · simp only [↓reduceIte]
        have hpow_L : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by
          rw [← Nat.pow_add, show L - j + j = L by omega]
        have hdiv : (packBits x i L + 2 ^ L) / 2 ^ j =
            packBits x i L / 2 ^ j + 2 ^ (L - j) := by
          rw [hpow_L, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (L - j) % 2 = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show L - j ≠ 0 by omega)
          rw [hq, Nat.pow_succ]; omega
        have hmod : (packBits x i L / 2 ^ j + 2 ^ (L - j)) % 2 =
            (packBits x i L / 2 ^ j) % 2 := by omega
        have htb : (packBits x i L + 2 ^ L).testBit j = (packBits x i L).testBit j := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
        rw [htb, ih hjlt]

private theorem packBits_succ_eq_or (x : Int → Bool) (i : Int) (L : Nat) :
    packBits x i (L + 1) = packBits x i L ||| ((x (i + (L : Int))).toNat <<< L) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j < L
  · rw [testBit_packBits x i (L + 1) j (by omega), testBit_packBits x i L j hj]
    have hge : ¬ (L ≤ j) := by omega
    simp [hge]
  · by_cases heq : j = L
    · subst j
      rw [testBit_packBits x i (L + 1) L (by omega), testBit_packBits_ge x i L L (Nat.le_refl _)]
      simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and, Bool.false_or]
      cases x (i + (L : Int)) <;> decide
    · rw [testBit_packBits_ge x i (L + 1) j (by omega), testBit_packBits_ge x i L j (by omega)]
      simp only [Bool.false_or]
      have hpos : j - L ≥ 1 := by omega
      cases x (i + (L : Int))
      · simp
      · have hlt : (1 : Nat) < 2 ^ (j - L) := by
          calc (1 : Nat) < 2 ^ 1 := by decide
          _ ≤ 2 ^ (j - L) := Nat.pow_le_pow_right (by decide) hpos
        simp [Nat.testBit_lt_two_pow hlt]

private theorem packBits_shift (x : Int → Bool) (i : Int) (L : Nat) :
    packBits x (i + 1) L = packBits x i (L + 1) >>> 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight]
  by_cases hj : j < L
  · rw [testBit_packBits x (i + 1) L j hj, testBit_packBits x i (L + 1) (1 + j) (by omega)]
    rw [show i + 1 + (j : Int) = i + ((1 + j : Nat) : Int) by omega]
  · rw [testBit_packBits_ge x (i + 1) L j (by omega), testBit_packBits_ge x i (L + 1) (1 + j) (by omega)]

private theorem packBits_mod_two (x : Int → Bool) (i : Int) (L : Nat) (hL : 0 < L) :
    ((packBits x i L) &&& 1 == 1) = x i := by
  have h0 := testBit_packBits x i L 0 hL
  rw [Nat.testBit_zero] at h0
  simp only [Int.ofNat_zero, Int.add_zero] at h0
  rw [Nat.and_one_is_mod, ← h0]
  have hlt : packBits x i L % 2 < 2 := Nat.mod_lt _ (by decide)
  have h01 : packBits x i L % 2 = 0 ∨ packBits x i L % 2 = 1 := by omega
  rcases h01 with h | h <;> rw [h] <;> decide

/-- Bitwise 1-step Rule 30 evolution on LSB-packed bits. -/
def evolBits (w : Nat) : Nat :=
  w ^^^ ((w >>> 1) ||| (w >>> 2))

private theorem packBits_evol_one (x : Int → Bool) (i : Int) (L : Nat) :
    (evolBits (packBits x i (L + 2))) &&& (2 ^ L - 1) = packBits (evol x 1) (i + 1) L := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  by_cases hj : j < L
  · rw [decide_eq_true hj, Bool.true_and, testBit_packBits (evol x 1) (i + 1) L j hj]
    unfold evolBits
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [testBit_packBits x i (L + 2) j (by omega),
        testBit_packBits x i (L + 2) (1 + j) (by omega),
        testBit_packBits x i (L + 2) (2 + j) (by omega)]
    change xor (x (i + (j : Int))) (x (i + ((1 + j : Nat) : Int)) || x (i + ((2 + j : Nat) : Int))) =
           rule (x (i + 1 + (j : Int) - 1)) (x (i + 1 + (j : Int))) (x (i + 1 + (j : Int) + 1))
    rw [show i + 1 + (j : Int) - 1 = i + (j : Int) by omega,
        show i + 1 + (j : Int) = i + ((1 + j : Nat) : Int) by omega,
        show i + ((1 + j : Nat) : Int) + 1 = i + ((2 + j : Nat) : Int) by omega]
    rfl
  · rw [decide_eq_false hj, Bool.false_and, testBit_packBits_ge (evol x 1) (i + 1) L j (by omega)]

private theorem evol_add (x : Int → Bool) (s t : Nat) : evol (evol x s) t = evol x (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    change rule (evol (evol x s) t (p - 1)) (evol (evol x s) t p) (evol (evol x s) t (p + 1)) =
           rule (evol x (s + t) (p - 1)) (evol x (s + t) p) (evol x (s + t) (p + 1))
    rw [ih]

/-- `k`-step bitwise Rule 30 evolution on an `(L + 2*k)`-bit packed window, returning `L` bits. -/
def evolBitsK : Nat → Nat → Nat → Nat
  | 0, w, L => w &&& (2 ^ L - 1)
  | k + 1, w, L => evolBitsK k (evolBits w &&& (2 ^ (L + 2 * k) - 1)) L

private theorem packBits_evol_k (x : Int → Bool) (i : Int) (k L : Nat) :
    evolBitsK k (packBits x i (L + 2 * k)) L = packBits (evol x k) (i + (k : Int)) L := by
  induction k generalizing x i with
  | zero =>
    unfold evolBitsK
    simp only [Nat.mul_zero, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (packBits_lt x i L)]
    rfl
  | succ k ih =>
    unfold evolBitsK
    have h1 := packBits_evol_one x i (L + 2 * k)
    rw [show L + 2 * (k + 1) = (L + 2 * k) + 2 by omega]
    rw [h1, ih (evol x 1) (i + 1)]
    rw [evol_add, show 1 + k = k + 1 by omega, show i + 1 + (k : Int) = i + ((k + 1 : Nat) : Int) by omega]

/-- Check whether an `L`-bit packed word has no interior `010` pattern. -/
def no010Word (w : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | L + 3 =>
    let ok := !(((w >>> L) &&& 7) == 2)
    ok && no010Word w (L + 2)

private theorem no010Word_of_quiet (x : Int → Bool) (hq : ∀ j, ¬ IsolatedBlack x j) (i : Int) (L : Nat) :
    no010Word (packBits x i L) L = true := by
  have haux : ∀ m ≤ L, no010Word (packBits x i L) m = true := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m =>
          unfold no010Word
          rw [Bool.and_eq_true]
          refine ⟨?_, ih (by omega)⟩
          have hnot := hq (i + ((m + 1 : Nat) : Int))
          have hb0 := testBit_packBits x i L m (by omega)
          have hb1 := testBit_packBits x i L (m + 1) (by omega)
          have hb2 := testBit_packBits x i L (m + 2) (by omega)
          have htri : ((packBits x i L >>> m) &&& 7) =
              (x (i + (m : Int))).toNat + 2 * (x (i + ((m + 1 : Nat) : Int))).toNat +
              4 * (x (i + ((m + 2 : Nat) : Int))).toNat := by
            apply Nat.eq_of_testBit_eq
            intro t
            rw [Nat.and_two_pow_sub_one_eq_mod (n := 3), Nat.testBit_mod_two_pow]
            by_cases ht : t < 3
            · rw [decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight]
              have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
              rcases ht012 with rfl | rfl | rfl
              · rw [Nat.add_zero, hb0]
                cases x (i + (m : Int)) <;> cases x (i + ((m + 1 : Nat) : Int)) <;> cases x (i + ((m + 2 : Nat) : Int)) <;> decide
              · rw [hb1]
                cases x (i + (m : Int)) <;> cases x (i + ((m + 1 : Nat) : Int)) <;> cases x (i + ((m + 2 : Nat) : Int)) <;> decide
              · rw [hb2]
                cases x (i + (m : Int)) <;> cases x (i + ((m + 1 : Nat) : Int)) <;> cases x (i + ((m + 2 : Nat) : Int)) <;> decide
            · rw [decide_eq_false ht, Bool.false_and]
              symm; apply Nat.testBit_lt_two_pow
              have hlt8 : (x (i + (m : Int))).toNat + 2 * (x (i + ((m + 1 : Nat) : Int))).toNat +
                  4 * (x (i + ((m + 2 : Nat) : Int))).toNat < 2 ^ 3 := by
                cases x (i + (m : Int)) <;> cases x (i + ((m + 1 : Nat) : Int)) <;> cases x (i + ((m + 2 : Nat) : Int)) <;> decide
              exact Nat.lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (by decide) (by omega))
          rw [htri]
          unfold IsolatedBlack at hnot
          rw [show i + ((m + 1 : Nat) : Int) - 1 = i + (m : Int) by omega,
              show i + ((m + 1 : Nat) : Int) + 1 = i + ((m + 2 : Nat) : Int) by omega] at hnot
          cases ha : x (i + (m : Int)) <;> cases hb : x (i + ((m + 1 : Nat) : Int)) <;> cases hc : x (i + ((m + 2 : Nat) : Int))
          · decide
          · decide
          · exact (hnot ⟨ha, hb, hc⟩).elim
          · decide
          · decide
          · decide
          · decide
          · decide
  exact haux L (Nat.le_refl L)

/-! ## Section 2: Generic Paired-Lane SCC Rank Engine & Well-Founded `die` Elimination Engine -/

/-- Generic paired-lane rank theorem: if `rank` is non-increasing along a `2p`-periodic paired walk
`u` with `u (j + p) = swap (u j)` and every same-rank self-conjugate `diff` edge forces `rank = target`,
then `rank (u j) = target` everywhere whenever at least one `diff` edge occurs. -/
private theorem paired_rank_const_target {α : Type} (u : Int → α) (swap : α → α)
    (rank : α → Nat) (target p : Nat) (hp : 0 < p)
    (hshift : ∀ j, u (j + (p : Int)) = swap (u j))
    (hfull : ∀ j, u (j + ((2 * p : Nat) : Int)) = u j)
    (hmono : ∀ j, rank (u (j + 1)) ≤ rank (u j))
    (hdiff : ∃ j₀, rank (u (j₀ + 1)) = rank (u j₀) → rank (swap (u j₀)) = rank (u j₀) → rank (u j₀) = target) :
    ∀ j : Int, rank (u j) = target := by
  have hdesc : ∀ (j : Int) (n : Nat), rank (u (j + (n : Int))) ≤ rank (u j) := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc]
      exact Nat.le_trans (hmono (j + (n : Int))) ih
  have hstep : ∀ j : Int, rank (u (j + 1)) = rank (u j) := by
    intro j
    have hb := hdesc (j + 1) (2 * p - 1)
    rw [show j + 1 + ((2 * p - 1 : Nat) : Int) = j + ((2 * p : Nat) : Int) by omega, hfull] at hb
    exact Nat.le_antisymm (hmono j) hb
  have heast : ∀ (j : Int) (n : Nat), rank (u (j + (n : Int))) = rank (u j) := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih => rw [Int.natCast_succ, ← Int.add_assoc, hstep, ih]
  have hsw : ∀ j : Int, rank (swap (u j)) = rank (u j) := by
    intro j; rw [← hshift j]; exact heast j p
  obtain ⟨j₀, hj₀⟩ := hdiff
  have hat : rank (u j₀) = target := hj₀ (hstep j₀) (hsw j₀)
  intro j
  by_cases hle : j₀ ≤ j
  · have h := heast j₀ (j - j₀).toNat
    rw [show j₀ + ((j - j₀).toNat : Int) = j by omega, hat] at h
    exact h
  · have h := heast j (j₀ - j).toNat
    rw [show j + ((j₀ - j).toNat : Int) = j₀ by omega, hat] at h
    exact h.symm

/-- Read a packed byte (8 bits) at index `idx` from `table`. -/
def getByte (table idx : Nat) : Nat := (table >>> (8 * idx)) &&& 255

/-- Read a packed 10-bit slot at index `idx` from `table`. -/
def get10 (table idx : Nat) : Nat := (table >>> (10 * idx)) &&& 1023

/-- Membership in a 4-slot packed 8-bit neighbor word (sentinel 255). -/
def mem4_8 (table u v : Nat) : Bool :=
  let w := table >>> (32 * u)
  let s0 := w &&& 255
  let s1 := (w >>> 8) &&& 255
  let s2 := (w >>> 16) &&& 255
  let s3 := (w >>> 24) &&& 255
  (s0 == v) || (s1 == v) || (s2 == v) || (s3 == v)

/-- Membership in a 2-slot packed 8-bit neighbor word (sentinel 255). -/
def mem2_8 (table u v : Nat) : Bool :=
  let w := table >>> (16 * u)
  ((w &&& 255) == v) || (((w >>> 8) &&& 255) == v)

/-- Membership in a 4-slot packed 10-bit neighbor word (sentinel 1023). -/
def mem4_10 (table u v : Nat) : Bool :=
  let w := table >>> (40 * u)
  let s0 := w &&& 1023
  let s1 := (w >>> 10) &&& 1023
  let s2 := (w >>> 20) &&& 1023
  let s3 := (w >>> 30) &&& 1023
  (s0 == v) || (s1 == v) || (s2 == v) || (s3 == v)

/-- Read bit `idx` of a bitmask `Nat`. -/
def getMaskBit (mask idx : Nat) : Bool := ((mask >>> idx) &&& 1) == 1

/-- Check that every outgoing edge in `outZ` appears in `inZ`. -/
def checkInZ (Z outZ inZ : Nat) : Nat → Bool
  | 0 => true
  | u + 1 =>
    let w := outZ >>> (32 * u)
    let ok (s : Nat) := s == 255 || (s < Z && mem2_8 inZ s u)
    ok (w &&& 255) && ok ((w >>> 8) &&& 255) && ok ((w >>> 16) &&& 255) && ok ((w >>> 24) &&& 255) &&
    checkInZ Z outZ inZ u

/-- Check that every outgoing edge in `outQ` appears in the 1-slot `inQ`. -/
def checkInQ (Q outQ inQ : Nat) : Nat → Bool
  | 0 => true
  | q + 1 =>
    let w := outQ >>> (40 * q)
    let ok (s : Nat) := s == 1023 || (s < Q && get10 inQ s == q)
    ok (w &&& 1023) && ok ((w >>> 10) &&& 1023) && ok ((w >>> 20) &&& 1023) && ok ((w >>> 30) &&& 1023) &&
    checkInQ Q outQ inQ q

/-- Check `die`+`tag`+`maxDie` elimination certificate for one `(x, q)` pair. -/
def checkDiePair (_Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q : Nat) : Bool :=
  let entry := getByte dieT (x * Q + q)
  let d := entry >>> 2
  let tg := entry &&& 3
  if d > getByte maxDieT x then false
  else if tg == 0 then
    -- Forward death: all incoming (x', q') have die(x', q') < d
    let w := inZ >>> (16 * x)
    let okX (xp : Nat) :=
      if xp == 255 then true
      else
        let qp := get10 (if getMaskBit bitZ xp then inQ1 else inQ0) q
        if qp == 1023 then true
        else (getByte dieT (xp * Q + qp) >>> 2) < d
    okX (w &&& 255) && okX ((w >>> 8) &&& 255)
  else if tg == 1 then
    -- Backward death: all outgoing (x', q') have die(x', q') < d
    let wz := outZ >>> (32 * x)
    let wq := (if getMaskBit bitZ x then outQ1 else outQ0) >>> (40 * q)
    let okQ (xn qn : Nat) := qn == 1023 || (getByte dieT (xn * Q + qn) >>> 2) < d
    let okX (xn : Nat) :=
      xn == 255 ||
      (okQ xn (wq &&& 1023) && okQ xn ((wq >>> 10) &&& 1023) &&
       okQ xn ((wq >>> 20) &&& 1023) && okQ xn ((wq >>> 30) &&& 1023))
    okX (wz &&& 255) && okX ((wz >>> 8) &&& 255) && okX ((wz >>> 16) &&& 255) && okX ((wz >>> 24) &&& 255)
  else if tg == 2 then
    -- Swap death: maxDie(swap x) < d
    getByte maxDieT (getByte swpZ x) < d
  else false

def checkDieRow (Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x : Nat) : Nat → Bool
  | 0 => true
  | q + 1 =>
    checkDiePair Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q &&
    checkDieRow Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q

def checkDieAll (Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT : Nat) : Nat → Bool
  | 0 => true
  | x + 1 =>
    checkDieRow Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x Q &&
    checkDieAll Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x

private theorem checkInZ_sound {Z outZ inZ u v : Nat} (h : checkInZ Z outZ inZ Z = true)
    (hu : u < Z) (hv : v < 255) (he : mem4_8 outZ u v = true) : mem2_8 inZ v u = true := by
  have hstep : ∀ n, checkInZ Z outZ inZ n = true → ∀ a < n,
      let w := outZ >>> (32 * a)
      let ok (s : Nat) := s == 255 || (s < Z && mem2_8 inZ s a)
      ok (w &&& 255) = true ∧ ok ((w >>> 8) &&& 255) = true ∧
      ok ((w >>> 16) &&& 255) = true ∧ ok ((w >>> 24) &&& 255) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro hc a ha
      unfold checkInZ at hc
      simp only [Bool.and_eq_true] at hc
      by_cases han : a < n
      · exact ih hc.2 a han
      · have haeq : a = n := by omega
        subst haeq
        exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2⟩
  obtain ⟨h0, h1, h2, h3⟩ := hstep Z h u hu
  unfold mem4_8 at he
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with ((rfl | rfl) | rfl) | rfl
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0; rcases h0 with h255 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with h255 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with h255 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with h255 | ⟨_, hm⟩; omega; exact hm

private theorem checkInQ_sound {Q outQ inQ q q' : Nat} (h : checkInQ Q outQ inQ Q = true)
    (hq : q < Q) (hq' : q' < 1023) (he : mem4_10 outQ q q' = true) : get10 inQ q' = q := by
  have hstep : ∀ n, checkInQ Q outQ inQ n = true → ∀ a < n,
      let w := outQ >>> (40 * a)
      let ok (s : Nat) := s == 1023 || (s < Q && get10 inQ s == a)
      ok (w &&& 1023) = true ∧ ok ((w >>> 10) &&& 1023) = true ∧
      ok ((w >>> 20) &&& 1023) = true ∧ ok ((w >>> 30) &&& 1023) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro hc a ha
      unfold checkInQ at hc
      simp only [Bool.and_eq_true] at hc
      by_cases han : a < n
      · exact ih hc.2 a han
      · have haeq : a = n := by omega
        subst haeq
        exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2⟩
  obtain ⟨h0, h1, h2, h3⟩ := hstep Q h q hq
  unfold mem4_10 at he
  simp only [Bool.or_eq_true, beq_iff_eq] at he
  rcases he with ((rfl | rfl) | rfl) | rfl
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0; rcases h0 with h1023 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1; rcases h1 with h1023 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with h1023 | ⟨_, hm⟩; omega; exact hm
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with h1023 | ⟨_, hm⟩; omega; exact hm

private theorem checkDieAll_sound {Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT : Nat}
    (h : checkDieAll Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT Z = true) :
    ∀ x < Z, ∀ q < Q, checkDiePair Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q = true := by
  have hrow : ∀ x m, checkDieRow Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x m = true →
      ∀ q < m, checkDiePair Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q = true := by
    intro x m
    induction m with
    | zero => intro _ q hq; omega
    | succ m ih =>
      intro hr q hq
      unfold checkDieRow at hr
      simp only [Bool.and_eq_true] at hr
      by_cases hqm : q < m
      · exact ih hr.2 q hqm
      · have hqeq : q = m := by omega
        subst hqeq; exact hr.1
  have hall : ∀ n, checkDieAll Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT n = true →
      ∀ x < n, ∀ q < Q, checkDiePair Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT x q = true := by
    intro n
    induction n with
    | zero => intro _ x hx; omega
    | succ n ih =>
      intro ha x hx q hq
      unfold checkDieAll at ha
      simp only [Bool.and_eq_true] at ha
      by_cases hxn : x < n
      · exact ih ha.2 x hxn q hq
      · have hxeq : x = n := by omega
        subst x; exact hrow n Q ha.1 q hq
  exact hall Z h

/-- **Unified Well-Founded Elimination Theorem (`die_cert_contradiction`):**
If a `die`+`tag`+`maxDie` certificate passes on `(Z, Q)`, then no periodic self-conjugate walk `x`
of `Z` can share its emitted bit-stream with any bi-infinite walk `q` of `Q`. -/
theorem die_cert_contradiction {Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT : Nat}
    (hZ255 : Z < 255) (hQ1023 : Q < 1023)
    (hinZ : checkInZ Z outZ inZ Z = true)
    (hinQ0 : checkInQ Q outQ0 inQ0 Q = true)
    (hinQ1 : checkInQ Q outQ1 inQ1 Q = true)
    (hdie : checkDieAll Z Q outZ inZ bitZ swpZ outQ0 outQ1 inQ0 inQ1 dieT maxDieT Z = true)
    (x q : Int → Nat) (p : Nat)
    (hxLt : ∀ i, x i < Z) (hqLt : ∀ i, q i < Q)
    (hEdgeZ : ∀ i, mem4_8 outZ (x i) (x (i + 1)) = true)
    (hEdgeQ : ∀ i, mem4_10 (if getMaskBit bitZ (x i) then outQ1 else outQ0) (q i) (q (i + 1)) = true)
    (hSwap : ∀ i, x (i + (p : Int)) = getByte swpZ (x i)) : False := by
  have hall := checkDieAll_sound hdie
  -- Strong induction on d = getByte dieT (x i * Q + q i) >>> 2
  have hno : ∀ d : Nat, ∀ i : Int, (getByte dieT (x i * Q + q i) >>> 2) < d → False := by
    intro d
    induction d with
    | zero => intro i h; omega
    | succ d ih =>
      intro i hlt
      have hpair := hall (x i) (hxLt i) (q i) (hqLt i)
      unfold checkDiePair at hpair
      dsimp only at hpair
      have hle_md : (getByte dieT (x i * Q + q i) >>> 2) ≤ getByte maxDieT (x i) := by
        split at hpair
        · cases hpair
        · omega
      split at hpair
      · cases hpair
      · split at hpair
        · -- Tag 0 (F): predecessor (x (i-1), q (i-1)) has strictly smaller die!
          have hz_prev : mem4_8 outZ (x (i - 1)) (x i) = true := by
            have h := hEdgeZ (i - 1); rwa [show i - 1 + 1 = i by omega] at h
          have hin_z := checkInZ_sound hinZ (hxLt (i - 1)) (by have := hxLt i; omega) hz_prev
          have hq_prev : mem4_10 (if getMaskBit bitZ (x (i - 1)) then outQ1 else outQ0) (q (i - 1)) (q i) = true := by
            have h := hEdgeQ (i - 1); rwa [show i - 1 + 1 = i by omega] at h
          have hin_q : get10 (if getMaskBit bitZ (x (i - 1)) then inQ1 else inQ0) (q i) = q (i - 1) := by
            cases hb : getMaskBit bitZ (x (i - 1)) <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hq_prev ⊢
            · exact checkInQ_sound hinQ0 (hqLt (i - 1)) (by have := hqLt i; omega) hq_prev
            · exact checkInQ_sound hinQ1 (hqLt (i - 1)) (by have := hqLt i; omega) hq_prev
          simp only [Bool.and_eq_true] at hpair
          unfold mem2_8 at hin_z
          simp only [Bool.or_eq_true, beq_iff_eq] at hin_z
          have hlt_prev : (getByte dieT (x (i - 1) * Q + q (i - 1)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2) := by
            rcases hin_z with hslot | hslot
            · have hp := hpair.1
              rw [hslot] at hp
              have hne : x (i - 1) ≠ 255 := by have := hxLt (i - 1); omega
              simp only [beq_iff_eq, hne, ↓reduceIte, hin_q] at hp
              have hqne : q (i - 1) ≠ 1023 := by have := hqLt (i - 1); omega
              simp only [hqne, ↓reduceIte, decide_eq_true_eq] at hp
              exact hp
            · have hp := hpair.2
              rw [hslot] at hp
              have hne : x (i - 1) ≠ 255 := by have := hxLt (i - 1); omega
              simp only [beq_iff_eq, hne, ↓reduceIte, hin_q] at hp
              have hqne : q (i - 1) ≠ 1023 := by have := hqLt (i - 1); omega
              simp only [hqne, ↓reduceIte, decide_eq_true_eq] at hp
              exact hp
          exact ih (i - 1) (by omega)
        · split at hpair
          · -- Tag 1 (B): successor (x (i+1), q (i+1)) has strictly smaller die!
            have hz_next := hEdgeZ i
            have hq_next := hEdgeQ i
            simp only [Bool.and_eq_true] at hpair
            have hlt_next : (getByte dieT (x (i + 1) * Q + q (i + 1)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2) := by
              have hcheckX : ∀ xn,
                  (xn == 255 ||
                    (((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) &&& 1023) == 1023 ||
                      decide ((getByte dieT (xn * Q + (((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) &&& 1023)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2))) &&
                     (((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 10) &&& 1023) == 1023 ||
                      decide ((getByte dieT (xn * Q + ((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 10) &&& 1023)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2))) &&
                     (((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 20) &&& 1023) == 1023 ||
                      decide ((getByte dieT (xn * Q + ((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 20) &&& 1023)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2))) &&
                     (((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 30) &&& 1023) == 1023 ||
                      decide ((getByte dieT (xn * Q + ((((if getMaskBit bitZ (x i) then outQ1 else outQ0) >>> (40 * q i)) >>> 30) &&& 1023)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2))))) = true →
                  xn = x (i + 1) →
                  (getByte dieT (x (i + 1) * Q + q (i + 1)) >>> 2) < (getByte dieT (x i * Q + q i) >>> 2) := by
                intro xn hok hxeq
                subst hxeq
                have hne : x (i + 1) ≠ 255 := by have := hxLt (i + 1); omega
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hne, false_or, decide_eq_true_eq] at hok
                unfold mem4_10 at hq_next
                simp only [Bool.or_eq_true, beq_iff_eq] at hq_next
                have hqne : q (i + 1) ≠ 1023 := by have := hqLt (i + 1); omega
                rcases hq_next with ((h0 | h1) | h2) | h3
                · rw [h0] at hok; rcases hok.1.1.1 with hc | hlt'; exact (hqne hc).elim; exact hlt'
                · rw [h1] at hok; rcases hok.1.1.2 with hc | hlt'; exact (hqne hc).elim; exact hlt'
                · rw [h2] at hok; rcases hok.1.2 with hc | hlt'; exact (hqne hc).elim; exact hlt'
                · rw [h3] at hok; rcases hok.2 with hc | hlt'; exact (hqne hc).elim; exact hlt'
              unfold mem4_8 at hz_next
              simp only [Bool.or_eq_true, beq_iff_eq] at hz_next
              rcases hz_next with ((h0 | h1) | h2) | h3
              · exact hcheckX _ hpair.1.1.1 h0
              · exact hcheckX _ hpair.1.1.2 h1
              · exact hcheckX _ hpair.1.2 h2
              · exact hcheckX _ hpair.2 h3
            exact ih (i + 1) (by omega)
          · split at hpair
            · -- Tag 2 (S): swap partner x (i + p) has maxDie < d!
              simp only [decide_eq_true_eq] at hpair
              have hsw_pair := hall (x (i + (p : Int))) (hxLt (i + (p : Int))) (q (i + (p : Int))) (hqLt (i + (p : Int)))
              unfold checkDiePair at hsw_pair
              dsimp only at hsw_pair
              have hsw_le : (getByte dieT (x (i + (p : Int)) * Q + q (i + (p : Int))) >>> 2) ≤
                  getByte maxDieT (x (i + (p : Int))) := by
                split at hsw_pair
                · cases hsw_pair
                · omega
              have hsw_lt : (getByte dieT (x (i + (p : Int)) * Q + q (i + (p : Int))) >>> 2) <
                  (getByte dieT (x i * Q + q i) >>> 2) := by
                have hmd : getByte maxDieT (x (i + (p : Int))) < (getByte dieT (x i * Q + q i) >>> 2) := by
                  rw [hSwap i]; exact hpair
                omega
              exact ih (i + (p : Int)) (by omega)
            · cases hpair
  exact hno ((getByte dieT (x 0 * Q + q 0) >>> 2) + 1) 0 (by omega)

/-! ## Section 3: Kernel-Checked Tables for `k = 3`, `k = 4`, Quotients, and All 6 Gap Certificates -/

private def ws3Table : Nat := 0x3f3e3d3c3b393837363331302f2e2d2c27262321201f1e1d1c1b19180f0e0d0c0706030100
private def idx3Table : Nat := 0x2423222120ff1f1e1d1cffff1bff1a1918171615ffffffff1413ffff12ff11100f0e0d0c0bff0a09ffffffffffffffff08070605ffffffff0403ffff02ff0100
private def rank3Table : Nat := 0x690009001100110011000011000611000900091100660611001139060011110011001106540069000900110011003c12000600001200090000120666001200063911000012001200570609006900150015000600003c001206003f0015090009126600391515001515002d005a1509000900690015000600113c001100000600420000091109006600151515000015002d00091511001500690003003c00001800033f000300033f0003033900660303003f03005d001b032d0011001500690003001818003f00000300110000033911000300661803000045000300181b110015000300690003000018003f03001200450300113903000318660003450003002d1b180011000600030069000606000300003f000300004b0303003f000303600000030030003303110006003c0003006900000600033f000300034b0003033f003f03030060030030003f0331003c00110018000600691b0006000006001b00001f063f000900064811000011001f002d060012003c00180006001b690006000006004b00001b06090042000621150000150048001b0611003c001800180006000069000606004b00241b0009063f00481e0600151500480027061b00060011003f00030006060069000003000900000363060003003f0603000033000300064e0600120003003f00030000060069030009000903000663030003063f000333000300364e06110006003f0003003f000006000369000300030900030363003f0303003303003f004e0331001200060003003f000606000300006900030000090303006300030333000003004200330309003f00030012000300004b0009030069001e0300091203000311090003210003003021090009004200110003001b4b00090000030069000003110900030009120300001f000300091f090015000300450003000024000903001e006903000918030003180900034e0003001e1e09110009003f0003004b00001b00030900030003690003031800180303004e03002a001e031e001200090003004b001e1b00030000090003000069030300180003034e0000030027001e036606091103391103030606096306030309110903036906030303360603030c3603030906510666120903113903033f0906066303031209180303066903030306360303360c03032a510611006600390003003f00003f0003630003000318000303690036030300360300390051032a001200660003003f0009420003000063000300001803030069000303360000030039002a0311003900660003003f00004800033f00030003180003033600690303003f030051002d033139061515036618030306061f3f0603031109180303360603030369060303214503031f062a063915150318660303482106063f03030912090303063603030306690303451e030336270600110015000300600011150003000033000300004e03030036000303690000030033002703110015003f00030060000015000333000300034e00030336003f03030069030033002d03271100150003004500030000150033030021004e03000c360300032145000369000300272a2100120015004500030011150033000003001e000003360c000300451f030000690003001f2711002d005d0003003000004800033f000300032a00030339005103030033030069002403240012002d00030030001e48000300004200030000270303003900030333000003006900240311005a001b002d003f00002700364e0030001e1e00092a51002d1e36002d270024006921210657150903181b33032d1b06064e033321091e031e0651032a03062727032a1e0324216906540609152d1b18033006061b4e063003091e091e0351062a03302a06032721272403210669
private def homZ3Table : Nat := 0x3000b000100000c000002000000000d0000000200030000000102000300020000000000000004000e00000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000f00000000000000000f000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000170000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000150000180000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000000012000000000000000000000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000b0000000000000000000001000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000001a0000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000130000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def homY3Table : Nat := 0x300000001000007000002000000000100000002000300000001020003000200000000000000040005000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000060000000000000000060000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000900000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000c00000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000009000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000c00000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def ws4Table : Nat := 0xfffefdfcfbf9f8f7f6f3f1f0efeeedece7e6e3e1e0dfdedddcdbd9d8cfcecdccc7c6c3c1c0bfbebdbcbbb9b8b7b6b3b1b09f9e9d9c9b99988f8e8d8c87868381807f7e7d7c7b797877767371706f6e6d6c67666361603f3e3d3c3b393837363331301f1e1d1c1b19180f0e0d0c0706030100
private def idx4Table : Nat := 0x71706f6e6dff6c6b6a69ffff68ff676665646362ffffffff6160ffff5fff5e5d5c5b5a5958ff5756ffffffffffffffff55545352ffffffff5150ffff4fff4e4d4c4b4a4948ff47464544ffff43ff4241ffffffffffffffffffffffffffffffff403f3e3d3cff3b3affffffffffffffff39383736ffffffff3534ffff33ff3231302f2e2d2cff2b2a2928ffff27ff262524232221ffffffff201fffff1eff1d1cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b1a191817ff16151413ffff12ff1110ffffffffffffffffffffffffffffffff0f0e0d0c0bff0a09ffffffffffffffff08070605ffffffff0403ffff02ff0100
private def rank4Table : Nat := 0x78000006000c0000261d040006002800001d0028000008001d2804000400001d00042800060004000a061d000028061d000600260000001d0024000628000008007604000a241d0000281d1d000600280000080006040008001d2806000028041d00060028000000100028000e240c000466007806000c000c26000000040006002a1d001d002a08001d0000000400041d00040000060004000a0000001d280000001d00060026041e0024000600002a06000804760a0004001d280000001d0006002a08001d040608001d00000006280000001e0006002a0c100028000e000c240a6804000678000c000c0e0000001d002a000604002c001d2000080000002c001d04001d00002c000a0004000000060400000006002600061d04000600240000060800060a0676000c0024060000001d002a0006500006201d2000080000002c0e00000004002a0006100c000e002c000c086a060a06000078000c00000e041e00280006000004001d0000200008042c001e000004001e06002c000a00041d0600000420060026000600000004000600240600000600060a00761d24000006201e00280006000050001d2000200008062c00000e2004002800060000000c000e002c080c000a06000c0c007800020e0000002600100002020002001d02002c0000001d005202002e00001d0022000200000002020000002e0002001d2602001d00020000022e0002240c0200760002020000002e00100002020002500802002c0000001d1d00000002001000022e02000e001d006c0a0c0c240c00000c007800001d260200020010000028000200002800021d02000200005200021d002200020022020a00001d2e020020000200000026000200200800002e0002020024027600001d2e0200020010000022000202002800021d02000002022e000200100000002e001d000e020200020c000c0c000200781d00000002000200102a00200002280002000000020002520002000022000200220000000a1d000000020020000202260002002000000802002e020224000200761d0000000200020010220050020228000200000002020000002e00020010022e001d000e000202240c0200260e000e001d78000000040010003004000c00301d001200000004000404000400001d000400040000001d040000001d0006005404040030000600000a1d001d0424060004001d760000001d001d005006000c04301a00120000001d3000000004001d00401d1e006e000c000e300e26042600000e001d000078040400100030000004003000001d001204040004000004000452001d000400042e1d000004061d0006005400000004003000060a00001d00240400062e1d0000761d1d001d0050000006003004001a0012301d0000300404001d00400000001d006e000c300e0004261d000004002600000478020002001d000030000200000400021d020002000028000204000400020028020400001d0402000400020000005a000200041d0000240002020028022400001d76020002001d000030000202003000021a0200000202300002001d00000040001d0004020200021d0400001e00020000040278001e000200000200040000020004021e002c0000020052040004002a0002040200000202040002000400000002000400020200000200042a000204020000020276001e000200000200043000020030021a0000043002001e0002000000020004001e042600300400041d002600020400000078001d000202000200040200040000001d002c02005200000400280002000000020200000004000200045a0200040002000002240002280402002400020200000076001d000202000230040200300000001a0400000002001d000240020004001d0026041d0430060000280002000010021e00780002000002001d000002001e0252001e000002001e060032001e0002140200000202060002000600000002000600020200000200061e00021402000002021e00760002000002001d1e0002001e025400001d20020070000200000002001000341d10001e0600062a00100002100000001d00780002020002001e02001d00000052001d02001d000032001d0002000000020200000006000200061d02000600020000021d00021d0602000c0002020000001d007600020200021d1e02001d000000541d00000002007000020e020010003400101e40061d2800000600100000301d020002007800001d000200001d00025202000200001d00023200060002001d02140000540602000600020000001d000200065400001e000202001d02140000501d0200020076000008000202001d00025402000002021e000200700000000e003400100202000240002a06000200103000000002000200781d001d00021d00020000000200021d00020000060002001d00000014540000000200060002021e0002000600005602001d02021d0002001450000000020002007608001d02021d000200000002020000001d00020070020e003400100002021d4002001d040002002a04000000020002001d780004000204000200000002000232000200000400020054000000041d000000020004000202280002000400001d0200220202500002002a1d000000020002001d760032020222000200000002020000005c0002001d0222001d0004000202341d021d000004002800000430020002001d000078000200000400021d020002000032000204000400020056020400001d0402000400020000002a000200041d0000220002020050022800001d0c020002001d000076000202002200021d02000002025c0002001d00000022001d0004020200021d001d2c000200200c000000020002001d040078000220000200000002000204000200003200020004000000580400000002002e000202040002005c00001d02002002022c000200500c000000020002001d32007602022000020000000202000000040002001d0220000c0040000202321d022800001d00020000300204001d00020000020078000002001d02040004000002000432001d000400025402000002021e0002002e00000002005c00020200000200280400025002000002021e001d00020000020076040002001d021d00005c0402001d0002000000020040000c341d000432002a1d001d00023000000004001e0002020002007802001d00000004000402000400001d0004000200000002020000001d0002002e0402005c00020000021d0002042a0200040002020000001d001e0002020002047602001d0000001d5c00000002001e00021d020040000c001d341d3204000820000200281d000000020002001d04002000027800020000000200020400020000200002000400000020040000000200200002020400020020000008020060020220000200201d000000020002001d22000802027200020000000202000000040002001d024a001d001200020220080208000020002800001d04020002001d000004000200007800020402000200000400021d00200002000402200000045402002000020000000400020020080000600002020020022000001d54020002001d00002200020200720002080200000202040002001d0000004a001d00120202000208001d08002c00021200000004001d0002020002001d020078000000040004020004000020000400020000000202000000540002001d0402001d0002000002600002041d02000400020200000054001d00020200020408020072000000081d00000002001d00024a020012002000481d081e041d00000800020000120204001e0002000002001d00000200780204000400000200041d0020000400021d0200000202560002001d00000002001d000202000002001d0400021d020000020256001e000200000200080400020072020800001d0402001e000200000002001200201d4800041d28000004001d0000041d020002005200001d000200000400027802000200001d00020400040002001d02040000540402000400020000001d0002000460000008000202001d021d0000541d0200020054000008000202000800027202000002021d0002004a0000001d0054000402020002420400002c0002000004021e00520002000002000400000200040278001e000002001e040004001e0002040200000202040002000400000002000400020200000200041e00020402000002021e0054000200000200041e0002000802720000042002004a00020000000200040058041e001e0400042c001d0002040000001d00520002020002000402000400000078001d02001d000004001d0002000000020200000004000200041d02000400020000020800021d0402001d0002020000001d005400020200021d04020008000000720400000002004a00021d0200040058001d0446041d0400001e0002000004022c001e000200000200040000020004021e00780000020034040004002400020402000002020400020004000000020004000202000002000424000204020000020208001e000200000200045e0002002c021e0000042802001e0002000000020004001e044800240400041d00520002040000002c001d000202000200040200040000001d007802003400000400240002000000020200000004000200043402000400020000023a0002240402005400020200000008001d00020200025e0402002c0000001d0400000002001d00023a020004001d0048041d0424001d040002005204000000020002001d320004000204000200000002000278000200000400020024000000041d0000000200040002023400020004000008020038020224000200581d000000020002001d24005e020228000200000002020000002c0002001d0238001d0004000202241d021d000004005200000428020002001d000032000200000400021d020002000078000204000400020024020400001d0402000400020000003400020004080000360002020024025800001d08020002001d000024000202002a00021d02000002022c0002001d00000036001d0004020200021d00041d002e00020400000052001d000202000200040200040000001d0034020078000004002200020000000202000000040002000460020004000200000234000222040200080002020000005a001d00020200023c040200300000001d0400000002001400025e020004001d0034041d04220400001e00020000040252001e000200000200040000020004021e0034000002007804000400220002040200000202040002000400000002000400020200000200042200020402000002025a001e000200000200043c00020030021e000004300200140002000000020004001e043400220428000006001d000052040400060032000004003200001d001d04040004000004000478000600040004061d000004061d0006006000000004003e00063400001d0008040006081d0000541d1d0006005e000006000604001d001d300600003004040006005e0000000e0044001d081d00043400062c001d00221d0000000400320006040032001d200020000000040004040004000078000400040000000604000000060060000604040006003e0000061d000604060800040008060000001d005e0006380006041d200020000000301d00000004005e00060e14001d0042001d1d3406040600002c002200001d040400320006000004001d0000200020040400040000040004060078000400041d06000004200600600006000000040006003e0600000600060400081d08000006201e005e0006000036001d0400200020063000001d0404005e000600000014001d00401d1e00040600040a002200020400000028001d000202000200040200040000001d002402002200000400780002000000020200000004000200040602000400020000022200027404020006000202000000220006000202000206040200220000001d0400000002001d000222020004000a0022040a04620400000a0002000004022a001e000200000200040000020004021e002400000200220400040078000204020000020204000200040000000200040002020000020004740002040200000202220006000200000200040600020022021e0000044c02001e0002000000020004000a0422006204000a040002002204000000020002001d5400040002040002000000020002240002000004000200780000000406000000020004000202060002000400001d020022020274000200060a0000000200020006540006020222000200000002020000004c0002001d0222000a0004000202620a020a000004002200000428020002001d000056000200000400021d020002000024000204000400020078020400000604020004000200000006000200041d0000220002020074020600000a220200020006000056000202002200021d02000002024c0002001d00000022000a0004020200020a0600001d000200002e0204001400020000020054000002001d02040004000002000406001d00040002780200000202060002000600000002000600020200000200060400027402000002020a001d00020000020054040002001d021d00004c0402001d000200000002004a001d620a0004061d000006000a00001d040200020014000004000200002000020402000200000400021d000600020004027800000406020006000200000004000200061d0000220002020006027400001d0a020002001d000006000202002000021d0200000202040002001d00000022001d004a020200021d001d060002000a1d00000002000200140400580002200002000000020002040002000006000200040000007804000000020006000202040002000600001d020022020206000200741d000000020002001d06005802022000020000000202000000040002001d0222001d004a000202061d020028040002001d0400000002000200541d000400020400020000000200021d00020000040002000600000004780000000200040002021e0002000400000602000602020a0002001d74000000020002005406001d020206000200000002020000001d000200540206006200040002020a440228000004001d0000041d020002005400001d000200000400025402000200001d00020400040002000602040000780402000400020000001d0002000406000006000202000a021d000074060200020054000006000202000600024c02000002021d000200540000000600620004020200024206000020002e000006040200020006000004000200005400020402000200000400020600200002000402060000047802002000020000000400020020060000060002020020020a000006740200020006000022000202004c000206020000020204000200060000005a0006002002020002061d000006000200001d020400060002000002001e00000200560204000400000200041d000600040002060200000202780002001e00000002001d000202000002001d0400020a020000020274000600020000020006040002004c020600001d04020006000200000002001d00060a4800041d001d06002e00021d0000000400060002020002001d020054000000040004020004000006000400020000000202000000780002001d0402001d0002000002060002041d0200040002020000007400060002020002040602004c000000061d00000002000600025a02001d000600480a061d04060000260020000006040200020006000004000200002000020402000200000400020600600002000402060000042002007800020000000400020036060000060002020026022e000006200200020006000028000202002000020602000002020400020006000000200006004a02020002060006260002002006000000020002000604002e000220000200000002000204000200006000020004000000060400000002007800020204000200360000060200060202260002002e0600000002000200062a000602022000020000000202000000040002000602200006004a000202260602260000060002000054020400060002000002002e000002001d020400040000020004600006000400020602000002021e0002007800000002003600020200000200260400022e02000002021e000600020000020006040002001d020600003c04020006000200000002004a00063c1d000426002606001d0002540000000400060002020002002e02001d0000000400040200040000060004000200000002020000001d0002007804020036000200000206000204260200040002020000001d00060002020002040602001d000000063c00000002000600021d02004a0006001d3c06260400041d00260002040000005a001d000202000200040200040000001d00340200600000040006000200000002020000000400020004780200040002000002060002280402002600020200000006001d00020200022e040200060000001d0400000002001d000206020004000a0026041d043a001e040002002604000000020002001e280004000204000200000002000234000200000400020006000000041e000000020004000202780002000400000602000602022c000200261e000000020002001e06002e02020600020000000202000000360002001e0206000a0004000202361e021d00000400260000045a020002001d00002a000200000400021d020002000034000204000400020006020400001d040200040002000000780002000406000006000202002c022600001d06020002001d000006000202000600021d0200000202380002001d00000006000a0004020200021d002406001d0002300000000400060002020002005c02001d0000000400040200040000060004000200000002020000001d0002003604020078000200000206000204240200040002020000001d000600020200020406020016000000066200000002000600021d0200360006001d36062404240000060002000030020400060002000002005c000002001d0204000400000200043e0006000400020602000002021d0002003600000002007800020200000200240400023202000002021d000600020000020006040002001602060000620402000600020000000200360006361d0004240006240002002006000000020002000604005c000220000200000002000204000200003e0002000400000006040000000200360002020400020078000006020006020224000200320600000002000200063200060202160002000000020200000004000200060220000600360002022406020600002400200000060402000200060000040002000020000204020002000004000206003e000200040206000004200200360002000000040002007806000006000202002402320000062002000200060000320002020016000206020000020204000200060000002000060036020200020628000006000800000a1d020002005400001d000200000800026002000200000800023400060002001d021d000006060200060002000000060002000678000008000202001d021d0000321d02000200320000080002020008000262020000020210000200460000001d0036001d0202000236002a06000200080a00000002000200561d001d00020800020000000200020800020000060002001d0000001d06000000020006000202060002000600007802000802021d0002001d32000000020002003208001d020208000200000002020000001000020046021e0036001d0002021d3602000608002e00021d00000024001d0002020002001d02006000000008003a02003400001d0022000200000002020000000600020006060200060002000002780002220602000600020200000032001d00020200020608020062000000081000000002001d00024402001d001d00361d08060808000006002e00001d24020002001e000022000200006000020802000200003600021d00060002002202220000060602000600020000000600020006080000780002020022022200001d32020002001e00002200020200620002080200000202160002001e00000040001d002002020002080008060002002e1d000000020002001d22002000026000020000000200023800020000060002002200000022060000000200060002020600020006000008020078020222000200221d000000020002001d22000802026200020000000202000000160002001d0242001d002000020208080276040a062402020424020428061d020202020228040202041d02041d042402022204080406740402020602020202021d0402022604280202042402020202220202780402022402020202021d220608020202020224040202221d02061d0424040202061d020218020204240a06240c0a04640476060a0c02022404022a041e060202020202042a02021d04021e0424040202042204060404740202040202020202041d0202042604020224040202020206020204780202040202020202221d08060202020202042402021d22021e0624044e02021e0602020c02022404060a0c24066404000a760002002406000000020002001d50002c000220000200000002000224000200000800020074000000060a0000000200260002022c0002002400001d020022020278000200240a00000002000200084e0024020222000200000002020000004e0002001d0218000a0024000202640a020a000076002400000628020002001d000050000200002000021d020002000024000206000800020074020600000a2002002600020000002c000200241d0000220002020078022400000a22020002000800004e000202002200021d02000002024e0002001d00000018000a0024020200020a24040c1d760202042e020424140c020202020250040202041d02041d04540202080408041d060402027402020202020a0402022e04260202043202020202060202240402027802020202020a061d0802020202024e040202061d021d1d044e040202180c0202060202043e1d1d640a0c04241d000024007600001d240200020014000028000200002000021d02000200005800021d000800020006027400001d0a02002e000200000026000200321d0000220002020024027800001d0a020002001d000024000202002000021d0200000202240002001800000022001d003e020200021d001d24000200761d00000002000200142a0050000220000200000002000258000200000800020006000000741d00000002002e000202260002003200001d020022020224000200781d000000020002001d24004e0202200002000000020200000024000200180222001d003e000202241d020028060002001d7600000002000200501d000c00021d00020000000200021d00020000060002000a0000001d740000000200060002021e0002000600003202001d02020a0002001d78000000020002004e08001d02021d000200000002020000001d0002004c021e0064000c0002020a3e0228000006001d0000761d020002005000001d000200001d00025402000200001d00025400060002000a021d0000740602000600020000001d000200063200001d000202000a021d0000781d020002004e000008000202001d00024e02000002021d0002004c0000001d0064000c020200023e1d000020002e00001d76020002001d00000c000200005400021d02000200000800021d002000020022020a00000674020020000200000006000200201d0000320002020022020a00001d78020002001d000022000202004e00021d0200000202240002001d0000004c001d0020020200021d1d00001e000200001d0276001e0002000002001e0000020056021e0008000002005a1d001e002200020a0200000202740002001e00000002001d000202000002001d2200020a020000020278001e00020000020008060002004e021e00001d2402001e000200000002001d001e0a3e00241d001d1d002e00021d00000076001d0002020002001d0200540000001d000802005a00001d002200020000000202000000740002001d0602001d0002000002320002221d02000600020200000078001d0002020002060802004e0000001d1d00000002001d00024c02001d001d003e0a1d1d2406000028000200001d021e00760002000002001d000002001e0254001e000002001e06005e000600021d0200000202060002000600000002000600020200000200060800021d02000002021e00780002000002001d1e0002001e025400001d20020064000200000002001d0048121000080600062a001000021d0000001d00760002020002001e02001d00000054001d02001d00005e00060002000000020200000006000200061d02000600020000021d000208060200080002020000001d007800020200021d1e02001d000000541d00000002006400021d02001d00480010124606082800000600100000501d020002007600001d000200001d00025402000200001d00025e000600020006021d0000540602000600020000001d000200063200001e0002020008021d00004e1d0200020078000006000202001d00025402000002021e000200640000001d0048001d0202000242002a06000200105000000002000200761d001d00021d00020000000200021d0002000006000200060000001d540000000200060002021e0002000600003202001d0202080002001d4e000000020002007806001d02021d000200000002020000001d00020064021e0048001d00020208440200085000020022060000000200020008760032000222000200000002000224000200003800020054000000060600000002002a000202060002003200000802002202024e00020024080000000200020006780006020222000200000002020000005c0002000802220008003800020246080208000050002200000630020002000800007600020000220002080200020000240002060036000200560206000006220200280002000000060002003208000022000202004e0224000008220200020006000078000202002200020802000002025c0002000800000022000800360202000208001d06000200500c000000020002001d32007600020800020000000200025e000200000600020006000000581d0000000200060002022e0002000600001d0200080202240002004e1d000000020002001d060078020208000200000002020000003a0002001d02080012004a000202181d020604201d50020204300204301d1d020202020276040202040802041d045e02023c0406041d060402025402020202020604020206042e0202040602020202060202240402024e020202020208061d1d0202020202780402020608021d1d045c0402021d1d0202060202044a120c42081d041804061d2008020230040230041e1e0202020202047602020804021e045e040202043c041d04040602020402020202020406020204060402020604020202020802020424020204020202020206081e1e0202020202047802020806021e1d5c043602021e1e02020802024a040c1208401d1804000820000200281a000000020002001d22002000027200020000000200022800020000200002002200000020060000000200200002020600020016000008020062020222000200201d000000020002001d22000802027800020000000202000000220002001d024c001d001200020220080208000020002800001a30020002001d000022000200007200020802000200002a00021d00200002002202200000064c02002000020000000600020016080000620002020022022000001d4e020002001d00002200020200780002080200000202220002001d0000004c001d00120202000208001d08002c00021200000030001d0002020002001d02007200000008002c0200300000200022000200000002020000004c0002001d060200160002000002620002221d0200060002020000004e001d00020200020608020078000000081d00000002001d00024c0200120020003c1d081e081d00000800020000120230001e0002000002001d00000200720208002c00000200301d0020002200021d02000002024c0002001d000000020016000202000002001d2200021d02000002024e001e000200000200080600020078020800001d2202001e000200000002001200201d3c00081d28000006001d0000301a020002005400001d000200000800027202000200001d00023000060002001d021d00004c0602000600020000001d0002000662000008000202001d021d00004e1d0200020054000008000202000800027802000002021d0002004c0000001d0048001d020200023c0600002c000200001d021a00540002000002001d00000200080272001e000002001e060030001e00021d0200000202060002000600000002000600020200000200061e00021d02000002021e00540002000002001d1e00020008027800001d2002004c000200000002001d0048081e001e0600062c001d00021d0000001a00540002020002001d02000800000072001d02001d000030001d0002000000020200000006000200061d02000600020000020800021d0602001d0002020000001d005400020200021d1d020008000000781d00000002004c00021d02001d0048001d083c061d00280e001d00023000000004001d0002020002005c02001d00000004000402000400001d0004000200000002020000001d0002003c04020062000200000210000204240200040002020000001d001d0002020002045c02001d0000001d7800000002001d00021d02003c001d001d460e3c042800000e00020000300204001d0002000002005c000002001d02040004000002000430001d000400024c02000002021d0002003c00000002006200020200000200240400024e02000002021d001d0002000002005c040002001d021d0000780402001d000200000002003c001d461d00043c04000020000200000402300020000200000200040000020004022000280000020030040004004c0002040200000202040002000400000002000400020200000200044e00020402000002022400200002000002000436000200220220000004780200200002000000020004002004360044041d000004002e00000430020002001e00005c000200000400021d02000200002c00020400040002004c020400001d040200040002000000380002000410000016000202004e022400001d24020002001e00005c000202002200021d0200000202780002001e00000022001d0004020200021d001e040002002e04000000020002001d5c000400020400020000000200022c00020000040002004c000000041d000000020004000202360002000400001002001602024e000200241d000000020002001d5c003a02022200020000000202000000780002001d0222001d0004000202401d0206000028000200001d021e00700002000002001d000002001e024a001e000002001406005e001e00021d0200000202060002000600000002000600020200000200061e00021802000002021e00640002000002001d1e0002001e024c00001d20020078000200000002001d003a1d10001e0600062a001000021d0000001d00700002020002001e02001d0000004a001d02001400005e001d0002000000020200000006000200061d02000600020000021d00021d0602000c0002020000001d006400020200021d1e02001d0000004c1d00000002007800020e02001d003a00101e3a061d2800000600100000401d020002007000001d000200001d00024a02000200001d00025e00060002001d021d0000540602000600020000001d000200064600001e000202001d021800004c1d0200020064000008000202001d00024c02000002021e000200780000000e003a001d020200023a002a06000200104000000002000200701d001d00021d00020000000200021d00020000060002001d0000001d540000000200060002021e0002000600004602001d02021d000200184c000000020002006408001d02021d000200000002020000001d00020078020e003a001d0002021d3a02000c10002e00021d00000040000e0002020002001d02004a0000001d003a02005e00000e0022000200000002020000005a0002001d0602001d0002000002440002180c0200060002020000004c001d0002020002060802004c0000001d1d00000002000e00027802001d001d003a1d100c2200100c0002002e1e000000020002000e22002000024a0002000000020002380002000014000200220000002206000000020020000202060002002000001e020042020218000200221e000000020002001e22000802024c00020000000202000000220002000e0278001e00200002022210021000000c002e00001d40020002000e000022000200004a00021d02000200003600020e00140002002202220000065a020020000200000006000200201d0000400002020018022200001d4c020002001d000022000202004c00021d0200000202220002000e00000078001d0020020200021000280e000e001d6e00000004001000341d000c00401d00120000000400041d000400001d0004000a0000001d620000001d0006004a040a003600060000361d001d04240a0004001d640000001d001d0048080012044a1d00120000001d3c0000001d001d003a1d1e0078000c000e380e38042800000e001d00006e1d040010003400001d004000001d00125404000400001d000444001d0004000a4a1d000062061d0006004a0000000a003600063600001d002404000a3e1d0000641d1d001d0048000008004a04001d0012481d00003c041d001d003a0000001d0078000c380e000438000e2c001d000e0c0000001d00340010040040000c12002000000058001d04001d000042000a00040000004a0400000006004a00060a040006003600001d1d00200a0624001d003e0c0000001d0048001d38004a120c120020000000481d00000004003a001d1d20000c0078001d1d380e0a0e00002c000e00000c041e00340010000004000c00001200200458001e000004001e1d0040000a00041d4a0000042006004a000600000004000600361d00002000060a00241d3e00000c201e0048001d000036000c12001200201d4800001d2004003a001d00000020000c00781d1e000a0e240c0c086c02020e300204261d100202020202341d0202481d02041d044802023404081d1d220402026202020202020a4802023c1d2602021d3602020202360202240c02026402020202020a3e12100202020202420802023c1d02081d1d460402021d1002023a02020e381d1d780a0c0c0a0c24080c0a0202300e022604101e02020202021d3402021d48021e044804020204341d1d1e042202020a0202020202480a02021d3c040202361d020202021d02020c2402020a02020202023e0a10120202020202084002021d3c021e08461d360202101e02021d0202380e1d1e0a78080a0c000a6a000c00240e0000001d0040001d340032001d20000800000046001d24001d000034000a0062000000060a00000006002600061d360006002400001d0800080a0664000c00240a0000001d004600084600181d1d2000080000003c0e00000040003a001d1022000e0038000c08780a0a0468060a0c020c26040230041e0602401d021d043208021e04021e0424041d02042204060404620a0204021d440202041d02060426041e0224040602023606020804640a0204021d3e0202241d0806024408021d041808021e08021e063c0444021d1e06023a0c100238040e0a0c0a0a780466040a06240c0204261d0430061d4002021d0232040208041d42041d0424021d22043404066204020a061d020242061d04060226043a021d0424020636020808026404020a241d02023e1d1d240608420202080218040208081d3c061d043c041d02061d3a0222021004380a0e0a0c0a0478
private def homZ4Table : Nat := 0x7100000000000000720000000000006f0000000000006800000000000000000000700000000030000000000000002f0000000000000000000000000000700000007130000000000000000000000000006f000000000000300000000000000000000000000000000000000000000000000000000000000000002a0014000000003b000000000000140000000000000000000000009a0000000033000000000000000000000000000000000000000000009a000000003300000000000014000000003b0000000000000000000000000000000000000000000000000000000000000000000000009b00000000000000002200000000000000001300001f00000000000000000000000000000000000000001f000000000000000000000000000000000000000000009b0000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340000000000000000000000000000000000000000003c0000000000000000000000000000000000000000000000000000003c000000000000000000000000000034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007600000000000038000000000000006a00000000000000000000000000000000280000005300000000000000000000000000000000000000000000000000000000000000000000003853000000000000000000000000002500000000000000000000000000001a0000000000000000000000000000000004000000000000000035000000000000000000001a0000000000000000000000000000000000000000000000000000001a00000000000000000000000000000000040000000000000000000000000000001a00000000000000000000000000003d0000000000000000000000000000000000000000000000000000000000000000000000003d0000000000000000000000000000000000000000000000000000003d00000000000000000000000000000000000000000000000000000000000000003d000000000000000000000000000029000000000000000000000000000044000000000000000000000000005f00000000000000290000000026000000000000000000000000006b0007000000000000290000000026003e00000000000000000000000000290000000000003e0000400000000000000000000000000000000011000000000000000000000000000000005a0000000000000000000000000077000000000011000000003900000000000000000000000000000039000000000000110000005239001d00000000000000000000000000110000000000001d00000000004f00000000000000000048000000000000000000000000001b000000000000000000008500000000000000000000000000000000000000310000000000000000000000000000850000000000000000000000003100000000001b00000000000000000000000000000000000000001b000000000031000000000000a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000000000000000003f000000000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000003f00000000000000a8000000ac0000000000000000000000000000000000000000002700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000004100000000000000000000000000006c0000000000000000000000000000002b00000000000000000000003b000000000063000010000000004500000000000000000000000000000010000000000000000060000045000000000000000000002b00000000000000060000003b000000002a00000000000000000000000000000000000000a9000000000000000000120000000000000051000000001300000000000000007400000000000000000a0000000000000000000000000000940000000000000000000000000a0000000000120000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000009003a00001e00000000000000003a00000000000000003a0000000000000000000000000000000000000000000000007800003a0000000000000000000000000000003a00001e0000000000000000000050000000000000000000000000003a0000003e00000000000000000000000000020000000000000000000000000000000000000000000000000000000062000000000000000000000000000000003e00000000000000000000620000000000000002000000000000000000000000000000000000000002000000620000000000005f0049000000000000000000000000003200000000000000000000a5000000000000000000000000000000000000007f0000000000000000000000000000a50000000000000000000000007f00000000003200000000000000000000a50000000000000000003200000000007f000000000000ba002400000000000000000000000000370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000037000000000000000000000000000000000000000037000000000000000000007b000000005600000000000000002100000000000000000000005600000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000560008000000000000210000000000000000000000ad00000000001c00870000000000000000000000000000000000005c0000000000000000000000150000000000000000000000009900000000000000000000000000bf000000000000000000000000009900000000000000000000005c000000b60000000000000000008700000000000087001c0000000000000000006d000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d00000000000000230000000000000000000000000000000000000000230000006d000000000000000000000000000000003600000000003b000000000000000000000000000000000000005e00000000000000000000000000000000000000000000000000000000000000000000000000003600000000003b00000000000000000000000000000000000000003b00000000003600000000000000001300000000000000000000001300000000000080000000000000000000000000000000000000000000000000000000000000000a0000006600000000000000000013000000000000000000000013000000000000000000000000000066000000000013000000000000000000005100000046000000000000000000000000000000000000340000000000000000000000000000ae0000000000003c0000000000000000000300000000009600000000000000460000003c0000000000000000000000000000000000000000000000009600000000000000000000000000003c000000aa00000000000b0000006100000000000000b3000000000000000000000000004e00000000000000002800000000000000000000000000007500000000000000000000000028000b000000610000000000000000000000000000000000000000009500000000000000750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000000000000170000000000000000000000000000000000b40000580000000054000000000000000000000000000000580000000000000000000000540000005800000000000017000000000000004b000000000000000000000000000000000058000000000000580000007900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000006300000000000000000000000000bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006300000000000000000000000000bb00000000000063000000000000003b000000600000002400000000000000000000000000370000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000180000000000000037000000000000000000000000000000000000000037000000180000000000007b004a000000000000000000000000000e000000000000000000002c000000000000000000000000000000000000009c0000000000000000000000000000000000000000000000000000009c00000000000e000000000000000000002c0000000000000000000e00000000009c0000000000007c0000250000000000000000000019000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000380000000000000000000000000000250000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057000000000000000000000000000000008200a200000000000000000000000000000000005700000000300000000000000000000000000000003000000000000057000000b93000000000000000000000008200a200000000000000000000000000000000000074004d00000000000000650000830000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000004c00000000000000000000000000b70000000000000000900000000000000083000000000000000000000083000000651a000000000000000000000088000000000000000000004b0000000000000000000000000000000000000000005d0000000000000000000000000000000000000000000000000000005d00000000000000000000000000004b0000000000000000008800000000000000000000008800005d00000000000000000000000000000000006e000000000000000000000000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420000000000006e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000037000000000000000000000000000000000000000000000000000003000000000000000000003c000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000003c0000000000000000000300000000000000000000000000000000280000000000000000000000000000000000000000280000000000000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000067000000000000000000000028000b000000000000670000000000000000004e000000000047000000000000001a000000000000000000000000000000000000000000000000003500000000000000000000000000000000000000000000000000040000000000000000000000001a00000000003500000000000000000000040000000000000000003500000000001a000000000000a300a700000000003d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7000000000000000000003d00000000000000970000000000000000000000000000000000000000970000003d000000000000ab000000000000002900000000000000000062000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000002900000000000000000000000f000000000000000000000000000500000000000000000000000000000000000000000011000000520000000000000073000000000000000000000000009300000000000000000000000000000000000000000000004f0000000000000000000000000000110000000000000000000000000000000000000000000000000039000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043000000000000005900000000000000000000000000000000000000000000000000430000000000000000000000000000000000000000000059000000000000004300000000000000000000000000000000000000000000000000000000590000000000000000000000590000000000007a00550000000000200000000000000000000000008600000000000000000000000000000000000000000000000000000000000000b5000000200000000000000000005500000000000000000000000000000000000000000000000000002000000000000000000000002000000000000064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000051000000000000003c00000000000000000000000000000000000003000000000000000000000000000000000000000000000000bc000000000000000000000000000000000000000000000000000000bc000000000000000000000003000000000000000000000000003c0000000000003c000000000000250000000000000000000019000000000000000000000000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001900000000000000000000000000380000000000001900000000000000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b000000000000000000000000009d000000000000000000005b000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000002d00000000009d000000000000000000005b0000000000000000009d0000000000000000000000007d00000000400000000000000000000000000000000000006b000000000000000000000000000000000000000000000000260000000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000400000000000004000000000000000000000000000000000000000000000000000000000a600000000000000000000000000000000000000000000390000000000000000000000000000000000000000000000000000003900000000000000000000000000000000000000000000000000000000000000000000730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006100000000000000b30000000000000000000000000000000000000000000028000b0000000000000000000000000000000000000000000000000028000b000000610000000000000000000000000000000000000000000000000000000000750000004e0000000000000000000000000000000000000000002a00140000000000000000000000000000000000000000140000009a0000000000000000000000000000000000000000000000140000009a0000000000000000000000140000000000000000000000000000000000000000000000140000001400000000000000000066000000000084000000000000b800000000000000000000000000009100000000000000000000000000000000000000000000000000000000000000000000000000000000000084000000000000000000000000000000000000000084000000000066001b00004d000000000000000000000059000000000000000000000000000000000000000000000000004300000000000000000000000000000000000000000000000000000000000000000000000000005900000000000000000000000000000000000000000000000000000000000000005900000000000000000000000000000000000000000000890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089000000000000000000000000000000000000000089000000000000000000000000000000000000000000000000006e000000000000000000006f000042000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000030000000000000000000000000006f0000420000000000006e000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000330000000000000000000000000000000000000000000000000000003300000000000000000000003b00000000000000000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000037000000000000000000000000000000000000000000000000000003000000000000000000003c000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000003c0000000000000000000300000000000000000000000000000000280000000000000000000000000000000000000000280000380000000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000067000000000000000000000028000b380000000000000000000000000000254e000000000047000000000000001a0000000000000000000000000000000004000000000000000035000000000000000000001a0000000000000000000000000000040000000000000000000000001a00000000003500000000000000000000040000000000000000000000000000001a000000000000a300a700000000003d0000000000000000000000000000000000000000000000000000000000000000000000003d00000000000000000000000000000000a7000000000000000000003d00000000000000970000000000000000000000000000000000000000000000003d000000000000ab000000000000002900000000000000000062000000004400000000000000000f000000000000000000000000290000000000000000000000000000000000000000070000000000002900000000000000000000000f000044000000000000000000000500000000000000000000000000000000000000000011000000520000000000000073000000005a00000000000000009300000000000000000000110000000000000000000000004f000000000000003900000000000011000000520000000000000000000000005a000000000000000039000000000000004f00000000000000000048000000000000003100000000001b00000000000000000000850000000000000000c000000000000000000000000000000000000000000000000000850000000000000000000000003100000000001b00000000000000000000850000000000000000001b000000000031000000000000a443000000000000005900000000000000000000000000000000000000000000000000430000000000000000000000000000000000000000000059000000000000004300000000000000000000000000000000000000000000000000000000590000000000000000000000590000000000007a0055a8000000002000000000003f000000000000860000000000009800000000000000be00000000000000000000000000000000b5000000200000000000000000005500000000000000000000003f00000000000000000000000000982000000000003f00000000002000a8000000ac640000000000000000004100000000000000000000270000000000000000000000000000000000000000006c0000000000000000000000000000000000000000000000000000006c0000000000000000000000000000270000000000000000004100000000000000000000004100000000000000000000000000002a0000002b00000000000000000000003b000000000063000010000000000000000000000000000000000000000010000000000000000060000000000000000000000000002b00000000000000060000003b000000002a00000000000000001000002a00000000000000000000000000000000001200000000000000510000000013000000000000000074000000000000000000005700000000000000000000000094000000000000000000000000000057000000120000000000000000000000001300000000000000000000000000000000940000007400000000000000000000000000000000000000000009003a00001e00000000000000003a000000000000000000000000160000000000000000000000000000000000000000780000000000001600000000000000000000003a00001e00000000000000000000500000000000000000003a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000370000000000000000000000000000000000000000000000000000000018000000000000000000000000000000002400000000000000000000180000000000000037000000000000000000000000000000000000000037000000000000000000007b00000000560000000000000000210d000000000000000000000000002f00000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000210d000000000000000000000000082f0000000000210d00000000000000000000004c000000001c0000000000000000000000000000000000000000000000000000000000000000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b60000000000000000000000000000000000001c00000000000000000000000000000000002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d00000000000000230000000000000000000000000000000000000000230000006d000000000000000000000000000000000000000000003b000000000000000000000000000000000000005e00000000000000000000000000000000000000000000000000000000000000000000000000003600000000003b00000000000000000000000000000000000000003b00000000003600000000000000001300000000000000000000001300000000000080000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000013000000000000000000000013000000000000000000000000000066000000000013000000000000000000005100000046000000000000000000000000000000000000340000000000000000000000000000ae0000000000003c0000000000000000000300000000000000000000000000460000003c0000000000000000000000000000000000000000000000009600000000000000000000000000003c000000aa00000000000b0000000000000000000000b3000000000000000000000000004e000000000000000028000b0000000000000000000000007500000000000000000000000028000b000000610000000000000000000000000000000000000000009500000000000000750000004e000000000000000000000000001a000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000040000000000000000000000000000010000000000000000001a00000000000000000000001a00000000000000000000005800003d000000000000000000000000bd0000000000000000b40000580000000054000000000000000000000000000000580000000000000000000000540000005800000000000017000000000000004bbd000000000000003d00000000000000005800003d0000005800000079000000004000000000000000003e0000000000000000006b00000000000000000000005f0000000000000000000000002600000000000000000000000000000000000000000000000000000026003e0000000000000000006b000000290000000000003e000040000000000f0040000000000000000000000000000000001d0000000000000000000000a6000000000000000000000077000000000000000000003900000000000000000000000000000000000000000000000000000039001d0000000000000000000000a600110000000000001d000000000000000000930073000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430000000000000000000000000000000000000000000000009e000000000000000000000000000000000000005900000000000000000000000000000000000000000000000000000059000000000000000000000000000000009e000000000000000000000000000000590000000000007a0000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000c000000000000002e00000000000000000000000000000000000000002e0000000c000000000000150000000000000000004100000000000000000000270000000000000000000000000000000000000000006c000000000000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000004100000000000000000000004100006c00000000000000000000002a0000002b00000000000000000000003b000000000063000000000000004500000000000000000000000000000010000000000000000060000045000000000000000000002b00000000000000060000003b000000002a00000000000000000000002a00000000000000a9000000000000000000120000000000000051000000001300000000000000007400000000000000000a0057000000000000000000000000940000000000000000000000000a0000000000120000000000000000000000001300000000000000000000000000000000000000007400000000000000000000000000000000000000000009003a00001e00000000000000003a00000000000000003a0000001600000000000000000000000000000000000000007800003a0000000000000000000000000000003a00001e00000000000000000000500000000000000000003a0000003a00000000000000000053000000000000000000000000760000000000003800000000000000000000000000000000000000000000000028000000530000000000000000000000000000000000000000001900000000000000000000000000385300000000000000000000005300250000b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000000000000000005b000000000000000000000000000000000000000000000000000000000000000000005b0000000000000000000000002d00000000009d000000000000000000005b0000000000000000000000000000002d000000000000000000000000002900000000000000000062000000004400000000000000000f000000005f00000000000000290000000026000000000000000000000000006b0007000000000000290000000026003e00000000000000440000000000290000000005003e0000400000000000000000000000000000000011000000520000000000000073000000005a0000000000000000930000000077000000000011000000003900000000000000000000000000000039000000000000110000005239001d0000000000000000005a000000110000000039001d00000000004f000000000000000000000000001f0000000000009b00000000000000000000000000000000001300001f0000000000000000000000000000000000000000000000000000000024120000000000001f0000000000009b000000370000000000000000000000001800000000000000371f0000000000001f24000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000002c0000000000000000000000000000000000002c00000000000000002c0000000000000000000e000000000000000000002c0000009c00000000000e00000000000000002c0000000000000000000000000000000067000000000000007600000028000038000000000000006a8100000000000000000000000000000028000000530000000000000000000000000000000000000000000000000000000000000000280000385300000000670000000000000000254e000000000000000000000000000000000000000000000000a1000000320000000000000000000092110000000000000000000000000000003200000000007f0000000092000000000000000000000000000000000000000000000000003200000000007f00000000000000a500000000140000000000000000000000000000000000a000000037000000002200000000000000008400008d00000000000000000000000000000000000000008d00000000000000240000000000000000000000000000a0000000000000009122000000000000000000000000000000370000000000000000000000000000000000000000000000000000000083008c00000000000000000000008c0000000000000000000000009f0000000069000000000000000000000000000000000000000000009f00000000690000000000008c000000000000000000000000009000000000000000000000000000000000000000000000000000b2000000af000000c1000000000000b000008a0000008e00000000000000000000b1000000008b000000000000008f0000000000000000000000000000b1000000b28b00000000000000000000000000b000008a0000008b0000af0000000000000000000000000000
private def homY4Table : Nat := 0x3100000000000000320000000000002f000000000000330000000000000000000030000000002100000000000000200000000000000000000000000000300000003121000000000000000000000000002f000000000000210000000000000000000000000000000000000000000000000000000000000000001b000d000000000c0000000000000d000000000000000000000000540000000024000000000000000000000000000000000000000000005400000000240000000000000d000000000c0000000000000000000000000000000000000000000000000000000000000000000000005500000000000000001100000000000000001c00001400000000000000000000000000000000000000001400000000000000000000000000000000000000000000550000000000000000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000017000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000029000000000000004100000000000000000000000000000000170000002b0000000000000000000000000000000000000000000000000000000000000000000000292b000000000000000000000000001400000000000000000000000000000a0000000000000000000000000000000004000000000000000026000000000000000000000a0000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000040000000000000000000000000000000a000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000001800000000000000000000000000002d000000000000000000000000003b0000000000000018000000001500000000000000000000000000420000000000000000180000000015001900000000000000000000000000180000000000001900002b000000000000000000000000000000000a0000000000000000000000000000000027000000000000000000000000004600000000000a000000002a0000000000000000000000000000002a0000000000000a000000222a0012000000000000000000000000000a0000000000001200000000001e00000000000000000031000000000000000000000000000b000000000000000000003d000000000000000000000000000000000000002200000000000000000000000000003d0000000000000000000000002200000000000b00000000000000000000000000000000000000000b0000000000220000000000005b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055000000000000000000001a000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000001a000000000000005500000057000000000000000000000000000000000000000000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000120000000000000000000000000000430000000000000000000000000000001a00000000000000000000000c00000000003f000009000000002e0000000000000000000000000000000900000000000000003c00002e000000000000000000001a00000000000000060000000c0000000019000000000000000000000000000000000000005f0000000000000000000b0000000000000023000000000c0000000000000000070000000000000000030000000000000000000000000000500000000000000000000000000300000000000b0000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000200280000130000000000000000280000000000000000280000000000000000000000000000000000000000000000004700002800000000000000000000000000000028000013000000000000000000001f00000000000000000000000000280000001b0000000000000000000000000002000000000000000000000000000000000000000000000000000000003e000000000000000000000000000000001b000000000000000000003e00000000000000020000000000000000000000000000000000000000020000003e0000000000005c00320000000000000000000000000023000000000000000000005e000000000000000000000000000000000000004400000000000000000000000000005e00000000000000000000000044000000000023000000000000000000005e0000000000000000002300000000004400000000000069000d00000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000028000000000000000000000000000000000000000028000000000000000000004a0000000025000000000000000016000000000000000000000025000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001600000000000000000000002500010000000000001600000000000000000000005800000000001100450000000000000000000000000000000000003800000000000000000000000e0000000000000000000000004e0000000000000000000000000065000000000000000000000000004e00000000000000000000003800000063000000000000000000450000000000004500110000000000000000002d000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000130000000000000000000000000000000000000000130000002d000000000000000000000000000000002700000000000c000000000000000000000000000000000000003a00000000000000000000000000000000000000000000000000000000000000000000000000002700000000000c00000000000000000000000000000000000000000c00000000002700000000000000000c00000000000000000000000c000000000000380000000000000000000000000000000000000000000000000000000000000003000000420000000000000000000c00000000000000000000000c00000000000000000000000000004200000000000c00000000000000000000230000002f000000000000000000000000000000000000250000000000000000000000000000590000000000001700000000000000000003000000000052000000000000002f0000001700000000000000000000000000000000000000000000000052000000000000000000000000000017000000600000000000040000003d000000000000005e000000000000000000000000001d0000000000000000170000000000000000000000000000370000000000000000000000001700040000003d000000000000000000000000000000000000000000510000000000000037000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002900000000000010000000000000000000000000000000000061000029000000002c0000000000000000000000000000002900000000000000000000002c00000029000000000000100000000000000020000000000000000000000000000000000029000000000000290000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c000000000000000000003f000000000000000000000000006100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000610000000000003f000000000000001c0000005d0000000d00000000000000000000000000280000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000028000000000000000000000000000000000000000028000000080000000000004a00330000000000000000000000000007000000000000000000001d000000000000000000000000000000000000004f0000000000000000000000000000000000000000000000000000004f000000000007000000000000000000001d0000000000000000000700000000004f0000000000004b0000140000000000000000000009000000000000000000000000002900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000290000000000000000000000000000140000004d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026000000000000000000000000000000003a005900000000000000000000000000000000002600000000210000000000000000000000000000002100000000000026000000682100000000000000000000003a0059000000000000000000000000000000000000070036000000000000004100003b0000000000000000000000000e000000000000000000000000000000000000000000000000000000000000000000000000000000000053000000000000000000000000006400000000000000000e000000000000003b00000000000000000000003b0000004166000000000000000000000046000000000000000000002000000000000000000000000000000000000000000039000000000000000000000000000000000000000000000000000000390000000000000000000000000000200000000000000000004600000000000000000000004600003900000000000000000000000000000000002e000000000000000000000000002c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000002e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000030000000000000000000017000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000001700000000000000000003000000000000000000000000000000001700000000000000000000000000000000000000001700000000000000000000003900000000000000000000000000000000000000000000000000000000000000000000000000000000430000000000000000000000170004000000000000430000000000000000001d000000000030000000000000000a000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000040000000000000000000000000a00000000002600000000000000000000040000000000000000002600000000000a0000000000005a00540000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540000000000000000000018000000000000000f00000000000000000000000000000000000000000f000000180000000000005600000000000000180000000000000000003e0000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000800000000000000000000000000050000000000000000000000000000000000000000000a000000220000000000000044000000000000000000000000004f00000000000000000000000000000000000000000000001e00000000000000000000000000000a000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000000000000002a0000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000002a0000000000000021000000000000000000000000000000000000000000000000000000002a00000000000000000000002a0000000000004900240000000000150000000000000000000000004e0000000000000000000000000000000000000000000000000000000000000062000000150000000000000000002400000000000000000000000000000000000000000000000000001500000000000000000000001500000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000230000000000000017000000000000000000000000000000000000030000000000000000000000000000000000000000000000006200000000000000000000000000000000000000000000000000000062000000000000000000000003000000000000000000000000001700000000000017000000000000140000000000000000000009000000000000000000000000002900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000290000000000000900000000000000000000004d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000500000000000000000000037000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000001e0000000000500000000000000000000037000000000000000000500000000000000000000000004c000000002b000000000000000000000000000000000000420000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000002b0000000000002b0000000000000000000000000000000000000000000000000000000052000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d000000000000005e00000000000000000000000000000000000000000000170004000000000000000000000000000000000000000000000000001700040000003d0000000000000000000000000000000000000000000000000000000000370000001d0000000000000000000000000000000000000000001b000d00000000000000000000000000000000000000000d0000005400000000000000000000000000000000000000000000000d0000005400000000000000000000000d00000000000000000000000000000000000000000000000d0000000d0000000000000000004200000000003c000000000000650000000000000000000000000000530000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000003c000000000042006700003600000000000000000000002a000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047000000000000000000000000000000000000000047000000000000000000000000000000000000000000000000002e000000000000000000002f00002c000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000021000000000000000000000000002f00002c0000000000002e000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000002400000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000030000000000000000000017000000000000000000000000000000000000000000000000000000000000000000001700000000000000000000000000000000000000000000000000000000001700000000000000000003000000000000000000000000000000001700000000000000000000000000000000000000001700002900000000000000003900000000000000000000000000000000000000000000000000000000000000000000000000000000430000000000000000000000170004290000000000000000000000000000141d000000000030000000000000000a0000000000000000000000000000000004000000000000000026000000000000000000000a0000000000000000000000000000040000000000000000000000000a00000000002600000000000000000000040000000000000000000000000000000a0000000000005a00540000000000180000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000540000000000000000000018000000000000000f000000000000000000000000000000000000000000000000180000000000005600000000000000180000000000000000003e000000002d000000000000000008000000000000000000000000180000000000000000000000000000000000000000000000000000001800000000000000000000000800002d00000000000000000000050000000000000000000000000000000000000000000a000000220000000000000044000000002700000000000000004f000000000000000000000a0000000000000000000000001e000000000000002a0000000000000a000000220000000000000000000000002700000000000000002a000000000000001e00000000000000000031000000000000002200000000000b000000000000000000003d000000000000000068000000000000000000000000000000000000000000000000003d0000000000000000000000002200000000000b000000000000000000003d0000000000000000000b0000000000220000000000005b21000000000000002a0000000000000000000000000000000000000000000000000021000000000000000000000000000000000000000000002a0000000000000021000000000000000000000000000000000000000000000000000000002a00000000000000000000002a00000000000049002455000000001500000000001a0000000000004e0000000000001000000000000000640000000000000000000000000000000062000000150000000000000000002400000000000000000000001a00000000000000000000000000101500000000001a000000000015005500000057400000000000000000001200000000000000000000160000000000000000000000000000000000000000004300000000000000000000000000000000000000000000000000000043000000000000000000000000000016000000000000000000120000000000000000000000120000000000000000000000000000190000001a00000000000000000000000c00000000003f00000900000000000000000000000000000000000000000900000000000000003c000000000000000000000000001a00000000000000060000000c000000001900000000000000000900001900000000000000000000000000000000000b0000000000000023000000000c0000000000000000070000000000000000000026000000000000000000000000500000000000000000000000000000260000000b0000000000000000000000000c0000000000000000000000000000000050000000070000000000000000000000000000000000000000000200280000130000000000000000280000000000000000000000000f0000000000000000000000000000000000000000470000000000000f000000000000000000000028000013000000000000000000001f00000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000280000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000d00000000000000000000080000000000000028000000000000000000000000000000000000000028000000000000000000004a0000000025000000000000000016060000000000000000000000000020000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000001606000000000000000000000000012000000000001606000000000000000000000035000000001100000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000000000001100000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000130000000000000000000000000000000000000000130000002d000000000000000000000000000000000000000000000c000000000000000000000000000000000000003a00000000000000000000000000000000000000000000000000000000000000000000000000002700000000000c00000000000000000000000000000000000000000c00000000002700000000000000000c00000000000000000000000c000000000000380000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000c00000000000000000000000c00000000000000000000000000004200000000000c00000000000000000000230000002f000000000000000000000000000000000000250000000000000000000000000000590000000000001700000000000000000003000000000000000000000000002f00000017000000000000000000000000000000000000000000000000520000000000000000000000000000170000006000000000000400000000000000000000005e000000000000000000000000001d0000000000000000170004000000000000000000000000370000000000000000000000001700040000003d0000000000000000000000000000000000000000005100000000000000370000001d000000000000000000000000000a000000000000000000000100000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000040000000000000000000000000000010000000000000000000a00000000000000000000000a00000000000000000000002900001800000000000000000000000063000000000000000061000029000000002c0000000000000000000000000000002900000000000000000000002c000000290000000000001000000000000000206300000000000000180000000000000000290000180000002900000048000000002b0000000000000000190000000000000000004200000000000000000000003b0000000000000000000000001500000000000000000000000000000000000000000000000000000015001900000000000000000042000000180000000000001900002b0000000008002b0000000000000000000000000000000012000000000000000000000052000000000000000000000046000000000000000000002a0000000000000000000000000000000000000000000000000000002a0012000000000000000000000052000a000000000000120000000000000000004f00440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000051000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000510000000000000000000000000000002a000000000000490000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000005000000000000001f00000000000000000000000000000000000000001f00000005000000000000340000000000000000001200000000000000000000160000000000000000000000000000000000000000004300000000000000000000000000000000000000000000000000000000000000000000000000000000000016000000000000000000120000000000000000000000120000430000000000000000000000190000001a00000000000000000000000c00000000003f000000000000002e0000000000000000000000000000000900000000000000003c00002e000000000000000000001a00000000000000060000000c0000000019000000000000000000000019000000000000005f0000000000000000000b0000000000000023000000000c0000000000000000070000000000000000030026000000000000000000000000500000000000000000000000000300000000000b0000000000000000000000000c0000000000000000000000000000000000000000070000000000000000000000000000000000000000000200280000130000000000000000280000000000000000280000000f00000000000000000000000000000000000000004700002800000000000000000000000000000028000013000000000000000000001f00000000000000000028000000280000000000000000002b0000000000000000000000004500000000000029000000000000000000000000000000000000000000000000170000002b0000000000000000000000000000000000000000000900000000000000000000000000292b00000000000000000000002b001400005e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e000000000000000000000000000000003700000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000001e00000000005000000000000000000000370000000000000000000000000000001e00000000000000000000000000180000000000000000003e000000002d000000000000000008000000003b00000000000000180000000015000000000000000000000000004200000000000000001800000000150019000000000000002d0000000000180000000005001900002b000000000000000000000000000000000a000000220000000000000044000000002700000000000000004f000000004600000000000a000000002a0000000000000000000000000000002a0000000000000a000000222a0012000000000000000000270000000a000000002a001200000000001e00000000000000000000000000140000000000005500000000000000000000000000000000001c000014000000000000000000000000000000000000000000000000000000000d6700000000000014000000000000550000002800000000000000000000000008000000000000002814000000000000140d00000000000000000000000000000000000000000000000000000000000000000000000000070000000000001d0000000000000000000000000000000000001d00000000000000001d00000000000000000007000000000000000000001d0000004f00000000000700000000000000001d0000000000000000000000000000000043000000000000004500000017000029000000000000004139000000000000000000000000000000170000002b0000000000000000000000000000000000000000000000000000000000000000170000292b00000000430000000000000000141d00000000000000000000000000000000000000000000000058000000230000000000000000000036660000000000000000000000000000002300000000004400000000360000000000000000000000000000000000000000000000000023000000000044000000000000005e000000000d00000000000000000000000000000000005700000028000000001100000000000000005d00004d00000000000000000000000000000000000000004d000000000000000d00000000000000000000000000005700000000000000351100000000000000000000000000000028000000000000000000000000000000000000000000000000000000005c004a00000000000000000000004a000000000000000000000000560000000040000000000000000000000000000000000000000000005600000000400000000000004a0000000000000000000000000034000000000000000000000000000000000000000000000000005b0000005f00000069000000000000600000480000004b000000000000000000005a0000000049000000000000004c00000000000000000000000000005a0000005b4900000000000000000000000000600000480000004900005f0000000000000000000000000000

def z3OutTable : Nat := 0xffffff00ffffff19ffffff18ffffff17ffffff16ffffff04ffffff14ffffff13ffffff12ffffff11ffffff10ffffff0fffffff0effffff03ffffff0cffffff0bffffff0affffff09ffffff07ffffff1bffffff06ffff0805ffff1507ffffff0affffff02ffff0d01ffff1a03ffffff0f
private def z3InTable  : Nat := 0xff08ff01ff1aff19ff18ff17ff05ff15ff14ff13ff12ff111000ff0fff02ff0dff0c0b04ff0aff060905ff07ff06ff160e01ff03ff02ff1b
def z3BitMask  : Nat := 0x7b33fce
def z3SwpTable : Nat := 0xc15141312111a19181716040a09081b000f0e0d030201100706050b

def z4OutTable : Nat := 0xffffffb2ffffff01ffffffbeffffffbdffffffbcffffffbbffffff02ffffffa4ffffff08ffffffb7ffffffb6ffffffb5ffffffb4ffffff09ffffb912ffffffb1ffffffb0ffffffafffffff00ffffff06ffffffacffffffabffffffaaffffffa9ffffff07ffffffa7ffffae46ffffff19ffffc01bffffffa3ffffffaaffffff0dffffffa0ffffff9fffffffb0ffffff9dffffff9cffffffa5ffffff9affffa26fffffff98ffffff97ffffff96ffffff10ffffff94ffffff93ffffffb3ffffff91ffffff90ffff998fffffff8effffffc1ffffff8cffffc18bffff8f8affffff89ffffff88ffffff87ffffaca8ffffff17ffffff35ffffff83ffffb287ffffff21ffffb880ffffff2bffff8d85ffffff7bffffff7cffffffbaffffba7affff7d79ffffff78ffffff77ffffff76ffffa09bffffff74ffffad73ffff7e61ffffff71ffffff70ffffff6fffffff6effffff6dffffff6cffffff6bffff6a19ffffff22ffffff8affffff72ffffff66ffff6510ffffff1cffffff79ffffff62ffff8561ffffff57ffffff5fffffa476ffffff27ffffbf5cffffff3fffffff0effffff67ff5d5b58ffffff3affffa656ffff553fffffff54ffffff1effff8d1fffffff0bffff6052ffffff4fffffff4effff514dffffff4cffffff15ff99504affffff49ffffff48ffffff47ffffff46ffffff45ffffff44ffffff67ffff544bffffff23ffffff40ffff7e25ffffff3dffc05348ffffff3cff605e3bff6e413eff735a39ff817538ffffff37ff7f5936ffffff6cffff9634ffff332bffffff42ffff8431ffffff04ffff422fff86682effffff2dffffff2cffff9232ffffff29ffb97140ffffff28ff848213ffffff26ffffff38ffffff24925e4943ffffff41ffff6933ffffff20ffffff58ffffff14ffffff1dffffff53ffff6455ffffff1affffbf3cffffff18ffffa59effffff16ffffffa6ffff867d82724d30ff452a1dffffff11ffffb828ffffff0fffffb395ffffa17fffffff0cffffff5bffffa20affff635affffff52ffffffb5ffffff81ffffff05ffffff75ffffae03ffff6336ffffff31ffffffbcffffff5d
private def z4InTable  : Nat := 0x8e8ca53e5d1affbfffbebd01ffbc7c7bb32a8111ffb8ffb7b608ffb5930fc183ffb2b19fffb0a704ff74ad87ffacaba3ffaaff87ffa857169c18ba5fffa49a0bff0ea176ffa0ff18ff9eff9dff76ff9b904bff99ff989735ff0fff95ff942c24ff92ff91908bff8f7f53ff8dff8c8b69ff8aff8988832f157f623228ff8428143907ff81370e73407a15ff7dff7eff7b7a64ff79ff78775f3905ff75743a6814722aff719a706f3bff6e6d36ff6cff6bff22ff2f5a44ff67ff66ff1c0a03ff637362513cff603c245900ff5d590c3a0aff375920ff61ff57561c55433e1d5109ff4eff4bff50ff4f4e14ff4dff43ff4b4a24493eff48a7474613ff45ff2433303b23412a5c56ff3bff3f3d1aff3cff58ff3a3926ff383703ff85ff353422ff2c3202ff14ff30ff2fff2eff2d8034ff13ff2b2911ff5eff27ff40ff25ff42ff6aff82ff21ff53ff541e13ff65ffa5ff1ba66bff19ff86ff17ff4cff1fff28ffb3ff129666ff10ff5bffa2ff0dff52ff0bffb4ffb9ffa9ffaeff06ff31ff04ffbbffc0ffaf
def z4BitMask  : Nat := 0x10388201dc833303f4c77ffe682ca719f41a383fe8f0cadb6
def z4SwpTable : Nat := 0xbab9b8b7b6b5b4c1c0bfbebdbcbba5a4a3aaa9a2a1a09fb0af9b9a96b3b2b1aeadacab959493a8a7861716a69e9d9c4d4c157d7c7e7b7a797877769961605f5e5d5c738d8f8e8c8b8a8988875b0e7f494847464544676665644a6c6b6a69636285848382818075363938353433424031322e2d2c92912f687271706f6e6d30541d532b2a2928133759583a5a5756555152434b504f4e3f3e3d3c21201f141e1c2726252341221211100f989790243b1b1a191874060504030201000d0c0b0a090807

def q3Out0Table : Nat := 0xfffffffffffffffffc0afffffffffffffffffffffffffffffffffffffc00fffffffffffffffffffffffffffffffffffffc02fffffffc01fffff01c03fffffffc06
def q3Out1Table : Nat := 0xfffffffc0bfffffffffffffffffc09fffffffc08fffffffc04fffffffffffffffffc05fffffffc03fffffffc06fffffffffffffffffffffffffffc0cffffffffff
private def q3In0Table  : Nat := 0x3ffffc0bfffff00400fffff0040300807
private def q3In1Table  : Nat := 0x1033ff02809ffc0401808017fffffff

def q4Out0Table : Nat := 0xfffffffc5bfffffffc01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc5ffffffffffffffff1a00bfffffffffffffffffffffffffffc5afffffffc60fffffffc06fffffffc57fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc09fffffffc50fffffffc4ffffffffc5efffffffffffffffffffffffffffc4bfffffffc69fffffffffffffff13048fffffffffffffffffffffffffffc45fffffffffffffff1343dfffffffc42fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc26fffffffffffffffffffffffffffc16fffff19438fffffffffffffffffc07fffffffc35fffffffffffffffffffffffffffc32fffffffc31fffffffc30fffffffc2ffffffffc2effffffffffffffffffffffffffffffffffffffffffc390dc29fffffffffffffffffffffffffffc43fffff14825fffff0901afffffffffffffff17422fffffffc04fffff0b020fffff13833fffffffffffffffffc1dfffff0d823ffffffffffffffffffffffffffffffffffffffffffffffffffffc3c0e80cfffffffc15fffffffffffffffffffffffffffffffffffffc2bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffc12fffffffc0afffffffc17fffffffffffffffffffffffff16044fffffffffffffffffffffffff16403fffff0fc27fffffffffffffffffc62ffffffffff
def q4Out1Table : Nat := 0xfffffffffffffffffffffffffffc66fffffffc65fffffffc64fffffffc63fffffffc62fffffffc61fffffffc02fffffffffffffffffc00fffffffc67fffffffc5cfffffffc5bfffffffffffffffffffffffffffffffffffffffffffffffc56fffffffc60fffffffc54fffff1642ffffffffc0efffffffffffffffffffffffffffffffffffffffffffffffc10fffffffc4afffffffffffffffffffffffff1a449fffffffffffffffffc47fffffffc46fffffffffffffff15c55fffffffffffffffffffffffff10409fffffffc11fffffffc48fffffffc3efffffffc3dfffffffffffffffffc3bfffffffc45fffffffffffffffffffffffffffc1afffffffffffffffffc53fffffffc34fffffffc4cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffc2dfffffffc43fffffffc13fffff13414fffffffffffffffffc28ffc440a827fffffffffffffffffffffffffffffffffffffc2cfffffffc3cfffffffffffffffffffffffffffc1ffffffffc1efffffffffffffffffffffffffffc1bfffff1a031fffffffc18fffffffc2bfffffffc17fffff1741cfffffffffffffffffc29fffffffc0dfffffffc12fffffffffffffff10024fffffffc0ffffffffc52fffffffc4e0e8360c821fffff0b819fffffffffffffffffffffffffffc08fffff17851fffffffffffffffffc05fffffffc37fffffffffffffffffc3ffffffffc22fffffffffffffffffc39
private def q4In0Table  : Nat := 0x12c5efffff0e7ffffc01ffc5a1804f08fff1a45b01007163fffffffffc26ffc511402011049133ffffc49fffff1180709c43fffff00fff11017ffc170a8390a81d0dbff080330c8310c02fffc2104bff0abff00c3d0982507423ffc21fffff07bffffc25fffff0283a05bffffc0cffffffffffffc171780b14bff0dc59ffc22013ff1a3ff
private def q4In1Table  : Nat := 0x1281b17867198651906318856ffc0805c5d173ff153ff11457114550d80f023ffffc0e0ac34ffc4d12840120470ec280b7ff1081100c3f0f8230f00d003ff0140dffc35ffc0d06fff1500c0b82406428054290a3ffffc11ffc02037ff0801fffc17070380301a063ffffc2b0b0131044e04053053fffffff10809fffff01bffffc61ffc5f

private def ws10Table  : Nat := 0x3ffffbfdff3fbfe7f8fdff6fcff1fc3effbbedfb3e7f9be3f87e0f7fdef77dcf6fd9f63cff3bcdf33c7f1bc3f07c0effbeef7bceefb9ee3b7edbb3ec7b0e7f9ee779ce6f99e638fe3b8de3387e1b83e0780dff7edf77cdef79de377ddb73dc770dbf6edb76cd9f66d8f61d833fcfb3dcf33bce738cdf36ccf31cc31fc7b1dc731bc6718c3f0ec370cc1f06c0f01c02ffbfafdbf2fbbe6f8bdef6bcef1bc2efbbaedbb2e7b9ae3b86e0b7edeb76dcb6ed9b62cfb3acdb32c7b1ac3b06c09fe7e9f67c9ee799e2779da739c6709be6e9b66c99e6698e619823f8fa3d8f23b8e6388de368ce318c21f87a1d8721b8661883e0e8360c81e0680e01801ff7f9fd7f1fb7e5f87ddf67cdf17c1ef7b9ed7b1e7799e3785e077dde775dc76dd9761cf739cd731c7719c3705c06fdbe6f5bc6edb96e1b76d9b36c5b067d9e6759c66d996618f6398d6318761983605803fcfe3f4fc3ecf93e0f73d8f33c4f03bcee3b4ec39ce638ce1380df378dd370db364d833cce334cc31cc630cc13007f1f87d1f07b1e4781dc761cc711c06f1b86d1b06719863184600fc3e0f43c0ec390e0370d8330c43007c1e0741c06c190600f0380d030070180300400
private def idx10Table : Nat := 0x5795d5715b56bff5655855d56fffff557ff55153549515414fffffffffff5394dfffff533ff52d4a5254851d46517ff51143ffffffffffffffffffff509415013fffffffffff4f93dfffff4f3ff4ed3a4e5384dd364d7ff4d1334c931fffff4c3ff4bd2effffffffffffffffffffffffffffffffffffffff4b52c4ad2a4a7ff4a127ffffffffffffffffffff4992549123ffffffffff48921fffff483ff47d1e4751c46d1a467ff4611745915fffff453ff44d124451043d0effffffffff4350cfffff42fff42909ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4210741905413ff40d0240500fffff3ffff3f8fdffffffffffffffffffffffffffffffffffffffff3f0fb3e8f93e3ff3dcf6ffffffffffffffffffff3d4f43ccf2ffffffffff3c4f0fffff3bfff3b8ed3b0eb3a8e93a3ff39ce6394e4fffff38fff388e1380df378ddffffffffff370dbfffff36bff364d835cd6354d434fff348d1ffffffffffffffffffff340cf338cdffffffffff330cbfffff32bff324c8ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff31cc6314c430fff308c1300bffffff2fbff2f4bc2ecba2e4b8ffffffffff2dcb6fffff2d7ff2d0b3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2c8b12c0af2bbff2b4ac2acaafffff2a7ff2a0a7ffffffffffffffffffffffffffffffffffffffff298a5290a328bff284a0ffffffffffffffffffff27c9e2749cffffffffff26c9afffff267ff26097258952509324bff2449023c8efffff237ff2308b2288922087ffffffffff21885fffff213ff20c82204801fc7e1f7ff1f07bffffffffffffffffffff1e8791e077ffffffffff1d875fffff1d3ff1cc721c4701bc6e1b7ff1b06b1a869fffff1a3ff19c66ffffffffffffffffffffffffffffffffffffffff1946418c62187ff1805fffffffffffffffffffff1785d1705bffffffffff16859fffff163ff15c56ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1545414c52147ff1404f1384dfffff133ff12c4a1244811c46ffffffffff11444fffff10fff108411003f0f83d0f3ff0ec3affffffffffffffffffff0e4380dc36ffffffffff0d434fffff0cfff0c831ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0c02f0b82d0b3ff0ac2a0a428fffff09fff098250902308821ffffffffff0801ffffff07bff0741cffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff06c1a0641805fff0581505013fffff04bff04410ffffffffffffffffffffffffffffffffffffffff03c0e0340c02fff02809ffffffffffffffffffff0200701805ffffffffff01003fffff00bff00400
private def q5Out0Table : Nat := 0xfffff57896fffffffffffffff57495fffffffffffffff57094fffffffffffffff56c93fffff56892fffffffffffffff56491fffffffffffffff56090fffffffffffffff55c8ffffffffffffffff5588efffffffffffffff5548dfffff5508cfffffffffffffff54c8bfffff5488afffffffffffffff54489fffffffffffffff54088fffffffffffffff53c87fffffffffffffff53886fffffffffffffff53485fffff53084fffffffffffffffffffffffff52882fffffffffffffff52481fffffffffffffffffffffffff52080fffffffffffffffffffffffff5187efffffffffffffff5147dfffffffffffffffffffffffff50c7bfffffffffffffff5087afffffffffffffff50479fffff50078fffffffffffffff4fc77fffff4f876fffffffffffffff4f475fffffffffffffff4f074fffffffffffffff4ec73fffffffffffffff4e872fffffffffffffff4e471fffff4e070fffffffffffffff4dc6ffffff4d86efffffffffffffff4d46dfffffffffffffff4d06cfffffffffffffff4cc6bfffffffffffffff4c86afffff4c469fffffffffffffffffffffffff4c068fffff4bc67fffffffffffffff4b866fffffffffffffff4b465fffff4b064fffffffffffffffffffffffffffffffffff4a862fffff4a461fffffffffffffffffffffffff49c5ffffffffffffffffffffffffff4985efffffffffffffff4945dfffff4905cfffffffffffffff48c5bfffffffffffffff4885afffff48459fffffffffffffffffffffffff48058fffffffffffffffffffffffff47856fffffffffffffffffd1dfffffffd1cfffffffffffffffffd1bfffffffd1afffffffffffffffffd19fffffffffffffffffd18fffffffffffffffffd17fffffffffffffffffd16fffffffd15fffffffffffffffffffffffffffd14fffffffd13fffffffffffffffffd12fffffffd11fffffffffffffffffd10fffffffffffffffffd0ffffffffffffffffffd0efffffffffffffffffd0dfffffffffffffffffd0cfffffffd0bfffffffffffffffffffffffffffd09fffffffffffffffffd08fffffffffffffffffffffffffffd07fffffffffffffffffffffffffffd05fffffffffffffffffd04fffffffffffffffffffffffffffd02fffffffffffffffffd01fffffffffffffffffd00fffffffcfffffffffffffffffffffffffffffcfdfffffffffffffffffcfcfffffffffffffffffcfbfffffffffffffffffcfafffffffffffffffffcf9fffffffcf8fffffffffffffffffffffffffffcf6fffffffffffffffffffffffffffcf5fffffffcf4fffffffffffffffffcf3fffffffcf2fffffffffffffffffcf1fffffffffffffffffcf0fffffffffffffffffceffffffffffffffffffceefffffffcedfffffffffffffffffcecfffffffc55fffff3ac54fffffffffffffff3a853fffffffc52fffffffce9fffff3a051fffffffffffffff39c50fffffffffffffff3984ffffffffffffffff3944efffffffc4dfffffffce4fffffffffffffff38c4cfffff3884bfffffffffffffff3844afffff38049fffffffffffffff37c48fffffffffffffff37847fffffffffffffff37446fffffffffffffff37045fffffffffffffff36c44fffff36843fffffffffffffffffffffffff36041fffffffffffffff35c40fffffffffffffffffffffffff3583ffffffffffffffffffffffffff3503dfffffffffffffff34c3cfffffffffffffffffffffffff3443afffffffffffffff34039fffffffffffffff33c38fffff33837fffffffffffffff33436fffff33035fffffffffffffff32c34fffffffffffffffffccafffffffc33fffff32432fffffffc31fffffffcc8fffffffffffffff31c30fffff3182ffffffffffffffff3142efffff3102dfffffffffffffff30c2cfffffffffffffff3082bfffffffffffffff3042afffffffffffffff30029fffff2fc28fffffffffffffffffffffffff2f827fffff2f426fffffffffffffff2f025fffff2ec24fffffffffffffff2e823fffffffffffffff2e422fffffffffffffff2e021fffffffffffffff2dc20fffffffffffffff2d81ffffff2d41efffffffffffffffffffffffff2cc1cfffffffffffffff2c81bfffffffffffffffffffffffff2c41afffffffffffffffffffffffff2bc18fffffffffffffff2b817fffffffffffffffffffffffff2b015fffffffffffffff2ac14fffffffffffffff2a813fffff2a412fffffffffffffffffffffffff29c10fffffffffffffff2980ffffffffffffffff2940efffffffffffffff2900dfffffffffffffff28c0cfffff2880bfffffffffffffffffffffffff28009fffffffffffffffffffffffff27c08fffffffc9efffffffc07fffff27406fffffffc9cfffffffc05fffff26c04fffffffffffffff26803fffffffffffffff26402fffffffffffffff26001fffffffc97fffffffc00
private def q5Out1Table : Nat := 0xfffffffffffffff57896fffffffffffffff57495fffffffffffffff56c93fffffffffffffffffffffffff56892fffffffffffffff56090fffffffffffffff55c8ffffffffffffffff5588efffffffffffffff5548dfffffffffffffffffffffffff54c8bfffffffffffffffffffffffff5488afffffffffffffff54489fffffffffffffff53c87fffffffffffffff53886fffffffffffffff53485fffffffffffffffffffffffff53084fffff52c83fffffffffffffff52882fffffffffffffff52481fffff52080fffffffffffffff51c7ffffff5187efffffffffffffff5147dfffffffffffffff5107cfffff50c7bfffffffffffffff5087afffffffffffffff50479fffffffffffffffffffffffff4fc77fffffffffffffffffffffffff4f876fffffffffffffff4f475fffffffffffffff4f074fffffffffffffff4e872fffffffffffffff4e471fffffffffffffffffffffffff4e070fffffffffffffffffffffffff4d86efffffffffffffff4d46dfffffffffffffff4cc6bfffffffffffffff4c86afffffffffffffffffffffffff4c469fffff4c068fffffffffffffffffffffffff4b866fffffffffffffff4b465fffffffffffffffffffffffff4b064fffff4ac63fffff4a862fffffffffffffffffffffffff4a461fffff4a060fffffffffffffff49c5ffffff4985efffffffffffffff4945dfffffffffffffffffffffffff48c5bfffffffffffffff4885afffffffffffffffffffffffff48459fffff48058fffffffffffffff47c57fffff47856fffffffffffffffffd1dfffffffffffffffffffffffffffd1cfffffffffffffffffffffffffffd1afffffffffffffffffd19fffffffffffffffffd17fffffffffffffffffd16fffffffffffffffffffffffffffd15fffffffd14fffffffffffffffffffffffffffd12fffffffffffffffffffffffffffd11fffffffffffffffffd10fffffffffffffffffd0efffffffffffffffffd0dfffffffffffffffffd0cfffffffffffffffffffffffffffd0bfffffffd0afffffffffffffffffd09fffffffffffffffffd08fffffffd07fffffffffffffffffd06fffffffd05fffffffffffffffffd04fffffffffffffffffd03fffffffd02fffffffffffffffffd01fffffffffffffffffd00fffffffffffffffffffffffffffcfffffffffcfefffffffffffffffffcfdfffffffffffffffffcfcfffffffffffffffffcfbfffffffffffffffffcf9fffffffffffffffffffffffffffcf8fffffffcf7fffffffffffffffffcf6fffffffcf5fffffffffffffffffffffffffffcf4fffffffffffffffffffffffffffcf2fffffffffffffffffcf1fffffffffffffffffcf0fffffffffffffffffceffffffffffffffffffffffffffffcedfffffffc55fffffffcecfffffffffffffff3ac54fffffffffffffffffce9fffffffc52fffffffffffffff3a051fffffffffffffff3984ffffffffffffffff3944efffffffffffffffffce4fffffffc4dfffff38c4cfffffffffffffffffffffffff3844afffffffffffffffffffffffff38049fffffffffffffff37c48fffffffffffffff37446fffffffffffffff37045fffffffffffffff36c44fffffffffffffffffffffffff36843fffff36442fffffffffffffff36041fffffffffffffff35c40fffff3583ffffffffffffffff3543efffff3503dfffffffffffffff34c3cfffffffffffffff3483bfffff3443afffffffffffffff34039fffffffffffffff33c38fffffffffffffffffffffffff33436fffffffffffffffffffffffff33035fffffffffffffff32c34fffffffc33fffffffccafffffffffffffffffcc8fffffffc31fffff31c30fffffffffffffffffffffffff3182ffffffffffffffffffffffffff3102dfffffffffffffff30c2cfffffffffffffff3042afffffffffffffff30029fffffffffffffffffffffffff2fc28fffff2f827fffffffffffffffffffffffff2f025fffffffffffffffffffffffff2ec24fffffffffffffff2e823fffffffffffffff2e021fffffffffffffff2dc20fffffffffffffff2d81ffffffffffffffffffffffffff2d41efffff2d01dfffffffffffffff2cc1cfffffffffffffff2c81bfffff2c41afffffffffffffff2c019fffff2bc18fffffffffffffff2b817fffffffffffffff2b416fffff2b015fffffffffffffff2ac14fffffffffffffff2a813fffffffffffffffffffffffff2a412fffff2a011fffffffffffffff29c10fffffffffffffff2980ffffffffffffffff2940efffffffffffffff28c0cfffffffffffffffffffffffff2880bfffff2840afffffffffffffff28009fffff27c08fffffffffffffffffc07fffffffc9efffffffffffffffffc05fffffffc9cfffffffffffffff26c04fffffffffffffff26803fffffffffffffff26402fffffffffffffffffc00fffffffc97
private def q5In0Table  : Nat := 0x15e5715a56157555535454f5354c5294951d4550d414fd3effd3b4e536ffd334c7ff4b92c4a92949d26491224811e4711b46518459144491043d0c42d0941d06ffd02407ff3f8fb3e4f83d8f43ccf0ffced3acea3a0e7394e3384df378db368d835cd534cd133ccd333ff324c7313ff304bfffcbc2e8b82dfff2d0b22c0ae2b0abffca8294a4288a127c9d26c9926096250922408f2348b2248721484208811fc7d1ec791dc76ffc731c46effc6b1a7ff198641886117c5e1705a1605615053144501384c1284811c4410c411003e0f03a0e0360d7ff0c8300b7ff0a828ffc2508c21083ff0741b0641705414ffc110380d02c0a02006010020055e5715a56157555535454f5354c5294951d4550d414fd3effd3b4e536ffd334c7ff4b92c4a92949d26491224811e4711b46518459144491043d0c42d0941d06ffd02407ff3f8fb3e4f83d8f43ccf0ffced254942489123c8d22c8922085210822047f1f47b1e4771dbff1cc711bbff1ac69ffc66190621845f1785c1645815c5414c511404e1304a1204711043104400f83c0e8380d835ffc320c02dffc2a0a3ff0942308420ffc1d06c1905c15053ff0440e0300b024080180400800
private def q5In1Table  : Nat := 0x15d56fff56556ffd545495053bff52d4851bff511425013d4f13a4e1374d5344c9304bd2d4afff4a12548d21ffd1f4751affd17457ff44d114390dffd0a4210541103400ff3f4fc3ebff3dcf53c8f13bcee3b0e9ffce6393ff388e0374dcffcd9358d4ffcd2340ce32cca320c6314c3308c02f8bd2ecb92d8b52ccb12bfff2b4aa2a4a7298a3ffca02789c26bff25c9524fff2448effc8c2288821bff20c801fbff1f07a1e0751d0721c06f1b46c1a86819c6518fff1805d16c59ffc5715452ffc4f137ff12c4911845ffc420fc3dffc3b0e4370d0330c42f0b82c0ac2909c260902207c1e0701a063ff058130481003c0cffc0901c0500fff0015d56fff56556ffd545495053bff52d4851bff511425013d4f13a4e1374d5344c9304bd2d4afff4a12548d21ffd1f4751affd17457ff44d114390dffd0a4210541103400ff3f4fc3ebff3dcf53c8f13bcee25893ffc9023bff2308a21c86ffc832007effc7c1e8781d4741c8701bc6d1b06a1a06719463ffc601745b16bff1585514bff13c4dffc4b12446117ff1083f0f7ff0ec390dc340cc310bc2e0b02b0a427098240881f0781c06818ffc1604c120400f037ff0280701403ffc01

private def die33Table : Nat := 0x911080909080909092608080810090810180819111e0908080810090810180819111e0908080810090810180820111909080808100908101108112811090808080911080909080909092608080808081908080910080809091009180908111008101810090808080911080909080909092008080808080908081009080810281010080810080809180808090921091909081110081020100908080809110909091809090926181911080809080811090808112111201009081020081911200908080810090810180819112109080808100908101808191120090808081009101018091911200909190911090818180819112009080808100908101108112611090808081009211020092111200909100918090819180826191909080808092008090908090909110808080808090808100908081021101010091010180919112109091909110908181808191120090808081009081020081911200908080808080908081009080810211010
private def md33Table  : Nat := 0x90707080a090606080a080809080808080808090809080808080808
private def die34Table : Nat := 0x3919090909090909091108460909210811080909090909112908080909180809290909110928110809090909210909191108181108090839210811090909092809091908080908292908091808090909090921080809091109090909090808080909080809080809080909092929292939211909082919110908090819111911290909080821190908110919110921090908102110110910180909080929081008090908091011191809101109080821080909081009081911101018210808291109181911312808080810180808100808110810090921212121213119090820191109080908191119112109090808291909081109191109200909081020101109101809090809210810080909080910111918091011090808200809090810090819111010182008082011091819112121080808101808081008081108100909191919191919290908192811090809082111211119090908081920090811092111091909090810191011091018090908091908100809090809101121180910110908081908090908100908281110101819080820110918211119190808081018080810080811081009091111111111111109081111210908090811191119110909080811110908210911190911090908101110180910110909080911081008090908091018111109101809080811080909081009081121101018110808111909111119112108080810180808100808210810191e0909090909090911081909091908110809090909091119080809091808091909091109191108090909091909091e1108181108090819190811090909091e09091e080809081e1e08091808090909090919080809091109090909090808080909080809080809080909090808190808100809211010080909090910080808080908090910290909080821080819090919080810080919080909190910290809090909092108211908390809090910100908380808090808100808100910080809080808080819090929080929080910080908090911101011101011090810111809080908111811101109090808101109082109101909100909081110111809111109090809100821080909080911191110091131090808100809090831090811101111181008081119091011101010080808112108082108081008191918090909090909091108190909190811080909090909111908080909190809190909110919110809090909190909181108191108090818180811090909092909092908080908181808092908090909090919080809091109090909090808080909080809080809080910110808090808090810091009081111101009080808081008111009091111080809080809102109080809081109081121091110090810101111100908090908090810111009101008200808210808090808102009080810080808080811111009081109082010082008090908081908081908091818180809090909180808080809080909191809090808100808100909190808180809180809091909191808090909090918081018081008090909181909081008080908081808081809190808090808080808180909180809180809190809080909111010111010110908101120090809081119111011090908081011090820091018091009090811101120091111090908091008200809090809111911100911180908081008090908180908111011112010080811180910111010100808081120080820080810081919180909090909090911091909091929111109090909091119101909091919091909091109191109090909091909091811091911090919181829110909090920090920381109191818100920100909090909191109090911090909090918185009092909091819091109111108080908080908210911090811112021090808080840081118090911110808090808092128090808090811090811280911180908111111112109080909080908111139091811082008082808080908084e20090808200808080808111120090811090820200820080909284939312921190908491911090809081911191131090908082119090811091911092109090810201011091029090908093908100809090809101119490910110908082008090908100908191110102921080820110929191129380808081040080810080811081009094130413129211909084119110908090819111911310909080821190908110919110921090908102110110910180909080940081008090908091011191809101109080821080909081009081911101018210808411109181911292808080810180808100808110810090939393839292119090820191109080908191119114809090808211909081109191109200909081020101109101809090809300810080909080910111918091011090808200809090810090819111010182008082011091819112939080808101808081008081108100909283131403121190918201911090909091911191138090909092119090911091911092009092810201811091818090928093118100909090909181119180910110909092028090910100909191118101820092120110918191150281809091818091810092111091009092829292948291909082019110908090819111911290909080849190908110919110920090908292019110929200909080929081108090908091911191809191109080820080909081109081911292020200808201109181911312808080829200808110808110811090911111111111111090811112909080908111911191109090808111109084109111909110909081011102009101109090809110810080909080910191111091020090808110809090810090811291010291108081119091111191141080808104908081008083108100909212121212141210940212111090909092811281121090909092956090911094111092909095610201011092121090939092121100909090909401138500956110909092010090921100909211110102128091020110921411121212809092121092110091011091009091919191919193909081930190908090821302130190909080819490908510921390919090908191918180918190909080919081908090908092148211809185809080819080909081909083019311918190808494009182139192808080851190808190808190848111109090909090909380811090911083108090909090931110808090911080949090931095650080909090911090911410811300809081111083809090909560909110808090811300809110809090909092008080909480909090909080808090908080908080908091011080809080809081009100908111110100908080808100811100909111108080908080910200908080908110908112009111009081010111110090809090809081011100910100820080820080809080810200908081008080808081111100908110908201008200809094930393129211909194819110909090919111911310909090921190909110919110921090930102119110931180909300939191009090909091911192809101109090921300909101009091911311018210921491109181911292850090948180919100921110910090950413831292119090820191109080908191119113109090808211909081109191109200909083120191109312909090809300811080909080919111918091911090808200809090811090819113158292008083011091819112941080808385008081108081108110909284139402921190908511911090809081911191138090908082119090811091911092109090810201011091029090908093908100809090809101119510910110908082008090908100908191110102921080820110929191129380808081040080810080811081010190808090808090810091009083119101009080808081008211009092120080809080809101109080809083009081911093010090810103119100908090908090810191009101008210808200808090808101109080810080808080819481009082009082110081108
private def md34Table  : Nat := 0x110e0c0a08070e0c0a08060814131210121412121516150814161412
private def die43Table : Nat := 0x91109090919090909262020111109191810091e111009091e090911090909190909091e1e1e110808090808190908082020201108080908081909080821212811091109090929090909291919110808090808110908081121112109210909091109090911201120110919191909181118090910091109191819091811180909100918090811110811201109080808091108090908090909280808080911090909100909092829101008080908081809080818212111110920211009101110090910090911090909190909092e28281108080908081909080830303011091109090919090909292929110808090808190908082121211109110909091e0909091e19191110090810110811201109080808091109090919090909292e29110808090808190908082121301109110909092909090929191911080809080811090808112111210808090808190908082939291108080908081909080821213111092909090911090909112e112909210909091109090911181118110919191009281110090921091909081111081130110908080811091919100910111009091009080809080811090808112011201109101819092811180909210919090811110811301109080808100908101108111e11090808080911080909080909091e08080808080908081009080810191010390908111108111911090808080931080909080909091108080809110909091009090928281010080809080818090808183029110808090808190908082120311109110909092909090929191911110908191008101110090808081009081011081118110908080809180809090809090911080808091809090911090909111e111e0808190808091e080809091e091909081110081020100908080809110909091009090921211010080809080818090808181e1e1111091919190928111809092109190908111108112e11090808080911080909080909092e08080809110909091009090938301010080809080818090808184038110808090808190908083920481109110909091909090941312811091109090910090909202810101109191910092811100909210911091019190928111809092109190908111108112e110908080811091919190918111809091009110910181009211110090928093009081111081119110908080809200909091109090911201120110921212009211120090928090911090909100909092121101008080908081809080818191911290908191908281919090808081009081011081129110908080809110909091809090921183811080809080831090808401919110808090808110908081148112911091021100921111009094109110910181009211110090921091e0908181908181918090808080920090909110909091120112010091e10180919111e09091009110920201809191120090910091109082828081911200908080810092910290919112109091009110910261809191121090919091109081828081911200908080810092810200919112109091909110908291808191128090808081009081021082111200908080810090810110811301109080808100908101e0818111809080808110921211009211110090928092e09081919081819180908080810090810110811201109080808080809080810090808103010100930090909100909091121101008082908080918080809091909110921211009211110090928090928090909110909091121112108082908080919080809091909091809090911090909111e111e0911090909190909092820201108080908081909080828302811091109090910090909212010100926090909110909091120112010090810110811201109080808091109090910090909212110103009081919081819180908080810090810110811201109080808091109090910090909262610100911090909180909092121281111092118100921111009092909092809090911090909112011202009081110081019100908080808080908081009080810191010080809080811090808111811180808100808091e080809091e0911091918100910111009091009180908111108111811090808080911080909080909092608080808080908081009080810191010091809090911090909111811181109191810092011100909200919090811110811281109080808091109090929090909291919110920090909110909091121112108082808080919080809091909100908101108112911090808081109202e100918111009091909100910103009191121090919091109201818091911290909100909110909091909090929302911080810080809190808090919090808090808190908082121291109110909092609090926191911080809080811090808111e111e0808090808180908081819191108080908081109080811201120100910102109211118090921091e09081818081e19190908080809200909091009090911211010190908111108113011090808080911080909080909092608080809180909091009090911211010080809080811090808112011201109101810092811100909210908082e08080910080809091009180908211008101810090808080911080909080909091e080808080809080810090808101e10100808090808180908081818191109310909091009090911211010091e0809090809090911080808080829080809180808090919091109212110091011100909100908082008080919080809091909110908281008101110090808081109082120082111200908080810090810190828191909080808110908282908181118090808081009081018082819190908080818090811110811201109080808091108090908090909280808082609081111081119110908080808080908082e0908082e19191109200909091109090911301129091108090908090909280808080808190808091e080809091e0919090811100810201009080808100921102109211120090930092909081918082119190908080808080908081809080818213011080809080831090808311919110911080909080909092008080809280809090809090911080808180908111108111811090808081809081111081118110908080809200809090809090911080808093009090911090909112111210808290808091908080909190908080908081809080818191911180908111108111811090808080911080909080909091e080808080821080809210808090928092e09081110081019100908080808080908081e0908081e1919111809081111081120110908080808081008080919080809091909080809080811090808111e111e08081008080919080809091909190908111108112e11090808080911080909080909092908080808081008080919080809091909190908111108112011090808080808090808190908081e1e1e11
private def md43Table  : Nat := 0x90707080a0a08080606080a0a08080b0c0a0807080b0c0a080e0c0b080a0c06080a0c0707060e0c0a0c0c0a06060607070808070a0b0b0e1012100a0a0a0b060a0c080a08060a0a0e10121008070807080a0a090a0a0a080c070a0b080c0c0a0a0a0a070a0c080908080c08090a0a0a080606070606090606080a0a080a0a0b0c0a0c060a090706080807080c0908080a0b080707060c070a08080a080a0a0a080a090b0c0a07080c0a0c0c080a0606080c0a0606070a0b07080607060b0a060807
private def die44Table : Nat := 0x29190909090909090911093909092119111109090909091151104009093931094109091109291109090909092109091911093911090928292119110909090941090919191109393141100940100909090909211109090911090909090919202909093109092021091109090919101919101951092119291109090909211118101909090909182909091109211109190909191910291109191909091909182911090909090921112119095111090909191809093811090978102919191909199111091021101010190909291909291109191009112919090909090909091109310909211911110909090909113148180909312009310909110929110909090909210909191109311109091820211911090909093109091919110918201831094820090909090921110909091109090909091971290909200909292109110928190808090808090811092009082119111109080808081108295009092929080809080809281109080809082109081911092911090829202119110908090908090819191109282008200808500808090808211109080811080808080819296e0908290908282108110821190808090808090811095809083019111109080808081108102109091021080809080809211109080809083009081910091011090821212819110908090908090819191109493008100808100808090808701109080811080808080819282109082109082130081108196909090909090909110919090919291111090909090911191018090919180919090911091911090909090919090981110919110909181919291109090909410909413811091841391009311009090909091911090909110909090909786030090918090929190911091111080809080809082109110908111121200908080808290811180909111108080908080920390908080908110908113909111809081111111121090809090809081111310918110831080829080809080831790908088008080808081111680908110908392108610811110909090909090929091109091111312909090909093111102109091111092909092109312109090909091109091121091131090911111111290909090956090911113109281151100911100909090909212109090921090909090911112109091109092031092109090918191919191818092119181109090909211121111809090909189109091109211109190909191918181109191909091909183911090909090921112119099111090909181009093911090918112819191909106011091918111919190909591909391109101109110909191919191918600921193111090909091811181119090909091841090911092111091909091919183011091919090919091841110909090909211121190941110909091810090971110909311120191919091041110919201119191909094119094111091011091109091111111111111109081111290908090811191119110909080811110908390911190911090908111111290911110909080911083908090908091119111109113909080811080909086909081129111128110808111909111119113908080811390808390808680819291909090909090909110831090921081108090909090911310808090931080931090911092911080909090921090919110831110809082921081109090909310909190808090870310809610809090909092108080909110909090909080808090908080908080908098119090909090909091109490909211911100909090909112929100909292909290909110986110909090909210909191109291109091070211911090909098609091919100910282929092959090909090921110909091109090909091929100909290909711009110921190808090808090811091809087919111109080808081108212109092121080809080809211109080809088609081911098611090821187819110908090908090818191109511808210808210808090808181109080811080808080819412109082109082169081108090921102021101021095110211109090909701170102109090909106809091109411109280909582110211109212109092009102111090909090970115858096811090909101009092111090921104121211009106811091059101010290909212109211109101009112919090909090909091109390909211911110909090909115149180909393109410909110929110909090909210909191109391109091829211911090909092809091919110918314139092041090909090921110909091109090909091931280909310909292109110929190808090808090811092009082119111109080808081108494109093931080809080809291109080809082109081911093011090831202119110908090908090819191109392008390808280808090808211109080811080808080819312909083109082921081108291909090909090909110939090921191111090909090911701041090939310941090911092911090909090921090919110939110909312921191109090909410909191911093031411009201009090909092111090909110909090909192829090931090928210911092919080809080809081109390908211911110908080808110878180909393108080908080929110908080908210908191109391109081829211911090809090809081919110918310839080828080809080821110908081108080808081931290908310908292108110819390909090909090911091909091929111109090909091119101809091918091909091109191109090909091909097e11091911090918191929110909090959090939301109183951100920100909090909191109090911090909090978283009091809092819091109090911111111111111090811112909080908111911191109090808111109084109111909110909081011102909101109090809110810080909080910191111091058090808110809090810090811291010281108081119091111191141080808103808081008083108103919090909090909091109400909211911110909090909112929180909292909290909110960110909090909210909191109291109091839211911090909093909091919110918292929091828090909090921110909091109090909091929590909290909382109110921190808090808090811092009083119111109080808081108212109092121080809080809211109080809086809081911093111090821203119110908090908090819191109302008210808200808090808511109080811080808080819482109082109082140081108193909090909090909110919090919291111090909090911191019090919190919090911091911090909090919090949110919110909191919291109090909500909397011091939501009391009090909091911090909110909090909492850090929090928190911091111080809080809082109110908111121210908080808310811180909111108080908080921310908080908110908115809111809081111111121090809090809081111780918110851080831080809080851410908084108080808081111300908110908312108310820190808090808090811092009082119111109080808081108291809092929080809080809201109080809082109081911092911090818202119110908090908090819191109182008290808280808090808211109080811080808080819296e09082909083821081108211908080908080908110920090828191111090808080811081021090910210808090808092111090808090828090819100910110908212028191109080909080908191911093020081008081008080908087011090808110808080808192821090821090821400811081111090909090909093909110909111129410909090909291110180909111109390909310941510909090909110909115109112909091111111139090909095e090911113909181139100911100909090909312809090941090909090911112809091109094828092809111109090909090909290911090911114928090909090949111021090911110929090921094921090909090911090911210911300909111111112909090909700909111139092811301009111009090909092121090909210909090909111121090911090918390921090909191019191019490921192911090909092111211019090909091829090911092111091909091919102911091919090919091829110909090909211121190951110909091918090949110909491029191919091951110910211010101909092919092911091910091109091111111111111109081111210908090811191119110909080811110908210911190911090908111111210911110909080911082108090908091119111109114e09080811080909084109081141111121110808111909111119114e080808112108082108084108190909191019191010380921103111090909092111211019090909091051090911092111091909091919103111091919090919091039110909090909211121190978110909091010090939110909311031191910091038110910201010101909094919093911091010091111110808090808090829091109081111512909080808085e08102109091011080809080809592009080809081109081110091028090811111111290908090908090811113909281108100808100808090808212109080821080808080811112109081109082039082108090919191819191941092119311109090909211118111909090909185109091109181109190909191918311109191909091809183011090909090921112119095111090909191809091011090931113119191909195111091920111919190909661909491109191109110909111111111111110908111129090809081119111911090908081111090849091119091109090811111129091111090908091108380809090809111911110911490908081108090908180908112911112911080811190911111911490808081168080841080839081909091111111111111109081111400908090811191119110909080811110908290911190911090908101110600910110909080911081008090908091019111109102909080811080909081009081140101039110808111909111119112908080810390808100808610810211909090909090909110831090939081108090909090911310808090918080921090911092111080909090959090919110818110809082139081109090909210909190808090859210809180809090909093108080909110909090909080808090908080908080908091029080809080809081009100908193110100908080808100829100909191908080908080910110908080908190908291109191009081010193110090809090809081051100910100819080820080809080810110908081008080808082929100908200908511008110809091111111111111109081111190908090811311138110909080811110908310911180911090908111111190911110909080911081908090908091159111109116809080811080909081809081119111159110808115909111138114908080811190808190808190849111109090909090909290811090911084008090909090940110808090911080929090920095951080909090911090911410811410809081111082909090909700909110808090811410809110809090909095108080909510909090909080808090908080908080908092919090909090909091109310909211911100909090909113128100909312009310909110929110909090909210909191109311109091018211911090909093109091919100910181831095120090909090921110909091109090909091928100909200909291009110928190808090808090811091809082119111109080808081108293009092929080809080809281109080809082109081911092911090829182019110908090908090818191109281808200808490808090808181109080811080808080819293009082909082021081108211908080908080908110938090830191111090808080811081021090910210808090808092111090808090830090819100910110908212120191109080909080908191911094130081008081008080908083811090808110808080808192021090821090820280811081939090909090909091109190909192911110909090909111910180909191809190909110919110909090909190909501109191109091819192811090909095909093938110918395010093910090909090919110909091109090909094039280909180909291909110909091910101910102109081021110908090861116110190909080810590908110910110910090908191021110919190909080910081108090908096111501009611109080810080909081109082110411919100808611109103910101008080821190808110808100811090911111111111111090811111909080908115911591109090808111109085109111809110909081011101909101109090809110810080909080910591111091059090808110809090810090811191010391108081158091111311159080808101908081008081908101111090909090909095608110909110829080909090909291108080909110809490909200956560809090909110909111808112908090811110856090909095609091108080908115608091108090909090931080809095609090909090808080909080809080809080911110909090909090929091109091111512909090909095911101809091111092909092109592109090909091109091118091151090911111111290909090928090911113909181169100911100909090909212009090921090909090911112009091109092020092009090908081908081908092119200809090909210808080809080909185109090808210808190909190808280809190809091909184908090909090921082119083008090909191809086108080908083108081909190808090808080808190909510809490809190809080909111010111010110908101128090809081119111011090908081011090849091019091009090811101129091111090908091008410809090809111911100911380908081008090908590908111011112910080811190910111010100808081149080841080810081929190909090909090911093909092119111009090909091141411009093931094109091109291109090909092109091911093911090910182119110909090940090919191009101818390941410909090909211109090911090909090919311009093109092910091109291908080908080908110918090821191111090808080811083e3e090939310808090808092911090808090821090819110939110908311820191109080909080908181911093918082008083e0808090808181109080811080808080819312909083109082021081108090919191919191940092119311109090909211121111909090909185109091109211109190909191918311109191909091909183011090909090921112119094011090909191809093011090931113119191909195111091920111919190909911909491109191109110909111111111111110908111129090809081119111911090908081111090849091119091109090811111129091111090908091108380809090809111911110911480908081108090908380908112911112911080811190911111911490808081189080841080839081929190909090909090911083909092108110809090909091181080809093908094109091109291108090909092109091911083911080908292108110909090941090919080809083141080940080909090909210808090911090909090908080809090808090808090809291909090909090909110920090921191110090909090911207910090939310941090911092011090909090921090919110939110909102921191109090909200909191910091031413909184109090909092011090909110909090909193110090931090929100911092919080809080809081109180908211911110908080808110828710909393108080908080929110908080908210908191109281109083118211911090809090809081819110939180839080820080809080818110908081108080808081928290908310908292108110829190808090808090811096e09082119111109080808081108103009091031080809080809291109080809082109081910091011090831292019110908090908090819191109283108100808100808090808211109080811080808080819202909083009082021081108291909090909090909110931090921191111090909090911311018090930180931090911092911090909090921090919110931110909182921191109090909280909191911091830311009201009090909092111090909110909090909196e280909180909292109110951190909090909090911094909092119111009090909091129291009092929092909091109511109090909092109091911092911090910182119110909090951090919191009101818290929510909090909201109090911090909090919291009092909095110091109090919101919101949092119291109090909211121101909090909182909091109211109190909191910291109191909091909182911090909090921112119099011090909191809093011090920102919191909194011091021101010190909291909291109191009110909181918191919180921192011090909092111211118090909091851090911091811091909091919182811091919090918091820110909090909211118190918110909091918090910110909181131191919091951110919181119191909096119092811091911091109091111111111111109081111280908090811191119110909080811110908490911190911090908111111290911110909080911082808090908091119111109112009080811080909081809081120111129110808111909111119114908080811590808300808200819090918191919191818092119181109090909211121111809090909187e09091109211109190909191918181109191909091909183911090909090921112119097e1109090918100909391109091811311919190910781109191811191919090959190930110910110911090921101821105821098e21211109090909311118102109090909183109091109101109100909282110211109212109091809182111090909090941118848093111090909291809091011090921108e212139094831110910411010102909092121092111092810091109091111111111111109081111190908090811291120110909080811110908290911180911090908111111190911110909080911081908090908091139111109112909080811080909081809081119111190110808119009111139112908080811190808190808190889111109090909090909290911090911115129090909090999111021090911110929090921095921090909090911090911210911280909111111112909090909200909111139092811281009111009090909092121090909210909090909111121090911090920390921090909212121212158210931212111090909093911411121090909092939090911093111092909097921202111092121090989092121110909090909311131390961110909092918090921110909211131212190093961110921411121212909092121092111092811091121190909090909090911093109093919111009090909091131211009092121092109091109211109090909094109091911094111090910213919110909090921090919191009104121210918210909090909311109090911090909090919311009092109092110091109192908080908080908110918090819311111090808080811082919090919190808090808091911090808090819090829110919110908191819311109080909080908183911091918081908082008080908081811090808110808080808292929090839090839190811080909191919191919510908197919090809082131213919090908081931090831092129091909090819193019091919090908091908190809090809212921190931590908081908090908190908891981192919080831290919213919590808087119080819080819082909091111111111111109081111710908090811191119110909080811110908290911190911090908101110380910110909080911081008090908091019111109102909080811080909081009081181101079110808111909111119112908080810690808100808490810211909090909090909110961090969191111090909090911391021090918210921090911092111090909090940090919110918110909212179191109090909210909191911092839211009181009090909097111090909110909090909181821090921090918500911091959080809080809081109190908196111110908080808110831180909191908080908080919110908080908190908691109191109081819197111090809090809085848110918300819080820080809080819110908081108080808086949200908200908311908110811110808090808090859091109081111292809080808082908102909091011080809080809286009080809081109081110091028090811111111690908090908090811115009281108100808100808090808286109080861080808080811114109081109083829085108090921101821104921095121211109090909301130102109090909183909091109101109100909682110211109212109091809182111090909090961116059096011090909291809091011090921106021213909595111091030101010290909212109211109391009110909211018211041210996212111090909097911181021090909091859090911091011091009092821102111092121090918091821110909090909961148480981110909092918090910110909211041212139094869110910391010102909092121092111092810091109091919181919183909081931190908090818711820190909080818490908510918180919090908191830190919190909080918081908090908092198211909507909080818080909081809083119201939190808495009192031196108080830190808190808190898111109090909090909690911090911112951090909090929111029090911110949090920095199090909090911090911910911290909111111116909090909710909111149092811591009111009090909093140090909580909090909111150090911090920290950090909402039202021190919401911090909091911191120090909092119090911091911092109095610211011093118090939093919100909090909191119510919110909092110090919100909191110101821091040110918191120205609094818091910091011091009094841393128211909192019110909090919111911310909090921190909110919110921090959312018110931290909390928191109090909091911199109191109090920100909191109091911315818200910491109181911284159090959500919110910110911090928413931292119090858191109080908191119113009090808211909081109191109210909083120181109182909090809390811080909080919111959091811090808200809090811090819113151292008088911092919112941080808515108081108081108110909603039312921190919491911090909091911191131090909092119090911091911092109094910211011093120090939093919100909090909191119490919110909092110090919100909191110102921091051110929191129814909094849091910091011091009094168413129211909194119110909090919111911310909090921190909110919110921090979312119110931290909410979191109090909091911194109181109090921580909101109091911314118210921411109181911294941090941410919110921110911090939397039292119090839191109080908191119117109090808211909081109191109210909087120191109602909090809410811080909080919111939091911090808200809090811090819113939292008083911092919112939080808393908081108081108110909313131783121190919311911090909091911191139090909092119090911091911092109093110211811093968090931093119100909090909191119310919110909092130090919100909191118103121092131110969191169316909093031091910092111091009092929292979291909082919110908090819111911290909080861190908110919110961090908294119110929310909080929081108090908091911191809191109080861080909081109081911296120290808291109181911312908080829290808110808110811090921212121214921090821211109080908311131112109090808292009081109391109290909081020101109102109090809210810080909080910115959091011090808200809090810090821111010212808082011092159112121080808102108081008081108100909111111111111110908111129090809081119111911090908081111090849091119091109090810111018091011090908091108100809090809101811110910180908081108090908100908112910101811080811190911111911490808081018080810080839081009091820181829181809083e18110908090818111811180909080818180908110918110921090908101810110910200909080918081008090908091011183e09101109080818080909081009081811101029200808181109291811203e080808103e080810080811081009092110212110582109612121110909090931113110210909090918310909110978110929090949211021110921210909390918211109090909094111484809311109090929180909201109092110782121390948311109104110101029090921210921110928100911090919191819191860090819311909080908212921291909090808184109082909187909190909081918301909191909090809180819080909080921392119094129090808180809090819090831193119791908084150091920391929080808411908081908081908590909111111111111110908111129090809081119111911090908081111090839091119091109090810111029091011090908091108100809090809101911110910390908081108090908100908112910102911080811190911111911390808081039080810080859081010190808090808090810091009082119101009080808081008291009092920080809080809101109080809082109081911092910090810102119100908090908090810191009101008290808200808090808101109080810080808080819291009082009084e1008110811110909090909090921091109091111181009090909091811111009091111092109095809213909090909091109091151091118090910111111180909090921090911111009101118490911280909090909718009090930090909090911111009091109093910095909090908082908085108091918180809090909180808080809080909411909090808190808510909310808180809290809094909291908090909090919081938081908090909182909081908080908081808081809880808090808080808690909200809190809310809080909201021211041210961212111090909094911491021090909091849090911094111092809099621102111092121090939091821110909090909611151600969110909092918090921110909201041212039094840110910391010102909092121092111092810091111110909090909090921091109091111212109090909093111111809091111092109092009213909090909091109091161091118090911111111210909090920090911116109181118200911310909090909616109090961090909090911115909091109092821095909090908082908085108091920190809090909190808080809080909281909090808190808280909310808190809290809095e092919080909090909190819590819080909095e29090819080809080829080851095e08080908080808085e0909290809190809300809081111090909090909092109110909111121210909090909391111180909111109210909290921390909090909110909113909112109091111111121090909092109091111780918112120091139090909090969290909093909090909091111290909110909282109290929190909090909090911098809092119111109090909091140101809091818093909091109291109090909092109091911091811090918292119110909090939090919191109183139100918100909090909211109090911090909090919282909091809092821091109201908080908080908110920090821191111090808080811084818090931200808090808092011090808090821090819110931110908182021191109080909080908191911091820083108082008080908082111090808110808080808199029090820090829210811082119090909090909091109310909391911100909090909113121100909212109210909110921110909090909900909191109691109091021391911090909092109091919100910612121091821090909090930110909091109090909091931100909210909211009110911110909090909090969091109091111293909090909092911102909091111097609093109395109090909091109091141091128090911111111490909090938090911117609281118100911100909090909314009090940090909090911114109091109092029095009090911111111111111090811119909080908111911191109090808111109084109111909110909081011103809101109090809110810080909080910191111091041090808110809090810090811991010281108081119091111191141080808103808081008086808102119090909090909091109400909961911100909090909113921100909212109210909110921110909090909900909191109901109091021961911090909092109091919100910392121091821090909090930110909091109090909091941100909210909211009110909091919181919183909081931190908090821412141190909080818680908410918390919090908191830190919190909080918081908090908092159211909506109080818080909081909083119311939190808684909192031194108080891190808190808190859090911111111111111090811112909080908111911191109090808111109087009111909110909081011102909101109090809110810080909080910191111091058090808110809090810090811291010291108081119091111191170080808108e08081008083108107119090909090909091109490909211911100909090909112929100909292009290909110960110909090909210909191109291109091071211911090909095909091919100910292929091820090909090921110909091109090909091929100909200909581009110921190909090909090911092009096919111109090909091120212109092121092109091109211109090909096809091911095111090921216919110909090920090919191109283921210918200909090909201109090911090909090919412109092109092160091109090921102121103821095121211109090909391118102109090909183909091109391109290909882110211109212109093909182111090909090969116959098e1109090929180909211109092110692121380938811109103010101029090921210921110939100911111109090909090909690911090911112881090909090929111018090911110940090920098959090909090911090911410911180909111111116909090909200909111189091811181009111009090909093128090909280909090909111128090911090941280928090909111010111010110908101119090809081138111011090908081011090838091018091009090811101119091111090908091008190809090809116111100911180908081008090908180908111011114010080811180910111010100808081119080819080810086910280808090808090810091009081981101009080808081008281009091919080809080809101109080809081909082811091910090810101979100908090908090810281009101008190808200808090808101109080810080808080828281009082009083110081108111108080908080908790911090811112928090808080829081029090910110808090808092818090808090811090811100910280908111111117109080909080908111130092811081008081008080908081830090808300808080808111130090811090818290830080909080818080838080971212108090909093008080808090809091830090908081008081009092008082108092008090918091821080909090909690810380810080909092918090810080809080838080838093808080908080808082009092108092108092008090809091910191910104009211031110909090918111810190909090910510909110921110919090919191028110919190909190910411109090909092111211909591109090910100909691109093110201919100910401109102010101019090948190930110910100911090911111111111111090811112909080908111911191109090808111109084909111909110909081111112909111109090809110839080909080911191111091151090808110809090861090811291111281108081119091111191148080808114108083808084808192919090909090909091108200909890811080909090909112008080909180809390909110920110809090909200909191108181108090829810811090909092009091908080908413908091808090909090920080809091109090909090808080909080809080809080910280808090808090810091009081931101009080808081008281009091919080809080809101109080809081909082811091910090810101931100908090908090810281009101008190808200808090808101109080810080808080828281009082009083910081108111109090909090909290911090911113128090909090931111021090911110929090921092821090909090911090911180911310909111111112909090909280909111130092811511009111009090909092121090909210909090909111121090911090918310921090909191019191019490921192911090909092111181019090909091829090911092111091909091919102911091919090919091829110909090909211121190991110909091918090949110909491029191919091969110910211010101909092919092911091910091109091111111111111109081111210908090811191119110909080811110908210911190911090908111111210911110909080911082108090908091119111109118909080811080909084109081141111121110808111909111119116108080811210808210808410819193909090909090909110919090919291111090909090911191018090919180919090911091911090909090919090949110919110909181919291109090909810909393011091839591009391009090909091911090909110909090909492830090918090928190911091111090909090909092109110909111121200909090909311111180909111109210909410921310909090909110909117909112109091111111121090909092109091111380918112151091131090909090951410909094109090909091111300909110909312109310909090808290808290809192019080909090919080808080908090949190909080819080839090929080819080929080909760929190809090909091908193908190809090940290908190808090808290808290939080809080808080849090929080919080929080908090911111111111111090811119109080908111911191109090808111109084109111909110909081011101809101109090809110810080909080910181111091018090808110809090810090811891010181108081119091111191141080808101808081008084008100909181041311021180919181811090909091911191018090909092119090911091911092109096931101811092829090941095019110909090909191119410919110909091850090919110909181031411818092141110910181010102809094141091911092110091109093128312031211909193119110909090919111911200909090921190909110919110921090931102119110939600909310931191009090909091911193109101109090921310909101009091911801031210921311109591911603161090931310919100921110910090929292929282919091929191109090909191119112909090909681909091109191109690909292941191109293109098109291911090909090919111981091911090909511009091911090919112959882909102911091819112829510909292909191109101109113919090909090909091109900909211911110909090909112910500909182909290909110960110909090909210909191109181109092939211911090909093909091919110928292910091810090909090921110909091109090909091928980909290909282109110909090808290808590809192019080909090919080808080908090928190909080810080810090931080819080929080909710929190809090909091908109608100809090971290908100808090808290808700996080809080808080871090929080919080930080908211908080908080908110958090831191111090808080811082118090921200808090808092111090808090868090819110931110908182131191109080909080908191911091830082108082008080908089911090808110808080808198921090820090821300811081960090909090909091109190909192911110909090909111910190909191909190909110919110909090909190909961109191109091919192911090909098109098870110919201810094810090909090919110909091109090909099660810909290909291909110911110808090808090821091109081111212109080808084908111809091111080809080809218109080809081109081179091118090811111111210908090908090811117809181108200808500808090808799609080896080808080811116809081109082821086108194808080908080908110918090819981111090808080811083119090919190808090808091911090808090819090838110919110908191819981109080909080908189811091918081908082008080908081811090808110808080808384839090889090831190811081111080809080809089909110908111129810908080808290810290909101108080908080961200908080908110908111009102809081111111199090809090809081111910928110810080810080809080831400908084008080808081111500908110908202908500809091821181821581809492121110909090939111811180909090918390909110918110929090928101821110921210909180918211009090909094911185109101109090929180909101009091811811021900948181109211811212129090921210921100928110910090919191919191960090819981909080908213121201909090808194909083109202009190909081919301909191909090809190819080909080921412118094918090808190809090818090898192019791908084920091820201920080808301908081908081908411111090909090909092109110909111121100909090909281111100909111109210909280920390909090909110909113909112109091011111121090909092009091111100910112129091128090909090971290909092809090909091111100909110909291009290909091111111111111109081111210908090811191119110909080811110908210911190911090908111111210911110909080911082108090908091119111109119109080811080909083809081128111121110808111909111119114808080811210808210808410819193009090909090909110819090919081108090909090911190808090919080919090911091911080909090919090950110819110809081919081109090909890909790808090839500809400809090909091908080909110909090909080808090908080908080908091111090909090909092109110909111121100909090909491111100909111109210909290920710909090909110909114909112109091011111121090909092009091111100910112129091148090909090920290909094909090909091111100909110909291009290911110808090808090829091109081111202909080808086908101809091011080809080809592009080809081109081110091018090811111111290908090908090811113909181108100808100808090808212009080820080808080811112009081109082020082008090919101819101951092119291109090909211118101909090909182909091109101109100909191910291109191909091809182011090909090921112119096911090909191809091011090971102919191909198911091021101010190909291909281109191009110909080839080810080921101008090909091008080808090809091061090908082108082109094908081008093108090939091039080909090909210821490891080909091010090839080809080810080810091008080908080808084909094808093008091008090809091810103110101809081018180908090819181910180909080810190908590910190910090908311018180918290909080910083108090908091919181009188909080810080909083109081810314118100808411909101810101008080841500808310808100819411809090909090909110839090920081108090909090911290808090929080929090911098111080909090920090918110829110809081818081109090909710909190808090818180809290809090909092008080909110909090909080808090908080908080908091019080809080809081009100908391910100908080808100821100909212108080908080910110908080908790908191109691009081010201910090809090809081019100910100820080821080809080810110908081008080808081931100908210908201008110819180808090808090811091809081831111109080808081108101909091019080809080809191109080809081809081810091011090819181828110908090908090818711109191808100808100808090808181109080811080808080818182909086109081819081108111109090909090909210911090911112110090909090931111110090911110921090920092131090909090911090911810911210909101111112109090909210909111110091011215809113109090909099858090909910909090909111110090911090931100931091111090909090909092908110909110840080909090909611108080909110809290909710990610809090909110909118908114108090811110829090909099009091108080908114108091108090909090961080809099009090909090808080909080809080809080909090808290808290809191818080909090918080808080908090960190909080819080828090929080818080929080909790929190809090909091908198908190809090918290908190808090808180808180960080809080808080899090929080919080929080908090920102121101021098810201109090909301130102109090909105109091109801109290909692110211109212109093909102111090909090991118070098011090909101009092111090920107121201009108111091068101010290909212109211109101009110909080831080821080919201908090909091908080808090809092119090908081908082109093108081908093908090931093119080909090909190819310819080909092131090819080809080880080821092108080908080808086109093108091908092108090809092810102910101909081019110908090819111910290909080810190908110910110910090908291019110929310909080910081108090908091911191009191109080810080909081109081910295988100808291109101910101008080829290808110808100811090921212121213021090821211109080908391161112109090808293909081109391109290909082120181109182109090809210811080909080949114951091811090808200809090811090821117921219008087911092169112121080808212108081108081108110909191919191919380908199819090809082131215919090908081949090831092131091909090810191019091019090908091908100809090809104121190910200908081908090908100908911910107119080849410919216119710808081019080810080819081009092020183929181909083919110908090819111911580909080818190908110918110921090908611819110958290909080918081108090908091911193909191109080818080909081109081911393029200808391109291911203908080839390808110808110811090919191919191941090819301909080908212921291909090808195109082809213109190909081019101809101809090809190810080909080910182118091018090808190809090810090830191010181908085151091821511928080808101808081008081908100909111111111111110908111120090809081119111911090908081111090880091119091109090811111120091111090908091108310809090809111911110911800908081108090908310908112011112911080811190911111911800808081151080831080820081988190909090909090911084909092108110809090909091129080809092908092909091109881108090909092109091911082911080908882108110909090988090919080809082829080929080909090909210808090911090909090908080809090808090808090809090911111111111111090811111909080908113111201109090808111109083109113109110909081111111909111109090809110819080909080911611111091190090808110809090819090811191111611108081161091111381179080808111908081908081908491928080809080809081109190908196111110908080808110828190909191908080908080919110908080908190908281109191109081919196611090809090809086666110919300819080820080809080819110908081108080808082828390908490908311908110811110909090909090959091109091111294109090909092911102909091111094109093109418609090909091109091141091129090911111111680909090986090911116809281171100911100909090909313009090961090909090911113009091109093829093009291909090909090909110831090921081108090909090911310808090918080931090911092911080909090921090919110818110809082921081109090909310909190808090856310809180809090909092108080909110909090909080808090908080908080908090909080819080819080921193008090909092108080808090809091841090908082108081909091908083108091908090919091838080909090909210821190878080909091918090838080809080831080819091908080908080808081909094108094108091908090809091110101110101109081011290908090811191110110909080810110908390910190910090908111011290911110909080910083908090908091119111009118009080810080909084009081110111129100808111909101110101008080811390808390808100819090921212121217121093121211109090909391159112109090909293909091109311109290909491020211109212109094909212110090909090931113139096011090909291809092110090921113110213009302011092159112121290909212109211009501109100909191919191919690908193819090809082131215119090908081931090831092129091909090819195819091919090908091908190809090809212921180931680908081908090908190908381941192919080831290918215119280808084119080819080819082921190808090808090811091809084919111109080808081108212109092121080809080809211109080809084909081911094911090821182019110908090908090818191109491808200808210808090808181109080811080808080819412109082109082049081108192008080908080908110919090819411111090808080811081019090910190808090808091911090808090819090820100910110908191919281109080909080908464111091946081008081008080908081911090808110808080808202039090846090820190811084119090909090909091108390909210811080909090909113108080909310809310909110949110809090909210909191108311108090841210811090909094909091908080908503108095908090909090921080809091109090909090808080909080809080809080911110909090909090929081109091108280809090909094011080809091108092909092909815908090909091109091141081149080908111108280909090998090911080809081171080911080909090909590808090959090909090908080809090808090808090809090911111111111111090811111909080908113811381109090808111109084909117909110909081111111909111109090809110819080909080911891111091188090808110809090819090811191111691108081188091111691179080808111908081908081908900909111111111111110908111119090809081178117811090908081111090870091139091109090811111119091111090908091108190809090809117811110911700908081108090908190908111911113911080811600911115111700808081119080819080819084911110909090909090980081109091108490809090909094911080809091108097809093109597108090909091109091141081149080908111108800909090978090911080809081178080911080909090909310808090968090909090908080809090808090808090809111109090909090909210911090911112120090909090931111118090911110921090971092131090909090911090911510911210909111111112109090909210909111140091811215809113109090909097158090909580909090909111131090911090931210931090909080829080829080919201908090909091908080808090809096019090908081908086e09092908081908092908090949092919080909090909190819600819080909094829090819080809080829080829096008080908080808086e090929080919080929080908192908080908080908110918090819311111090808080811082919090919190808090808091911090808090819090829110919110908191819311109080909080908189811091918081908082008080908081811090808110808080808292929090861090859190811080909111111111111110908111129090809081119111911090908081111090849091119091109090811111129091111090908091108310809090809111911110911800908081108090908310908112911112911080811190911111911400808081141080831080831081941190909090909090911083909092108110809090909091129080809092908092909091109881108090909092109091911082911080908412108110909090971090919080809082929080929080909090909210808090911090909090908080809090808090808090809090908082108083008096120200809090909790808080809080909188109090808480808280909510808210809210809093909182008090909090961082030082808090909291809082008080908088108083009300808090808080808290909210809210809390809080909111010111010110908101119090809081171111011090908081011090879091050091009090811101119091111090908091008190809090809115911100911300908081008090908190908111011117910080811280910111010100808081119080819080810085919200808090808090811091909081971111109080808081108101909091019080809080809191109080809081909082010091011090819191971110908090908090861881109194908100808100808090808191109080811080808080820203909088809082019081108090911111111111111090811112009080908111911191109090808111109088909111909110909081111112009111109090809110831080909080911191111091189090808110809090831090811201111291108081119091111191168080808115108083108082008190909080829080829080919201908090909091908080808090809094919090908081008081009092908081908092908090960092919080909090909190810390810080909098029090810080809080829080829093908080908080808084909092908091908092908090811110808090808090821091109081111212009080808083108111809091111080809080809203109080809081109081151091118090811111111210908090908090811113809181108490808280808090808388009080879080808080811113009081109083121083108090908082908082908091920190809090909190808080809080909411909090808100808100909290808190809290809094909291908090909090919081071081008090909402909081008080908082908082909880808090808080808400909290809190809290809080909111111111111110908111121090809081119111911090908081111090821091118091109090811111121091111090908091108210809090809111911110911610908081108090908180908116911112111080811190911111911810808081121080821080849081919610909090909090911081909091908110809090909091119080809091908091909091109191108090909091909097e11081911080908191908110909090959090941080809084151080920080909090909190808090911090909090908080809090808090808090809090908082108085908091920190809090909190808080809080909291909090808100808100909310808190809210809093109211908090909090919081088081008090909292109081008080908082108087009710808090808080808290909210809190809310809080909111111111111110908111121090809081119111911090908081111090821091119091109090811111121091111090908091108210809090809111911110911490908081108090908390908117111112111080811190911111911890808081121080821080849081929190808090808090811092009082119111109080808081108108009091031080809080809291109080809082109081910091011090831202119110908090908090819191109302008100808100808090808211109080811080808080819312909083109082921081108
private def md44Table  : Nat := 0x14241c1b1c202015241c1a1c21211c14121c1e1f16181a1c1e1b1c171c14131e17191a1816141a1c141210161816151a1816100f2422201e1c1b1b142418161f23242624100e22201e1c1a1a252626152422201e1c1e1e16120f1e1e161320222518171e2224241d262524231c1a23221a201e1c1a18220e142422201e1d241a20222625262525262624261c24221c1a222422201e1c262426242022242618142022241921151e201c1a12111626241e201c1b262022201e2222202022201f222220
private def die35Table : Nat := 0x3909080918081031091908190918081109101109211109590919091009110880180909080919090811090810093909082109110919110951210908091109a9091009180809110809110911081909110809091011093109101909090910190909510909180811180911091908090929090819091108091808091909210811091808090910110921110919093909100911081918090908091109081809081009110908590918081111090911091109310911091021090919090911080918110911090809110911080911110809180810210950081109180811091011092111092109390910091108211809090809190908110908100929090821091109211109212109080911112911100918080911080911091108190911080909101109311109a909110910091908111109090809190908110908100939090821091808111109091109110941093909103109091909091808111811113109080918093108100918081009080909100908091109080911090911090910091009760919090809091119081109110809110809110929080929091109091109091008190921091909110908180908100919090809180908114909091109690909101911090910180911110908090976092109087611092108091909081009081009100908091109082111090911090910091009190931090809091119081109310809110809210919080911090809091011091909100910091109091018091118090811090929091908110950090811191808100908100910090809110908211109091109091009100951097609080909111908110911080911080911092108092909110909110909100821192109191011090818090810091909080918090811490909110909100910091109110908090919110818091108091108091109290809110908090910110939091009100969090910180929110908210931190910082909110908100918081009080909100908091109080911090911090910091009210919090809091119081109110809110809110941080961091109091109091008190976091909110908180908100919090809180908112909091109290909101911090910180911110908090920092009082111095808091909081009081009100908091109084911090911090910091009190921090809091119081109200809110809200919080911090809091011091909100910091109091018091118090811090921091908110921090811191808100908100910090809110908761109091109091009100921092109080909111908110911080911080911094108092109110909110909100876194909191011090818090810091909080918090811760909110909100910091109110908090919110818091108091108091109410809110908090910110920091009100921090910180931110908610920190910082909110908100918081009080909100908091109080911090911090910091009190959090809091171081109110809110809110921080919091109091109091008210919095109110908180908100941090809180908111909091109190909102811090910180911110908090919091909081911091908092009081009081009100908091109081911090911090910091009390919090809091141081109190809110809190978080911090809091011092009100910091109091018091118090811090921095908110921090811201808100908100910090809110908191109091109091009100939092109080909114108110911080911080911092108092109110909110909100821211909291011090818090810097809080918090811190909110909100910091109110908090978110818091108091108091109210809110908090910110920091009100939090910180919110908190919290910082809110908100918081009080909100908091809080951090969090910091009190911090809091911084909190809390809200911080911091909092009091008110911091109280908110908100911090809110908311109093909110909101176090910110928180908090911091909081951091908091109081009081009100908091809081119090929090910091009110911090809091911082109110809760809110911080918090809091021091109100910091909091011091911090831090911091108210911090818111108100908100910090809180908112109092909091009100911091109080909191108210919080929080920091108091109300909200909100811111109111028090811090810091109080911090831110909390909100910091909190908090911190811091908093908092009110809180908090910710911091009100919090910180919180908110911110910081109290908102009080918081019094908610918081109101109411109190928091009110819180909080930090811090810092909083109110976110919190908091109190910091808091108091109110821091108090910110919091071090909102009091909091808111809110929080909190908200911080918080920091908110918080909101109191109210919091009110828180909080911090818090810091109081909180811110909110911091909110910190909310909110809181109110908091109110809111108091808102009290811091808110910110921110931092809100911082818090908092909081109081009290908210911097611093020090809111149111009180809110809110911082109110809091011091911091909110910093808111109090809300908110908100929090831091808111109091109110931092809101909096909091808111811112009080918092108100910091809390909110919091109390911090908090939081109080941091109091059091109101909113109110918110918090809090809091109210910090809110909100909110910091109500909111909090809190908117108090911500811110968090908091909091911091919093009091109091909110921091109091811090908090919081109080919091109091039091109101109112109190918110911092109091911081009310811090809091119081121090911090821091009110910090910301009110929190911094109110921181109090809092108110908092109110909103909110910190911290911091811091809080909080909110921211009081911090910090911091009110950090911190909080909390811090809110919090910110919091019091131091109181109110968090921110810093908110908090911190819110939180908290911093109100919180920081909080909310908093109080939090951090911092909190911090809091911081009180809180809580911080911091909095809097008100911091109380908110908190911090809110908101109093109110909191120090919110918290908090911091909081918091808091109082109081109190908091909081019090929090911091909110911090809091911081009110809180809110911080931090809091118091109110921091909096911091811090810090911091108210911090820111108310908110929090809310908102109092909091109290911091109080909191108100918080918080921091108091109690909390909290810111109111138090811090839091109080911090810110909310909110921091909190908090911190811091808091808095809110809210908090911180911091109290919090939190918310908100911110931081009290908112809080929081019093108490919081109101109181109190960091009110819780909080940090811090810091809082909110928110919190908091109190910091908091108091109110821091108090910110918091020090909102909091909091908116109110918080909190908210911080921080929091908110921080909101109181109200919091009110831210909080911090831090810091109081909190811110909110911091909110910190909200909110809291109110908091109110809111108092908102909310811092108110910110918110920095109100911086021090908094009081109081009180908210911092811092021090809111120111009290809110809110911082109110809091011091811091909110910096108111109090809310908110908100918090829091908111109091109110920096009101909092009092108113111112909080929092108103009210911094111091809200911091809117108101909080920082109190911110909110911090910090919091009091109280811190811110919092009110819091019092111091909180911091911090929190810092908090908111109090809091109181108280910210909100909100910110911290911091109190911490909111908104109080911081909210911110909110921090910090919091009091109110918590909080919090809200811110909080909211109110809190911092109211109301011091129191109110920091168180911290810410908091108210921091111090911091109091009091909100909110921081121081111095909201011081909102109211109190918091109211109096119081019090809200811091109281909092809110909100909190910090911091109182109090809290908092008211109090809091168181108281109290911092119180919093909200909110919091109280911090908090918081109080930091109091128091109111909112009110921110919090809090809091109210919090809110909210909110941091109390909111909090809190908111808090911510810110928090908091909091011091919093809091109091909110921091109091911090908090918081109080919091109091128091109191109112009190959110911092109091911083009180811090809091119081021090911090810097009100921090911381909110920190911096909110921191109090809091808110908092109110909112809110911190911200911092111092109080909080909110921181909081811090921090911097009110939090911190909080909180811090809110919090951110910091119091120091109211109110928090921110821091808110908090911190810110928190908100911093009110919200931081909080909300908092009080938090930090911092809190911090809091911081009190809390809310911080911091909094909093008100911091109400908110908190911090809110908101109093009110909191151090919110938200908090911091909081878091908091109082109081109190908091909081019090929090911091909110911090809091911081009110809780809110911080920090809091121091109110921091909093011091911090810090911091108180911090828111108280908110929090809200908102109092909091109280911091109080909191108100919080929080921091108091109200909490909290810111109111140090811090861091109080911090810110909300909110921091909190908090911190811091908093908093109110809200908090911490911091109280919090930190919200908100911110930081009290908112909210931091119099009380919091109411109991109190929092109110919380909190939090911090911092909093109110949110919190911091109190911091911091120091109110921091119090911110919091180090909199909091909091909112909110929210909190909210911190921110949091909110921110909291109191109210919091109110941210909190911090959090911091109091909190911110909110911091909110921190909310909112909311109110919091109112809111121093811114909290911092111110929110921110931092909110911094121090919092909091109091109290909210911094911094021091109111180111109301109112009110911092109112909091111091911091909110921092809111109091109390909110909110929090931091909111109091109110931092909211909094109092111113811113109110938092111202109290911093111093909910911091909114008111909080921082909190911110909110911090928090919091109091109880811190811110919092109110819091119094111091909210911091911090939190811095108090908111109090809091109191108290921290909110909300919110911210911091109190911210909111908112109080911081909410911110909110938090911090919092109091109110919210909080919090809210811110909080909291109110809190911092909401109211911091196191109110929091121190911210811310908091108290941091111090911091109092809091909110909110988081191081111092109211911081909114009411109190921091109291109093919081119090809210811091109481909098809110909280909190911090911091109193009090809310908092108291109090809091121191108391109310911092919210921081009080909100908091109080911090911090910091009290919090809091119081109110809110809110931080970091109091109091008190921091909110908190908100919090809190908113909091109a8090910191109091019091111090809092909210908291109210809190908100908100910090809110908211109091109091009100919094909080909111908110979080911080921091908091109080909101109190910091009110909103109112909081109093109190811092909081119210810090810091009080911090821110909110909100910092909490908090911190811091108091108091109210809700911090911090910082119210919101109085809081009190908092909081139090911090910091009110911090809091911085809110809110809110931080911090809091011094809100910092909091049092811090821093919091008310911090810091808100908090910090809110908091109091109091009100929091909080909111908110911080911080911093108099109110909110909100819092109190911090818090810091909080918090811410909110971090910191109091018091111090809092909210908291109210809190908100908100910090809110908211109091109091009100919097809080909111908110959080911080921091908091109080909101109190910091009110909101809111809081109093009190811092909081119180810090810091009080911090821110909110909100910092909780908090911190811091108091108091109210809a9091109091109091008211921091910110908180908100919090809180908114109091109091009100911091109080909191108180911080911080911093108091109080909101109600910091009290909101809501109082109411909100831091109081009180810090809091009080911090809110909110909100910092909190908090911190811091108091108091109390809490911090911090910081909210919091109081809081009190908091809081180090911095109091019110909101809111109080909200920090829110921080919090810090810091009080911090821110909110909100910091909a10908090911190811092008091108092009190809110908090910110919091009100911090910180911180908110909580919081109290908111918081009081009100908091109082111090911090910091009290989090809091119081109110809110809110921080969091109091109091008211921091910110908180908100919090809180908118009091109091009100911091109080909191108180911080911080911093908091109080909101109200910091009290909101809681109082109201909100839091109081009210951092009091109280911091909110909110909180911093109190911090911190911091130091119091109881109490911090911090911091909210919091109091909091109190911091909091199090911092809091119110909111909111109190909200921090951110921280919090911090921091109190911090921110909110909180911091909610911090911190911092811091119092109191109110919090921110919091809110911090911480911400909110909700919091109310909111921091109193109110928091109192111090911090918091109310941091109091119091109113009111909110921110939091109091109091109211921091918110909390909110919091109400909118109091109091809110911091109300909191109180911300911190911098811091109190909401109390918091109310909114809281109192109201909110959091109211909490828090809091109080911090809110909110909190911096109190908090911190811091108091108091109910809300911090911090911081909490919091109081909081109190908091909081159090911093009091119110909111909111109080909500948090878110929080919090811090830091109080911090829110909110909380911091909310908090911190811093108091108094809190809110908090938110919091909110911090911310911200908110909290919081109510908111929081109083009110908091109082911090911090938091109900941090809091119081109110809110809110929080929091109091109091108281929091930110908290908110919090809200908113909091109091909110911091109080909191108200911080911080911097908091109080909291109200938091109900909114809311109082909501909110828091109081909410810090809091009080939090809480909210909100910091909110908090919110829091908096108094109110809110919090978090910081109110911092109081109081009110908091109084111090929091109091011290909101109582909080909110919090819a80919080911090810090810091009080919090811190909210909100910091109110908090919110839091108092108091109110809210908090910590911091009100919090910110919110908210909110911083109110908211111081009081009100908092109081129090921090910091009110911090809091911083909190809a80809410911080911092109092109091008111111091110210908110908100911090809110908411109096109091009100919091909080909111908110919080949080941091108093909080909102109110910091009190909101909193909081109111109100811093909081009300918095109091109210911096109110909110909290911092109800911090911410911091149091149091109511109380911090911090911095809710921091109093809091109210911095009091129090911092909091151110909115009111109290909290929090921110949210921090911090929091109690911090998110909110909510911092109210911090911210911092111091180093109211109110941090968110921092109110911090911210911500909110909290921091109300909114130091109212909110951091109615911090911090951091109890961091109091121091109114909112909110951110938091109091109091109585939092121110909380909110921091109500909113909091109092109110911091109290909301109480911490911410911093111091109210909391109280929091109710909112109411109619809492109110949091109311809200849090809091909080919090809610909390909410919092109400908090960290819094008091908095809210809190949090919090919082109190941091909082109086109a009080949090819190909190919090981291909093970091919090809091909580908211909380809290908190908190959090809210908195909091909091909210949091909080909213108190919080919080919093108091909080909191909500931091909210909191909302109086909092109a0081909210908202919082109081909590908092109081981090921090921094109490921090809092169081909400809190809580921080921093909095809092108212119094119390908210908490951090809490908811909091909094109190921094009080909605108190940080919080958092108091909080909213809210941093909290909193109302109081909193909590841094109082928090809110810110959083109110819091059091119091109600910091908111109090809110908590908100911090811097e091119091111090809600911091009110809510809190951081109190809091019091109101109090910110909110909110819110938096108090911090828091908091108091109110819091108090910190911480911091109100931081111090908093109081109081009790908110911081948090919091909110960091011090911090931080911290919090809510929080928190809110810110911083109110819091068091148091109110910094108111109090809110908590908100911090811092909113109111109080941191140100911080951080919097e081109390809091019091119091109600910091108601909090809110908410908100911090811091108192909094909480911096009101109093109091108191119381109080911093908102109200911095911091809390911091809112008101909080921082909190911110909110911090910090919091009091109490811190811110919092109110819091019092811091909180911091911090930190810092008090908111109090809091109181108290910200909100909100910110911210911091109190911210909111908102109080911081909780911110909110920090910090919091009091109110918210909080919090809210811110909080909291109110809190911092809201109211011091141191109110929091121180911200810380908091108290978091111090911091109091009091909100909110969081128081111092009211011081909102009281109190918091109291109093019081019090809210811091109381909094109110909100909190910090911091109184009090809380908092108291109090809091121181108611109200911092019180921092909310909110948091109190911090911090919091109290919091109091119091109113909111909110931110949091109091109091109190921091909110909190909110919091109190909113909091109610909111911090911190911110919090929092109092911092148091909091109092109110919091109092111090911090921091109190989091109091119091109601109111909210919110911091909092111091909190911091109091131091129090911090930091909110929090911192109110919890911092909110919211109091109093009110929098109110909111909110911290911190911092111094909110909110909110921192109193811090998090911091909110929090911390909110909190911091109110989090919110918091139091119091109311109110919090949110989093009110929090911380939110919210939190911093109110921190921082909080909110908091109080911090911090919091109290919090809091119081109110809110809110931080959091109091109091108190921091909110908190908110919090809190908118109091109680909111911090911190911110908090929092109082911092108091909081109082109110908091109082111090911090921091109190941090809091119081109a00809110809210919080911090809092111091909190911091109091131091129090811090931091908110929090811192108110908500911090809110908211109091109093109110929094109080909111908110911080911080911092108095909110909110909110821192109195011090881090811091909080929090811790909110909190911091109110908090919110840091108091108091109310809110908090981110920093109110929090911410981110908210940190911083109110908190921081009080909100908091109080911090911090910091009290919090809091119081109110809110809110979080970091109091109091008190921091909110908190908100919090809190908113909091109510909101911090910190911110908090929092109082911092108091909081009081009100908091109082111090911090910091009190951090809091119081109710809110809210919080911090809091011091909100910091109091079091129090811090979091908110929090811192108100908100910090809110908211109091109091009100929095109080909111908110911080911080911092108097009110909110909100821192109191011090858090810091909080929090811390909110909100910091109110908090919110858091108091108091109710809110908090910110941091009100929090910410928110908210939190910084809110908103109190929091120091809190951091109881108101109080919081909110949190909a10919090910090911091009092909110818110849200911091109210811091011091119091109110919091131090911110810091108090908511909090809092909111908110910190909100909100910200919110919091809110919110909191108101109080921081109110919190909210911090910090911091009092109a1091111090908091109080911081920090908090911310929080911092009110911290911102009211111200918091109511111092111081011090809310811091109311909092109190909100909110910090929091108181108492009110911102108110910110911580911091109190911310909111108101109080911081909190911110909110919090910090911091009092909210911110909080911090809310819200909080909391111210811200911092909201118
private def md35Table  : Nat := 0x2a1d1d1e1d1d1c1c1e1c1c1e26252a2a2826242a26281f1e26281e28

private def ws53Table   : Nat := 0x33f0fd9f07ecf83c0fd9f0701dfbecd8300cfdf66c1306010067e1fbf6d9b0601becb320c033d866018ec3300c36098060b00c06030080000
private def idx53Table  : Nat := 0xffffffffffffffffff16ffffffffffffffffff12ffffffffffffffffffffffffffffffffffff1d0effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff21ffff0bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2515ffffffffff08ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2cffffffffffffffffffffffffffff0affffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2414ffffffffff02ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff28ffff11ffffffffffffffffffff1c05ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff18ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff07ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27ffff10ffffffffffffffffffff1a01ffffffff22ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2affffffffffff0dffffffffffffffffffffffffffffffffffffffff20ffff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1b04ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff17ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff06ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2bffffffffffffffffffffffffffff09ffffffffffffffffffffffffffffffff29ffffffffffff0cffffffffffffffff26ffff0fffffffff2313ffff1fff1900
private def rank53Table : Nat := 0x4000501040000030100000200000001000000030601010000010000010200000200010300020401050700010200040000000b01000001010001090d00010201000000000201000401000001010201000001000000000602000205000401040000030100000200000001000000030501010000010000010200000200010300020401060500010201000104010000010a0000010000000900000008010c0300000a00000701000001000603000101050101000301040004010400000301000002000000010000000304010100000100000102000002000103000205010406000102000b000000040100000101000109030001020100000000020100080100000101020100000100000000060200020001000000010400000602000906010006010900000000010600010200000205010800000400000000010200070300030103000004010000020000000100000005030101000001000001020000020001040002030105030001020100010a01000001040000010000000200000008010207000005000007010000010004020001010501010004010001000000010600000405000505010008010500000000010500010400000703010300000500000000010800060001000000010200000504000602010002010800000000010200010400000402010200000200000000010400040200020102000002010000040000000100000002020101000001000001080000030001020003040102020001040001000000010900000506000404010005010d00000000010600010600000303010300000400000000010300070009000000090600000502000404040004040400000000030e0006020000020503040000070000000007040005000d000000030100000101000104040001050100000000030100030100000101030100000100000000030700030100010901000001020000010000000400000003010502000007000002010000010002030001010201010003010001000000010600000802000504010004010300000000010500010200000203010300000400000000010200060002000000020100000101000104050001040100000000050100020100000101080100000100000000020c00060001000000010900000508000d04010003010400000000010400010400000304010600000300000000010300040300030803000005080000020000000300000004030305000006000009020000020008080002030606030004020600050104000003010000020000000100000003040101000001000001020000020001030002040105060001020100010c0100000102000001000000050000000301040200000a00000201000001000203000101020101000301010001030100000107000001000000020000000501020400000300000301000001000302000101030101000501000200000002010000010100010303000105010000000004010002010000010109010000010000000002030005000100000001060000050200060e010005010400000000010400010200000207010400000400000000010200080100010a01000001050000010000000700000006010a0300000400000f01000001000604000101080101000501000400000008010000010100010603000102010000000002010004010000010102010000010000000004020002000100000001020000040400060201000201040000000001020001040000030201020000020000000001030006010001070100000107000001000000020000000901020300000f00000401000001000802000101050101000301020002010200000201000008000000010000000202010100000100000104000010000102000705010202000106000100000001020000070400030201000201030000000001020001030000040201020000020000000001050003000100000001050000030200030501000301040000000001070001020000020401040000030000000001020007020202010202010201010103010303010108010202010109010102010110010104010102010903010202030107000100000001080000030200030401000301060000000001040001020000020401040000030000000001020004010001060100000104000001000000020000000801020300000600000801000001000402000101040101000301030003030300000402000002000000030000000803030200000400000202000002000204000203020a0300040200010000000104000005020004070100040103000000000104000102000002030103000004000000000102000502000201020000020100000300000001000000020201010000010000010700000900010200040301020200010404000401050000030100000400000001000000030401010000010000010500000300010300030401040b00010501000105010000010500000100000002000000060102030000080000050100000100040200010104010100030105000601040000050100000200000001000000060501010000010000010200000200010a00020401040500010207060501060601030101010201070301010201030601010201010401010201010201010301020b01050402010200020000000202000008040003040700020c030000000003020002030000050203020000020000000002040003010001030100000104000001000000030000000401030500000500000301000001000304000101030101000401020202010202070201060404070503010606040202010105080102060106030707040102050405010202030104
private def mask11C3    : Nat := 0x1000030000000009000000000000000000c100000000000000000000000000000000000090030000000000000000400000010000000000000000000090030000000000000000000000008100000900000000000000000000000000000000200000000000000300000000000000000000000000000000000000008100000900400000000000000000000000000000000000000000000080010000000000c10000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000090000000000000000000000000000000020000000000000030000000000000000400000010000000080010000810090cb

/-! ### 3.1. `k = 3` (`W = 7, V = 6`) Rank & Quotient Homomorphism Certificates -/

private theorem idx3_valid_check :
    ∀ w : Fin 64, no010Word w.val 6 = true →
      let idx := getByte idx3Table w.val
      idx < 37 ∧ getByte ws3Table idx = w.val := by
  decide +kernel

private def checkEdge3 (i j bL bR : Nat) : Bool :=
  let wL := getByte ws3Table i
  let wR := getByte ws3Table j
  let fL := wL ||| (bL <<< 6)
  let fR := wR ||| (bR <<< 6)
  let i2 := getByte idx3Table (fL >>> 1)
  let j2 := getByte idx3Table (fR >>> 1)
  if i2 >= 37 || j2 >= 37 then true
  else if evolBitsK 3 fL 1 != evolBitsK 3 fR 1 then true
  else
    let ru := getByte rank3Table (i * 37 + j)
    let rv := getByte rank3Table (i2 * 37 + j2)
    let rsw := getByte rank3Table (j * 37 + i)
    if rv > ru then false
    else if rv == ru && rsw == ru && evolBitsK 2 fL 3 != evolBitsK 2 fR 3 && ru != 17 then false
    else if ru == 17 && rv == 17 then
      let xu := getByte homZ3Table (i * 37 + j)
      let xv := getByte homZ3Table (i2 * 37 + j2)
      let xsw := getByte homZ3Table (j * 37 + i)
      let qu := getByte homY3Table (i * 37 + j)
      let qv := getByte homY3Table (i2 * 37 + j2)
      let eb := evolBitsK 3 fL 1 == 1
      xu < 28 && qu < 13 &&
      mem4_8 z3OutTable xu xv &&
      (getMaskBit z3BitMask xu == ((wL &&& 1) == 1)) &&
      (xsw == getByte z3SwpTable xu) &&
      mem4_10 (if eb then q3Out1Table else q3Out0Table) qu qv
    else true

private def checkRow3 (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    checkEdge3 i j 0 0 && checkEdge3 i j 0 1 && checkEdge3 i j 1 0 && checkEdge3 i j 1 1 &&
    checkRow3 i j

private def checkAll3 : Nat → Bool
  | 0 => true
  | i + 1 => checkRow3 i 37 && checkAll3 i

private theorem cert_k3_ok : checkAll3 37 = true := by decide +kernel

private theorem checkAll3_sound (i j bL bR : Nat) (hi : i < 37) (hj : j < 37) (hbL : bL < 2) (hbR : bR < 2) :
    checkEdge3 i j bL bR = true := by
  have hrow : ∀ a m, checkRow3 a m = true → ∀ b < m,
      checkEdge3 a b 0 0 = true ∧ checkEdge3 a b 0 1 = true ∧
      checkEdge3 a b 1 0 = true ∧ checkEdge3 a b 1 1 = true := by
    intro a m
    induction m with
    | zero => intro _ b hb; omega
    | succ m ih =>
      intro hr b hb
      unfold checkRow3 at hr; simp only [Bool.and_eq_true] at hr
      by_cases hbm : b < m
      · exact ih hr.2 b hbm
      · have hbeq : b = m := by omega
        subst hbeq; exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2⟩
  have hall : ∀ n, checkAll3 n = true → ∀ a < n, checkRow3 a 37 = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro ha a hlt
      unfold checkAll3 at ha; simp only [Bool.and_eq_true] at ha
      by_cases han : a < n
      · exact ih ha.2 a han
      · have haeq : a = n := by omega
        subst haeq; exact ha.1
  obtain ⟨h00, h01, h10, h11⟩ := hrow i 37 (hall 37 cert_k3_ok i hi) j hj
  have hL : bL = 0 ∨ bL = 1 := by omega
  have hR : bR = 0 ∨ bR = 1 := by omega
  rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> assumption

/-- **3-Step Doubling Classification (`k3_in_C3`):**
Every `010`-free `2p`-periodic row `z` with `Period (evol z 3) p` and `¬ Period (evol z 2) p`
projects to a valid periodic self-conjugate walk in `Qz3` (`28` states) tracking `z`, and a
valid bi-infinite walk in `Qy3` (`13` states) emitting `evol z 3`. -/
theorem k3_in_C3 {z : Int → Bool} {p : Nat} (pos : 0 < p)
    (hper : Period (evol z 3) p) (hlift : Period z (2 * p))
    (hgain : ¬ Period (evol z 2) p) (hquiet : ∀ i, ¬ IsolatedBlack z i) :
    (∃ x : Int → Nat, (∀ j, x j < 28) ∧ (∀ j, mem4_8 z3OutTable (x j) (x (j + 1)) = true) ∧
      (∀ j, getMaskBit z3BitMask (x j) = z j) ∧ (∀ j, x (j + (p : Int)) = getByte z3SwpTable (x j))) ∧
    (∃ q : Int → Nat, (∀ j, q j < 13) ∧
      (∀ j, mem4_10 (if evol z 3 j then q3Out1Table else q3Out0Table) (q j) (q (j + 1)) = true)) := by
  let idxAt (j : Int) : Nat := getByte idx3Table (packBits z j 6)
  have hidx : ∀ j : Int, idxAt j < 37 ∧ getByte ws3Table (idxAt j) = packBits z j 6 := by
    intro j
    have hlt := packBits_lt z j 6
    have hq := no010Word_of_quiet z hquiet j 6
    exact idx3_valid_check ⟨packBits z j 6, hlt⟩ hq
  let u (j : Int) : Nat × Nat := (idxAt j, idxAt (j + (p : Int)))
  have hshift : ∀ j, u (j + (p : Int)) = ((u j).2, (u j).1) := by
    intro j
    simp only [u, idxAt]
    have hpack : packBits z (j + (p : Int) + (p : Int)) 6 = packBits z j 6 := by
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < 6
      · rw [testBit_packBits _ _ 6 t ht, testBit_packBits _ _ 6 t ht]
        rw [show j + (p : Int) + (p : Int) + (t : Int) = (j + (t : Int)) + ((2 * p : Nat) : Int) by omega]
        exact hlift (j + (t : Int))
      · rw [testBit_packBits_ge _ _ 6 t (by omega), testBit_packBits_ge _ _ 6 t (by omega)]
    rw [hpack]
  have hfull : ∀ j, u (j + ((2 * p : Nat) : Int)) = u j := by
    intro j
    rw [show j + ((2 * p : Nat) : Int) = (j + (p : Int)) + (p : Int) by omega, hshift, hshift]
  have hedge : ∀ j : Int, checkEdge3 (u j).1 (u j).2 (z (j + 6)).toNat (z (j + (p : Int) + 6)).toNat = true := by
    intro j
    exact checkAll3_sound _ _ _ _ (hidx j).1 (hidx (j + (p : Int))).1
      (by cases z (j + 6) <;> decide) (by cases z (j + (p : Int) + 6) <;> decide)
  have hfL : ∀ j : Int, getByte ws3Table (u j).1 ||| ((z (j + 6)).toNat <<< 6) = packBits z j 7 := by
    intro j; rw [(hidx j).2]; exact (packBits_succ_eq_or z j 6).symm
  have hfR : ∀ j : Int, getByte ws3Table (u j).2 ||| ((z (j + (p : Int) + 6)).toNat <<< 6) = packBits z (j + (p : Int)) 7 := by
    intro j; rw [(hidx (j + (p : Int))).2]; exact (packBits_succ_eq_or z (j + (p : Int)) 6).symm
  have hev3 : ∀ j : Int, evolBitsK 3 (packBits z j 7) 1 = evolBitsK 3 (packBits z (j + (p : Int)) 7) 1 := by
    intro j
    rw [packBits_evol_k z j 3 1, packBits_evol_k z (j + (p : Int)) 3 1]
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < 1
    · rw [testBit_packBits _ _ 1 t ht, testBit_packBits _ _ 1 t ht]
      rw [show j + (p : Int) + ((3 : Nat) : Int) + (t : Int) = (j + ((3 : Nat) : Int) + (t : Int)) + (p : Int) by omega]
      exact (hper (j + ((3 : Nat) : Int) + (t : Int))).symm
    · rw [testBit_packBits_ge _ _ 1 t (by omega), testBit_packBits_ge _ _ 1 t (by omega)]
  have hmono : ∀ j : Int, getByte rank3Table ((u (j + 1)).1 * 37 + (u (j + 1)).2) ≤
      getByte rank3Table ((u j).1 * 37 + (u j).2) := by
    intro j
    have he := hedge j
    unfold checkEdge3 at he; dsimp only at he
    rw [hfL j, hfR j, ← packBits_shift z j 6, ← packBits_shift z (j + (p : Int)) 6] at he
    rw [show j + (p : Int) + 1 = (j + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (j + 1) ≥ 37) = false := decide_eq_false (by have := (hidx (j + 1)).1; omega)
    have hlt2 : decide (idxAt (j + 1 + (p : Int)) ≥ 37) = false := decide_eq_false (by have := (hidx (j + 1 + (p : Int))).1; omega)
    simp only [u, idxAt] at he hlt1 hlt2 ⊢
    rw [hev3 j, hlt1, hlt2] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    split at he
    · cases he
    · omega
  have hdiff : ∃ j₀ : Int,
      getByte rank3Table ((u (j₀ + 1)).1 * 37 + (u (j₀ + 1)).2) = getByte rank3Table ((u j₀).1 * 37 + (u j₀).2) →
      getByte rank3Table ((u j₀).2 * 37 + (u j₀).1) = getByte rank3Table ((u j₀).1 * 37 + (u j₀).2) →
      getByte rank3Table ((u j₀).1 * 37 + (u j₀).2) = 17 := by
    obtain ⟨i0, hi0⟩ := Classical.not_forall.mp hgain
    refine ⟨i0 - 2, ?_⟩
    intro hreq hsw
    have he := hedge (i0 - 2)
    unfold checkEdge3 at he; dsimp only at he
    rw [hfL, hfR, ← packBits_shift z (i0 - 2) 6, ← packBits_shift z (i0 - 2 + (p : Int)) 6] at he
    rw [show i0 - 2 + (p : Int) + 1 = (i0 - 2 + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (i0 - 2 + 1) ≥ 37) = false := decide_eq_false (by have := (hidx (i0 - 2 + 1)).1; omega)
    have hlt2 : decide (idxAt (i0 - 2 + 1 + (p : Int)) ≥ 37) = false := decide_eq_false (by have := (hidx (i0 - 2 + 1 + (p : Int))).1; omega)
    have hne2 : (evolBitsK 2 (packBits z (i0 - 2) 7) 3 != evolBitsK 2 (packBits z (i0 - 2 + (p : Int)) 7) 3) = true := by
      rw [bne_iff_ne]
      intro heq
      rw [packBits_evol_k z (i0 - 2) 2 3, packBits_evol_k z (i0 - 2 + (p : Int)) 2 3] at heq
      have ht0 := congrArg (fun n => n.testBit 0) heq
      rw [testBit_packBits _ _ 3 0 (by decide), testBit_packBits _ _ 3 0 (by decide)] at ht0
      rw [show i0 - 2 + ((2 : Nat) : Int) + ((0 : Nat) : Int) = i0 by omega,
          show i0 - 2 + (p : Int) + ((2 : Nat) : Int) + ((0 : Nat) : Int) = i0 + (p : Int) by omega] at ht0
      exact hi0 ht0.symm
    simp only [u, idxAt] at he hlt1 hlt2 hreq hsw ⊢
    rw [hev3 (i0 - 2), hlt1, hlt2] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    rw [hreq, hsw, hne2] at he
    have hgt : ¬ (getByte rank3Table (getByte idx3Table (packBits z (i0 - 2) 6) * 37 + getByte idx3Table (packBits z (i0 - 2 + (p : Int)) 6)) >
                  getByte rank3Table (getByte idx3Table (packBits z (i0 - 2) 6) * 37 + getByte idx3Table (packBits z (i0 - 2 + (p : Int)) 6))) := by omega
    simp only [hgt, ↓reduceIte, beq_self_eq_true, Bool.true_and] at he
    by_cases h17 : getByte rank3Table (getByte idx3Table (packBits z (i0 - 2) 6) * 37 + getByte idx3Table (packBits z (i0 - 2 + (p : Int)) 6)) = 17
    · exact h17
    · have hbne : (getByte rank3Table (getByte idx3Table (packBits z (i0 - 2) 6) * 37 + getByte idx3Table (packBits z (i0 - 2 + (p : Int)) 6)) != 17) = true := bne_iff_ne.mpr h17
      rw [hbne] at he; cases he
  have htarget := paired_rank_const_target u (fun a => (a.2, a.1))
    (fun a => getByte rank3Table (a.1 * 37 + a.2)) 17 p pos hshift hfull hmono hdiff
  have hhom : ∀ j : Int,
      let xu := getByte homZ3Table ((u j).1 * 37 + (u j).2)
      let xv := getByte homZ3Table ((u (j + 1)).1 * 37 + (u (j + 1)).2)
      let xsw := getByte homZ3Table ((u j).2 * 37 + (u j).1)
      let qu := getByte homY3Table ((u j).1 * 37 + (u j).2)
      let qv := getByte homY3Table ((u (j + 1)).1 * 37 + (u (j + 1)).2)
      xu < 28 ∧ qu < 13 ∧ mem4_8 z3OutTable xu xv = true ∧
      getMaskBit z3BitMask xu = z j ∧ xsw = getByte z3SwpTable xu ∧
      mem4_10 (if evol z 3 (j + 3) then q3Out1Table else q3Out0Table) qu qv = true := by
    intro j
    have he := hedge j
    unfold checkEdge3 at he; dsimp only at he
    rw [hfL j, hfR j, ← packBits_shift z j 6, ← packBits_shift z (j + (p : Int)) 6] at he
    rw [show j + (p : Int) + 1 = (j + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (j + 1) ≥ 37) = false := decide_eq_false (by have := (hidx (j + 1)).1; omega)
    have hlt2 : decide (idxAt (j + 1 + (p : Int)) ≥ 37) = false := decide_eq_false (by have := (hidx (j + 1 + (p : Int))).1; omega)
    have hru := htarget j
    have hrv := htarget (j + 1)
    simp only [u, idxAt] at he hlt1 hlt2 hru hrv ⊢
    rw [hev3 j, hlt1, hlt2, hru, hrv] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, gt_iff_lt, Nat.lt_irrefl,
      beq_self_eq_true, Bool.and_false, Bool.and_true] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    have hbitZ : ((getByte ws3Table (getByte idx3Table (packBits z j 6)) &&& 1) == 1) = z j := by
      have hws := (hidx j).2; dsimp only [idxAt] at hws
      rw [hws]; exact packBits_mod_two z j 6 (by decide)
    have hbitY : (evolBitsK 3 (packBits z j 7) 1 == 1) = evol z 3 (j + 3) := by
      rw [packBits_evol_k z j 3 1]
      have h0 := packBits_mod_two (evol z 3) (j + ((3 : Nat) : Int)) 1 (by decide)
      rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (packBits_lt (evol z 3) (j + ((3 : Nat) : Int)) 1)] at h0
      exact h0
    rw [← hev3 j, hbitZ, hbitY] at he
    simp only [beq_iff_eq] at he
    exact ⟨he.1.1.1.1.1, he.1.1.1.1.2, he.1.1.1.2, he.1.1.2, he.1.2, he.2⟩
  refine ⟨⟨fun j => getByte homZ3Table ((u j).1 * 37 + (u j).2),
    fun j => (hhom j).1, fun j => (hhom j).2.2.1, fun j => (hhom j).2.2.2.1,
    fun j => by dsimp only; rw [hshift j]; exact (hhom j).2.2.2.2.1⟩,
    ⟨fun j => getByte homY3Table ((u (j - 3)).1 * 37 + (u (j - 3)).2),
    fun j => (hhom (j - 3)).2.1,
    fun j => by
      have h := (hhom (j - 3)).2.2.2.2.2
      rwa [show j - 3 + 3 = j by omega, show j - 3 + 1 = j + 1 - 3 by omega] at h⟩⟩

/-! ### 3.2. `k = 4` (`W = 9, V = 8`) Rank & Quotient Homomorphism Certificates -/

private theorem idx4_valid_check :
    ∀ w : Fin 256, no010Word w.val 8 = true →
      let idx := getByte idx4Table w.val
      idx < 114 ∧ getByte ws4Table idx = w.val := by
  decide +kernel

private def checkEdge4 (i j bL bR : Nat) : Bool :=
  let wL := getByte ws4Table i
  let wR := getByte ws4Table j
  let fL := wL ||| (bL <<< 8)
  let fR := wR ||| (bR <<< 8)
  let i2 := getByte idx4Table (fL >>> 1)
  let j2 := getByte idx4Table (fR >>> 1)
  if i2 >= 114 || j2 >= 114 then true
  else if evolBitsK 4 fL 1 != evolBitsK 4 fR 1 then true
  else
    let ru := getByte rank4Table (i * 114 + j)
    let rv := getByte rank4Table (i2 * 114 + j2)
    let rsw := getByte rank4Table (j * 114 + i)
    if rv > ru then false
    else if rv == ru && rsw == ru && evolBitsK 3 fL 3 != evolBitsK 3 fR 3 && ru != 29 then false
    else if ru == 29 && rv == 29 then
      let xu := getByte homZ4Table (i * 114 + j)
      let xv := getByte homZ4Table (i2 * 114 + j2)
      let xsw := getByte homZ4Table (j * 114 + i)
      let qu := getByte homY4Table (i * 114 + j)
      let qv := getByte homY4Table (i2 * 114 + j2)
      let eb := evolBitsK 4 fL 1 == 1
      xu < 194 && qu < 106 &&
      mem4_8 z4OutTable xu xv &&
      (getMaskBit z4BitMask xu == ((wL &&& 1) == 1)) &&
      (xsw == getByte z4SwpTable xu) &&
      mem4_10 (if eb then q4Out1Table else q4Out0Table) qu qv
    else true

private def checkRow4 (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    checkEdge4 i j 0 0 && checkEdge4 i j 0 1 && checkEdge4 i j 1 0 && checkEdge4 i j 1 1 &&
    checkRow4 i j

private def checkAll4 : Nat → Bool
  | 0 => true
  | i + 1 => checkRow4 i 114 && checkAll4 i

private theorem cert_k4_ok : checkAll4 114 = true := by decide +kernel

private theorem checkAll4_sound (i j bL bR : Nat) (hi : i < 114) (hj : j < 114) (hbL : bL < 2) (hbR : bR < 2) :
    checkEdge4 i j bL bR = true := by
  have hrow : ∀ a m, checkRow4 a m = true → ∀ b < m,
      checkEdge4 a b 0 0 = true ∧ checkEdge4 a b 0 1 = true ∧
      checkEdge4 a b 1 0 = true ∧ checkEdge4 a b 1 1 = true := by
    intro a m
    induction m with
    | zero => intro _ b hb; omega
    | succ m ih =>
      intro hr b hb
      unfold checkRow4 at hr; simp only [Bool.and_eq_true] at hr
      by_cases hbm : b < m
      · exact ih hr.2 b hbm
      · have hbeq : b = m := by omega
        subst hbeq; exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2⟩
  have hall : ∀ n, checkAll4 n = true → ∀ a < n, checkRow4 a 114 = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro ha a hlt
      unfold checkAll4 at ha; simp only [Bool.and_eq_true] at ha
      by_cases han : a < n
      · exact ih ha.2 a han
      · have haeq : a = n := by omega
        subst haeq; exact ha.1
  obtain ⟨h00, h01, h10, h11⟩ := hrow i 114 (hall 114 cert_k4_ok i hi) j hj
  have hL : bL = 0 ∨ bL = 1 := by omega
  have hR : bR = 0 ∨ bR = 1 := by omega
  rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> assumption

/-- **4-Step Doubling Classification (`k4_in_C4`):**
Every `010`-free `2p`-periodic row `z` with `Period (evol z 4) p` and `¬ Period (evol z 3) p`
projects to a valid periodic self-conjugate walk in `Qz4` (`194` states) tracking `z`, and a
valid bi-infinite walk in `Qy4` (`106` states) emitting `evol z 4`. -/
theorem k4_in_C4 {z : Int → Bool} {p : Nat} (pos : 0 < p)
    (hper : Period (evol z 4) p) (hlift : Period z (2 * p))
    (hgain : ¬ Period (evol z 3) p) (hquiet : ∀ i, ¬ IsolatedBlack z i) :
    (∃ x : Int → Nat, (∀ j, x j < 194) ∧ (∀ j, mem4_8 z4OutTable (x j) (x (j + 1)) = true) ∧
      (∀ j, getMaskBit z4BitMask (x j) = z j) ∧ (∀ j, x (j + (p : Int)) = getByte z4SwpTable (x j))) ∧
    (∃ q : Int → Nat, (∀ j, q j < 106) ∧
      (∀ j, mem4_10 (if evol z 4 j then q4Out1Table else q4Out0Table) (q j) (q (j + 1)) = true)) := by
  let idxAt (j : Int) : Nat := getByte idx4Table (packBits z j 8)
  have hidx : ∀ j : Int, idxAt j < 114 ∧ getByte ws4Table (idxAt j) = packBits z j 8 := by
    intro j
    have hlt := packBits_lt z j 8
    have hq := no010Word_of_quiet z hquiet j 8
    exact idx4_valid_check ⟨packBits z j 8, hlt⟩ hq
  let u (j : Int) : Nat × Nat := (idxAt j, idxAt (j + (p : Int)))
  have hshift : ∀ j, u (j + (p : Int)) = ((u j).2, (u j).1) := by
    intro j
    simp only [u, idxAt]
    have hpack : packBits z (j + (p : Int) + (p : Int)) 8 = packBits z j 8 := by
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < 8
      · rw [testBit_packBits _ _ 8 t ht, testBit_packBits _ _ 8 t ht]
        rw [show j + (p : Int) + (p : Int) + (t : Int) = (j + (t : Int)) + ((2 * p : Nat) : Int) by omega]
        exact hlift (j + (t : Int))
      · rw [testBit_packBits_ge _ _ 8 t (by omega), testBit_packBits_ge _ _ 8 t (by omega)]
    rw [hpack]
  have hfull : ∀ j, u (j + ((2 * p : Nat) : Int)) = u j := by
    intro j
    rw [show j + ((2 * p : Nat) : Int) = (j + (p : Int)) + (p : Int) by omega, hshift, hshift]
  have hedge : ∀ j : Int, checkEdge4 (u j).1 (u j).2 (z (j + 8)).toNat (z (j + (p : Int) + 8)).toNat = true := by
    intro j
    exact checkAll4_sound _ _ _ _ (hidx j).1 (hidx (j + (p : Int))).1
      (by cases z (j + 8) <;> decide) (by cases z (j + (p : Int) + 8) <;> decide)
  have hfL : ∀ j : Int, getByte ws4Table (u j).1 ||| ((z (j + 8)).toNat <<< 8) = packBits z j 9 := by
    intro j; rw [(hidx j).2]; exact (packBits_succ_eq_or z j 8).symm
  have hfR : ∀ j : Int, getByte ws4Table (u j).2 ||| ((z (j + (p : Int) + 8)).toNat <<< 8) = packBits z (j + (p : Int)) 9 := by
    intro j; rw [(hidx (j + (p : Int))).2]; exact (packBits_succ_eq_or z (j + (p : Int)) 8).symm
  have hev4 : ∀ j : Int, evolBitsK 4 (packBits z j 9) 1 = evolBitsK 4 (packBits z (j + (p : Int)) 9) 1 := by
    intro j
    rw [packBits_evol_k z j 4 1, packBits_evol_k z (j + (p : Int)) 4 1]
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < 1
    · rw [testBit_packBits _ _ 1 t ht, testBit_packBits _ _ 1 t ht]
      rw [show j + (p : Int) + ((4 : Nat) : Int) + (t : Int) = (j + ((4 : Nat) : Int) + (t : Int)) + (p : Int) by omega]
      exact (hper (j + ((4 : Nat) : Int) + (t : Int))).symm
    · rw [testBit_packBits_ge _ _ 1 t (by omega), testBit_packBits_ge _ _ 1 t (by omega)]
  have hmono : ∀ j : Int, getByte rank4Table ((u (j + 1)).1 * 114 + (u (j + 1)).2) ≤
      getByte rank4Table ((u j).1 * 114 + (u j).2) := by
    intro j
    have he := hedge j
    unfold checkEdge4 at he; dsimp only at he
    rw [hfL j, hfR j, ← packBits_shift z j 8, ← packBits_shift z (j + (p : Int)) 8] at he
    rw [show j + (p : Int) + 1 = (j + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (j + 1) ≥ 114) = false := decide_eq_false (by have := (hidx (j + 1)).1; omega)
    have hlt2 : decide (idxAt (j + 1 + (p : Int)) ≥ 114) = false := decide_eq_false (by have := (hidx (j + 1 + (p : Int))).1; omega)
    simp only [u, idxAt] at he hlt1 hlt2 ⊢
    rw [hev4 j, hlt1, hlt2] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    split at he
    · cases he
    · omega
  have hdiff : ∃ j₀ : Int,
      getByte rank4Table ((u (j₀ + 1)).1 * 114 + (u (j₀ + 1)).2) = getByte rank4Table ((u j₀).1 * 114 + (u j₀).2) →
      getByte rank4Table ((u j₀).2 * 114 + (u j₀).1) = getByte rank4Table ((u j₀).1 * 114 + (u j₀).2) →
      getByte rank4Table ((u j₀).1 * 114 + (u j₀).2) = 29 := by
    obtain ⟨i0, hi0⟩ := Classical.not_forall.mp hgain
    refine ⟨i0 - 3, ?_⟩
    intro hreq hsw
    have he := hedge (i0 - 3)
    unfold checkEdge4 at he; dsimp only at he
    rw [hfL, hfR, ← packBits_shift z (i0 - 3) 8, ← packBits_shift z (i0 - 3 + (p : Int)) 8] at he
    rw [show i0 - 3 + (p : Int) + 1 = (i0 - 3 + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (i0 - 3 + 1) ≥ 114) = false := decide_eq_false (by have := (hidx (i0 - 3 + 1)).1; omega)
    have hlt2 : decide (idxAt (i0 - 3 + 1 + (p : Int)) ≥ 114) = false := decide_eq_false (by have := (hidx (i0 - 3 + 1 + (p : Int))).1; omega)
    have hne3 : (evolBitsK 3 (packBits z (i0 - 3) 9) 3 != evolBitsK 3 (packBits z (i0 - 3 + (p : Int)) 9) 3) = true := by
      rw [bne_iff_ne]
      intro heq
      rw [packBits_evol_k z (i0 - 3) 3 3, packBits_evol_k z (i0 - 3 + (p : Int)) 3 3] at heq
      have ht0 := congrArg (fun n => n.testBit 0) heq
      rw [testBit_packBits _ _ 3 0 (by decide), testBit_packBits _ _ 3 0 (by decide)] at ht0
      rw [show i0 - 3 + ((3 : Nat) : Int) + ((0 : Nat) : Int) = i0 by omega,
          show i0 - 3 + (p : Int) + ((3 : Nat) : Int) + ((0 : Nat) : Int) = i0 + (p : Int) by omega] at ht0
      exact hi0 ht0.symm
    simp only [u, idxAt] at he hlt1 hlt2 hreq hsw ⊢
    rw [hev4 (i0 - 3), hlt1, hlt2] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    rw [hreq, hsw, hne3] at he
    have hgt : ¬ (getByte rank4Table (getByte idx4Table (packBits z (i0 - 3) 8) * 114 + getByte idx4Table (packBits z (i0 - 3 + (p : Int)) 8)) >
                  getByte rank4Table (getByte idx4Table (packBits z (i0 - 3) 8) * 114 + getByte idx4Table (packBits z (i0 - 3 + (p : Int)) 8))) := by omega
    simp only [hgt, ↓reduceIte, beq_self_eq_true, Bool.true_and] at he
    by_cases h29 : getByte rank4Table (getByte idx4Table (packBits z (i0 - 3) 8) * 114 + getByte idx4Table (packBits z (i0 - 3 + (p : Int)) 8)) = 29
    · exact h29
    · have hbne : (getByte rank4Table (getByte idx4Table (packBits z (i0 - 3) 8) * 114 + getByte idx4Table (packBits z (i0 - 3 + (p : Int)) 8)) != 29) = true := bne_iff_ne.mpr h29
      rw [hbne] at he; cases he
  have htarget := paired_rank_const_target u (fun a => (a.2, a.1))
    (fun a => getByte rank4Table (a.1 * 114 + a.2)) 29 p pos hshift hfull hmono hdiff
  have hhom : ∀ j : Int,
      let xu := getByte homZ4Table ((u j).1 * 114 + (u j).2)
      let xv := getByte homZ4Table ((u (j + 1)).1 * 114 + (u (j + 1)).2)
      let xsw := getByte homZ4Table ((u j).2 * 114 + (u j).1)
      let qu := getByte homY4Table ((u j).1 * 114 + (u j).2)
      let qv := getByte homY4Table ((u (j + 1)).1 * 114 + (u (j + 1)).2)
      xu < 194 ∧ qu < 106 ∧ mem4_8 z4OutTable xu xv = true ∧
      getMaskBit z4BitMask xu = z j ∧ xsw = getByte z4SwpTable xu ∧
      mem4_10 (if evol z 4 (j + 4) then q4Out1Table else q4Out0Table) qu qv = true := by
    intro j
    have he := hedge j
    unfold checkEdge4 at he; dsimp only at he
    rw [hfL j, hfR j, ← packBits_shift z j 8, ← packBits_shift z (j + (p : Int)) 8] at he
    rw [show j + (p : Int) + 1 = (j + 1) + (p : Int) by omega] at he
    have hlt1 : decide (idxAt (j + 1) ≥ 114) = false := decide_eq_false (by have := (hidx (j + 1)).1; omega)
    have hlt2 : decide (idxAt (j + 1 + (p : Int)) ≥ 114) = false := decide_eq_false (by have := (hidx (j + 1 + (p : Int))).1; omega)
    have hru := htarget j
    have hrv := htarget (j + 1)
    simp only [u, idxAt] at he hlt1 hlt2 hru hrv ⊢
    rw [hev4 j, hlt1, hlt2, hru, hrv] at he
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, gt_iff_lt, Nat.lt_irrefl,
      beq_self_eq_true, Bool.and_false, Bool.and_true] at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    have hbitZ : ((getByte ws4Table (getByte idx4Table (packBits z j 8)) &&& 1) == 1) = z j := by
      have hws := (hidx j).2; dsimp only [idxAt] at hws
      rw [hws]; exact packBits_mod_two z j 8 (by decide)
    have hbitY : (evolBitsK 4 (packBits z j 9) 1 == 1) = evol z 4 (j + 4) := by
      rw [packBits_evol_k z j 4 1]
      have h0 := packBits_mod_two (evol z 4) (j + ((4 : Nat) : Int)) 1 (by decide)
      rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (packBits_lt (evol z 4) (j + ((4 : Nat) : Int)) 1)] at h0
      exact h0
    rw [← hev4 j, hbitZ, hbitY] at he
    simp only [beq_iff_eq] at he
    exact ⟨he.1.1.1.1.1, he.1.1.1.1.2, he.1.1.1.2, he.1.1.2, he.1.2, he.2⟩
  refine ⟨⟨fun j => getByte homZ4Table ((u j).1 * 114 + (u j).2),
    fun j => (hhom j).1, fun j => (hhom j).2.2.1, fun j => (hhom j).2.2.2.1,
    fun j => by dsimp only; rw [hshift j]; exact (hhom j).2.2.2.2.1⟩,
    ⟨fun j => getByte homY4Table ((u (j - 4)).1 * 114 + (u (j - 4)).2),
    fun j => (hhom (j - 4)).2.1,
    fun j => by
      have h := (hhom (j - 4)).2.2.2.2.2
      rwa [show j - 4 + 4 = j by omega, show j - 4 + 1 = j + 1 - 4 by omega] at h⟩⟩

/-! ### 3.3. Five `die`-Certificate Gap Exclusions: `(3,3)`, `(3,4)`, `(4,3)`, `(4,4)`, `(3,5)` -/

private theorem inZ3_ok : checkInZ 28 z3OutTable z3InTable 28 = true := by decide +kernel
private theorem inZ4_ok : checkInZ 194 z4OutTable z4InTable 194 = true := by decide +kernel
private theorem inQ3_0_ok : checkInQ 13 q3Out0Table q3In0Table 13 = true := by decide +kernel
private theorem inQ3_1_ok : checkInQ 13 q3Out1Table q3In1Table 13 = true := by decide +kernel
private theorem inQ4_0_ok : checkInQ 106 q4Out0Table q4In0Table 106 = true := by decide +kernel
private theorem inQ4_1_ok : checkInQ 106 q4Out1Table q4In1Table 106 = true := by decide +kernel
private theorem inQ5_0_ok : checkInQ 351 q5Out0Table q5In0Table 351 = true := by decide +kernel
private theorem inQ5_1_ok : checkInQ 351 q5Out1Table q5In1Table 351 = true := by decide +kernel

private theorem cert_die33_ok :
    checkDieAll 28 13 z3OutTable z3InTable z3BitMask z3SwpTable
      q3Out0Table q3Out1Table q3In0Table q3In1Table die33Table md33Table 28 = true := by decide +kernel

private theorem cert_die34_ok :
    checkDieAll 28 106 z3OutTable z3InTable z3BitMask z3SwpTable
      q4Out0Table q4Out1Table q4In0Table q4In1Table die34Table md34Table 28 = true := by decide +kernel

private theorem cert_die43_ok :
    checkDieAll 194 13 z4OutTable z4InTable z4BitMask z4SwpTable
      q3Out0Table q3Out1Table q3In0Table q3In1Table die43Table md43Table 194 = true := by decide +kernel

private theorem cert_die44_ok :
    checkDieAll 194 106 z4OutTable z4InTable z4BitMask z4SwpTable
      q4Out0Table q4Out1Table q4In0Table q4In1Table die44Table md44Table 194 = true := by decide +kernel

private theorem cert_die35_ok :
    checkDieAll 28 351 z3OutTable z3InTable z3BitMask z3SwpTable
      q5Out0Table q5Out1Table q5In0Table q5In1Table die35Table md35Table 28 = true := by decide +kernel

private theorem idx10_valid_check :
    ∀ w : Fin 1024, no010Word w.val 10 = true →
      let idx := get10 idx10Table w.val
      idx < 351 ∧ get10 ws10Table idx = w.val := by
  decide +kernel

private def checkQ5Edges : Nat → Bool
  | 0 => true
  | i + 1 =>
    let w := get10 ws10Table i
    let chk (b : Nat) :=
      let wf := w ||| (b <<< 10)
      let i2 := get10 idx10Table (wf >>> 1)
      if i2 >= 351 then true
      else mem4_10 (if evolBitsK 5 wf 1 == 1 then q5Out1Table else q5Out0Table) i i2
    chk 0 && chk 1 && checkQ5Edges i

private theorem cert_q5_edges_ok : checkQ5Edges 351 = true := by decide +kernel

private theorem checkQ5Edges_sound (i b : Nat) (hi : i < 351) (hb : b < 2) :
    let w := get10 ws10Table i
    let wf := w ||| (b <<< 10)
    let i2 := get10 idx10Table (wf >>> 1)
    i2 < 351 → mem4_10 (if evolBitsK 5 wf 1 == 1 then q5Out1Table else q5Out0Table) i i2 = true := by
  have hall : ∀ n, checkQ5Edges n = true → ∀ a < n,
      (let w := get10 ws10Table a
       (let wf := w ||| (0 <<< 10); let i2 := get10 idx10Table (wf >>> 1);
        i2 < 351 → mem4_10 (if evolBitsK 5 wf 1 == 1 then q5Out1Table else q5Out0Table) a i2 = true) ∧
       (let wf := w ||| (1 <<< 10); let i2 := get10 idx10Table (wf >>> 1);
        i2 < 351 → mem4_10 (if evolBitsK 5 wf 1 == 1 then q5Out1Table else q5Out0Table) a i2 = true)) := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro hc a ha
      unfold checkQ5Edges at hc; simp only [Bool.and_eq_true] at hc
      by_cases han : a < n
      · exact ih hc.2 a han
      · have haeq : a = n := by omega
        subst a
        refine ⟨?_, ?_⟩
        · dsimp only; intro hlt; have h0 := hc.1.1; have hge : ¬ (get10 idx10Table ((get10 ws10Table n ||| (0 <<< 10)) >>> 1) ≥ 351) := by omega
          simp only [hge, ↓reduceIte] at h0; exact h0
        · dsimp only; intro hlt; have h1 := hc.1.2; have hge : ¬ (get10 idx10Table ((get10 ws10Table n ||| (1 <<< 10)) >>> 1) ≥ 351) := by omega
          simp only [hge, ↓reduceIte] at h1; exact h1
  obtain ⟨h0, h1⟩ := hall 351 cert_q5_edges_ok i hi
  have h01 : b = 0 ∨ b = 1 := by omega
  rcases h01 with rfl | rfl
  · exact h0
  · exact h1

/-- No consecutive `(3, 3)` doubling gaps exist for any periodic row. -/
theorem no_gap_3_3 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 3 = y)
    (hper0 : Period (evol y 3) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 2) p) (hq1 : ∀ i, ¬ IsolatedBlack y i)
    (hlift2 : Period z (4 * p)) (hgain2 : ¬ Period (evol z 2) (2 * p))
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨⟨x, hxLt, hxE, hxB, hxSw⟩, _⟩ := k3_in_C3 pos hper0 hlift1 hgain1 hq1
  obtain ⟨_, ⟨q, hqLt, hqE⟩⟩ := k3_in_C3 (Nat.mul_pos (by decide) pos)
    (by rwa [heq]) (by rwa [show 2 * (2 * p) = 4 * p by omega]) hgain2 hq2
  exact die_cert_contradiction (by decide) (by decide) inZ3_ok inQ3_0_ok inQ3_1_ok cert_die33_ok
    x q p hxLt hqLt hxE (fun j => by rw [hxB j, ← heq]; exact hqE j) hxSw

/-- No consecutive `(3, 4)` doubling gaps exist for any periodic row. -/
theorem no_gap_3_4 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 4 = y)
    (hper0 : Period (evol y 3) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 2) p) (hq1 : ∀ i, ¬ IsolatedBlack y i)
    (hlift2 : Period z (4 * p)) (hgain2 : ¬ Period (evol z 3) (2 * p))
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨⟨x, hxLt, hxE, hxB, hxSw⟩, _⟩ := k3_in_C3 pos hper0 hlift1 hgain1 hq1
  obtain ⟨_, ⟨q, hqLt, hqE⟩⟩ := k4_in_C4 (Nat.mul_pos (by decide) pos)
    (by rwa [heq]) (by rwa [show 2 * (2 * p) = 4 * p by omega]) hgain2 hq2
  exact die_cert_contradiction (by decide) (by decide) inZ3_ok inQ4_0_ok inQ4_1_ok cert_die34_ok
    x q p hxLt hqLt hxE (fun j => by rw [hxB j, ← heq]; exact hqE j) hxSw

/-- No consecutive `(4, 3)` doubling gaps exist for any periodic row. -/
theorem no_gap_4_3 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 3 = y)
    (hper0 : Period (evol y 4) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 3) p) (hq1 : ∀ i, ¬ IsolatedBlack y i)
    (hlift2 : Period z (4 * p)) (hgain2 : ¬ Period (evol z 2) (2 * p))
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨⟨x, hxLt, hxE, hxB, hxSw⟩, _⟩ := k4_in_C4 pos hper0 hlift1 hgain1 hq1
  obtain ⟨_, ⟨q, hqLt, hqE⟩⟩ := k3_in_C3 (Nat.mul_pos (by decide) pos)
    (by rwa [heq]) (by rwa [show 2 * (2 * p) = 4 * p by omega]) hgain2 hq2
  exact die_cert_contradiction (by decide) (by decide) inZ4_ok inQ3_0_ok inQ3_1_ok cert_die43_ok
    x q p hxLt hqLt hxE (fun j => by rw [hxB j, ← heq]; exact hqE j) hxSw

/-- No consecutive `(4, 4)` doubling gaps exist for any periodic row. -/
theorem no_gap_4_4 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 4 = y)
    (hper0 : Period (evol y 4) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 3) p) (hq1 : ∀ i, ¬ IsolatedBlack y i)
    (hlift2 : Period z (4 * p)) (hgain2 : ¬ Period (evol z 3) (2 * p))
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨⟨x, hxLt, hxE, hxB, hxSw⟩, _⟩ := k4_in_C4 pos hper0 hlift1 hgain1 hq1
  obtain ⟨_, ⟨q, hqLt, hqE⟩⟩ := k4_in_C4 (Nat.mul_pos (by decide) pos)
    (by rwa [heq]) (by rwa [show 2 * (2 * p) = 4 * p by omega]) hgain2 hq2
  exact die_cert_contradiction (by decide) (by decide) inZ4_ok inQ4_0_ok inQ4_1_ok cert_die44_ok
    x q p hxLt hqLt hxE (fun j => by rw [hxB j, ← heq]; exact hqE j) hxSw

/-- **Stronger `(3, 5)` Exclusion (`no_gap_3_5`):**
No `010`-free `2p`-periodic row `y` with a 3-step doubling gap (`Period (evol y 3) p`,
`¬ Period (evol y 2) p`) admits ANY 5-step `010`-free preimage `z` (`evol z 5 = y`),
even without assuming periodicity or doubling on `z`! -/
theorem no_gap_3_5 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 5 = y)
    (hper0 : Period (evol y 3) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 2) p) (hq1 : ∀ i, ¬ IsolatedBlack y i)
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨⟨x, hxLt, hxE, hxB, hxSw⟩, _⟩ := k3_in_C3 pos hper0 hlift1 hgain1 hq1
  let q (j : Int) : Nat := get10 idx10Table (packBits z (j - 5) 10)
  have hqIdx : ∀ j : Int, q j < 351 ∧ get10 ws10Table (q j) = packBits z (j - 5) 10 := by
    intro j
    exact idx10_valid_check ⟨packBits z (j - 5) 10, packBits_lt z (j - 5) 10⟩ (no010Word_of_quiet z hq2 (j - 5) 10)
  have hqE : ∀ j : Int, mem4_10 (if getMaskBit z3BitMask (x j) then q5Out1Table else q5Out0Table) (q j) (q (j + 1)) = true := by
    intro j
    have hstep := checkQ5Edges_sound (q j) (z (j - 5 + ((10 : Nat) : Int))).toNat (hqIdx j).1 (by cases z (j - 5 + ((10 : Nat) : Int)) <;> decide)
    dsimp only at hstep
    rw [(hqIdx j).2, ← packBits_succ_eq_or z (j - 5) 10, ← packBits_shift z (j - 5) 10,
        show j - 5 + 1 = j + 1 - 5 by omega] at hstep
    have hbit : (evolBitsK 5 (packBits z (j - 5) 11) 1 == 1) = getMaskBit z3BitMask (x j) := by
      rw [packBits_evol_k z (j - 5) 5 1, show j - 5 + ((5 : Nat) : Int) = j by omega, heq, hxB j]
      have h0 := packBits_mod_two y j 1 (by decide)
      rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (packBits_lt y j 1)] at h0
      exact h0
    rw [hbit] at hstep
    exact hstep (hqIdx (j + 1)).1
  exact die_cert_contradiction (by decide) (by decide) inZ3_ok inQ5_0_ok inQ5_1_ok cert_die35_ok
    x q p hxLt (fun j => (hqIdx j).1) hxE hqE hxSw

/-! ### 3.4. `(5, 3)` Exclusion via 11-Step Word-Mask on `Qy3` (`13` States) & 45-Word Rank Table -/

/-- Compute bitmask of `L`-bit words reachable ending at state `q < 13` of `Qy3`. -/
private def q3WordMask : Nat → Nat → Nat
  | 0, _ => 1
  | step + 1, q =>
    let p0 := get10 q3In0Table q
    let p1 := get10 q3In1Table q
    let m0 := if p0 == 1023 then 0 else q3WordMask step p0
    let m1 := if p1 == 1023 then 0 else (q3WordMask step p1) <<< (1 <<< step)
    m0 ||| m1

/-- Every `L`-bit word emitted by an `L`-step walk in `Qy3` has its bit set in `q3WordMask L (q (j + L))`. -/
private theorem q3WordMask_sound (q : Int → Nat) (y : Int → Bool)
    (hqLt : ∀ i, q i < 13)
    (hqE : ∀ i, mem4_10 (if y i then q3Out1Table else q3Out0Table) (q i) (q (i + 1)) = true)
    (j : Int) : ∀ L : Nat, (q3WordMask L (q (j + (L : Int)))).testBit (packBits y j L) = true := by
  intro L
  induction L with
  | zero => unfold q3WordMask packBits; decide
  | succ L ih =>
    unfold q3WordMask packBits
    dsimp only
    rw [Nat.testBit_or]
    have he := hqE (j + (L : Int))
    rw [show j + (L : Int) + 1 = j + ((L + 1 : Nat) : Int) by omega] at he
    have hprev_lt := hqLt (j + (L : Int))
    have hnxt_lt := hqLt (j + ((L + 1 : Nat) : Int))
    have hne : q (j + (L : Int)) ≠ 1023 := by omega
    cases hy : y (j + (L : Int))
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at he ⊢
      have hin := checkInQ_sound inQ3_0_ok hprev_lt (by omega) he
      rw [hin]
      simp only [beq_iff_eq, hne, ↓reduceIte, ih, Bool.true_or]
    · simp only [hy, ↓reduceIte] at he ⊢
      have hin := checkInQ_sound inQ3_1_ok hprev_lt (by omega) he
      rw [hin]
      simp only [beq_iff_eq, hne, ↓reduceIte, Nat.testBit_shiftLeft]
      have hsh : 1 <<< L = 2 ^ L := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hsh]
      have hge : 2 ^ L ≤ packBits y j L + 2 ^ L := by omega
      rw [decide_eq_true hge, Bool.true_and, Nat.add_sub_cancel, ih, Bool.or_true]

private theorem q3WordMask_11_subset :
    ∀ q : Fin 13, q3WordMask 11 q.val &&& mask11C3 = q3WordMask 11 q.val := by
  decide +kernel

private theorem mask11C3_idx_ok :
    ∀ w : Fin 2048, getMaskBit mask11C3 w.val = true →
      let p := w.val &&& 1023
      let s := w.val >>> 1
      let i1 := getByte idx53Table p
      let i2 := getByte idx53Table s
      i1 < 45 ∧ get10 ws53Table i1 = p ∧ i2 < 45 ∧ get10 ws53Table i2 = s := by
  decide +kernel

private def checkEdge53 (i j bL bR : Nat) : Bool :=
  let wL := get10 ws53Table i
  let wR := get10 ws53Table j
  let fL := wL ||| (bL <<< 10)
  let fR := wR ||| (bR <<< 10)
  if !getMaskBit mask11C3 fL || !getMaskBit mask11C3 fR then true
  else if evolBitsK 5 fL 1 != evolBitsK 5 fR 1 then true
  else
    let i2 := getByte idx53Table (fL >>> 1)
    let j2 := getByte idx53Table (fR >>> 1)
    let ru := getByte rank53Table (i * 45 + j)
    let rv := getByte rank53Table (i2 * 45 + j2)
    let rsw := getByte rank53Table (j * 45 + i)
    if rv > ru then false
    else if rv == ru && rsw == ru && evolBitsK 4 fL 3 != evolBitsK 4 fR 3 then false
    else true

private def checkRow53 (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    checkEdge53 i j 0 0 && checkEdge53 i j 0 1 && checkEdge53 i j 1 0 && checkEdge53 i j 1 1 &&
    checkRow53 i j

private def checkAll53 : Nat → Bool
  | 0 => true
  | i + 1 => checkRow53 i 45 && checkAll53 i

private theorem cert_53_ok : checkAll53 45 = true := by decide +kernel

private theorem checkAll53_sound (i j bL bR : Nat) (hi : i < 45) (hj : j < 45) (hbL : bL < 2) (hbR : bR < 2) :
    checkEdge53 i j bL bR = true := by
  have hrow : ∀ a m, checkRow53 a m = true → ∀ b < m,
      checkEdge53 a b 0 0 = true ∧ checkEdge53 a b 0 1 = true ∧
      checkEdge53 a b 1 0 = true ∧ checkEdge53 a b 1 1 = true := by
    intro a m
    induction m with
    | zero => intro _ b hb; omega
    | succ m ih =>
      intro hr b hb
      unfold checkRow53 at hr; simp only [Bool.and_eq_true] at hr
      by_cases hbm : b < m
      · exact ih hr.2 b hbm
      · have hbeq : b = m := by omega
        subst hbeq; exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2⟩
  have hall : ∀ n, checkAll53 n = true → ∀ a < n, checkRow53 a 45 = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
      intro ha a hlt
      unfold checkAll53 at ha; simp only [Bool.and_eq_true] at ha
      by_cases han : a < n
      · exact ih ha.2 a han
      · have haeq : a = n := by omega
        subst haeq; exact ha.1
  obtain ⟨h00, h01, h10, h11⟩ := hrow i 45 (hall 45 cert_53_ok i hi) j hj
  have hL : bL = 0 ∨ bL = 1 := by omega
  have hR : bR = 0 ∨ bR = 1 := by omega
  rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> assumption

private theorem rank53_lt_255 : ∀ k : Fin 2025, getByte rank53Table k.val < 255 := by
  decide +kernel

/-- No consecutive `(5, 3)` doubling gaps exist for any periodic row. -/
theorem no_gap_5_3 {y z : Int → Bool} {p : Nat} (pos : 0 < p)
    (heq : evol z 3 = y)
    (hper0 : Period (evol y 5) p) (hlift1 : Period y (2 * p))
    (hgain1 : ¬ Period (evol y 4) p)
    (hlift2 : Period z (4 * p)) (hgain2 : ¬ Period (evol z 2) (2 * p))
    (hq2 : ∀ i, ¬ IsolatedBlack z i) : False := by
  obtain ⟨_, ⟨q, hqLt, hqE⟩⟩ := k3_in_C3 (Nat.mul_pos (by decide) pos)
    (by rwa [heq]) (by rwa [show 2 * (2 * p) = 4 * p by omega]) hgain2 hq2
  have hqEy : ∀ j, mem4_10 (if y j then q3Out1Table else q3Out0Table) (q j) (q (j + 1)) = true :=
    fun j => by rw [← heq]; exact hqE j
  have hmask11 : ∀ j : Int, getMaskBit mask11C3 (packBits y j 11) = true := by
    intro j
    have hbit := q3WordMask_sound q y hqLt hqEy j 11
    have hsub := q3WordMask_11_subset ⟨q (j + (11 : Nat)), hqLt _⟩
    have htb := congrArg (fun n => n.testBit (packBits y j 11)) hsub
    rw [Nat.testBit_and, hbit, Bool.true_and] at htb
    unfold getMaskBit
    rw [Nat.and_one_is_mod]
    have htb0 : (mask11C3 >>> packBits y j 11).testBit 0 = true := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]; exact htb
    rw [Nat.testBit_zero] at htb0
    have h01 : (mask11C3 >>> packBits y j 11) % 2 = 0 ∨ (mask11C3 >>> packBits y j 11) % 2 = 1 := by omega
    rcases h01 with h | h <;> rw [h] at htb0 ⊢ <;> first | exact htb0 | decide
  have hpack10 : ∀ j : Int, packBits y j 11 &&& 1023 = packBits y j 10 := by
    intro j
    rw [packBits_succ_eq_or y j 10, Nat.and_two_pow_sub_one_eq_mod (n := 10)]
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_mod_two_pow]
    by_cases ht : t < 10
    · rw [decide_eq_true ht, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge : ¬ (10 ≤ t) := by omega
      simp [hge]
    · rw [decide_eq_false ht, Bool.false_and, testBit_packBits_ge y j 10 t (by omega)]
  let idxAt (j : Int) : Nat := getByte idx53Table (packBits y j 10)
  have hidx : ∀ j : Int, idxAt j < 45 ∧ get10 ws53Table (idxAt j) = packBits y j 10 := by
    intro j
    have hm := mask11C3_idx_ok ⟨packBits y j 11, packBits_lt y j 11⟩ (hmask11 j)
    dsimp only at hm
    rw [hpack10 j] at hm
    exact ⟨hm.1, hm.2.1⟩
  let u (j : Int) : Nat × Nat := (idxAt j, idxAt (j + (p : Int)))
  have hshift : ∀ j, u (j + (p : Int)) = ((u j).2, (u j).1) := by
    intro j; simp only [u, idxAt]
    have hpack : packBits y (j + (p : Int) + (p : Int)) 10 = packBits y j 10 := by
      apply Nat.eq_of_testBit_eq; intro t
      by_cases ht : t < 10
      · rw [testBit_packBits _ _ 10 t ht, testBit_packBits _ _ 10 t ht]
        rw [show j + (p : Int) + (p : Int) + (t : Int) = (j + (t : Int)) + ((2 * p : Nat) : Int) by omega]
        exact hlift1 (j + (t : Int))
      · rw [testBit_packBits_ge _ _ 10 t (by omega), testBit_packBits_ge _ _ 10 t (by omega)]
    rw [hpack]
  have hfull : ∀ j, u (j + ((2 * p : Nat) : Int)) = u j := by
    intro j; rw [show j + ((2 * p : Nat) : Int) = (j + (p : Int)) + (p : Int) by omega, hshift, hshift]
  have hedge : ∀ j : Int, checkEdge53 (u j).1 (u j).2 (y (j + 10)).toNat (y (j + (p : Int) + 10)).toNat = true := by
    intro j
    exact checkAll53_sound _ _ _ _ (hidx j).1 (hidx (j + (p : Int))).1
      (by cases y (j + 10) <;> decide) (by cases y (j + (p : Int) + 10) <;> decide)
  have hfL : ∀ j : Int, get10 ws53Table (u j).1 ||| ((y (j + 10)).toNat <<< 10) = packBits y j 11 := by
    intro j; rw [(hidx j).2]; exact (packBits_succ_eq_or y j 10).symm
  have hfR : ∀ j : Int, get10 ws53Table (u j).2 ||| ((y (j + (p : Int) + 10)).toNat <<< 10) = packBits y (j + (p : Int)) 11 := by
    intro j; rw [(hidx (j + (p : Int))).2]; exact (packBits_succ_eq_or y (j + (p : Int)) 10).symm
  have hev5 : ∀ j : Int, evolBitsK 5 (packBits y j 11) 1 = evolBitsK 5 (packBits y (j + (p : Int)) 11) 1 := by
    intro j
    rw [packBits_evol_k y j 5 1, packBits_evol_k y (j + (p : Int)) 5 1]
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < 1
    · rw [testBit_packBits _ _ 1 t ht, testBit_packBits _ _ 1 t ht]
      rw [show j + (p : Int) + ((5 : Nat) : Int) + (t : Int) = (j + ((5 : Nat) : Int) + (t : Int)) + (p : Int) by omega]
      exact (hper0 (j + ((5 : Nat) : Int) + (t : Int))).symm
    · rw [testBit_packBits_ge _ _ 1 t (by omega), testBit_packBits_ge _ _ 1 t (by omega)]
  have hmono : ∀ j : Int, getByte rank53Table ((u (j + 1)).1 * 45 + (u (j + 1)).2) ≤
      getByte rank53Table ((u j).1 * 45 + (u j).2) := by
    intro j
    have he := hedge j
    unfold checkEdge53 at he; dsimp only at he
    rw [hfL j, hfR j, ← packBits_shift y j 10, ← packBits_shift y (j + (p : Int)) 10] at he
    rw [show j + (p : Int) + 1 = (j + 1) + (p : Int) by omega] at he
    simp only [u, idxAt] at he ⊢
    rw [hmask11 j, hmask11 (j + (p : Int)), hev5 j] at he
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    split at he
    · cases he
    · omega
  have hdiff : ∃ j₀ : Int,
      getByte rank53Table ((u (j₀ + 1)).1 * 45 + (u (j₀ + 1)).2) = getByte rank53Table ((u j₀).1 * 45 + (u j₀).2) →
      getByte rank53Table ((u j₀).2 * 45 + (u j₀).1) = getByte rank53Table ((u j₀).1 * 45 + (u j₀).2) →
      getByte rank53Table ((u j₀).1 * 45 + (u j₀).2) = 255 := by
    obtain ⟨i0, hi0⟩ := Classical.not_forall.mp hgain1
    refine ⟨i0 - 4, ?_⟩
    intro hreq hsw
    have he := hedge (i0 - 4)
    unfold checkEdge53 at he; dsimp only at he
    rw [hfL, hfR, ← packBits_shift y (i0 - 4) 10, ← packBits_shift y (i0 - 4 + (p : Int)) 10] at he
    rw [show i0 - 4 + (p : Int) + 1 = (i0 - 4 + 1) + (p : Int) by omega] at he
    have hne4 : (evolBitsK 4 (packBits y (i0 - 4) 11) 3 != evolBitsK 4 (packBits y (i0 - 4 + (p : Int)) 11) 3) = true := by
      rw [bne_iff_ne]
      intro heq'
      rw [packBits_evol_k y (i0 - 4) 4 3, packBits_evol_k y (i0 - 4 + (p : Int)) 4 3] at heq'
      have ht0 := congrArg (fun n => n.testBit 0) heq'
      rw [testBit_packBits _ _ 3 0 (by decide), testBit_packBits _ _ 3 0 (by decide)] at ht0
      rw [show i0 - 4 + ((4 : Nat) : Int) + ((0 : Nat) : Int) = i0 by omega,
          show i0 - 4 + (p : Int) + ((4 : Nat) : Int) + ((0 : Nat) : Int) = i0 + (p : Int) by omega] at ht0
      exact hi0 ht0.symm
    simp only [u, idxAt] at he hreq hsw ⊢
    rw [hmask11 (i0 - 4), hmask11 (i0 - 4 + (p : Int)), hev5 (i0 - 4)] at he
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] at he
    rw [hreq, hsw, hne4] at he
    have hgt : ¬ (getByte rank53Table (getByte idx53Table (packBits y (i0 - 4) 10) * 45 + getByte idx53Table (packBits y (i0 - 4 + (p : Int)) 10)) >
                  getByte rank53Table (getByte idx53Table (packBits y (i0 - 4) 10) * 45 + getByte idx53Table (packBits y (i0 - 4 + (p : Int)) 10))) := by omega
    simp only [hgt, ↓reduceIte, beq_self_eq_true, Bool.true_and] at he
    cases he
  have h255 := paired_rank_const_target u (fun a => (a.2, a.1))
    (fun a => getByte rank53Table (a.1 * 45 + a.2)) 255 p pos hshift hfull hmono hdiff 0
  have hlt255 := rank53_lt_255 ⟨(u 0).1 * 45 + (u 0).2, by
    have h1 : (u 0).1 < 45 := (hidx 0).1
    have h2 : (u 0).2 < 45 := (hidx (0 + (p : Int))).1
    have hle : (u 0).1 * 45 ≤ 44 * 45 := Nat.mul_le_mul_right 45 (by omega)
    omega⟩
  dsimp only at hlt255
  omega

/-! ## Section 4: Main Theorems — `period_nine_step` and `nine_step_ancestor` -/

private theorem period_image {x : Int → Bool} {p : Nat} (hper : Period x p) : Period (evol x 1) p := by
  intro i
  change rule (x (i + (p : Int) - 1)) (x (i + (p : Int))) (x (i + (p : Int) + 1)) =
         rule (x (i - 1)) (x i) (x (i + 1))
  have h1 := hper (i - 1); have h2 := hper i; have h3 := hper (i + 1)
  rw [show i - 1 + (p : Int) = i + (p : Int) - 1 by omega] at h1
  rw [show i + 1 + (p : Int) = i + (p : Int) + 1 by omega] at h3
  rw [h1, h2, h3]

private theorem period_evol {x : Int → Bool} {p : Nat} (hper : Period x p) (t : Nat) :
    Period (evol x t) p := by
  induction t with
  | zero => exact hper
  | succ t ih => exact period_image ih

private theorem period_double_of_per {x : Int → Bool} {p : Nat} (hper : Period x p) :
    Period x (2 * p) := by
  intro i
  rw [show i + ((2 * p : Nat) : Int) = (i + (p : Int)) + (p : Int) by omega, hper, hper]

private theorem nonconstant_evol_before {x : Int → Bool} {t : Nat} (h : Nonconstant (evol x t)) :
    Nonconstant x := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (nonconstant_before h)

private theorem exists_white_of_nonconstant {x : Int → Bool} (h : Nonconstant x) :
    ∃ j, x j = false := by
  obtain ⟨i, j, hne⟩ := h
  cases hi : x i
  · exact ⟨i, hi⟩
  · cases hj : x j
    · exact ⟨j, hj⟩
    · exact (hne (hi.trans hj.symm)).elim

private theorem exists_black_of_nonconstant {x : Int → Bool} (h : Nonconstant x) :
    ∃ j, x j = true := by
  obtain ⟨i, j, hne⟩ := h
  cases hi : x i
  · cases hj : x j
    · exact (hne (hi.trans hj.symm)).elim
    · exact ⟨j, hj⟩
  · exact ⟨i, hi⟩

private theorem quiet_of_gain {x : Int → Bool} {p : Nat} (pos : 0 < p)
    (hper : Period (evol x 1) p) (hgain : ¬ Period x p) :
    ∀ i, ¬ IsolatedBlack (evol x 1) i := by
  intro i hm
  exact hgain (marker_preserves_period pos hper hm)

private theorem first_loss {Y : Nat → (Int → Bool)} {P : Nat} (a b : Nat) (hab : a ≤ b)
    (ha : Period (Y a) P) (hb : ¬ Period (Y b) P) :
    ∃ r, a < r ∧ r ≤ b ∧ Period (Y (r - 1)) P ∧ ¬ Period (Y r) P := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact (hb ha).elim
  | succ b ih =>
    by_cases hprev : Period (Y b) P
    · have hlt : a < b + 1 := by
        by_cases heq : a = b + 1
        · subst heq; exact (hb ha).elim
        · omega
      exact ⟨b + 1, hlt, by omega, by simpa using hprev, hb⟩
    · have hab' : a ≤ b := by
        by_cases heq : a = b + 1
        · subst heq; exact (hb ha).elim
        · omega
      obtain ⟨r, h1, h2, h3, h4⟩ := ih hab' hprev
      exact ⟨r, h1, by omega, h3, h4⟩

private theorem gap_ge_three {Y : Nat → (Int → Bool)} {q r1 r2 : Nat}
    (hchain : ∀ k < 9, evol (Y (k + 1)) 1 = Y k)
    (hq : 0 < q) (hr1 : 1 ≤ r1) (hr12 : r1 < r2) (hr2 : r2 ≤ 9)
    (hper1 : Period (Y (r1 - 1)) q) (hgain1 : ¬ Period (Y r1) q)
    (hper2 : Period (Y (r2 - 1)) (2 * q)) (hgain2 : ¬ Period (Y r2) (2 * q))
    (hno4 : ¬ Period (Y (r1 - 1)) 4) (hnc1 : Nonconstant (Y (r1 - 1))) :
    3 ≤ r2 - r1 := by
  have hquiet2 : ∀ i, ¬ IsolatedBlack (Y (r2 - 1)) i := by
    have hstep := hchain (r2 - 1) (by omega)
    rw [show r2 - 1 + 1 = r2 by omega] at hstep
    rw [← hstep] at hper2 ⊢
    exact quiet_of_gain (Nat.mul_pos (by decide) hq) hper2 hgain2
  by_cases hd1 : r2 = r1 + 1
  · subst hd1
    have hstep1 := hchain (r1 - 1) (by omega)
    rw [show r1 - 1 + 1 = r1 by omega] at hstep1
    have hmark := isolated_black_of_period_gain (x := Y r1) hq (by rw [hstep1]; exact hper1)
      (by rw [hstep1]; exact exists_black_of_nonconstant hnc1) hgain1
    obtain ⟨i, hi⟩ := hmark
    exact (hquiet2 i (by simpa using hi)).elim
  · by_cases hd2 : r2 = r1 + 2
    · subst hd2
      have hstep1 := hchain (r1 - 1) (by omega)
      have hstep2 := hchain r1 (by omega)
      rw [show r1 - 1 + 1 = r1 by omega] at hstep1
      have h2 := marker_free_gain_has_period_eight (z := Y (r1 + 1)) hq
        (by rw [hstep2, hstep1]; exact hper1)
        (by simpa using hper2)
        (by rw [hstep2]; exact hgain1)
        (by simpa using hquiet2)
      rw [hstep2, hstep1] at h2
      exact (hno4 h2.2).elim
    · omega

/-- **Universal Nine-Step Spatial-Period Quadrupling Theorem (`period_nine_step`):**
If `evol z 9` is nonconstant, has period `p > 0`, and does not have period `4`, then `z` has
period `4 * p` (at most two spatial-period doublings in every nine inverse generations). -/
theorem period_nine_step {z : Int → Bool} {p : Nat}
    (pos : 0 < p) (per : Period (evol z 9) p)
    (mixed : Nonconstant (evol z 9)) (outside : ¬ Period (evol z 9) 4) :
    Period z (4 * p) := by
  apply Classical.byContradiction
  intro hnot4p
  let Y (m : Nat) : Int → Bool := evol z (9 - m)
  have hchain : ∀ k < 9, evol (Y (k + 1)) 1 = Y k := by
    intro k hk
    dsimp only [Y]
    rw [evol_add, show 9 - (k + 1) + 1 = 9 - k by omega]
  have hYevol : ∀ m d, d ≤ m → m ≤ 9 → evol (Y m) d = Y (m - d) := by
    intro m d hdm hm9
    dsimp only [Y]
    rw [evol_add, show 9 - m + d = 9 - (m - d) by omega]
  have hnc : ∀ m ≤ 9, Nonconstant (Y m) := by
    intro m hm
    have hev : evol (Y m) m = evol z 9 := by simpa [Y] using hYevol m m (Nat.le_refl m) hm
    exact nonconstant_evol_before (by rwa [hev])
  have hno4 : ∀ m ≤ 9, ¬ Period (Y m) 4 := by
    intro m hm h4
    have hev : evol (Y m) m = evol z 9 := by simpa [Y] using hYevol m m (Nat.le_refl m) hm
    apply outside; rw [← hev]; exact period_evol h4 m
  have hY0 : Period (Y 0) p := by simpa [Y] using per
  have hY9 : ¬ Period (Y 9) (4 * p) := by simpa [Y, evol] using hnot4p
  have hY9_p : ¬ Period (Y 9) p := fun hp =>
    hY9 (by simpa [show 2 * (2 * p) = 4 * p by omega] using period_double_of_per (period_double_of_per hp))
  -- 1st doubling at r1
  obtain ⟨r1, hr1_gt, hr1_le, hper1, hgain1⟩ := first_loss (Y := Y) 0 9 (by decide) hY0 hY9_p
  have hr1_2p : Period (Y r1) (2 * p) := by
    have hstep := hchain (r1 - 1) (by omega)
    rw [show r1 - 1 + 1 = r1 by omega] at hstep
    exact period_predecessor pos (by rw [hstep]; exact hper1)
      (exists_white_of_nonconstant (by rw [hstep]; exact hnc (r1 - 1) (by omega)))
  have hY9_2p : ¬ Period (Y 9) (2 * p) := fun h2p => hY9 (by simpa [show 2 * (2 * p) = 4 * p by omega] using period_double_of_per h2p)
  -- 2nd doubling at r2
  obtain ⟨r2, hr2_gt, hr2_le, hper2, hgain2⟩ := first_loss (Y := Y) r1 9 (by omega) hr1_2p hY9_2p
  have hr2_4p : Period (Y r2) (4 * p) := by
    have hstep := hchain (r2 - 1) (by omega)
    rw [show r2 - 1 + 1 = r2 by omega] at hstep
    have hpos2 : 0 < 2 * p := Nat.mul_pos (by decide) pos
    have h := period_predecessor hpos2 (by rw [hstep]; exact hper2)
      (exists_white_of_nonconstant (by rw [hstep]; exact hnc (r2 - 1) (by omega)))
    rwa [show 2 * (2 * p) = 4 * p by omega] at h
  -- 3rd doubling at r3
  obtain ⟨r3, hr3_gt, hr3_le, hper3, hgain3⟩ := first_loss (Y := Y) r2 9 (by omega) hr2_4p hY9
  -- Gaps d1 = r2 - r1 >= 3, d2 = r3 - r2 >= 3, and d1 + d2 <= 8!
  have hd1 : 3 ≤ r2 - r1 := gap_ge_three hchain pos (by omega) hr2_gt hr2_le hper1 hgain1 hper2 hgain2
    (hno4 (r1 - 1) (by omega)) (hnc (r1 - 1) (by omega))
  have hd2 : 3 ≤ r3 - r2 := gap_ge_three hchain (Nat.mul_pos (by decide) pos) (by omega) hr3_gt hr3_le hper2 hgain2
    (by rwa [show 2 * (2 * p) = 4 * p by omega]) (by rwa [show 2 * (2 * p) = 4 * p by omega])
    (hno4 (r2 - 1) (by omega)) (hnc (r2 - 1) (by omega))
  have hq2 : ∀ i, ¬ IsolatedBlack (Y (r2 - 1)) i := by
    have hstep := hchain (r2 - 1) (by omega); rw [show r2 - 1 + 1 = r2 by omega] at hstep
    rw [← hstep] at hper2 ⊢; exact quiet_of_gain (Nat.mul_pos (by decide) pos) hper2 hgain2
  have hq3 : ∀ i, ¬ IsolatedBlack (Y (r3 - 1)) i := by
    have hstep := hchain (r3 - 1) (by omega); rw [show r3 - 1 + 1 = r3 by omega] at hstep
    rw [← hstep] at hper3 ⊢; exact quiet_of_gain (Nat.mul_pos (by decide) pos) hper3 hgain3
  -- Exhaust the 6 cases of (d1, d2) with d1 >= 3, d2 >= 3, d1 + d2 <= 8
  have hcases :
      (r2 - r1 = 3 ∧ r3 - r2 = 3) ∨
      (r2 - r1 = 3 ∧ r3 - r2 = 4) ∨
      (r2 - r1 = 4 ∧ r3 - r2 = 3) ∨
      (r2 - r1 = 4 ∧ r3 - r2 = 4) ∨
      (r2 - r1 = 3 ∧ r3 - r2 = 5) ∨
      (r2 - r1 = 5 ∧ r3 - r2 = 3) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_gap_3_3 pos
      (by have h := hYevol (r3 - 1) 3 (by omega) (by omega); rwa [show r3 - 1 - 3 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 3 (by omega) (by omega); rw [h, show r2 - 1 - 3 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 2 (by omega) (by omega); rw [h, show r2 - 1 - 2 = r1 by omega]; exact hgain1)
      hq2 hper3
      (by have h := hYevol (r3 - 1) 2 (by omega) (by omega); rw [h, show r3 - 1 - 2 = r2 by omega]; exact hgain2)
      hq3
  · exact no_gap_3_4 pos
      (by have h := hYevol (r3 - 1) 4 (by omega) (by omega); rwa [show r3 - 1 - 4 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 3 (by omega) (by omega); rw [h, show r2 - 1 - 3 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 2 (by omega) (by omega); rw [h, show r2 - 1 - 2 = r1 by omega]; exact hgain1)
      hq2 hper3
      (by have h := hYevol (r3 - 1) 3 (by omega) (by omega); rw [h, show r3 - 1 - 3 = r2 by omega]; exact hgain2)
      hq3
  · exact no_gap_4_3 pos
      (by have h := hYevol (r3 - 1) 3 (by omega) (by omega); rwa [show r3 - 1 - 3 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 4 (by omega) (by omega); rw [h, show r2 - 1 - 4 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 3 (by omega) (by omega); rw [h, show r2 - 1 - 3 = r1 by omega]; exact hgain1)
      hq2 hper3
      (by have h := hYevol (r3 - 1) 2 (by omega) (by omega); rw [h, show r3 - 1 - 2 = r2 by omega]; exact hgain2)
      hq3
  · exact no_gap_4_4 pos
      (by have h := hYevol (r3 - 1) 4 (by omega) (by omega); rwa [show r3 - 1 - 4 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 4 (by omega) (by omega); rw [h, show r2 - 1 - 4 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 3 (by omega) (by omega); rw [h, show r2 - 1 - 3 = r1 by omega]; exact hgain1)
      hq2 hper3
      (by have h := hYevol (r3 - 1) 3 (by omega) (by omega); rw [h, show r3 - 1 - 3 = r2 by omega]; exact hgain2)
      hq3
  · exact no_gap_3_5 pos
      (by have h := hYevol (r3 - 1) 5 (by omega) (by omega); rwa [show r3 - 1 - 5 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 3 (by omega) (by omega); rw [h, show r2 - 1 - 3 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 2 (by omega) (by omega); rw [h, show r2 - 1 - 2 = r1 by omega]; exact hgain1)
      hq2 hq3
  · exact no_gap_5_3 pos
      (by have h := hYevol (r3 - 1) 3 (by omega) (by omega); rwa [show r3 - 1 - 3 = r2 - 1 by omega] at h)
      (by have h := hYevol (r2 - 1) 5 (by omega) (by omega); rw [h, show r2 - 1 - 5 = r1 - 1 by omega]; exact hper1)
      hper2
      (by have h := hYevol (r2 - 1) 4 (by omega) (by omega); rw [h, show r2 - 1 - 4 = r1 by omega]; exact hgain1)
      hper3
      (by have h := hYevol (r3 - 1) 2 (by omega) (by omega); rw [h, show r3 - 1 - 2 = r2 by omega]; exact hgain2)
      hq3

/-- **Iterated Nine-Step Ancestor Bound (`nine_step_ancestor`, Exponent `≤ 2/9 < 1/4`):**
For every `k : Nat`, every `9 * k`-step ancestor `x` of a nonconstant `p`-periodic row
(`0 < p`, `¬ Period (evol x (9 * k)) 4`) satisfies `Period x (4 ^ k * p)`. -/
theorem nine_step_ancestor (x : Int → Bool) (k : Nat) {p : Nat}
    (pos : 0 < p) (per : Period (evol x (9 * k)) p)
    (mixed : Nonconstant (evol x (9 * k))) (outside : ¬ Period (evol x (9 * k)) 4) :
    Period x (4 ^ k * p) := by
  induction k generalizing p with
  | zero => simpa [evol] using per
  | succ k ih =>
    rw [show 9 * (k + 1) = 9 * k + 9 by omega, ← evol_add] at per mixed outside
    have hstep := period_nine_step pos per mixed outside
    have hmc : Nonconstant (evol x (9 * k)) := nonconstant_evol_before mixed
    have hno : ¬ Period (evol x (9 * k)) 4 := fun h => outside (period_evol h 9)
    have hfin := ih (p := 4 * p) (Nat.mul_pos (by decide) pos) hstep hmc hno
    simpa [Nat.pow_succ, Nat.mul_assoc] using hfin

end Ruliology.CellularAutomata.Rule30NineStepQuadruple
