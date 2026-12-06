module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30InverseDoublingPause

/-!
# Uniform 20-Cell Moving-Edge Marker Certificate, Vacuum-Gap Period Locks, and Linear-Subsequence Deficit

This module formalizes the uniform all-start 20-cell moving-edge isolated-black certificate,
its transfer to vacuum-gap period locks on arbitrary backward Rule 30 chains of spatially
periodic rows, and the resulting uniform linear-subsequence vacuum-gap deficit theorem.
Contributed by bair82 with ChatGPT and Gemini:

1. **Uniform 20-Cell Moving-Edge Isolated-Marker Certificate (`iterQ_20_in_core20`,
   `leftFinite_collar_has_isolatedBlack`):**
   - For the western moving-edge collar map `Q B x = ((x <<< 2) ^^^ (x ||| (x <<< 1))) % 2^B`,
     proves exact lower-triangularity (`Q B x % 2^k = Q k (x % 2^k)`) and uses a three-stage
     triangular lift (`8 + 8 + 10 = 26` ticks, checking `128 + 128 + 256 = 512` states instead
     of all `524,288` odd 20-bit integers) to prove that for **every** odd `x` and **every**
     `n ≥ 26`, `iterQ 20 n x` lies in the 4-state cycle `{124691, 291707, 866835, 759419}`.
   - Each of the four cycle states contains a strictly interior isolated black (`010`) at depth
     `4, 18, 4, 12` respectively. Hence **every** left-finite Rule 30 configuration (arbitrary
     right half) contains an `IsolatedBlack` cell in its first 20 moving-edge cells at EVERY
     age `n ≥ 26`.

2. **Vacuum-Gap Period Locks (`vacuum_gap_forces_isolatedBlack`, `vacuum_gap_locks_period`,
   `period_gain_bounds_ancestor_vacuum_gap`, `period_gain_plus25_gap_le_51`):**
   - By finite-speed locality (`evol_agree_of_right_agree`), any physical row `y` with a vacuum
     gap of length `Z ≥ 2 * n` (`n ≥ 26`) agrees with its left-truncated version on the entire
     20-cell moving collar after `n` ticks, forcing an `IsolatedBlack` cell in `evol y n`.
   - Composing with `Rule30InverseDoublingPause.marker_preserves_period` proves that in ANY
     backward Rule 30 chain `Y` (`∀ k, evol (Y (k + 1)) 1 = Y k`), if `Y m` has a vacuum gap
     of length `Z ≥ 2 * n` (`26 ≤ n ≤ m`) and `Period (Y (m - n)) p`, then `Period (Y (m - n + 1)) p`.
   - Contrapositively, every strict inverse period gain at depth `r ≥ 1` (`Period (Y (r - 1)) p`
     and `¬ Period (Y r) p`) forces EVERY vacuum gap `Z` of `Y m` (for ALL `m ≥ r + 25`) to
     satisfy `Z ≤ 2 * (m - r + 1) - 1`, hence `2 * m - Z ≥ 2 * r - 1`, and at `m = r + 25`
     gives the period-independent uniform bound `Z ≤ 51`.

3. **Linear-Subsequence Deficit Dichotomy & Three-Step Gain Bound
   (`vacuum_gap_white_interior_persists`, `universal_linear_subsequence_deficit`,
   `gain_count_deficit_bound_6`):**
   - For **every** infinite backward chain `Y` of spatially periodic Rule 30 rows,
     there exists a uniform constant `B` (either `51` when periods are unbounded, or `P` when
     uniformly bounded by `P`) such that for infinitely many depths `m`, EVERY vacuum gap `Z`
     of `Y m` satisfies `Z ≤ B` (so `2 * m - Z ≥ 2 * m - B`, giving `limsup D_m / m = 2`).
   - Combining the vacuum-gap period lock directly with `Rule30InverseDoublingPause.triple_ancestor`
     yields the unconditional `6`-per-doubling deficit bound: starting from any nonconstant
     `p₀`-periodic row `Y 0` (`p₀ > 0`, `¬ Period (Y 0) 4`), whenever `¬ Period (Y r) (2 ^ (g - 1) * p₀)`
     (`g ≥ 1`), every vacuum gap `(b, Z)` of `Y m` (`m ≥ r + 25`) satisfies `Z + 6 * g ≤ 2 * m + 5`.
   - Whenever `g` strict period gains occur up to `r` with at most one gain per 3 steps
     (`3 * g ≤ r + 2`), every `m ≥ r + 25` satisfies `2 * m - Z ≥ 6 * g - 5`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30VacuumGapPeriodLocks

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30InverseSpatialPeriod (Period)
open Ruliology.CellularAutomata.Rule30InverseDoublingPause (IsolatedBlack marker_preserves_period)

/-! ## Section 1: Uniform 20-Cell Moving-Edge Isolated-Marker Certificate -/

/-- The `B`-bit western moving-edge collar map `Q_B(x) = ((x <<< 2) ^^^ (x ||| (x <<< 1))) % 2^B`.
Bit `0` is the moving leftmost black edge (`b - t`), increasing eastward. -/
def Q (B x : Nat) : Nat :=
  ((x <<< 2) ^^^ (x ||| (x <<< 1))) % (2 ^ B)

/-- `t`-fold iteration of `Q B`. -/
def iterQ (B : Nat) : Nat → Nat → Nat
  | 0, x => x % (2 ^ B)
  | t + 1, x => Q B (iterQ B t x)

theorem testBit_Q (B x j : Nat) (hj : j < B) :
    (Q B x).testBit j =
      rule (if 2 ≤ j then x.testBit (j - 2) else false)
           (if 1 ≤ j then x.testBit (j - 1) else false)
           (x.testBit j) := by
  unfold Q
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  cases j with
  | zero => simp [rule]
  | succ j =>
    cases j with
    | zero => simp [rule, Bool.or_comm]
    | succ j =>
      have h1 : decide (1 ≤ j + 2) = true := decide_eq_true (by omega)
      have h2 : decide (2 ≤ j + 2) = true := decide_eq_true (by omega)
      simp only [h1, h2, Bool.true_and, show j + 2 - 2 = j by omega,
                 show j + 2 - 1 = j + 1 by omega]
      rw [Bool.or_comm]
      rfl

theorem Q_mod_pow (B k x : Nat) (hk : k ≤ B) :
    Q B x % (2 ^ k) = Q k (x % (2 ^ k)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < k
  · rw [decide_eq_true hj, Bool.true_and, testBit_Q B x j (by omega), testBit_Q k _ j hj]
    by_cases h2 : 2 ≤ j
    · have h1 : 1 ≤ j := by omega
      simp only [h2, h1, ↓reduceIte, Nat.testBit_mod_two_pow,
        decide_eq_true hj, decide_eq_true (show j - 2 < k by omega),
        decide_eq_true (show j - 1 < k by omega), Bool.true_and]
    · by_cases h1 : 1 ≤ j
      · simp only [h2, h1, ↓reduceIte, Nat.testBit_mod_two_pow,
          decide_eq_true hj, decide_eq_true (show j - 1 < k by omega), Bool.true_and]
      · simp only [h2, h1, ↓reduceIte, Nat.testBit_mod_two_pow,
          decide_eq_true hj, Bool.true_and]
  · rw [decide_eq_false hj, Bool.false_and]
    unfold Q
    rw [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]

theorem iterQ_add (B s t x : Nat) :
    iterQ B (s + t) x = iterQ B t (iterQ B s x) := by
  induction t with
  | zero =>
    simp only [Nat.add_zero, iterQ]
    cases s with
    | zero => simp [iterQ]
    | succ s =>
      simp only [iterQ]
      exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos B))).symm
  | succ t ih =>
    rw [← Nat.add_assoc, iterQ, iterQ, ih]

theorem iterQ_mod_pow (B k t x : Nat) (hk : k ≤ B) :
    iterQ B t x % (2 ^ k) = iterQ k t (x % (2 ^ k)) := by
  induction t with
  | zero =>
    simp only [iterQ]
    have hpow : 2 ^ B = 2 ^ k * 2 ^ (B - k) := by
      rw [← Nat.pow_add, show k + (B - k) = B by omega]
    rw [hpow, Nat.mod_mul_right_mod, Nat.mod_mod]
  | succ t ih =>
    simp only [iterQ]
    rw [Q_mod_pow B k _ hk, ih]

/-- The 4-state universal 20-bit moving-edge attractor cycle. -/
def core20 : List Nat := [124691, 291707, 866835, 759419]

private def stage1Set : List Nat := [19, 123]
private def stage2Set : List Nat := [5755, 10003, 13179, 14867]

private def stage1Check : Bool :=
  (List.range 128).all (fun i => iterQ 8 8 (2 * i + 1) ∈ stage1Set)

private def stage2Check : Bool :=
  stage1Set.all (fun s =>
    (List.range 64).all (fun hi => iterQ 14 8 (s + hi * 256) ∈ stage2Set))

private def stage3Check : Bool :=
  stage2Set.all (fun s =>
    (List.range 64).all (fun hi => iterQ 20 10 (s + hi * 16384) ∈ core20))

private def core20ClosedCheck : Bool :=
  core20.all (fun c => Q 20 c ∈ core20)

private def hasInteriorMarker20 (c : Nat) : Bool :=
  (List.range 18).any (fun k =>
    let j := k + 1
    !(c.testBit (j - 1)) && c.testBit j && !(c.testBit (j + 1)))

private def core20MarkerCheck : Bool :=
  core20.all hasInteriorMarker20

private theorem stage1Check_true : stage1Check = true := by decide +kernel
private theorem stage2Check_true : stage2Check = true := by decide +kernel
private theorem stage3Check_true : stage3Check = true := by decide +kernel
private theorem core20ClosedCheck_true : core20ClosedCheck = true := by decide +kernel
private theorem core20MarkerCheck_true : core20MarkerCheck = true := by decide +kernel

private theorem mod_split (y a b : Nat) :
    y % (2 ^ (a + b)) = y % (2 ^ a) + ((y % (2 ^ (a + b))) / (2 ^ a)) * (2 ^ a) ∧
    (y % (2 ^ (a + b))) / (2 ^ a) < 2 ^ b := by
  have h1 := Nat.div_add_mod (y % (2 ^ (a + b))) (2 ^ a)
  have hpow : 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
  have hmod : (y % (2 ^ (a + b))) % (2 ^ a) = y % (2 ^ a) := by
    rw [hpow, Nat.mod_mul_right_mod]
  have hlt : y % (2 ^ (a + b)) < 2 ^ a * 2 ^ b := by
    rw [← hpow]; exact Nat.mod_lt y (Nat.two_pow_pos (a + b))
  have hdiv_lt : (y % (2 ^ (a + b))) / (2 ^ a) < 2 ^ b := by
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr (by rw [Nat.mul_comm]; exact hlt)
  refine ⟨?_, hdiv_lt⟩
  rw [hmod, Nat.mul_comm] at h1
  omega

/-- **Universal 20-Cell Attractor Stabilization (`iterQ_20_in_core20`):**
For EVERY odd `x : Nat` and EVERY `n ≥ 26`, `iterQ 20 n x ∈ core20`. -/
theorem iterQ_20_in_core20 (x n : Nat) (hodd : x % 2 = 1) (hn : 26 ≤ n) :
    iterQ 20 n x ∈ core20 := by
  -- Step 1: iterQ 20 8 x % 256 ∈ stage1Set
  have h8_mod : iterQ 20 8 x % 256 ∈ stage1Set := by
    have hm := iterQ_mod_pow 20 8 8 x (by omega)
    have hodd8 : (x % 256) % 2 = 1 := by
      have : 256 = 2 * 128 := by decide
      rw [this, Nat.mod_mul_right_mod]; exact hodd
    have hi_lt : (x % 256) / 2 < 128 := by
      have := Nat.mod_lt x (by omega : 0 < 256); omega
    have hx8 : x % 256 = 2 * ((x % 256) / 2) + 1 := by omega
    have hchk := List.all_eq_true.mp stage1Check_true ((x % 256) / 2) (List.mem_range.mpr hi_lt)
    have hmem : iterQ 8 8 (2 * ((x % 256) / 2) + 1) ∈ stage1Set := by simpa using hchk
    rw [← hx8] at hmem
    simpa [show (2 : Nat) ^ 8 = 256 by decide, hm] using hmem
  -- Step 2: iterQ 20 16 x % 16384 ∈ stage2Set
  have h16_mod : iterQ 20 16 x % 16384 ∈ stage2Set := by
    have hsplit := mod_split (iterQ 20 8 x) 8 6
    have hs1 : iterQ 20 8 x % 256 ∈ stage1Set := h8_mod
    have hhi_lt : (iterQ 20 8 x % 16384) / 256 < 64 := by
      simpa [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ (8 + 6) = 16384 by decide,
             show (2 : Nat) ^ 6 = 64 by decide] using hsplit.2
    have hchk := List.all_eq_true.mp
      (List.all_eq_true.mp stage2Check_true (iterQ 20 8 x % 256) hs1)
      ((iterQ 20 8 x % 16384) / 256) (List.mem_range.mpr hhi_lt)
    have hmem : iterQ 14 8 (iterQ 20 8 x % 256 + (iterQ 20 8 x % 16384) / 256 * 256) ∈ stage2Set := by
      simpa using hchk
    have heq14 : iterQ 20 8 x % 16384 =
        iterQ 20 8 x % 256 + (iterQ 20 8 x % 16384) / 256 * 256 := by
      simpa [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ (8 + 6) = 16384 by decide] using hsplit.1
    rw [← heq14] at hmem
    have hm := iterQ_mod_pow 20 14 8 (iterQ 20 8 x) (by omega)
    rw [show 16 = 8 + 8 by decide, iterQ_add 20 8 8 x]
    simpa [show (2 : Nat) ^ 14 = 16384 by decide, hm] using hmem
  -- Step 3: iterQ 20 26 x ∈ core20
  have h26 : iterQ 20 26 x ∈ core20 := by
    have hsplit := mod_split (iterQ 20 16 x) 14 6
    have hs2 : iterQ 20 16 x % 16384 ∈ stage2Set := h16_mod
    have hhi_lt : (iterQ 20 16 x % 1048576) / 16384 < 64 := by
      simpa [show (2 : Nat) ^ 14 = 16384 by decide, show (2 : Nat) ^ (14 + 6) = 1048576 by decide,
             show (2 : Nat) ^ 6 = 64 by decide] using hsplit.2
    have hchk := List.all_eq_true.mp
      (List.all_eq_true.mp stage3Check_true (iterQ 20 16 x % 16384) hs2)
      ((iterQ 20 16 x % 1048576) / 16384) (List.mem_range.mpr hhi_lt)
    have hmem : iterQ 20 10 (iterQ 20 16 x % 16384 + (iterQ 20 16 x % 1048576) / 16384 * 16384) ∈ core20 := by
      simpa using hchk
    have heq20 : iterQ 20 16 x % 1048576 =
        iterQ 20 16 x % 16384 + (iterQ 20 16 x % 1048576) / 16384 * 16384 := by
      simpa [show (2 : Nat) ^ 14 = 16384 by decide, show (2 : Nat) ^ (14 + 6) = 1048576 by decide] using hsplit.1
    rw [← heq20] at hmem
    have hlt20 : iterQ 20 16 x < 2 ^ 20 := Nat.mod_lt _ (Nat.two_pow_pos 20)
    have hmod_id : iterQ 20 16 x % 1048576 = iterQ 20 16 x :=
      Nat.mod_eq_of_lt (by simpa [show (2 : Nat) ^ 20 = 1048576 by decide] using hlt20)
    rw [hmod_id] at hmem
    rw [show 26 = 16 + 10 by decide, iterQ_add 20 16 10 x]
    exact hmem
  -- Step 4: closure of core20 under Q 20 gives all n ≥ 26
  have hclosed : ∀ k, iterQ 20 (26 + k) x ∈ core20 := by
    intro k
    induction k with
    | zero => exact h26
    | succ k ih =>
      rw [show 26 + (k + 1) = (26 + k) + 1 by omega, iterQ]
      have hchk := List.all_eq_true.mp core20ClosedCheck_true (iterQ 20 (26 + k) x) ih
      simpa using hchk
  have h := hclosed (n - 26)
  rwa [show 26 + (n - 26) = n by omega] at h

/-- Every state in `core20` has a strictly interior `010` isolated-black bit at some `1 ≤ j ≤ 18`. -/
theorem core20_has_interior_marker (c : Nat) (hc : c ∈ core20) :
    ∃ j, 1 ≤ j ∧ j ≤ 18 ∧
      c.testBit (j - 1) = false ∧ c.testBit j = true ∧ c.testBit (j + 1) = false := by
  have hchk := List.all_eq_true.mp core20MarkerCheck_true c hc
  obtain ⟨k, hk_mem, hk_ok⟩ := List.any_eq_true.mp hchk
  have hk_lt : k < 18 := List.mem_range.mp hk_mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk_ok
  exact ⟨k + 1, by omega, by omega, hk_ok.1.1, hk_ok.1.2, hk_ok.2⟩

/-- Left-finite evolution keeps all sites `< b - t` white and site `b - t` black. -/
theorem evol_left_zero (x : Int → Bool) (b : Int) (hzero : ∀ p < b, x p = false) :
    ∀ t : Nat, ∀ p : Int, p < b - (t : Int) → evol x t p = false := by
  intro t
  induction t with
  | zero => intro p hp; exact hzero p (by omega)
  | succ t ih =>
    intro p hp
    change rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
    rfl

theorem evol_left_edge (x : Int → Bool) (b : Int) (hb : x b = true) (hzero : ∀ p < b, x p = false) :
    ∀ t : Nat, evol x t (b - (t : Int)) = true := by
  intro t
  induction t with
  | zero => simpa [evol] using hb
  | succ t ih =>
    change rule (evol x t (b - ((t + 1 : Nat) : Int) - 1))
                (evol x t (b - ((t + 1 : Nat) : Int)))
                (evol x t (b - ((t + 1 : Nat) : Int) + 1)) = true
    rw [evol_left_zero x b hzero t _ (by omega), evol_left_zero x b hzero t _ (by omega)]
    have h1 : b - ((t + 1 : Nat) : Int) + 1 = b - (t : Int) := by omega
    rw [h1, ih]; rfl

/-- Pack `B` consecutive cells starting at `pos` eastward into a `B`-bit `Nat`. -/
def packCollar (y : Int → Bool) (pos : Int) : Nat → Nat
  | 0 => 0
  | B + 1 => packCollar y pos B + (if y (pos + (B : Int)) then 2 ^ B else 0)

private theorem packCollar_lt (y : Int → Bool) (pos : Int) (B : Nat) :
    packCollar y pos B < 2 ^ B := by
  induction B with
  | zero => unfold packCollar; decide
  | succ B ih =>
    unfold packCollar
    rw [Nat.pow_succ, Nat.mul_two]
    cases y (pos + (B : Int)) <;> simp <;> omega

private theorem testBit_packCollar_ge (y : Int → Bool) (pos : Int) (B j : Nat) (hj : B ≤ j) :
    (packCollar y pos B).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have h1 := packCollar_lt y pos B
  have h2 : 2 ^ B ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  omega

private theorem testBit_packCollar (y : Int → Bool) (pos : Int) (B j : Nat) (hj : j < B) :
    (packCollar y pos B).testBit j = y (pos + (j : Int)) := by
  induction B with
  | zero => omega
  | succ B ih =>
    unfold packCollar
    have hlt := packCollar_lt y pos B
    by_cases hjB : j = B
    · subst hjB
      cases hb : y (pos + (j : Int))
      · simp [testBit_packCollar_ge y pos j j (Nat.le_refl j)]
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
        rfl
    · have hjlt : j < B := by omega
      cases hb : y (pos + (B : Int))
      · simp [ih hjlt]
      · simp only [↓reduceIte]
        have hpow_B : 2 ^ B = 2 ^ (B - j) * 2 ^ j := by
          rw [← Nat.pow_add, show B - j + j = B by omega]
        have hdiv : (packCollar y pos B + 2 ^ B) / 2 ^ j =
            packCollar y pos B / 2 ^ j + 2 ^ (B - j) := by
          rw [hpow_B, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (B - j) % 2 = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show B - j ≠ 0 by omega)
          rw [hq, Nat.pow_succ]; omega
        have hmod : (packCollar y pos B / 2 ^ j + 2 ^ (B - j)) % 2 =
            (packCollar y pos B / 2 ^ j) % 2 := by omega
        rw [← ih hjlt, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]

/-- Exact closure of the `B`-bit moving left collar under `Q B` for any left-finite row. -/
theorem packCollar_evol_step (x : Int → Bool) (b : Int) (hzero : ∀ p < b, x p = false) (B t : Nat) :
    packCollar (evol x (t + 1)) (b - ((t + 1 : Nat) : Int)) B =
      Q B (packCollar (evol x t) (b - (t : Int)) B) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < B
  · rw [testBit_packCollar _ _ B j hj, testBit_Q B _ j hj]
    change rule (evol x t (b - ((t + 1 : Nat) : Int) + (j : Int) - 1))
                (evol x t (b - ((t + 1 : Nat) : Int) + (j : Int)))
                (evol x t (b - ((t + 1 : Nat) : Int) + (j : Int) + 1)) = _
    have hR : (packCollar (evol x t) (b - (t : Int)) B).testBit j =
              evol x t (b - ((t + 1 : Nat) : Int) + (j : Int) + 1) := by
      rw [testBit_packCollar _ _ B j hj]
      congr 1; omega
    have hC : (if 1 ≤ j then (packCollar (evol x t) (b - (t : Int)) B).testBit (j - 1) else false) =
              evol x t (b - ((t + 1 : Nat) : Int) + (j : Int)) := by
      by_cases h1 : 1 ≤ j
      · simp only [h1, ↓reduceIte, testBit_packCollar _ _ B (j - 1) (by omega)]
        congr 1; omega
      · simp only [h1, ↓reduceIte]
        exact (evol_left_zero x b hzero t _ (by omega)).symm
    have hL : (if 2 ≤ j then (packCollar (evol x t) (b - (t : Int)) B).testBit (j - 2) else false) =
              evol x t (b - ((t + 1 : Nat) : Int) + (j : Int) - 1) := by
      by_cases h2 : 2 ≤ j
      · simp only [h2, ↓reduceIte, testBit_packCollar _ _ B (j - 2) (by omega)]
        congr 1; omega
      · simp only [h2, ↓reduceIte]
        exact (evol_left_zero x b hzero t _ (by omega)).symm
    rw [hL, hC, hR]
  · rw [testBit_packCollar_ge _ _ B j (by omega)]
    unfold Q
    rw [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]

theorem packCollar_evol_eq_iterQ (x : Int → Bool) (b : Int) (hzero : ∀ p < b, x p = false) (B t : Nat) :
    packCollar (evol x t) (b - (t : Int)) B = iterQ B t (packCollar x b B) := by
  induction t with
  | zero =>
    simp only [Int.ofNat_zero, Int.sub_zero, iterQ]
    exact (Nat.mod_eq_of_lt (packCollar_lt x b B)).symm
  | succ t ih =>
    rw [packCollar_evol_step x b hzero B t, ih]; rfl

/-- **Uniform All-Start 20-Cell Isolated-Marker Theorem (`leftFinite_collar_has_isolatedBlack`):**
For EVERY left-finite Rule 30 row `x` with leftmost black at `b` (arbitrary right half) and
EVERY age `n ≥ 26`, `evol x n` has an `IsolatedBlack` cell inside its first 20 moving-edge cells
(`[b - n + 1, b - n + 18]`). -/
theorem leftFinite_collar_has_isolatedBlack (x : Int → Bool) (b : Int)
    (hb : x b = true) (hzero : ∀ p < b, x p = false) (n : Nat) (hn : 26 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ IsolatedBlack (evol x n) (b - (n : Int) + (j : Int)) := by
  have hodd : (packCollar x b 20) % 2 = 1 := by
    have h0 := testBit_packCollar x b 20 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero, hb] at h0
    rw [Nat.testBit_zero] at h0
    simpa using h0
  have hin : packCollar (evol x n) (b - (n : Int)) 20 ∈ core20 := by
    rw [packCollar_evol_eq_iterQ x b hzero 20 n]
    exact iterQ_20_in_core20 (packCollar x b 20) n hodd hn
  obtain ⟨j, hj1, hj18, hprev, hcurr, hnext⟩ := core20_has_interior_marker _ hin
  rw [testBit_packCollar _ _ 20 (j - 1) (by omega)] at hprev
  rw [testBit_packCollar _ _ 20 j (by omega)] at hcurr
  rw [testBit_packCollar _ _ 20 (j + 1) (by omega)] at hnext
  refine ⟨j, by omega, by omega, ?_, hcurr, ?_⟩
  · simpa [show b - (n : Int) + (j : Int) - 1 = b - (n : Int) + ((j - 1 : Nat) : Int) by omega] using hprev
  · simpa [show b - (n : Int) + (j : Int) + 1 = b - (n : Int) + ((j + 1 : Nat) : Int) by omega] using hnext

/-! ## Section 2: Vacuum-Gap Period Locks on Arbitrary Backward Periodic Chains -/

/-- Row `y` has a vacuum gap of length `Z` immediately west of a black cell at site `b`:
`y b = true` and `y (b - j) = false` for all `1 ≤ j ≤ Z`. -/
def HasVacuumGap (y : Int → Bool) (b : Int) (Z : Nat) : Prop :=
  y b = true ∧ ∀ j, 1 ≤ j → j ≤ Z → y (b - (j : Int)) = false

/-- Finite-speed locality: agreement on all sites `≥ c` propagates to all sites `≥ c + n` after `n` ticks. -/
theorem evol_agree_of_right_agree (x y : Int → Bool) (c : Int)
    (hagree : ∀ p, c ≤ p → x p = y p) :
    ∀ n : Nat, ∀ p : Int, c + (n : Int) ≤ p → evol x n p = evol y n p := by
  intro n
  induction n with
  | zero => intro p hp; exact hagree p (by omega)
  | succ n ih =>
    intro p hp
    change rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) =
           rule (evol y n (p - 1)) (evol y n p) (evol y n (p + 1))
    rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]

/-- Composition law `evol (evol y s) t = evol y (s + t)`. -/
theorem evol_add (y : Int → Bool) (s t : Nat) : evol (evol y s) t = evol y (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    change rule (evol (evol y s) t (p - 1)) (evol (evol y s) t p) (evol (evol y s) t (p + 1)) =
           rule (evol y (s + t) (p - 1)) (evol y (s + t) p) (evol y (s + t) (p + 1))
    rw [ih]

/-- **Vacuum-Gap Isolated-Marker Transport (`vacuum_gap_forces_isolatedBlack`):**
If `y` has a vacuum gap of length `Z ≥ 2 * n` west of `b` with `n ≥ 26`, then `evol y n`
contains an `IsolatedBlack` cell inside `[b - n + 1, b - n + 18]`. -/
theorem vacuum_gap_forces_isolatedBlack (y : Int → Bool) (b : Int) (Z n : Nat)
    (hgap : HasVacuumGap y b Z) (hn : 26 ≤ n) (hZ : 2 * n ≤ Z) :
    ∃ j, 1 ≤ j ∧ j ≤ 18 ∧ IsolatedBlack (evol y n) (b - (n : Int) + (j : Int)) := by
  let x : Int → Bool := fun p => if p < b then false else y p
  have hxb : x b = true := by simp [x, hgap.1]
  have hxzero : ∀ p < b, x p = false := fun p hp => by simp [x, hp]
  have hagree : ∀ p, b - (Z : Int) ≤ p → x p = y p := by
    intro p hp
    by_cases hpb : p < b
    · simp only [x, hpb, ↓reduceIte]
      have hd : 1 ≤ (b - p).toNat ∧ (b - p).toNat ≤ Z := by omega
      have h := hgap.2 (b - p).toNat hd.1 hd.2
      rw [show b - ((b - p).toNat : Int) = p by omega] at h
      exact h.symm
    · simp [x, hpb]
  obtain ⟨j, hj1, hj18, hm0, hm1, hm2⟩ := leftFinite_collar_has_isolatedBlack x b hxb hxzero n hn
  have hloc := evol_agree_of_right_agree x y (b - (Z : Int)) hagree n
  refine ⟨j, hj1, hj18, ?_, ?_, ?_⟩
  · rw [← hloc _ (by omega)]; exact hm0
  · rw [← hloc _ (by omega)]; exact hm1
  · rw [← hloc _ (by omega)]; exact hm2

/-- An infinite backward Rule 30 chain `Y : Nat → (Int → Bool)` satisfying `evol (Y (k + 1)) 1 = Y k`. -/
def IsBackwardChain (Y : Nat → (Int → Bool)) : Prop :=
  ∀ k, evol (Y (k + 1)) 1 = Y k

theorem backwardChain_evol (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y) (m n : Nat) (hnm : n ≤ m) :
    evol (Y m) n = Y (m - n) := by
  induction n with
  | zero => simp [evol]
  | succ n ih =>
    have hstep := ih (by omega)
    have h1 : evol (Y m) (n + 1) = evol (evol (Y m) n) 1 := (evol_add (Y m) n 1).symm
    rw [h1, hstep]
    have hsub : m - n = (m - (n + 1)) + 1 := by omega
    rw [hsub]
    exact hY (m - (n + 1))

/-- **Vacuum-Gap Period Lock Theorem (`vacuum_gap_locks_period`):**
In ANY backward Rule 30 chain `Y`, if `Y m` has a vacuum gap of length `Z ≥ 2 * n` (`26 ≤ n ≤ m`)
and `Y (m - n)` has spatial period `p > 0`, then its immediate ancestor `Y (m - n + 1)` ALSO has
spatial period `p`. -/
theorem vacuum_gap_locks_period (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y)
    (m n Z p : Nat) (b : Int) (hp : 0 < p) (hn26 : 26 ≤ n) (hnm : n ≤ m) (hZ : 2 * n ≤ Z)
    (hgap : HasVacuumGap (Y m) b Z) (hper : Period (Y (m - n)) p) :
    Period (Y (m - n + 1)) p := by
  have hev : evol (Y m) n = Y (m - n) := backwardChain_evol Y hY m n hnm
  obtain ⟨j, _, _, hmark⟩ := vacuum_gap_forces_isolatedBlack (Y m) b Z n hgap hn26 hZ
  rw [hev] at hmark
  have hstep : evol (Y (m - n + 1)) 1 = Y (m - n) := hY (m - n)
  rw [← hstep] at hper hmark
  exact marker_preserves_period hp hper hmark

/-- **Period-Gain Vacuum-Gap Ceiling (`period_gain_bounds_ancestor_vacuum_gap`):**
In ANY backward Rule 30 chain `Y`, if a strict spatial period gain occurs at depth `r ≥ 1`
(`Period (Y (r - 1)) p` with `0 < p`, and `¬ Period (Y r) p`), then for EVERY ancestor depth
`m ≥ r + 25` and EVERY vacuum gap `(b, Z)` of `Y m`,
    `Z ≤ 2 * (m - r + 1) - 1`   (equivalently `2 * m - Z ≥ 2 * r - 1`). -/
theorem period_gain_bounds_ancestor_vacuum_gap (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y)
    (r m Z p : Nat) (b : Int) (hr : 1 ≤ r) (hm : r + 25 ≤ m) (hp : 0 < p)
    (hper : Period (Y (r - 1)) p) (hgain : ¬ Period (Y r) p)
    (hgap : HasVacuumGap (Y m) b Z) :
    Z ≤ 2 * (m - r + 1) - 1 := by
  apply Classical.byContradiction
  intro hgt
  have hZ : 2 * (m - r + 1) ≤ Z := by omega
  have hlock := vacuum_gap_locks_period Y hY m (m - r + 1) Z p b hp (by omega) (by omega) hZ hgap
    (by rwa [show m - (m - r + 1) = r - 1 by omega])
  rw [show m - (m - r + 1) + 1 = r by omega] at hlock
  exact hgain hlock

/-- **Period-Independent `Z ≤ 51` Ceiling at `m = r + 25` (`period_gain_plus25_gap_le_51`):**
At exact depth `m = r + 25` above ANY strict period gain `r ≥ 1`, every vacuum gap `Z` of
`Y (r + 25)` satisfies `Z ≤ 51` (independent of period size!). -/
theorem period_gain_plus25_gap_le_51 (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y)
    (r Z p : Nat) (b : Int) (hr : 1 ≤ r) (hp : 0 < p)
    (hper : Period (Y (r - 1)) p) (hgain : ¬ Period (Y r) p)
    (hgap : HasVacuumGap (Y (r + 25)) b Z) :
    Z ≤ 51 := by
  have h := period_gain_bounds_ancestor_vacuum_gap Y hY r (r + 25) Z p b hr (Nat.le_refl _) hp hper hgain hgap
  omega

/-! ## Section 3: Gap Monotonicity, Universal Linear-Subsequence Deficit, & `6 log₂` Gain Bound -/

/-- One forward Rule 30 step shrinks a white interval by at most 2 cells (monotonicity of `2m - Z_m`). -/
theorem vacuum_gap_white_interior_persists (y : Int → Bool) (b : Int) (Z : Nat)
    (hgap : HasVacuumGap y b Z) :
    ∀ j, 2 ≤ j → j + 1 ≤ Z → evol y 1 (b - (j : Int)) = false := by
  intro j hj2 hjZ
  change rule (y (b - (j : Int) - 1)) (y (b - (j : Int))) (y (b - (j : Int) + 1)) = false
  have h1 := hgap.2 (j + 1) (by omega) (by omega)
  have h2 := hgap.2 j (by omega) (by omega)
  have h3 := hgap.2 (j - 1) (by omega) (by omega)
  rw [show b - ((j + 1 : Nat) : Int) = b - (j : Int) - 1 by omega] at h1
  rw [show b - ((j - 1 : Nat) : Int) = b - (j : Int) + 1 by omega] at h3
  rw [h1, h2, h3]; rfl

/-- In any nonconstant periodic row of period `P > 0`, every vacuum gap has length `< P`. -/
theorem vacuum_gap_lt_period (y : Int → Bool) (P : Nat) (hP : 0 < P)
    (hper : Period y P) (b : Int) (Z : Nat) (hgap : HasVacuumGap y b Z) :
    Z < P := by
  apply Classical.byContradiction
  intro hge
  have hZ : P ≤ Z := by omega
  have h0 := hgap.2 P hP hZ
  have h1 : y (b - (P : Int)) = y b := by
    have hp := hper (b - (P : Int))
    rw [show b - (P : Int) + (P : Int) = b by omega] at hp
    exact hp.symm
  rw [h1, hgap.1] at h0
  cases h0

/-- **Universal Linear-Subsequence Vacuum-Gap Deficit Dichotomy (`universal_linear_subsequence_deficit`):**
For EVERY backward Rule 30 chain `Y` of spatially periodic rows (`∀ m, ∃ p > 0, Period (Y m) p`),
there exists a uniform constant `B : Nat` (`51` when periods are unbounded, or `P` when a uniform
period bound `P` exists) such that for **infinitely many** depths `m` (`∀ M, ∃ m ≥ M`),
EVERY vacuum gap `(b, Z)` of `Y m` satisfies `Z ≤ B` (giving `2 * m - Z ≥ 2 * m - B`, i.e.,
`limsup (2m - Z_m) / m = 2`). -/
theorem universal_linear_subsequence_deficit (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y)
    (hper_all : ∀ m, ∃ p, 0 < p ∧ Period (Y m) p) :
    ∃ B : Nat, ∀ M : Nat, ∃ m ≥ M, ∀ b Z, HasVacuumGap (Y m) b Z → Z ≤ B := by
  by_cases hub : ∀ M : Nat, ∃ r ≥ M, 1 ≤ r ∧ ∃ p, 0 < p ∧ Period (Y (r - 1)) p ∧ ¬ Period (Y r) p
  · -- Unbounded period gains: B = 51 works along m = r + 25!
    refine ⟨51, ?_⟩
    intro M
    obtain ⟨r, hrM, hr1, p, hp, hper_prev, hgain⟩ := hub M
    refine ⟨r + 25, by omega, ?_⟩
    intro b Z hgap
    exact period_gain_plus25_gap_le_51 Y hY r Z p b hr1 hp hper_prev hgain hgap
  · -- Eventually no strict period gain: Y stabilizes to a single period P from some depth M₀!
    have hex : ∃ M₀ : Nat, ∀ r ≥ M₀, 1 ≤ r → ∀ p, 0 < p → Period (Y (r - 1)) p → Period (Y r) p := by
      apply Classical.byContradiction
      intro hno
      apply hub
      intro M
      apply Classical.byContradiction
      intro hnone
      apply hno
      refine ⟨M, ?_⟩
      intro r hrM hr1 p hp hper
      apply Classical.byContradiction
      intro hnot
      exact hnone ⟨r, hrM, hr1, p, hp, hper, hnot⟩
    obtain ⟨M₀, hstab⟩ := hex
    obtain ⟨P, hP, hper0⟩ := hper_all M₀
    have hallP : ∀ k, Period (Y (M₀ + k)) P := by
      intro k
      induction k with
      | zero => simpa using hper0
      | succ k ih =>
        exact hstab (M₀ + k + 1) (by omega) (by omega) P hP (by simpa using ih)
    refine ⟨P, ?_⟩
    intro M
    refine ⟨M₀ + M, by omega, ?_⟩
    intro b Z hgap
    exact Nat.le_of_lt (vacuum_gap_lt_period (Y (M₀ + M)) P hP (hallP M) b Z hgap)

private theorem period_mul {y : Int → Bool} {p k : Nat} (hper : Period y p) :
    Period y (k * p) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [show i + (((k + 1) * p : Nat) : Int) = (i + ((k * p : Nat) : Int)) + (p : Int) by
      simp [Nat.succ_mul]; omega]
    rw [hper, ih]

private theorem period_evol_step {y : Int → Bool} {p : Nat} (hper : Period y p) :
    Period (evol y 1) p := by
  intro i
  change rule (y (i + (p : Int) - 1)) (y (i + (p : Int))) (y (i + (p : Int) + 1)) =
         rule (y (i - 1)) (y i) (y (i + 1))
  have h1 := hper (i - 1)
  have h2 := hper i
  have h3 := hper (i + 1)
  rw [show i - 1 + (p : Int) = i + (p : Int) - 1 by omega] at h1
  rw [show i + 1 + (p : Int) = i + (p : Int) + 1 by omega] at h3
  rw [h1, h2, h3]

private theorem period_evol_n {y : Int → Bool} {p : Nat} (hper : Period y p) (t : Nat) :
    Period (evol y t) p := by
  induction t with
  | zero => exact hper
  | succ t ih => exact period_evol_step ih

private theorem exists_first_period_loss (Y : Nat → (Int → Bool)) (P : Nat)
    (h0 : Period (Y 0) P) :
    ∀ r : Nat, ¬ Period (Y r) P → ∃ r' : Nat, 1 ≤ r' ∧ r' ≤ r ∧ Period (Y (r' - 1)) P ∧ ¬ Period (Y r') P := by
  intro r
  induction r with
  | zero => intro hnot; exact (hnot h0).elim
  | succ r ih =>
    intro hnot
    by_cases hprev : Period (Y r) P
    · exact ⟨r + 1, by omega, by omega, by simpa using hprev, hnot⟩
    · obtain ⟨r', hr1, hrr, hp1, hp2⟩ := ih hprev
      exact ⟨r', hr1, by omega, hp1, hp2⟩

/-- **Unconditional Three-Step Gain-Count Deficit Bound (`gain_count_deficit_bound_6`):**
In ANY backward Rule 30 chain `Y` starting from a nonconstant `p₀`-periodic row `Y 0`
(`0 < p₀`, `¬ Period (Y 0) 4`), if at least `g ≥ 1` spatial-period doublings have occurred by
depth `r` (i.e. `¬ Period (Y r) (2 ^ (g - 1) * p₀)`), then for EVERY ancestor depth `m ≥ r + 25`
and EVERY vacuum gap `(b, Z)` of `Y m`,
    `Z + 6 * g ≤ 2 * m + 5`   (equivalently `2 * m - Z ≥ 6 * g - 5`). -/
theorem gain_count_deficit_bound_6 (Y : Nat → (Int → Bool)) (hY : IsBackwardChain Y)
    (p₀ r m g Z : Nat) (b : Int)
    (hp0 : 0 < p₀) (hper0 : Period (Y 0) p₀)
    (hnc0 : Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.Nonconstant (Y 0))
    (hno4 : ¬ Period (Y 0) 4)
    (hg : 1 ≤ g) (hm : r + 25 ≤ m)
    (hgain : ¬ Period (Y r) (2 ^ (g - 1) * p₀))
    (hgap : HasVacuumGap (Y m) b Z) :
    Z + 6 * g ≤ 2 * m + 5 := by
  let P := 2 ^ (g - 1) * p₀
  have hP0 : Period (Y 0) P := period_mul hper0
  obtain ⟨r', hr1, hrr, hprev', hgain'⟩ := exists_first_period_loss Y P hP0 r hgain
  have hPpos : 0 < P := Nat.mul_pos (Nat.pow_pos (by decide)) hp0
  have hr'_gt : 3 * (g - 1) < r' := by
    apply Classical.byContradiction
    intro hle
    have htr : Period (Y (3 * (g - 1))) P := by
      have hev : evol (Y (3 * (g - 1))) (3 * (g - 1)) = Y 0 := by
        simpa [Nat.sub_self] using backwardChain_evol Y hY (3 * (g - 1)) (3 * (g - 1)) (Nat.le_refl _)
      exact Ruliology.CellularAutomata.Rule30InverseDoublingPause.triple_ancestor
        (Y (3 * (g - 1))) (g - 1) hp0 (by rwa [hev]) (by rwa [hev]) (by rwa [hev])
    have hev2 : evol (Y (3 * (g - 1))) (3 * (g - 1) - r') = Y r' := by
      have h := backwardChain_evol Y hY (3 * (g - 1)) (3 * (g - 1) - r') (by omega)
      rwa [show 3 * (g - 1) - (3 * (g - 1) - r') = r' by omega] at h
    have hper_r' : Period (Y r') P := by
      rw [← hev2]
      exact period_evol_n htr (3 * (g - 1) - r')
    exact hgain' hper_r'
  have hZ := period_gain_bounds_ancestor_vacuum_gap Y hY r' m Z P b hr1 (by omega) hPpos hprev' hgain' hgap
  omega

end Ruliology.CellularAutomata.Rule30VacuumGapPeriodLocks
