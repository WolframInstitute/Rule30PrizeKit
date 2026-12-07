module

public import Ruliology.CellularAutomata.Rule30PeriodThreeArithmeticH
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry

/-!
# Period-3 `011` East-Coupled Arithmetic: Pulse-Gap Transducer, Bounded Carry-Cluster / Co-Sparse
# and Weight-24 Exclusions, Sharp Forbidden Runs, and Physical `trap011` Bridge

Consolidates the western arithmetic of `H = G0 ∘ G1 ∘ G0` (`Rule30PeriodThreeArithmeticH`) with
the east-coupled `trap011` white-gate gap language (`Rule30PeriodThreeEntry.gaps_011`: consecutive
phase-0 free head-`1` gaps `g ∈ {3, 6, 7, ..., 17}`, deadline `17`). All results are partial;
`Left011`, `C3w0 w011`, period-3 exclusion, and Problem 1 remain open.

Main results:
1. **Exact 1-tick coalescence (`G0_coalesce_mod32`):** `G0 (k * 32 + 23) = G0 (k * 32 + 24)` for all `k`.
2. **Exact first-failure equality for truncated `etherLeft` (`truncated_q0_exact_first_fail`):**
   for every `W : Nat`, `q0Mod W` survives `*01` through tick `W + q0Offset (W % 12) - 1` and fails
   at exact tick `W + q0Offset (W % 12)`.
3. **Sharpened Rational Pulse-Gap & Full-Cycle Transducer (`pulse_gap_exact_countdown`,
   `pulse_gap_full_cycle_iff`):** for every `g ≥ 2` and odd `u` with `1365 * x + 1789 = 2^(3*g) * u`,
   `x % 32 = 23`, `G0 x = G0 (x + 1)`, `x` realizes `101 (001)^(g-1) 1`,
   `v_2(1365 * iterH j x + 424) = 3 * (g - j)` for `1 ≤ j ≤ g`, and full-cycle continuation
   `SurvivesTo x (3 * g + 3)` holds iff `u % 8 = q0SurvivingU8 (g % 4)`.
4. **Unrestricted-width coupled exclusions under `*01` + `gaps_011` (pure-Bool 2-diagonal kernel engine):**
   - `no_coupled_single_cluster`: `clusterCount x ≤ 1 → ¬ CoupledSurvivesTo x 24`.
   - `no_coupled_clusterCount_le_6`: `clusterCount x ≤ 6 → ¬ CoupledSurvivesTo x 132`.
   - `two_mul_clusterCount_sub_one_le_internalZeros` & `no_coupled_internalZeros_le_11`: every finite
     integer of arbitrary width with at most `11` internal zero-bits fails by tick `131`.
   - `no_coupled_no000_above_v2` & `no_coupled_no111_above_2`: every coupled survivor to tick `25`
     contains `000` above `v_2(x)` in bits `0..24`, and every coupled survivor to tick `58` contains
     `111` at index `≥ 3` in bits `3..57`.
   - `no_coupled_popcount_le_24`: every finite integer of arbitrary width with `popcount x ≤ 24`
     fails coupled `*01` + `gaps_011` by exact tick `75` (`¬ CoupledSurvivesTo x 76`).
5. **Explicit physical bridge from actual `011` trap entry (`cell_011_coupledSurvivesTo`,
   `cell_011_post_trap_coupledSurvivesTo`, `cell_011_post_trap_clusterCount_gt_6`,
   `cell_011_post_trap_popcount_gt_24`, `cell_011_post_trap_forced_runs`):** connects actual
   single-cell `Rule30Jen.cell` `011` center intervals and `Rule30PeriodThreeEntry.trap011` entry
   (at least 6 gate steps prior) directly to `CoupledSurvivesTo` on the packed finite left half.

Contributed by bair82 with Gemini and ChatGPT.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeCoupledArithmetic

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen Rule30DrivenLeft
open Rule30PeriodThreeArithmeticH

/-! ## Section 1: East-Coupled `gaps_011` Survival Predicate -/

/-- Allowed east-trap white-gate gap set `{3, 6, 7, ..., 17}` from `Rule30PeriodThreeEntry.gaps_011`. -/
def gapAllowed (g : Nat) : Bool :=
  (g == 3) || (6 ≤ g && g ≤ 17)

/-- Coupled `*01` + `gaps_011` survival through tick `N - 1`:
1. `*01` holds at all ticks `t < N`.
2. Whenever free phase-0 head-`1`s occur at `j₁ < j₂` (with `3*j₂ < N`) and no free head-`1`
   occurs strictly between them, `gapAllowed (j₂ - j₁) = true`.
3. Whenever a free head-`1` occurs at `j₁` and `3*(j₁ + 17) < N`, some free head-`1` occurs
   at `j` with `j₁ < j ≤ j₁ + 17` (gap deadline `17`). -/
def CoupledSurvivesTo (x N : Nat) : Prop :=
  SurvivesTo x N ∧
  (∀ j₁ j₂, j₁ < j₂ → 3 * j₂ < N →
    (iterH j₁ x).testBit 0 = true →
    (iterH j₂ x).testBit 0 = true →
    (∀ j, j₁ < j → j < j₂ → (iterH j x).testBit 0 = false) →
    gapAllowed (j₂ - j₁) = true) ∧
  (∀ j₁, 3 * (j₁ + 17) < N →
    (iterH j₁ x).testBit 0 = true →
    ∃ j, j₁ < j ∧ j ≤ j₁ + 17 ∧ (iterH j x).testBit 0 = true)

def CoupledSurvivesForever (x : Nat) : Prop :=
  ∀ N, CoupledSurvivesTo x N

theorem coupledSurvivesTo_mono {x M N : Nat} (h : CoupledSurvivesTo x M) (hNM : N ≤ M) :
    CoupledSurvivesTo x N := by
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨survivesTo_mono h1 hNM,
         fun j₁ j₂ hlt hltN => h2 j₁ j₂ hlt (by omega),
         fun j₁ hltN => h3 j₁ (by omega)⟩

/-! ## Section 2: Exact 1-Tick Coalescence (`G0 (x + 1) = G0 x` for `x ≡ 23 mod 32`) -/

/-- Exact 1-tick coalescence: for EVERY `x` with `x % 32 = 23`, `G0 x = G0 (x + 1)` identically in `Nat`. -/
theorem G0_coalesce_mod32 (k : Nat) : G0 (k * 32 + 23) = G0 (k * 32 + 24) := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 4
  · have hmod : ∀ r, (k * 32 + r) % 2 ^ 5 = r % 2 ^ 5 := by
      intro r
      have h1 : k * 32 + r = 2 ^ 5 * k + r := by rw [Nat.mul_comm]
      rw [h1, Nat.mul_add_mod]
    have hG1 := G0_mod_congr (x := k * 32 + 23) (y := 23) (m := 4) (hmod 23)
    have hG2 := G0_mod_congr (x := k * 32 + 24) (y := 24) (m := 4) (hmod 24)
    rw [testBit_eq_of_mod_pow_eq hG1 hj, testBit_eq_of_mod_pow_eq hG2 hj]
    match j with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide | j + 4 => omega
  · -- For `j ≥ 4`, `(G0 n).testBit j` uses `n.testBit (j - 1), j, j + 1`, and `k*32+23` vs `k*32+24`
    -- agree on ALL bits `≥ 4`, while at `j = 4`, bit `3` is `0` vs `1` and bit `4` is `1` in BOTH (`1 || _ = 1`)!
    have hhi : ∀ i, 4 ≤ i → (k * 32 + 23).testBit i = (k * 32 + 24).testBit i := by
      intro i hi
      have hdiv : (k * 32 + 23) / 16 = (k * 32 + 24) / 16 := by omega
      have htb : ∀ n, n.testBit i = (n / 16).testBit (i - 4) := by
        intro n
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            Nat.div_div_eq_div_mul, show (16 : Nat) = 2 ^ 4 by rfl, ← Nat.pow_add,
            Nat.add_sub_cancel' hi]
      rw [htb, htb, hdiv]
    rw [testBit_G0, testBit_G0]
    have h1 := hhi (j + 1) (by omega)
    have h0 := hhi j (by omega)
    by_cases hj4 : j = 4
    · subst hj4
      have hb4 : (k * 32 + 24).testBit 4 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : (k * 32 + 24) / 2 ^ 4 % 2 = 1 := by omega
        simp [this]
      rw [h1, h0, hb4]; simp
    · have hm : (if j = 0 then false else (k * 32 + 23).testBit (j - 1)) =
                (if j = 0 then false else (k * 32 + 24).testBit (j - 1)) := by
        have hne : j ≠ 0 := by omega
        simp [hne, hhi (j - 1) (by omega)]
      rw [h1, h0, hm]

theorem G0_coalesce_of_mod32 {x : Nat} (hx : x % 32 = 23) : G0 x = G0 (x + 1) := by
  have hk : x = (x / 32) * 32 + 23 := by omega
  have hk1 : (x / 32) * 32 + 23 + 1 = (x / 32) * 32 + 24 := by omega
  rw [hk, hk1]; exact G0_coalesce_mod32 (x / 32)

theorem H_coalesce_of_mod32 {x : Nat} (hx : x % 32 = 23) : H x = H (x + 1) := by
  unfold H; rw [G0_coalesce_of_mod32 hx]

theorem iterH_coalesce_of_mod32 {x : Nat} (hx : x % 32 = 23) : ∀ j, 1 ≤ j →
    iterH j x = iterH j (x + 1)
  | 0, h => by omega
  | j + 1, _ => by
    change iterH j (H x) = iterH j (H (x + 1))
    rw [H_coalesce_of_mod32 hx]

/-! ## Section 3: Sharpened Pulse-Gap Transducer (`Z = -1789/1365`) & Exact Truncated `q_0` -/

theorem q0_iterH_u8 : ∀ m x u, u % 2 = 1 →
    1365 * x + 424 = 2 ^ (3 * m) * u →
    ∃ u0, u0 % 2 = 1 ∧ 1365 * iterH m x + 424 = u0 ∧
      u0 % 8 = (u + match m % 4 with | 0 => 0 | 1 => 2 | 2 => 0 | _ => 4) % 8
  | 0, x, u, hu, heq => ⟨u, hu, by simpa [iterH] using heq, by simp⟩
  | m + 1, x, u, hu, heq => by
    obtain ⟨u', hu', hstep⟩ := q0_H_step_u8 hu heq
    have hu'_odd : u' % 2 = 1 := by
      have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
      unfold q0StepU8 at hstep
      generalize m % 4 = rm at hm4 hstep
      match rm with
      | 0 => simp only at hstep; omega | 1 => simp only at hstep; omega
      | 2 => simp only at hstep; omega | 3 => simp only at hstep; omega | rm + 4 => omega
    obtain ⟨u0, hu0_odd, hu0, hmod0⟩ := q0_iterH_u8 m (H x) u' hu'_odd hu'
    refine ⟨u0, hu0_odd, hu0, ?_⟩
    rw [hmod0, Nat.add_mod, hstep]
    unfold q0StepU8
    have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rw [hm4]
    have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
    generalize m % 4 = rm at hlt ⊢
    match rm with
    | 0 => simp only; omega | 1 => simp only; omega
    | 2 => simp only; omega | 3 => simp only; omega | rm + 4 => omega

/-- Exact partial-step countdown for `q0`: for any `j ≤ m`, `v_2(1365 * iterH j x + 424) = 3 * (m - j)`. -/
theorem q0_partial_countdown : ∀ j m x u, j ≤ m → u % 2 = 1 →
    1365 * x + 424 = 2 ^ (3 * m) * u →
    ∃ uj, uj % 2 = 1 ∧ 1365 * iterH j x + 424 = 2 ^ (3 * (m - j)) * uj
  | 0, m, x, u, _, hu, heq => ⟨u, hu, by simpa [iterH] using heq⟩
  | j + 1, m, x, u, hle, hu, heq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨u', hu', hstep⟩ := q0_H_step_u8 hu heq
    have hu'_odd : u' % 2 = 1 := by
      have hm4 : m' % 4 < 4 := Nat.mod_lt m' (by omega)
      unfold q0StepU8 at hstep
      generalize m' % 4 = rm at hm4 hstep
      match rm with
      | 0 => simp only at hstep; omega | 1 => simp only at hstep; omega
      | 2 => simp only at hstep; omega | 3 => simp only at hstep; omega | rm + 4 => omega
    have hrec := q0_partial_countdown j m' (H x) u' (by omega) hu'_odd hu'
    simpa [iterH, Nat.succ_sub_succ] using hrec

/-- `q0Mod W` survives `*01` through tick `W - 1`. -/
theorem q0Mod_survivesTo (W : Nat) : SurvivesTo (q0Mod W) W := by
  intro t ht
  have hk : iter010 t (q0Mod W) = iter010 (t % 3) (iterH (t / 3) (q0Mod W)) := by
    have h := iter010_shift_three_mul (t / 3) (t % 3) (q0Mod W)
    rwa [show 3 * (t / 3) + t % 3 = t by omega] at h
  rw [hk]
  constructor
  · intro h1
    rw [h1]
    have hmod2 : q0Mod W % 2 ^ (2 + 3 * (t / 3)) = q0Mod (2 + 3 * (t / 3)) % 2 ^ (2 + 3 * (t / 3)) := by
      apply mod_pow_eq_of_testBit; intro j hj
      rw [q0Mod_testBit, q0Mod_testBit]
      have hjW : j < W := by omega
      simp [hj, hjW]
    have hH : iterH (t / 3) (q0Mod W) % 2 ^ 2 = q0Mod 2 % 2 ^ 2 := by
      rw [iterH_mod_congr (t / 3) hmod2, iterH_q0Mod (t / 3) 2, Nat.mod_eq_of_lt (q0Mod_lt 2)]
    change (G0 (iterH (t / 3) (q0Mod W))).testBit 0 = false
    rw [testBit_eq_of_mod_pow_eq (G0_mod_congr hH) (j := 0) (by omega)]; decide
  · intro h2
    rw [h2]
    have hmod3 : q0Mod W % 2 ^ (3 + 3 * (t / 3)) = q0Mod (3 + 3 * (t / 3)) % 2 ^ (3 + 3 * (t / 3)) := by
      apply mod_pow_eq_of_testBit; intro j hj
      rw [q0Mod_testBit, q0Mod_testBit]
      have hjW : j < W := by omega
      simp [hj, hjW]
    have hH : iterH (t / 3) (q0Mod W) % 2 ^ 3 = q0Mod 3 % 2 ^ 3 := by
      rw [iterH_mod_congr (t / 3) hmod3, iterH_q0Mod (t / 3) 3, Nat.mod_eq_of_lt (q0Mod_lt 3)]
    change (G1 (G0 (iterH (t / 3) (q0Mod W)))).testBit 0 = true
    rw [testBit_eq_of_mod_pow_eq (G1_mod_congr (G0_mod_congr hH)) (j := 0) (by omega)]; decide

/-- **Sharpened Rational Pulse-Gap & Full-Cycle Transducer Theorem** (formalizing ChatGPT `8e70a59 §5`
and sharpening it with our `q0` odd-part transducer):
For every gap `g ≥ 2`, `x : Nat`, and odd `u` with `1365 * x + 1789 = 2^(3*g) * u`:
1. `x % 32 = 23` and `G0 x = G0 (x + 1)` (1-tick coalescence with `x + 1`).
2. `x` realizes the exact `*01` head word `101 (001)^(g-1) 1` of length `3*g + 1`.
3. For every `1 ≤ j ≤ g`, `v_2(1365 * iterH j x + 424) = 3 * (g - j)`.
4. Full-cycle continuation `SurvivesTo x (3 * g + 3)` holds IFF `u % 8 = q0SurvivingU8 (g % 4)`. -/
theorem pulse_gap_exact_countdown {x g u : Nat} (hg : 2 ≤ g) (hu : u % 2 = 1)
    (heq : 1365 * x + 1789 = 2 ^ (3 * g) * u) :
    x % 32 = 23 ∧
    G0 x = G0 (x + 1) ∧
    SurvivesTo x (3 * g + 1) ∧
    x.testBit 0 = true ∧
    (∀ j, 1 ≤ j → j < g → (iterH j x).testBit 0 = false) ∧
    (iterH g x).testBit 0 = true ∧
    (∀ j, 1 ≤ j → j ≤ g → ∃ uj, uj % 2 = 1 ∧ 1365 * iterH j x + 424 = 2 ^ (3 * (g - j)) * uj) := by
  have heq1 : 1365 * (x + 1) + 424 = 2 ^ (3 * g) * u := by omega
  have ⟨hmod1, hne1⟩ := q0_val_bits heq1 hu
  have hmod32_1 : (x + 1) % 32 = 24 := by
    have h6 : (x + 1) % 2 ^ 5 = q0Mod 5 % 2 ^ 5 := by
      apply mod_pow_eq_of_testBit; intro j hj
      have hmod1' : (x + 1) % 2 ^ (3 * g) = q0Mod (3 * g) % 2 ^ (3 * g) := by
        rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod1
      have h1 := testBit_eq_of_mod_pow_eq hmod1' (show j < 3 * g by omega)
      rw [h1, q0Mod_testBit, q0Mod_testBit]
      have h2 : j < 3 * g := by omega
      simp [hj, h2]
    have hq5 : q0Mod 5 % 2 ^ 5 = 24 := by decide
    simpa [hq5] using h6
  have hx32 : x % 32 = 23 := by omega
  have hcoal : G0 x = G0 (x + 1) := G0_coalesce_of_mod32 hx32
  have hsurv1 : SurvivesTo (x + 1) (3 * g) :=
    (survivesTo_of_mod_eq (by rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod1) (Nat.le_refl _)).2
      (q0Mod_survivesTo (3 * g))
  have hiter_eq : ∀ t, 1 ≤ t → iter010 t x = iter010 t (x + 1) := by
    intro t ht
    cases t with
    | zero => omega
    | succ t' =>
      induction t' with
      | zero => simpa [iter010, step010] using hcoal
      | succ t'' ih =>
        change step010 (t'' + 1) (iter010 (t'' + 1) x) = step010 (t'' + 1) (iter010 (t'' + 1) (x + 1))
        rw [ih (by omega)]
  have hsurv_x : SurvivesTo x (3 * g + 1) := by
    intro t ht
    cases t with
    | zero => exact ⟨fun h => by omega, fun h => by omega⟩
    | succ t' =>
      by_cases hlt : t' + 1 < 3 * g
      · rw [hiter_eq (t' + 1) (by omega)]; exact hsurv1 (t' + 1) hlt
      · have heqt : t' + 1 = 3 * g := by omega
        rw [heqt]; exact ⟨fun h => by omega, fun h => by omega⟩
  have hbit0_x : x.testBit 0 = true := by
    rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
  have hmid : ∀ j, 1 ≤ j → j < g → (iterH j x).testBit 0 = false := by
    intro j hj1 hjg
    rw [iterH_coalesce_of_mod32 hx32 j hj1]
    have hmod_in : (x + 1) % 2 ^ (1 + 3 * j) = q0Mod (1 + 3 * j) % 2 ^ (1 + 3 * j) := by
      apply mod_pow_eq_of_testBit; intro i hi
      have hmod1' : (x + 1) % 2 ^ (3 * g) = q0Mod (3 * g) % 2 ^ (3 * g) := by
        rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod1
      have h1 := testBit_eq_of_mod_pow_eq hmod1' (show i < 3 * g by omega)
      rw [h1, q0Mod_testBit, q0Mod_testBit]
      have h2 : i < 3 * g := by omega
      simp [hi, h2]
    have hHj : iterH j (x + 1) % 2 ^ 1 = q0Mod 1 := by
      rw [iterH_mod_congr j hmod_in, iterH_q0Mod j 1]
    have hHj' : iterH j (x + 1) % 2 ^ 1 = q0Mod 1 % 2 ^ 1 := by
      rw [Nat.mod_eq_of_lt (q0Mod_lt 1)]; exact hHj
    have h0 := testBit_eq_of_mod_pow_eq hHj' (j := 0) (by omega)
    rw [h0]; decide
  have hbit_g : (iterH g x).testBit 0 = true := by
    rw [iterH_coalesce_of_mod32 hx32 g (by omega)]
    have hmod_y : (x + 1) % 2 ^ (0 + 3 * g) = q0Mod (3 * g + 1) % 2 ^ (0 + 3 * g) := by
      rw [Nat.zero_add, hmod1, ← Nat.mod_eq_of_lt (q0Mod_lt (3 * g))]
      apply mod_pow_eq_of_testBit; intro i hi
      rw [q0Mod_testBit, q0Mod_testBit]
      have hi1 : i < 3 * g + 1 := by omega
      simp [hi, hi1]
    have hdrop := (iterH_val_drop (k := 0) g hmod_y (by simpa using hne1)).2
    have hq : iterH g (q0Mod (3 * g + 1)) % 2 ^ 1 = q0Mod 1 % 2 ^ 1 := by
      rw [Nat.mod_eq_of_lt (q0Mod_lt 1), show 3 * g + 1 = 1 + 3 * g by omega, iterH_q0Mod g 1]
    have hqb : (iterH g (q0Mod (3 * g + 1))).testBit 0 = false := by
      rw [testBit_eq_of_mod_pow_eq hq (j := 0) (by omega)]; decide
    rw [hqb] at hdrop
    cases hh : (iterH g (x + 1)).testBit 0 <;> simp_all
  have hcd : ∀ j, 1 ≤ j → j ≤ g → ∃ uj, uj % 2 = 1 ∧ 1365 * iterH j x + 424 = 2 ^ (3 * (g - j)) * uj := by
    intro j hj1 hjg
    rw [iterH_coalesce_of_mod32 hx32 j hj1]
    exact q0_partial_countdown j g (x + 1) u hjg hu heq1
  exact ⟨hx32, hcoal, hsurv_x, hbit0_x, hmid, hbit_g, hcd⟩

private theorem mod8_of_1365_eq {z u0 : Nat} (heq : 1365 * z + 424 = u0) :
    (z % 8 = 7 ↔ u0 % 8 = 3) ∧ (u0 % 8 = 7 → z % 8 = 3) ∧ (u0 % 8 = 1 → z % 8 = 5) := by
  omega

private theorem mod4_of_mod8 {z r : Nat} (h : z % 8 = r) : z % 2 ^ 2 = r % 2 ^ 2 := by
  omega

theorem pulse_gap_full_cycle_iff {x g u : Nat} (hg : 2 ≤ g) (hu : u % 2 = 1)
    (heq : 1365 * x + 1789 = 2 ^ (3 * g) * u) :
    SurvivesTo x (3 * g + 3) ↔ u % 8 = q0SurvivingU8 (g % 4) := by
  have hmain := pulse_gap_exact_countdown hg hu heq
  rcases hmain with ⟨hx32, _, hsurv1, _, _, hbitg, _⟩
  have heq1 : 1365 * (x + 1) + 424 = 2 ^ (3 * g) * u := by omega
  obtain ⟨u0, hu0_odd, hu0_eq, hu0_mod⟩ := q0_iterH_u8 g (x + 1) u hu heq1
  rw [← iterH_coalesce_of_mod32 hx32 g (by omega)] at hu0_eq
  have hu0_iff : u0 % 8 = 3 ↔ u % 8 = q0SurvivingU8 (g % 4) := by
    rw [hu0_mod]
    unfold q0SurvivingU8
    have hlt : g % 4 < 4 := Nat.mod_lt g (by omega)
    generalize g % 4 = rm at hlt ⊢
    match rm with
    | 0 => simp only; omega | 1 => simp only; omega
    | 2 => simp only; omega | 3 => simp only; omega | rm + 4 => omega
  have hmod8_iff : iterH g x % 8 = 7 ↔ u0 % 8 = 3 := (mod8_of_1365_eq hu0_eq).1
  constructor
  · intro hs
    have hshift := survivesTo_shift_H (k := g) (N := 3) hs
    have h1 := (hshift 1 (by omega)).1 (by decide)
    have h2 := (hshift 2 (by omega)).2 (by decide)
    change (G0 (iterH g x)).testBit 0 = false at h1
    change (G1 (G0 (iterH g x))).testBit 0 = true at h2
    have h8 := (one_cycle_ok_iff_mod8 (iterH g x)).1 ⟨h1, h2⟩
    have hodd : iterH g x % 2 = 1 := by
      have h := Nat.testBit_zero (iterH g x); rw [hbitg] at h; exact of_decide_eq_true h.symm
    have hx7 : iterH g x % 8 = 7 := by omega
    exact hu0_iff.1 (hmod8_iff.1 hx7)
  · intro hures
    have hx7 : iterH g x % 8 = 7 := hmod8_iff.2 (hu0_iff.2 hures)
    have hok := (one_cycle_ok_iff_mod8 (iterH g x)).2 (Or.inr hx7)
    intro t ht
    by_cases hlt : t < 3 * g + 1
    · exact hsurv1 t hlt
    · by_cases ht1 : t = 3 * g + 1
      · subst ht1
        have hstep : iter010 (3 * g + 1) x = G0 (iterH g x) := by
          rw [iter010_shift_three_mul]; rfl
        rw [hstep]
        exact ⟨fun _ => hok.1, fun h => by omega⟩
      · have ht2 : t = 3 * g + 2 := by omega
        subst ht2
        have hstep : iter010 (3 * g + 2) x = G1 (G0 (iterH g x)) := by
          rw [iter010_shift_three_mul]; rfl
        rw [hstep]
        exact ⟨fun h => by omega, fun _ => hok.2⟩


private theorem tickOk_three_mul (m v : Nat) : tickOk (3 * m) v :=
  ⟨fun h => by omega, fun h => by omega⟩

/-- **Exact First-Failure Equality for Truncated `etherLeft` (ALL `W : Nat`, including `W = 0`):**
Elevates the upper bound in `Rule30PeriodThreeArithmeticH.lean` to exact equality:
`q0Mod W` survives through tick `W + q0Offset (W % 12) - 1` AND fails at exact tick `W + q0Offset (W % 12)`. -/
theorem truncated_q0_exact_first_fail (W : Nat) :
    SurvivesTo (q0Mod W) (W + q0Offset (W % 12)) ∧
    ¬ SurvivesTo (q0Mod W) (W + q0Offset (W % 12) + 1) := by
  let k := W / 12
  have hdecomp : W = 12 * k + W % 12 := (Nat.div_add_mod W 12).symm
  have hr_lt : W % 12 < 12 := Nat.mod_lt W (by omega)
  have hex := q0Mod_1365_exact k (W % 12)
  rw [← hdecomp] at hex
  -- Helper: from `1365*x + 424 = 2^v * u` (`u` odd), `SurvivesTo x v` holds!
  have hsurv_v : ∀ x v u, u % 2 = 1 → 1365 * x + 424 = 2 ^ v * u → SurvivesTo x v := by
    intro x v u hu heq
    have ⟨hmod, _⟩ := q0_val_bits heq hu
    exact (survivesTo_of_mod_eq (by rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod) (Nat.le_refl _)).2
      (q0Mod_survivesTo v)
  -- Helper for `v = 3*m + r` (`r ∈ {1, 2}`): fails at `3*m + r`!
  have hfail_mod3 : ∀ x m r u, (r = 1 ∨ r = 2) → u % 2 = 1 →
      1365 * x + 424 = 2 ^ (3 * m + r) * u → ¬ SurvivesTo x (3 * m + r + 1) := by
    intro x m r u hr hu heq
    have ⟨hmod, hne⟩ := q0_val_bits heq hu
    have hmod' : x % 2 ^ (r + 3 * m) = q0Mod (3 * m + r + 1) % 2 ^ (r + 3 * m) := by
      rw [Nat.add_comm r (3 * m), hmod, ← Nat.mod_eq_of_lt (q0Mod_lt _)]
      apply mod_pow_eq_of_testBit; intro j hj; rw [q0Mod_testBit, q0Mod_testBit]
      have hj1 : j < 3 * m + r + 1 := by omega
      simp [hj, hj1]
    have hdrop := iterH_val_drop (x := x) (y := q0Mod (3 * m + r + 1)) (k := r) m hmod'
      (by simpa [Nat.add_comm r (3 * m)] using hne)
    have hq : iterH m (q0Mod (3 * m + r + 1)) % 2 ^ (r + 1) = q0Mod (r + 1) % 2 ^ (r + 1) := by
      rw [Nat.mod_eq_of_lt (q0Mod_lt _), show 3 * m + r + 1 = (r + 1) + 3 * m by omega, iterH_q0Mod]
    have hq_r : iterH m (q0Mod (3 * m + r + 1)) % 2 ^ r = q0Mod r % 2 ^ r := by
      apply mod_pow_eq_of_testBit; intro j hj
      rw [testBit_eq_of_mod_pow_eq hq (by omega), q0Mod_testBit, q0Mod_testBit]
      have hj1 : j < r + 1 := by omega
      simp [hj, hj1]
    have hq_bit := testBit_eq_of_mod_pow_eq hq (j := r) (by omega)
    intro hs; have hsh := survivesTo_shift_H (k := m) (N := r + 1) hs
    rcases hr with rfl | rfl
    · have hb0 : (iterH m x).testBit 0 = false := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
      have hb1 : (iterH m x).testBit 1 = true := by
        have h1 := hdrop.2; rw [hq_bit] at h1; have hq1 : (q0Mod 2).testBit 1 = false := by decide
        rw [hq1] at h1
        cases hh : (iterH m x).testBit 1
        · rw [hh] at h1; exact False.elim (h1 rfl)
        · rfl
      have hfail := (hsh 1 (by decide)).1 (by decide)
      change (G0 (iterH m x)).testBit 0 = false at hfail
      rw [testBit_G0_zero, hb0, hb1] at hfail; exact Bool.noConfusion hfail
    · have hb0 : (iterH m x).testBit 0 = false := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
      have hb1 : (iterH m x).testBit 1 = false := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 1) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 1) (by omega)]; decide
      have hb2 : (iterH m x).testBit 2 = true := by
        have h2 := hdrop.2; rw [hq_bit] at h2; have hq2 : (q0Mod 3).testBit 2 = false := by decide
        rw [hq2] at h2
        cases hh : (iterH m x).testBit 2
        · rw [hh] at h2; exact False.elim (h2 rfl)
        · rfl
      have hmod8 : iterH m x % 8 = 4 := by
        have : iterH m x % 2 ^ 3 = 4 % 2 ^ 3 := by
          apply mod_pow_eq_of_testBit; intro j hj
          match j with
          | 0 => rw [hb0]; decide | 1 => rw [hb1]; decide | 2 => rw [hb2]; decide | j + 3 => omega
        simpa using this
      have h1 := (hsh 1 (by omega)).1 (by decide)
      have h2 := (hsh 2 (by omega)).2 (by decide)
      change (G0 (iterH m x)).testBit 0 = false at h1
      change (G1 (G0 (iterH m x))).testBit 0 = true at h2
      have hok := (one_cycle_ok_iff_mod8 (iterH m x)).1 ⟨h1, h2⟩
      rw [hmod8] at hok
      rcases hok with h0 | h7
      · exact absurd h0 (by decide)
      · exact absurd h7 (by decide)
  -- Helper for `v = 3*m` with `u0 % 8 = 7` (gives `iterH m x % 8 = 3` -> survives tick `3m + 1`, fails `3m + 2`)!
  have hcase_u0_7 : ∀ x m u, u % 2 = 1 → 1365 * x + 424 = 2 ^ (3 * m) * u →
      (u + match m % 4 with | 0 => 0 | 1 => 2 | 2 => 0 | _ => 4) % 8 = 7 →
      SurvivesTo x (3 * m + 2) ∧ ¬ SurvivesTo x (3 * m + 3) := by
    intro x m u hu heq hu7
    obtain ⟨u0, _, hu0_eq, hu0_mod⟩ := q0_iterH_u8 m x u hu heq
    rw [hu7] at hu0_mod
    have hx8 : iterH m x % 8 = 3 := (mod8_of_1365_eq hu0_eq).2.1 hu0_mod
    have hG0_0 : (G0 (iterH m x)).testBit 0 = false := by
      rw [testBit_eq_of_mod_pow_eq (G0_mod_congr (mod4_of_mod8 hx8)) (j := 0) (by omega)]; decide
    have hsurv_base := hsurv_v x (3 * m) u hu heq
    constructor
    · intro t ht
      by_cases hlt : t < 3 * m
      · exact hsurv_base t hlt
      · by_cases ht0 : t = 3 * m
        · subst ht0; exact ⟨fun h => by omega, fun h => by omega⟩
        · have ht1 : t = 3 * m + 1 := by omega
          subst ht1
          have hstep : iter010 (3 * m + 1) x = G0 (iterH m x) := by rw [iter010_shift_three_mul]; rfl
          rw [hstep]; exact ⟨fun _ => hG0_0, fun h => by omega⟩
    · intro hs
      have hsh := survivesTo_shift_H (k := m) (N := 3) hs
      have h1 := (hsh 1 (by omega)).1 (by decide)
      have h2 := (hsh 2 (by omega)).2 (by decide)
      change (G0 (iterH m x)).testBit 0 = false at h1
      change (G1 (G0 (iterH m x))).testBit 0 = true at h2
      have hok := (one_cycle_ok_iff_mod8 (iterH m x)).1 ⟨h1, h2⟩
      rw [hx8] at hok
      rcases hok with h0 | h7
      · exact absurd h0 (by decide)
      · exact absurd h7 (by decide)
  generalize W % 12 = r at hdecomp hr_lt hex ⊢
  match r with
  | 0 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have h := hcase_u0_7 (q0Mod W) (4 * k + 1) 53 (by decide) h1 (by rw [show (4 * k + 1) % 4 = 1 by omega]; decide)
    simpa [show 3 * (4 * k + 1) + 2 = W + q0Offset 0 by change 3 * (4 * k + 1) + 2 = W + 5; omega,
           show 3 * (4 * k + 1) + 3 = W + q0Offset 0 + 1 by change 3 * (4 * k + 1) + 3 = W + 5 + 1; omega] using h
  | 1 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have h := hcase_u0_7 (q0Mod W) (4 * k + 1) 53 (by decide) h1 (by rw [show (4 * k + 1) % 4 = 1 by omega]; decide)
    simpa [show 3 * (4 * k + 1) + 2 = W + q0Offset 1 by change 3 * (4 * k + 1) + 2 = W + 4; omega,
           show 3 * (4 * k + 1) + 3 = W + q0Offset 1 + 1 by change 3 * (4 * k + 1) + 3 = W + 4 + 1; omega] using h
  | 2 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have h := hcase_u0_7 (q0Mod W) (4 * k + 1) 53 (by decide) h1 (by rw [show (4 * k + 1) % 4 = 1 by omega]; decide)
    simpa [show 3 * (4 * k + 1) + 2 = W + q0Offset 2 by change 3 * (4 * k + 1) + 2 = W + 3; omega,
           show 3 * (4 * k + 1) + 3 = W + q0Offset 2 + 1 by change 3 * (4 * k + 1) + 3 = W + 3 + 1; omega] using h
  | 3 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have h := hcase_u0_7 (q0Mod W) (4 * k + 1) 53 (by decide) h1 (by rw [show (4 * k + 1) % 4 = 1 by omega]; decide)
    simpa [show 3 * (4 * k + 1) + 2 = W + q0Offset 3 by change 3 * (4 * k + 1) + 2 = W + 2; omega,
           show 3 * (4 * k + 1) + 3 = W + q0Offset 3 + 1 by change 3 * (4 * k + 1) + 3 = W + 2 + 1; omega] using h
  | 4 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1) + 1) * 709 := by
      rw [hex, show 1365 * q0Mod 4 + 424 = 2 ^ 4 * 709 by decide,
          show 3 * (4 * k + 1) + 1 = 4 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 709, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 1) + 1) 709 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 1) 1 709 (Or.inl rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 1) + 1 = W + q0Offset 4 by change 3 * (4 * k + 1) + 1 = W + 0; omega] using hs,
           by simpa [show 3 * (4 * k + 1) + 1 + 1 = W + q0Offset 4 + 1 by change 3 * (4 * k + 1) + 2 = W + 0 + 1; omega] using hf⟩
  | 5 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1) + 2) * 1037 := by
      rw [hex, show 1365 * q0Mod 5 + 424 = 2 ^ 5 * 1037 by decide,
          show 3 * (4 * k + 1) + 2 = 5 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 1037, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 1) + 2) 1037 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 1) 2 1037 (Or.inr rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 1) + 2 = W + q0Offset 5 by change 3 * (4 * k + 1) + 2 = W + 0; omega] using hs,
           by simpa [show 3 * (4 * k + 1) + 2 + 1 = W + q0Offset 5 + 1 by change 3 * (4 * k + 1) + 3 = W + 0 + 1; omega] using hf⟩
  | 6 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 2)) * 1201 := by
      rw [hex, show 1365 * q0Mod 6 + 424 = 2 ^ 6 * 1201 by decide,
          show 3 * (4 * k + 2) = 6 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 1201, ← Nat.mul_assoc]
    have hbase := hsurv_v (q0Mod W) (3 * (4 * k + 2)) 1201 (by decide) h1
    obtain ⟨u0, _, hu0, hmod0⟩ := q0_iterH_u8 (4 * k + 2) (q0Mod W) 1201 (by decide) h1
    have hu0_1 : u0 % 8 = 1 := by
      clear hu0 hbase h1 hex
      rw [show (4 * k + 2) % 4 = 2 by omega] at hmod0; simp only at hmod0; omega
    constructor
    · intro t ht
      by_cases hlt : t < 3 * (4 * k + 2)
      · exact hbase t hlt
      · have ht0 : t = 3 * (4 * k + 2) := by
          clear hu0 hbase h1 hex hmod0 hu0_1
          change t < W + 1 at ht; omega
        subst ht0; exact tickOk_three_mul _ _
    · intro hs
      have hsh := survivesTo_shift_H (k := 4 * k + 2) (N := 2) (by
        have heqW : 3 * (4 * k + 2) + 2 = W + q0Offset 6 + 1 := by
          clear hu0 hbase h1 hex hmod0 hu0_1 hs
          change 3 * (4 * k + 2) + 2 = W + 1 + 1; omega
        rw [heqW]; exact hs)
      have hfail := (hsh 1 (by decide)).1 (by decide)
      change (G0 (iterH (4 * k + 2) (q0Mod W))).testBit 0 = false at hfail
      have hx8 : iterH (4 * k + 2) (q0Mod W) % 8 = 5 := (mod8_of_1365_eq hu0).2.2 hu0_1
      have hG0 : (G0 (iterH (4 * k + 2) (q0Mod W))).testBit 0 = true := by
        rw [testBit_eq_of_mod_pow_eq (G0_mod_congr (mod4_of_mod8 hx8)) (j := 0) (by decide)]; decide
      rw [hG0] at hfail; exact Bool.noConfusion hfail
  | 7 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 2) + 1) * 1283 := by
      rw [hex, show 1365 * q0Mod 7 + 424 = 2 ^ 7 * 1283 by decide,
          show 3 * (4 * k + 2) + 1 = 7 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 1283, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 2) + 1) 1283 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 2) 1 1283 (Or.inl rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 2) + 1 = W + q0Offset 7 by change 3 * (4 * k + 2) + 1 = W + 0; omega] using hs,
           by simpa [show 3 * (4 * k + 2) + 1 + 1 = W + q0Offset 7 + 1 by change 3 * (4 * k + 2) + 2 = W + 0 + 1; omega] using hf⟩
  | 8 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex, show 1365 * q0Mod 8 + 424 = 2 ^ 10 * 331 by decide,
          show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 3) + 1) 331 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 3) 1 331 (Or.inl rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 3) + 1 = W + q0Offset 8 by change 3 * (4 * k + 3) + 1 = W + 2; omega] using hs,
           by simpa [show 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 8 + 1 by change 3 * (4 * k + 3) + 2 = W + 2 + 1; omega] using hf⟩
  | 9 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex, show 1365 * q0Mod 9 + 424 = 2 ^ 10 * 331 by decide,
          show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 3) + 1) 331 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 3) 1 331 (Or.inl rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 3) + 1 = W + q0Offset 9 by change 3 * (4 * k + 3) + 1 = W + 1; omega] using hs,
           by simpa [show 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 9 + 1 by change 3 * (4 * k + 3) + 2 = W + 1 + 1; omega] using hf⟩
  | 10 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex, show 1365 * q0Mod 10 + 424 = 2 ^ 10 * 331 by decide,
          show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hs := hsurv_v (q0Mod W) (3 * (4 * k + 3) + 1) 331 (by decide) h1
    have hf := hfail_mod3 (q0Mod W) (4 * k + 3) 1 331 (Or.inl rfl) (by decide) h1
    exact ⟨by simpa [show 3 * (4 * k + 3) + 1 = W + q0Offset 10 by change 3 * (4 * k + 3) + 1 = W + 0; omega] using hs,
           by simpa [show 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 10 + 1 by change 3 * (4 * k + 3) + 2 = W + 0 + 1; omega] using hf⟩
  | 11 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 5)) * 53 := by
      rw [hex, show 1365 * q0Mod 11 + 424 = 2 ^ 15 * 53 by decide,
          show 3 * (4 * k + 5) = 15 + 12 * k by omega, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm 53, ← Nat.mul_assoc]
    have h := hcase_u0_7 (q0Mod W) (4 * k + 5) 53 (by decide) h1 (by rw [show (4 * k + 5) % 4 = 1 by omega]; decide)
    simpa [show 3 * (4 * k + 5) + 2 = W + q0Offset 11 by change 3 * (4 * k + 5) + 2 = W + 6; omega,
           show 3 * (4 * k + 5) + 3 = W + q0Offset 11 + 1 by change 3 * (4 * k + 5) + 3 = W + 6 + 1; omega] using h
  | r + 12 => omega

/-! ## Section 4: Streaming Carry-Cluster Count, Internal Zeros, and Coupled Prefix DFS Verifier -/

/-- One-bit transition of the streaming `00`-separated cluster counter `(c, z)`:
`c` = clusters started so far, `z ∈ {0, 1, 2}` = consecutive zeros since last `1` (capped at 2). -/
def clusterStep (b : Bool) (cz : Nat × Nat) : Nat × Nat :=
  let (c, z) := cz
  if c == 0 then
    if b then (1, 0) else (0, 0)
  else
    if b then (if z ≥ 2 then c + 1 else c, 0)
    else (c, if z == 0 then 1 else 2)

/-- Streaming cluster state after reading bits `0 .. W - 1` of `x`. -/
def clusterState (x : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | W + 1 => clusterStep (x.testBit W) (clusterState x W)

/-- Number of `00`-separated `1`-clusters of `x` within its low `W` bits. -/
def clusterCountPrefix (x W : Nat) : Nat := (clusterState x W).1

/-- Total number of `00`-separated `1`-clusters of a finite integer `x` (equals `popcount (clusterCarry x)`). -/
def clusterCount (x : Nat) : Nat :=
  if x = 0 then 0 else clusterCountPrefix x (Nat.log2 x + 1)

theorem clusterState_mono_c (x W : Nat) :
    (clusterState x W).1 ≤ (clusterState x (W + 1)).1 := by
  change (clusterState x W).1 ≤ (clusterStep (x.testBit W) (clusterState x W)).1
  cases hcz : clusterState x W with
  | mk c z =>
    unfold clusterStep; dsimp only
    cases x.testBit W <;> by_cases hc : c = 0 <;> by_cases hz : z ≥ 2 <;> simp [beq_iff_eq, hc, hz]

theorem clusterCountPrefix_mono {x A B : Nat} (hAB : A ≤ B) :
    clusterCountPrefix x A ≤ clusterCountPrefix x B := by
  obtain ⟨d, rfl⟩ : ∃ d, B = A + d := ⟨B - A, by omega⟩
  clear hAB
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    unfold clusterCountPrefix at ih ⊢
    exact Nat.le_trans ih (clusterState_mono_c x (A + d))

theorem clusterState_congr {x y : Nat} : ∀ W,
    x % 2 ^ W = y % 2 ^ W → clusterState x W = clusterState y W
  | 0, _ => rfl
  | W + 1, h => by
    unfold clusterState
    have hprev : x % 2 ^ W = y % 2 ^ W := by
      apply mod_pow_eq_of_testBit; intro j hj; exact testBit_eq_of_mod_pow_eq h (by omega)
    rw [clusterState_congr W hprev, testBit_eq_of_mod_pow_eq h (j := W) (by omega)]

/-- Trailing zero bits above the MSB do not increase `clusterCountPrefix`. -/
theorem clusterState_zero_ext {x W : Nat} (hzero : ∀ j, W ≤ j → x.testBit j = false) :
    ∀ d, (clusterState x (W + d)).1 = (clusterState x W).1
  | 0 => rfl
  | d + 1 => by
    have heq : W + (d + 1) = (W + d) + 1 := by omega
    rw [heq]
    change (clusterStep (x.testBit (W + d)) (clusterState x (W + d))).1 = (clusterState x W).1
    rw [hzero (W + d) (by omega)]
    have hstep : ∀ cz : Nat × Nat, (clusterStep false cz).1 = cz.1 := by
      intro ⟨c, z⟩; unfold clusterStep; by_cases hc : c = 0 <;> simp [beq_iff_eq, hc]
    rw [hstep, clusterState_zero_ext hzero d]

theorem clusterCountPrefix_le_clusterCount (x W : Nat) :
    clusterCountPrefix x W ≤ clusterCount x := by
  unfold clusterCount
  by_cases hx : x = 0
  · subst hx
    have h0 : ∀ n, clusterState 0 n = (0, 0) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => unfold clusterState; rw [Nat.zero_testBit, ih]; rfl
    simp [clusterCountPrefix, h0]
  · simp only [hx, ↓reduceIte]
    let L := Nat.log2 x + 1
    by_cases hWL : W ≤ L
    · exact clusterCountPrefix_mono hWL
    · have hzero : ∀ j, L ≤ j → x.testBit j = false := by
        intro j hj
        apply testBit_eq_false_of_lt'
        have hlt : x < 2 ^ L := Nat.lt_log2_self
        have hpow : 2 ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
        omega
      have hW : W = L + (W - L) := by omega
      unfold clusterCountPrefix
      rw [hW, clusterState_zero_ext hzero (W - L)]
      exact Nat.le_refl _

/-- Count of internal zero-bits of `x` (zero bits strictly after the first `1`-bit within bits `0..W-1`). -/
def internalZerosState (x : Nat) : Nat → Bool × Nat
  | 0 => (false, 0)
  | W + 1 =>
    let (seen1, zs) := internalZerosState x W
    if x.testBit W then (true, zs)
    else if seen1 then (true, zs + 1) else (false, 0)

/-- Number of zero bits between the lowest `1`-bit and highest `1`-bit of a positive integer `x`. -/
def internalZeros (x : Nat) : Nat :=
  if x = 0 then 0 else (internalZerosState x (Nat.log2 x + 1)).2

/-- Fundamental co-sparse inequality: `2 * (clusterCount x - 1) ≤ internalZeros x` for ALL `x : Nat`.
(Every gap between consecutive `1`-clusters consumes at least two internal zero-bits!) -/
private theorem cluster_internalZeros_inv (x W : Nat) :
    let (c, z) := clusterState x W
    let (seen1, zs) := internalZerosState x W
    (seen1 = decide (0 < c)) ∧
    (c = 0 → zs = 0) ∧
    (0 < c → 2 * (c - 1) + z ≤ zs) := by
  induction W with
  | zero => simp [clusterState, internalZerosState]
  | succ W ih =>
    unfold clusterState internalZerosState
    cases hcs : clusterState x W with
    | mk c z =>
      cases his : internalZerosState x W with
      | mk seen1 zs =>
        rw [hcs, his] at ih
        rcases ih with ⟨hseen, hc0, hcpos⟩
        dsimp only [clusterStep]
        cases hb : x.testBit W with
        | true =>
          by_cases hc : c = 0
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte]
            exact ⟨by simp, fun h => by omega, fun _ => by omega⟩
          · have hcp : 0 < c := by omega
            have h1 := hcpos hcp
            simp only [beq_iff_eq, hc, ↓reduceIte]
            by_cases hz : z ≥ 2
            · simp only [hz, ↓reduceIte]; exact ⟨by simp, fun h => by omega, fun _ => by omega⟩
            · simp only [hz, ↓reduceIte]; exact ⟨by simp [hcp], fun h => by omega, fun _ => by omega⟩
        | false =>
          by_cases hc : c = 0
          · subst hc; simp only [beq_self_eq_true, ↓reduceIte, hseen]; simp
          · have hcp : 0 < c := by omega
            have h1 := hcpos hcp
            have hst : seen1 = true := by rw [hseen]; exact decide_eq_true hcp
            simp only [beq_iff_eq, hc, ↓reduceIte, hst, Bool.false_eq_true]
            cases z with
            | zero =>
              simp only [↓reduceIte]
              exact ⟨by simp [hcp], fun h => False.elim h, fun _ => by omega⟩
            | succ z' =>
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
              exact ⟨by simp [hcp], fun h => False.elim h, fun _ => by omega⟩

theorem two_mul_clusterCount_sub_one_le_internalZeros (x : Nat) :
    2 * (clusterCount x - 1) ≤ internalZeros x := by
  unfold clusterCount internalZeros
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ↓reduceIte, clusterCountPrefix]
    have h := cluster_internalZeros_inv x (Nat.log2 x + 1)
    cases hcs : clusterState x (Nat.log2 x + 1) with
    | mk c z =>
      cases his : internalZerosState x (Nat.log2 x + 1) with
      | mk seen1 zs =>
        rw [hcs, his] at h
        dsimp only at h ⊢
        by_cases hc : c = 0
        · subst hc; omega
        · have := h.2.2 (by omega); omega

/-! ### Coupled Prefix DFS Engine (Pure-Kernel Reducible) -/

/-- Exact gap-state transition at a free phase-0 bit `u`:
`dist = 0` means no head-`1` seen yet; `dist = d + 1` means `d` zeros seen since last head-`1`
(so `dist = 1` means the previous phase-0 sample was `1`).
Returns `some newDist` if valid, `none` if `gaps_011` is violated. -/
def gapStep (dist : Nat) (u : Bool) : Option Nat :=
  match dist with
  | 0 => some (if u then 1 else 0)
  | d + 1 =>
    let g := d + 1
    if u then
      if gapAllowed g then some 1 else none
    else
      if g < 17 then some (g + 1) else none

/-- Running `gapStep` along the first `n` phase-0 samples of `x`. -/
def gapState (x : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 =>
    match gapState x n with
    | none => none
    | some d => gapStep d ((iterH n x).testBit 0)

/-- Soundness of `gapState`: if `CoupledSurvivesTo x N` with `3 * k < N` for all `k < n`, then
`gapState x n ≠ none` AND its value accurately tracks the distance since the last free head-`1`. -/
private theorem gapState_of_coupled (x N : Nat) : ∀ n,
    (∀ k, k < n → 3 * k < N) →
    CoupledSurvivesTo x N →
    ∃ d, gapState x n = some d ∧
      (d = 0 → ∀ j, j < n → (iterH j x).testBit 0 = false) ∧
      (∀ g, d = g + 1 → g < 17 ∧ g < n ∧
        (iterH (n - 1 - g) x).testBit 0 = true ∧
        (∀ j, n - 1 - g < j → j < n → (iterH j x).testBit 0 = false))
  | 0, _, _ => ⟨0, rfl, fun _ _ h => by omega, fun _ h => by omega⟩
  | n + 1, hltN, hc => by
    have hprev := gapState_of_coupled x N n (fun k hk => hltN k (by omega)) hc
    rcases hprev with ⟨d, hgd, hd0, hdpos⟩
    have h3n : 3 * n < N := hltN n (by omega)
    unfold gapState; rw [hgd]
    cases d with
    | zero =>
      cases hu : (iterH n x).testBit 0 with
      | false =>
        refine ⟨0, rfl, fun _ j hj => ?_, fun _ h => by omega⟩
        by_cases hjn : j < n
        · exact hd0 rfl j hjn
        · have heq : j = n := by omega
          subst heq; exact hu
      | true =>
        refine ⟨1, rfl, fun h => by omega, fun g hg => ?_⟩
        have hg0 : g = 0 := by omega
        subst hg0
        refine ⟨by omega, by omega, by simpa using hu, fun j ha hb => by omega⟩
    | succ d' =>
      rcases hdpos d' rfl with ⟨hdlt17, hdlt, hlast1, hmid0⟩
      let j₁ := n - 1 - d'
      cases hu : (iterH n x).testBit 0 with
      | true =>
        have hgap : gapAllowed (d' + 1) = true := by
          have hG := hc.2.1 j₁ n (by omega) h3n hlast1 hu hmid0
          have hsub : n - j₁ = d' + 1 := by omega
          rw [hsub] at hG; exact hG
        unfold gapStep; simp only [hgap, ↓reduceIte]
        refine ⟨1, rfl, fun h => by omega, fun g hg => ?_⟩
        have hg0 : g = 0 := by omega
        subst hg0
        refine ⟨by omega, by omega, by simpa using hu, fun j ha hb => by omega⟩
      | false =>
        have hlt17 : d' + 1 < 17 := by
          by_cases h17 : d' + 1 < 17
          · exact h17
          · have heq16 : d' = 16 := by omega
            have hD := hc.2.2 j₁ (by omega) hlast1
            rcases hD with ⟨j, ha, hb, hj1⟩
            by_cases hjn : j < n
            · rw [hmid0 j ha hjn] at hj1; exact Bool.noConfusion hj1
            · have heq : j = n := by omega
              subst heq; rw [hu] at hj1; exact Bool.noConfusion hj1
        unfold gapStep; simp only [Bool.false_eq_true, ↓reduceIte, hlt17]
        refine ⟨d' + 2, rfl, fun h => by omega, fun g hg => ?_⟩
        have hgd' : g = d' + 1 := by omega
        subst hgd'
        refine ⟨by omega, by omega, by simpa [show n - (d' + 1) = j₁ by omega] using hlast1, ?_⟩
        intro j ha hb
        by_cases hjn : j < n
        · exact hmid0 j (by omega) hjn
        · have heq : j = n := by omega
          subst heq; exact hu

/-- Bitwise evolution of `iter010` via `r30` and the period-3 boundary bit `decide (t % 3 = 1)`. -/
theorem testBit_step010 (x t j : Nat) :
    (step010 t (iter010 t x)).testBit j =
      r30 (if j = 0 then decide (t % 3 = 1) else (iter010 t x).testBit (j - 1))
          ((iter010 t x).testBit j)
          ((iter010 t x).testBit (j + 1)) := by
  unfold step010 r30
  by_cases h1 : t % 3 = 1
  · simp only [h1, ↓reduceIte, decide_true, testBit_G1]
  · simp only [h1, ↓reduceIte, decide_false, testBit_G0]

/-- Incremental pure-Bool 2-diagonal Rule-30 engine (zero `Nat.bitwise` or `Nat` ops in the inner loop!).
At width `w`, index `t` stores `(cell(t, w - 1 - t), leftNeighbor(t, w - 1 - t))`.
Feeding `b = x.testBit w` at the top with `bdy = (w % 3 == 1)` returns `(newDiag, (iter010 w x).testBit 0)`. -/
def diagStep (bdy : Bool) (b : Bool) : List (Bool × Bool) → List (Bool × Bool) × Bool
  | [] => ([(b, bdy)], b)
  | (cur, prev) :: rest =>
    let res := diagStep bdy (r30 prev cur b) rest
    ((b, cur) :: res.1, res.2)

def diagInv (x : Nat) : Nat → Nat → List (Bool × Bool) → Prop
  | _, 0, [] => True
  | t, w + 1, (cur, prev) :: rest =>
    cur = (iter010 t x).testBit w ∧
    prev = (if w = 0 then (t % 3 == 1) else (iter010 t x).testBit (w - 1)) ∧
    diagInv x (t + 1) w rest
  | _, _, _ => False

theorem diagStep_sound (x : Nat) : ∀ w t ds,
    diagInv x t w ds →
    diagInv x t (w + 1) (diagStep ((t + w) % 3 == 1) ((iter010 t x).testBit w) ds).1 ∧
    (diagStep ((t + w) % 3 == 1) ((iter010 t x).testBit w) ds).2 = (iter010 (t + w) x).testBit 0
  | 0, t, [], _ => by
    simp [diagStep, diagInv]
  | 0, _, _ :: _, h => False.elim h
  | w + 1, _, [], h => False.elim h
  | w + 1, t, (cur, prev) :: rest, h => by
    rcases h with ⟨hcur, hprev, hrest⟩
    have hnext : r30 prev cur ((iter010 t x).testBit (w + 1)) = (iter010 (t + 1) x).testBit w := by
      rw [hcur, hprev]
      have htb := testBit_step010 x t w
      have hdec : decide (t % 3 = 1) = (t % 3 == 1) := by by_cases h1 : t % 3 = 1 <;> simp [h1]
      rw [hdec] at htb
      exact htb.symm
    have htw : t + 1 + w = t + (w + 1) := by omega
    have ih := diagStep_sound x w (t + 1) rest hrest
    rw [htw] at ih
    unfold diagStep
    rw [hnext]
    refine ⟨⟨rfl, ?_, ih.1⟩, ih.2⟩
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact hcur

/-- Generic tick-by-tick coupled `*01` + `gaps_011` DFS using the pure-Bool 2-diagonal engine. -/
def checkTickDFS {α : Type} (step : Nat → Bool → α → α) (ok : α → Bool) :
    Nat → Nat → Nat → List (Bool × Bool) → α → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, w, dist, ds, st =>
    let m := w % 3
    let bdy := (m == 1)
    let go (b : Bool) : Bool :=
      let st' := step w b st
      if !ok st' then true
      else
        let res := diagStep bdy b ds
        if m == 1 then
          if res.2 then true else checkTickDFS step ok fuel (w + 1) dist res.1 st'
        else if m == 2 then
          if !res.2 then true else checkTickDFS step ok fuel (w + 1) dist res.1 st'
        else
          match gapStep dist res.2 with
          | none => true
          | some dist' => checkTickDFS step ok fuel (w + 1) dist' res.1 st'
    go false && go true

/-- Number of phase-0 ticks `3*j < w` already processed. -/
def gapCount (w : Nat) : Nat := (w + 2) / 3

theorem checkTickDFS_sound {α : Type} (step : Nat → Bool → α → α) (ok : α → Bool)
    (stFn : Nat → Nat → α) (hstep : ∀ y w, stFn y (w + 1) = step w (y.testBit w) (stFn y w)) :
    ∀ fuel w y dist ds,
      checkTickDFS step ok fuel w dist ds (stFn y w) = true →
      diagInv y 0 w ds →
      gapState y (gapCount w) = some dist →
      (∀ k, k ≤ fuel → ok (stFn y (w + k)) = true) →
      ¬ CoupledSurvivesTo y (w + fuel)
  | 0, _, _, _, _, hchk, _, _, _ => Bool.noConfusion hchk
  | fuel + 1, w, y, dist, ds, hchk, hds, hgap, hok => by
    intro hsurv
    unfold checkTickDFS at hchk
    dsimp only at hchk
    have ⟨hf, ht⟩ := Bool.and_eq_true_iff.1 hchk
    have hbr :
        (let st' := step w (y.testBit w) (stFn y w)
         if !ok st' then true
         else
           let res := diagStep (w % 3 == 1) (y.testBit w) ds
           if w % 3 == 1 then
             if res.2 then true else checkTickDFS step ok fuel (w + 1) dist res.1 st'
           else if w % 3 == 2 then
             if !res.2 then true else checkTickDFS step ok fuel (w + 1) dist res.1 st'
           else
             match gapStep dist res.2 with
             | none => true
             | some dist' => checkTickDFS step ok fuel (w + 1) dist' res.1 st') = true := by
      cases hb : y.testBit w
      · exact hf
      · exact ht
    dsimp only at hbr
    have hst1 : step w (y.testBit w) (stFn y w) = stFn y (w + 1) := (hstep y w).symm
    have hok1 : ok (step w (y.testBit w) (stFn y w)) = true := by rw [hst1]; exact hok 1 (by omega)
    have hdiag := diagStep_sound y w 0 ds hds
    simp only [Nat.zero_add, iter010] at hdiag
    have hbit0 : (diagStep (w % 3 == 1) (y.testBit w) ds).2 = (iter010 w y).testBit 0 := hdiag.2
    have hok' : ∀ k, k ≤ fuel → ok (stFn y (w + 1 + k)) = true := by
      intro k hk; simpa [Nat.add_assoc, Nat.add_comm 1 k] using hok (k + 1) (by omega)
    have hsurv' : CoupledSurvivesTo y (w + 1 + fuel) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hsurv
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ite_false] at hbr
    let res := diagStep (w % 3 == 1) (y.testBit w) ds
    change (if (w % 3 == 1) = true then
              if res.2 = true then true else checkTickDFS step ok fuel (w + 1) dist res.1 (step w (y.testBit w) (stFn y w))
            else if (w % 3 == 2) = true then
              if (!res.2) = true then true else checkTickDFS step ok fuel (w + 1) dist res.1 (step w (y.testBit w) (stFn y w))
            else
              match gapStep dist res.2 with
              | none => true
              | some dist' => checkTickDFS step ok fuel (w + 1) dist' res.1 (step w (y.testBit w) (stFn y w))) = true at hbr
    by_cases hm1 : w % 3 = 1
    · have hfalse : (iter010 w y).testBit 0 = false := (hsurv.1 w (by omega)).1 hm1
      have hres2 : res.2 = false := by dsimp only [res]; rw [hbit0, hfalse]
      have hm1t : (w % 3 == 1) = true := beq_iff_eq.2 hm1
      simp only [hm1t, ite_true, hres2, Bool.false_eq_true, ite_false, hst1] at hbr
      have hgc : gapCount (w + 1) = gapCount w := by unfold gapCount; omega
      exact checkTickDFS_sound step ok stFn hstep fuel (w + 1) y dist
        res.1 hbr hdiag.1 (by rw [hgc]; exact hgap) hok' hsurv'
    · by_cases hm2 : w % 3 = 2
      · have htrue : (iter010 w y).testBit 0 = true := (hsurv.1 w (by omega)).2 hm2
        have hres2 : res.2 = true := by dsimp only [res]; rw [hbit0, htrue]
        have hm1b : (w % 3 == 1) = false := beq_false_of_ne hm1
        have hm2t : (w % 3 == 2) = true := beq_iff_eq.2 hm2
        simp only [hm1b, Bool.false_eq_true, ite_false, hm2t, ite_true, hres2, Bool.not_true, hst1] at hbr
        have hgc : gapCount (w + 1) = gapCount w := by unfold gapCount; omega
        exact checkTickDFS_sound step ok stFn hstep fuel (w + 1) y dist
          res.1 hbr hdiag.1 (by rw [hgc]; exact hgap) hok' hsurv'
      · have hm0 : w % 3 = 0 := by omega
        have h3gc : 3 * gapCount w = w := by unfold gapCount; omega
        have hgc1 : gapCount (w + 1) = gapCount w + 1 := by unfold gapCount; omega
        have hgs := gapState_of_coupled y (w + (fuel + 1)) (gapCount w + 1) (fun k hk => by omega) hsurv
        rcases hgs with ⟨dist', hgd', _, _⟩
        unfold gapState at hgd'; rw [hgap] at hgd'
        have hiterH : (iterH (gapCount w) y).testBit 0 = res.2 := by
          dsimp only [res]; rw [hbit0, ← iter010_three_mul, h3gc]
        rw [hiterH] at hgd'
        have hm1b : (w % 3 == 1) = false := beq_false_of_ne hm1
        have hm2b : (w % 3 == 2) = false := beq_false_of_ne hm2
        simp only [hm1b, hm2b, Bool.false_eq_true, ite_false, hgd', hst1] at hbr
        have hgap1 : gapState y (gapCount (w + 1)) = some dist' := by
          rw [hgc1]; unfold gapState; rw [hgap, hiterH]; exact hgd'
        exact checkTickDFS_sound step ok stFn hstep fuel (w + 1) y dist'
          res.1 hbr hdiag.1 hgap1 hok' hsurv'

set_option maxRecDepth 8192 in
/-- Pure-kernel certificate: single-cluster (`c(x) ≤ 1`) extinction at tick `24` (63 nodes). -/
theorem checkCluster1_ok :
    checkTickDFS (fun _ b cz => clusterStep b cz) (fun cz => Nat.ble cz.1 1) 24 0 0 [] (0, 0) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Pure-kernel certificate: bounded carry-cluster (`c(x) ≤ 6`) extinction at tick `132` (6,957 nodes). -/
theorem checkCluster6_ok :
    checkTickDFS (fun _ b cz => clusterStep b cz) (fun cz => Nat.ble cz.1 6) 132 0 0 [] (0, 0) = true := by
  decide

/-- **Coupled Unrestricted-Width Exclusion 1a (Single-Cluster Extinction):**
Every integer `x : Nat` of ARBITRARY WIDTH and ARBITRARY HAMMING WEIGHT with `clusterCount x ≤ 1`
(no `00` above `v_2(x)`) fails coupled `*01` + `gaps_011` by tick `23` (`¬ CoupledSurvivesTo x 24`). -/
theorem no_coupled_single_cluster {x : Nat} (hc : clusterCount x ≤ 1) :
    ¬ CoupledSurvivesTo x 24 :=
  checkTickDFS_sound (fun _ b cz => clusterStep b cz) (fun cz => Nat.ble cz.1 1) clusterState
    (fun _ _ => rfl) 24 0 x 0 [] checkCluster1_ok trivial rfl
    (fun k _ => by rw [Nat.ble_eq]; exact Nat.le_trans (clusterCountPrefix_le_clusterCount x (0 + k)) hc)

/-- **Coupled Unrestricted-Width Exclusion 1b (Bounded Carry-Clusters `c(x) ≤ 6`):**
Every integer `x : Nat` of ARBITRARY WIDTH and ARBITRARY HAMMING WEIGHT with `clusterCount x ≤ 6`
fails coupled `*01` + `gaps_011` by tick `131` (`¬ CoupledSurvivesTo x 132`). -/
theorem no_coupled_clusterCount_le_6 {x : Nat} (hc : clusterCount x ≤ 6) :
    ¬ CoupledSurvivesTo x 132 :=
  checkTickDFS_sound (fun _ b cz => clusterStep b cz) (fun cz => Nat.ble cz.1 6) clusterState
    (fun _ _ => rfl) 132 0 x 0 [] checkCluster6_ok trivial rfl
    (fun k _ => by rw [Nat.ble_eq]; exact Nat.le_trans (clusterCountPrefix_le_clusterCount x (0 + k)) hc)

/-- **Coupled Co-Sparse Corollary (`internalZeros x ≤ 11`):**
Every finite integer `x : Nat` of ARBITRARY WIDTH (`W = 10^100` included) with at most `11` internal
zero-bits between its lowest and highest `1`-bits fails coupled `*01` + `gaps_011` by tick `131`. -/
theorem no_coupled_internalZeros_le_11 {x : Nat} (hz : internalZeros x ≤ 11) :
    ¬ CoupledSurvivesTo x 132 := by
  have hle := two_mul_clusterCount_sub_one_le_internalZeros x
  exact no_coupled_clusterCount_le_6 (by omega)

/-! ## Section 5: Sharp Forbidden-Block Theorems (`no 000 above v_2` at `25`, `no 111 above bit 2` at `58`) -/

def zero3Step (b : Bool) (st : Nat) : Nat :=
  -- st: 0 = no 1 seen yet; 1 = seen 1 (0 trailing zeros); 2 = seen 1 + 0; 3 = seen 1 + 00; 4 = found 000!
  if st == 4 then 4
  else if st == 0 then (if b then 1 else 0)
  else if b then 1
  else st + 1

def zero3State (x : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 => zero3Step (x.testBit W) (zero3State x W)

theorem zero3State_eq4_sound (x W : Nat) :
    zero3State x W = 4 →
      ∃ i j, i < j ∧ j + 2 < W ∧ x.testBit i = true ∧
        x.testBit j = false ∧ x.testBit (j + 1) = false ∧ x.testBit (j + 2) = false := by
  have hinv : ∀ n,
      (zero3State x n = 1 → ∃ i, i < n ∧ x.testBit i = true) ∧
      (zero3State x n = 2 → (∃ i, i + 1 < n ∧ x.testBit i = true) ∧ n ≥ 2 ∧ x.testBit (n - 1) = false) ∧
      (zero3State x n = 3 → (∃ i, i + 2 < n ∧ x.testBit i = true) ∧ n ≥ 3 ∧
        x.testBit (n - 2) = false ∧ x.testBit (n - 1) = false) ∧
      (zero3State x n = 4 → ∃ i j, i < j ∧ j + 2 < n ∧ x.testBit i = true ∧
        x.testBit j = false ∧ x.testBit (j + 1) = false ∧ x.testBit (j + 2) = false) ∧
      zero3State x n ≤ 4 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun h => by simp [zero3State] at h, fun h => by simp [zero3State] at h,
              fun h => by simp [zero3State] at h, fun h => by simp [zero3State] at h, by simp [zero3State]⟩
    | succ n ih =>
      rcases ih with ⟨h1, h2, h3, h4, hle4⟩
      unfold zero3State
      have hcases : zero3State x n = 0 ∨ zero3State x n = 1 ∨ zero3State x n = 2 ∨
                    zero3State x n = 3 ∨ zero3State x n = 4 := by omega
      rcases hcases with hs | hs | hs | hs | hs <;> rw [hs] <;> cases hb : x.testBit n
      · refine ⟨fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · refine ⟨fun _ => ⟨n, by omega, hb⟩, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · rcases h1 hs with ⟨i0, hi0, hbi0⟩
        refine ⟨fun h => by simp [zero3Step] at h,
                fun _ => ⟨⟨i0, by omega, hbi0⟩, by omega, by simpa using hb⟩,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · refine ⟨fun _ => ⟨n, by omega, hb⟩, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · rcases h2 hs with ⟨⟨i0, hi0, hbi0⟩, hn2, hlast⟩
        refine ⟨fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h,
                fun _ => ⟨⟨i0, by omega, hbi0⟩, by omega, by simpa [show n + 1 - 2 = n - 1 by omega] using hlast, by simpa using hb⟩,
                fun h => by simp [zero3Step] at h, by decide⟩
      · refine ⟨fun _ => ⟨n, by omega, hb⟩, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · rcases h3 hs with ⟨⟨i0, hi0, hbi0⟩, hn3, hlast2, hlast1⟩
        refine ⟨fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h,
                fun _ => ⟨i0, n - 2, by omega, by omega, hbi0, hlast2,
                          by simpa [show n - 2 + 1 = n - 1 by omega] using hlast1,
                          by simpa [show n - 2 + 2 = n by omega] using hb⟩, by decide⟩
      · refine ⟨fun _ => ⟨n, by omega, hb⟩, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h, by decide⟩
      · rcases h4 hs with ⟨i, j, hij, hjn, hi1, hj0, hj1, hj2⟩
        refine ⟨fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h,
                fun _ => ⟨i, j, hij, by omega, hi1, hj0, hj1, hj2⟩, by decide⟩
      · rcases h4 hs with ⟨i, j, hij, hjn, hi1, hj0, hj1, hj2⟩
        refine ⟨fun h => by simp [zero3Step] at h, fun h => by simp [zero3Step] at h,
                fun h => by simp [zero3Step] at h,
                fun _ => ⟨i, j, hij, by omega, hi1, hj0, hj1, hj2⟩, by decide⟩
  exact (hinv W).2.2.2.1

theorem zero3State_eq4_mono {x A B : Nat} (hAB : A ≤ B) (h4 : zero3State x A = 4) :
    zero3State x B = 4 := by
  obtain ⟨d, rfl⟩ : ∃ d, B = A + d := ⟨B - A, by omega⟩
  clear hAB
  induction d with
  | zero => exact h4
  | succ d ih =>
    have heq : A + (d + 1) = (A + d) + 1 := by omega
    rw [heq]; simp only [zero3State, ih]; rfl


def ones3Step (b : Bool) (st : Nat) : Nat :=
  if st == 3 then 3 else if b then st + 1 else 0

def ones3State (x : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 => if W < 3 then 0 else ones3Step (x.testBit W) (ones3State x W)

theorem ones3State_eq3_sound (x W : Nat) :
    ones3State x W = 3 →
      ∃ j, 3 ≤ j ∧ j + 2 < W ∧
        x.testBit j = true ∧ x.testBit (j + 1) = true ∧ x.testBit (j + 2) = true := by
  have hinv : ∀ n,
      (ones3State x n = 1 → n ≥ 4 ∧ x.testBit (n - 1) = true) ∧
      (ones3State x n = 2 → n ≥ 5 ∧ x.testBit (n - 2) = true ∧ x.testBit (n - 1) = true) ∧
      (ones3State x n = 3 → ∃ j, 3 ≤ j ∧ j + 2 < n ∧
        x.testBit j = true ∧ x.testBit (j + 1) = true ∧ x.testBit (j + 2) = true) ∧
      ones3State x n ≤ 3 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun h => by simp [ones3State] at h, fun h => by simp [ones3State] at h,
              fun h => by simp [ones3State] at h, by simp [ones3State]⟩
    | succ n ih =>
      rcases ih with ⟨h1, h2, h3, hle3⟩
      unfold ones3State
      by_cases hlt3 : n < 3
      · simp only [hlt3, ↓reduceIte]
        exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, by decide⟩
      · simp only [hlt3, ↓reduceIte]
        have hcases : ones3State x n = 0 ∨ ones3State x n = 1 ∨ ones3State x n = 2 ∨ ones3State x n = 3 := by omega
        rcases hcases with hs | hs | hs | hs <;> rw [hs] <;> cases hb : x.testBit n
        · exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun h => by simp [ones3Step] at h, by decide⟩
        · exact ⟨fun _ => ⟨by omega, by simpa using hb⟩, fun h => by simp [ones3Step] at h,
                 fun h => by simp [ones3Step] at h, by decide⟩
        · exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun h => by simp [ones3Step] at h, by decide⟩
        · rcases h1 hs with ⟨hn4, hlast⟩
          exact ⟨fun h => by simp [ones3Step] at h,
                 fun _ => ⟨by omega, by simpa [show n + 1 - 2 = n - 1 by omega] using hlast, by simpa using hb⟩,
                 fun h => by simp [ones3Step] at h, by decide⟩
        · exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun h => by simp [ones3Step] at h, by decide⟩
        · rcases h2 hs with ⟨hn5, hlast2, hlast1⟩
          exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun _ => ⟨n - 2, by omega, by omega, hlast2,
                           by simpa [show n - 2 + 1 = n - 1 by omega] using hlast1,
                           by simpa [show n - 2 + 2 = n by omega] using hb⟩, by decide⟩
        · rcases h3 hs with ⟨j, hj3, hjn, hb0, hb1, hb2⟩
          exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun _ => ⟨j, hj3, by omega, hb0, hb1, hb2⟩, by decide⟩
        · rcases h3 hs with ⟨j, hj3, hjn, hb0, hb1, hb2⟩
          exact ⟨fun h => by simp [ones3Step] at h, fun h => by simp [ones3Step] at h,
                 fun _ => ⟨j, hj3, by omega, hb0, hb1, hb2⟩, by decide⟩
  exact (hinv W).2.2.1

theorem ones3State_eq3_mono {x A B : Nat} (hAB : A ≤ B) (h3 : ones3State x A = 3) :
    ones3State x B = 3 := by
  have hA3 : 3 ≤ A := by
    obtain ⟨j, hj3, hjn, _⟩ := ones3State_eq3_sound x A h3; omega
  obtain ⟨d, rfl⟩ : ∃ d, B = A + d := ⟨B - A, by omega⟩
  clear hAB
  induction d with
  | zero => exact h3
  | succ d ih =>
    have heq : A + (d + 1) = (A + d) + 1 := by omega
    rw [heq]
    have hge : ¬ (A + d < 3) := by omega
    simp only [ones3State, hge, ↓reduceIte, ih]; rfl


set_option maxRecDepth 8192 in
theorem checkZero3_ok :
    checkTickDFS (fun _ b st => zero3Step b st) (fun st => st != 4) 25 0 0 [] 0 = true := by
  decide

set_option maxRecDepth 8192 in
theorem checkOnes3_ok :
    checkTickDFS (fun w b st => if w < 3 then 0 else ones3Step b st) (fun st => st != 3) 58 0 0 [] 0 = true := by
  decide

/-- **Sharp Forbidden-Block Theorem 1 (`no 000 above v_2`):**
Every coupled survivor to tick `25` (arbitrary width, arbitrary weight, even in `ℤ₂`) MUST contain
three consecutive zero-bits `000` strictly above its lowest `1`-bit within bits `0..24`. -/
theorem no_coupled_no000_above_v2 {x : Nat} (hsurv : CoupledSurvivesTo x 25) :
    ∃ i j, i < j ∧ j + 2 < 25 ∧ x.testBit i = true ∧
      x.testBit j = false ∧ x.testBit (j + 1) = false ∧ x.testBit (j + 2) = false := by
  by_cases h4 : zero3State x 25 = 4
  · exact zero3State_eq4_sound x 25 h4
  · exfalso
    have hok : ∀ k, k ≤ 25 → (zero3State x (0 + k) != 4) = true := by
      intro k hk
      have hne : zero3State x (0 + k) ≠ 4 := fun hEq => h4 (zero3State_eq4_mono (by omega) hEq)
      exact bne_iff_ne.2 hne
    exact checkTickDFS_sound (fun _ b st => zero3Step b st) (fun st => st != 4) zero3State
      (fun _ _ => rfl) 25 0 x 0 [] checkZero3_ok trivial rfl hok hsurv

/-- **Sharp Forbidden-Block Theorem 2 (`no 111 above bit 2`):**
Every coupled survivor to tick `58` (arbitrary width, arbitrary weight, even in `ℤ₂`) MUST contain
three consecutive `1`-bits `111` at indices `≥ 3` within bits `3..57`. -/
theorem no_coupled_no111_above_2 {x : Nat} (hsurv : CoupledSurvivesTo x 58) :
    ∃ j, 3 ≤ j ∧ j + 2 < 58 ∧
      x.testBit j = true ∧ x.testBit (j + 1) = true ∧ x.testBit (j + 2) = true := by
  by_cases h3 : ones3State x 58 = 3
  · exact ones3State_eq3_sound x 58 h3
  · exfalso
    have hok : ∀ k, k ≤ 58 → (ones3State x (0 + k) != 3) = true := by
      intro k hk
      have hne : ones3State x (0 + k) ≠ 3 := fun hEq => h3 (ones3State_eq3_mono (by omega) hEq)
      exact bne_iff_ne.2 hne
    exact checkTickDFS_sound (fun w b st => if w < 3 then 0 else ones3Step b st) (fun st => st != 3) ones3State
      (fun _ _ => rfl) 58 0 x 0 [] checkOnes3_ok trivial rfl hok hsurv

/-! ## Section 6: Coupled Sparse Exclusion (`popcount x ≤ 24` at Exact Tick `76`) -/

def popcountPrefix (x : Nat) : Nat → Nat
  | 0 => 0
  | W + 1 => popcountPrefix x W + if x.testBit W then 1 else 0

theorem popcountPrefix_add_shiftRight (x : Nat) : ∀ W,
    popcountPrefix x W + popcount (x >>> W) = popcount x
  | 0 => by simp [popcountPrefix]
  | W + 1 => by
    have hih := popcountPrefix_add_shiftRight x W
    have hdiv : x >>> (W + 1) = (x >>> W) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hbit : (if x.testBit W then 1 else 0) = (x >>> W) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      have hm : (x / 2 ^ W) % 2 = 0 ∨ (x / 2 ^ W) % 2 = 1 := by omega
      rcases hm with h0 | h1
      · simp [h0]
      · simp [h1]
    unfold popcountPrefix
    rw [hbit, hdiv]
    by_cases hz : x >>> W = 0
    · rw [hz] at hih ⊢
      simp [popcount_zero] at hih ⊢
      exact hih
    · have heq := popcount_eq (x >>> W) hz
      omega

theorem popcountPrefix_le_popcount (x W : Nat) : popcountPrefix x W ≤ popcount x := by
  have h := popcountPrefix_add_shiftRight x W
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Pure-kernel certificate: coupled sparse exclusion `popcount x ≤ 24` at exact tick `76` (3,492 nodes). -/
theorem checkPop24_ok :
    checkTickDFS (fun _ b p => p + if b then 1 else 0) (fun p => Nat.ble p 24) 76 0 0 [] 0 = true := by
  decide

/-- **Coupled Unrestricted-Width Sparse Exclusion (`popcount x ≤ 24`, formalizing ChatGPT `f28c9fc §4`):**
Every finite integer `x : Nat` of ARBITRARY WIDTH with at most `24` ones fails coupled `*01` + `gaps_011`
by tick `75` (`¬ CoupledSurvivesTo x 76`). -/
theorem no_coupled_popcount_le_24 {x : Nat} (hp : popcount x ≤ 24) :
    ¬ CoupledSurvivesTo x 76 :=
  checkTickDFS_sound (fun _ b p => p + if b then 1 else 0) (fun p => Nat.ble p 24) popcountPrefix
    (fun _ _ => rfl) 76 0 x 0 [] checkPop24_ok trivial rfl
    (fun k _ => by rw [Nat.ble_eq]; exact Nat.le_trans (popcountPrefix_le_popcount x (0 + k)) hp)

/-! ## Section 7: Explicit Physical Bridge from Actual `011` Trap Entry to `CoupledSurvivesTo` -/

/-- Pack the low `W` left-half cells `s (-1), ..., s (-W)` into a natural number (bit `j` = `s (-(j+1))`). -/
def packLeft (s : Int → Bool) : Nat → Nat
  | 0 => 0
  | W + 1 => packLeft s W + if s (-((W + 1 : Nat) : Int)) then 2 ^ W else 0

theorem packLeft_lt (s : Int → Bool) (W : Nat) : packLeft s W < 2 ^ W := by
  induction W with
  | zero => simp [packLeft]
  | succ W ih =>
    unfold packLeft; rw [Nat.pow_succ]
    cases s (-((W + 1 : Nat) : Int)) <;> simp <;> omega

theorem packLeft_testBit (s : Int → Bool) (W j : Nat) :
    (packLeft s W).testBit j = (decide (j < W) && s (-((j + 1 : Nat) : Int))) := by
  induction W with
  | zero => simp [packLeft]
  | succ W ih =>
    unfold packLeft
    cases hb : s (-((W + 1 : Nat) : Int)) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        simp [hj, hj']
      · by_cases heq : j = W
        · subst heq
          simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Nat.lt_succ_self, decide_true, Bool.true_and, hb]
        · have hj' : ¬ j < W + 1 := by omega
          simp [hj, hj']
    | true =>
      simp only [↓reduceIte, add_two_pow_testBit (packLeft_lt s W), ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        have hne : j ≠ W := by omega
        simp [hj, hj', hne]
      · by_cases heq : j = W
        · subst heq
          simp only [Nat.lt_irrefl, decide_false, Bool.false_and, decide_true, Bool.false_or, Nat.lt_succ_self, Bool.true_and, hb]
        · have hj' : ¬ j < W + 1 := by omega
          have hne : j ≠ W := by omega
          simp [hj, hj', hne]

theorem ofNatLeft_packLeft {s : Int → Bool} {W : Nat}
    (hfin : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∀ p : Int, p < 0 → Rule30EtherThree.ofNatLeft (packLeft s W) p = s p := by
  intro p hp
  unfold Rule30EtherThree.ofNatLeft
  simp only [hp, ite_true, packLeft_testBit]
  have hpj : -((((-p).toNat - 1) + 1 : Nat) : Int) = p := by omega
  by_cases hjW : (-p).toNat - 1 < W
  · simp only [hjW, decide_true, Bool.true_and, hpj]
  · simp only [hjW, decide_false, Bool.false_and]
    exact (hfin p (by omega)).symm

/-- Temporal locality of the driven left half `L`: state at step `t` depends only on driver bits `< t`. -/
theorem L_congr_upto {c1 c2 : Nat → Bool} {s1 s2 : Int → Bool} : ∀ t,
    (∀ j, j < t → c1 j = c2 j) →
    (∀ p : Int, p < 0 → s1 p = s2 p) →
    ∀ p : Int, p < 0 → L c1 s1 t p = L c2 s2 t p
  | 0, _, hs, p, hp => by rw [L_zero hp, L_zero hp]; exact hs p hp
  | t + 1, hc, hs, p, hp => by
    rw [L_succ hp, L_succ hp]
    have ih := L_congr_upto t (fun j hj => hc j (by omega)) hs
    rw [ih (p - 1) (by omega), ih p hp]
    by_cases hp1 : p = -1
    · subst hp1
      rw [show (-1 : Int) + 1 = 0 by rfl, L_col0, L_col0, hc t (by omega)]
    · rw [ih (p + 1) (by omega)]

/-- Finite-horizon column-`-1` law under a `011` center interval `[T0, T0 + N]` (requiring one extra center tick `T0 + N`). -/
theorem col_m1_011_local {T0 N : Nat}
    (h : ∀ j, j ≤ N → cell (T0 + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j)
    {t : Nat} (ht : t < N) :
    (t % 3 = 0 → cell (T0 + t) (-1) = !cell (T0 + t) 1) ∧
    (t % 3 = 1 → cell (T0 + t) (-1) = false) ∧
    (t % 3 = 2 → cell (T0 + t) (-1) = true) := by
  have c0 := h t (by omega)
  have c1 := h (t + 1) (by omega)
  rw [Rule30EtherThree.wordAt3_011] at c0 c1
  rw [show T0 + (t + 1) = T0 + t + 1 by omega] at c1
  refine ⟨fun hφ => ?_, fun hφ => ?_, fun hφ => ?_⟩
  · rw [Rule30EtherThree.col_m1, c1, c0, show (t + 1) % 3 = 1 by omega, hφ]; cases cell (T0 + t) 1 <;> rfl
  · rw [Rule30EtherThree.col_m1, c1, c0, show (t + 1) % 3 = 2 by omega, hφ]; rfl
  · rw [Rule30EtherThree.col_m1, c1, c0, show (t + 1) % 3 = 0 by omega, hφ]; rfl

/-- **Explicit Physical Bridge from Actual `011` Trap Entry to `CoupledSurvivesTo`:**
If the single-cell Rule 30 center column follows `011` from age `T` through `T + 3*k0 + N`
(one extra center tick beyond the final head tick `3*k0 + N - 1`), and the driven right half
is already inside `Rule30PeriodThreeEntry.trap011` at least `6` gate steps before `t0 = T + 3*k0`,
then the packed finite left half `x = packLeft (fun p => cell (T + 3*k0) p) (T + 3*k0)`
satisfies `CoupledSurvivesTo x N`. -/
theorem cell_011_coupledSurvivesTo {T k0 N : Nat} (hk0 : 6 ≤ k0)
    (hclock : ∀ j, j ≤ 3 * k0 + N → cell (T + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j)
    (htrap : Rule30PeriodThreeEntry.InTrap Rule30PeriodThreeEntryTables.trap011
      (Rule30PeriodThreeEntry.half Rule30EtherThree.w011 (fun p => Rule30Ether.trueRight T p) 0)
      (3 * (k0 - 6))) :
    CoupledSurvivesTo (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) N := by
  let t0 := T + 3 * k0
  let x := packLeft (fun p => cell t0 p) t0
  have hclock0 : ∀ j, j ≤ N → cell (t0 + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j := by
    intro j hj
    have h := hclock (3 * k0 + j) (by omega)
    rw [show T + (3 * k0 + j) = t0 + j by omega] at h
    rw [h, Rule30EtherThree.wordAt3_011, Rule30EtherThree.wordAt3_011,
        show (3 * k0 + j) % 3 = j % 3 by omega]
  have hhead : ∀ t, t < N → (iter010 t x).testBit 0 = cell (t0 + t) (-1) := by
    intro t ht
    rw [← L_ofNatLeft_eq_iter010_bit0]
    have h1 : L Rule30EtherThree.eff011 (Rule30EtherThree.ofNatLeft x) t (-1) =
        L (fun k => center (t0 + k) && center (t0 + k + 1)) (fun p => cell t0 p) t (-1) := by
      refine L_congr_upto t (fun j hj => ?_) (fun p hp => ?_) (-1) (by omega)
      · unfold Rule30EtherThree.eff011
        rw [Rule30EtherThree.wordAt3_effWord3]
        show (Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j &&
              Rule30EtherThree.wordAt3 Rule30EtherThree.w011 (j + 1)) =
             (cell (t0 + j) 0 && cell (t0 + j + 1) 0)
        rw [hclock0 j (by omega), show t0 + j + 1 = t0 + (j + 1) by omega, hclock0 (j + 1) (by omega)]
      · exact ofNatLeft_packLeft (fun q hq => cell_eq_false_of_lt t0 q hq) p hp
    rw [h1]
    exact cell_eq_L_effective t0 t (-1) (by omega)
  have hsurv : SurvivesTo x N := by
    intro t ht
    unfold tickOk
    rw [hhead t ht]
    have hcm := col_m1_011_local hclock0 ht
    exact ⟨hcm.2.1, hcm.2.2⟩
  have hgate : ∀ j, 3 * j < N →
      Rule30PeriodThreeEntry.gate
        (Rule30PeriodThreeEntry.half Rule30EtherThree.w011 (fun p => Rule30Ether.trueRight T p) 0)
        (3 * (k0 - 6)) (6 + j) = !((iterH j x).testBit 0) := by
    intro j hj
    have hHbit : (iterH j x).testBit 0 = cell (t0 + 3 * j) (-1) := by
      rw [← iter010_three_mul, hhead (3 * j) hj]
    have hcm0 := (col_m1_011_local hclock0 hj).1 (by omega)
    rw [hHbit, hcm0, Bool.not_not]
    unfold Rule30PeriodThreeEntry.gate
    have htick : 3 * (k0 - 6) + 3 * (6 + j) = 3 * k0 + 3 * j := by omega
    rw [htick]
    have hcl : ∀ m, m < 3 * k0 + 3 * j →
        Rule30Ether.trueRight (T + m) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 (m + 0) := by
      intro m hm
      simpa [Rule30Ether.trueRight] using hclock m (by omega)
    have hagree := Rule30PeriodThreeEntry.agree Rule30Ether.trueRight_isR30 hcl
      (3 * k0 + 3 * j) (Nat.le_refl _) 0
    have hhalf : Rule30PeriodThreeEntry.half Rule30EtherThree.w011
        (fun p => Rule30Ether.trueRight T p) 0 (3 * k0 + 3 * j) 1 =
        cell (T + (3 * k0 + 3 * j)) 1 := hagree.symm
    rw [hhalf, show T + (3 * k0 + 3 * j) = t0 + 3 * j by omega]
  refine ⟨hsurv, ?_, ?_⟩
  · intro j1 j2 hlt h3j2 hb1 hb2 hmid
    have hwhite1 : Rule30PeriodThreeEntry.gate
        (Rule30PeriodThreeEntry.half Rule30EtherThree.w011 (fun p => Rule30Ether.trueRight T p) 0)
        (3 * (k0 - 6)) (6 + j1) = false := by
      rw [hgate j1 (by omega), hb1]; rfl
    have hwhite2 : Rule30PeriodThreeEntry.gate
        (Rule30PeriodThreeEntry.half Rule30EtherThree.w011 (fun p => Rule30Ether.trueRight T p) 0)
        (3 * (k0 - 6)) (6 + j2) = false := by
      rw [hgate j2 h3j2, hb2]; rfl
    obtain ⟨g, hg_ok, hg_white, hg_black⟩ :=
      Rule30PeriodThreeEntry.gaps_011 (by omega) htrap (6 + j1) (by omega) hwhite1
    have hge : j2 - j1 = g := by
      by_cases hltg : j2 - j1 < g
      · have hbk := hg_black (j2 - j1) (by omega) hltg
        rw [show 6 + j1 + (j2 - j1) = 6 + j2 by omega, hwhite2] at hbk
        exact Bool.noConfusion hbk
      · by_cases hgtg : g < j2 - j1
        · have h3g : 3 * (j1 + g) < N := by omega
          have hg1 := hgate (j1 + g) h3g
          rw [show 6 + (j1 + g) = 6 + j1 + g by omega, hg_white] at hg1
          have hmidg := hmid (j1 + g) (by omega) (by omega)
          rw [hmidg] at hg1
          exact Bool.noConfusion hg1
        · omega
    rw [hge]
    unfold gapAllowed
    rcases hg_ok with rfl | ⟨hlo, hhi⟩
    · decide
    · simp [hlo, hhi]
  · intro j1 h17 hb1
    have hwhite1 : Rule30PeriodThreeEntry.gate
        (Rule30PeriodThreeEntry.half Rule30EtherThree.w011 (fun p => Rule30Ether.trueRight T p) 0)
        (3 * (k0 - 6)) (6 + j1) = false := by
      rw [hgate j1 (by omega), hb1]; rfl
    obtain ⟨g, hg_ok, hg_white, _⟩ :=
      Rule30PeriodThreeEntry.gaps_011 (by omega) htrap (6 + j1) (by omega) hwhite1
    have hg_pos : 0 < g := by rcases hg_ok with rfl | ⟨hlo, _⟩ <;> omega
    have hg_le17 : g ≤ 17 := by rcases hg_ok with rfl | ⟨_, hhi⟩ <;> omega
    refine ⟨j1 + g, by omega, by omega, ?_⟩
    have hg1 := hgate (j1 + g) (by omega)
    rw [show 6 + (j1 + g) = 6 + j1 + g by omega, hg_white] at hg1
    cases hh : (iterH (j1 + g) x).testBit 0
    · rw [hh] at hg1; exact Bool.noConfusion hg1
    · rfl

/-- **Automatic Post-Trap Bridge:** discharges `InTrap trap011` directly from `Rule30PeriodThreeEntry.finite_enters_011`
whenever `3 * T + 838 ≤ 3 * k0` (i.e. `3 * T + 820 ≤ 3 * (k0 - 6)`). -/
theorem cell_011_post_trap_coupledSurvivesTo {T k0 N : Nat}
    (hlate : 3 * T + 838 ≤ 3 * k0)
    (hclock : ∀ j, j ≤ 3 * k0 + N → cell (T + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j) :
    CoupledSurvivesTo (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) N := by
  have fin : ∀ p, T < p → Rule30Ether.trueRight T p = false :=
    fun p hp => Rule30Diagonals.cell_eq_false_of_gt T p (by omega)
  have htrap := Rule30PeriodThreeEntry.finite_enters_011 fin (φ := 0) (t := 3 * (k0 - 6)) (by omega) (by omega)
  exact cell_011_coupledSurvivesTo (by omega) hclock htrap

/-- **Physical Corollary 1 (Carry-Cluster & Internal-Zero Lower Bounds on Actual `011` Rows):**
After `011` trap entry (+ 6 gate steps), any single-cell Rule 30 row `T + 3*k0` whose center
continues `011` for `132` more ticks must have at least `7` `00`-separated left carry-clusters
and at least `12` internal zero-bits on the left half. -/
theorem cell_011_post_trap_clusterCount_gt_6 {T k0 : Nat}
    (hlate : 3 * T + 838 ≤ 3 * k0)
    (hclock : ∀ j, j ≤ 3 * k0 + 132 → cell (T + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j) :
    7 ≤ clusterCount (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) ∧
    12 ≤ internalZeros (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) := by
  have hc := cell_011_post_trap_coupledSurvivesTo hlate hclock
  have hcc : 7 ≤ clusterCount (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) := by
    by_cases hle : clusterCount (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) ≤ 6
    · exact False.elim (no_coupled_clusterCount_le_6 hle hc)
    · omega
  have hiz := two_mul_clusterCount_sub_one_le_internalZeros (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0))
  exact ⟨hcc, by omega⟩

/-- **Physical Corollary 2 (Left-Half Hamming Weight Lower Bound on Actual `011` Rows):**
After `011` trap entry (+ 6 gate steps), any single-cell Rule 30 row `T + 3*k0` whose center
continues `011` for `76` more ticks must have at least `25` black cells on the left half. -/
theorem cell_011_post_trap_popcount_gt_24 {T k0 : Nat}
    (hlate : 3 * T + 838 ≤ 3 * k0)
    (hclock : ∀ j, j ≤ 3 * k0 + 76 → cell (T + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j) :
    25 ≤ popcount (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) := by
  have hc := cell_011_post_trap_coupledSurvivesTo hlate hclock
  by_cases hle : popcount (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)) ≤ 24
  · exact False.elim (no_coupled_popcount_le_24 hle hc)
  · omega

/-- **Physical Corollary 3 (Forced Left-Half `000` and `111` Runs on Actual `011` Rows):**
After `011` trap entry (+ 6 gate steps), any single-cell Rule 30 row `T + 3*k0` whose center
continues `011` for `58` more ticks must contain both three consecutive white cells `000`
west of a black cell within columns `-1 .. -25` and three consecutive black cells `111` within
columns `-4 .. -58`. -/
theorem cell_011_post_trap_forced_runs {T k0 : Nat}
    (hlate : 3 * T + 838 ≤ 3 * k0)
    (hclock : ∀ j, j ≤ 3 * k0 + 58 → cell (T + j) 0 = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 j) :
    (∃ i j, i < j ∧ j + 2 < 25 ∧
      cell (T + 3 * k0) (-((i + 1 : Nat) : Int)) = true ∧
      cell (T + 3 * k0) (-((j + 1 : Nat) : Int)) = false ∧
      cell (T + 3 * k0) (-((j + 2 : Nat) : Int)) = false ∧
      cell (T + 3 * k0) (-((j + 3 : Nat) : Int)) = false) ∧
    (∃ j, 3 ≤ j ∧ j + 2 < 58 ∧
      cell (T + 3 * k0) (-((j + 1 : Nat) : Int)) = true ∧
      cell (T + 3 * k0) (-((j + 2 : Nat) : Int)) = true ∧
      cell (T + 3 * k0) (-((j + 3 : Nat) : Int)) = true) := by
  have hc58 := cell_011_post_trap_coupledSurvivesTo hlate hclock
  have hc25 := coupledSurvivesTo_mono (N := 25) hc58 (by omega)
  have hbit : ∀ idx, idx < 58 →
      (packLeft (fun p => cell (T + 3 * k0) p) (T + 3 * k0)).testBit idx =
      cell (T + 3 * k0) (-((idx + 1 : Nat) : Int)) := by
    intro idx hidx
    rw [packLeft_testBit]
    have hlt : idx < T + 3 * k0 := by omega
    simp [hlt]
  constructor
  · obtain ⟨i, j, hij, hj25, hi1, hj0, hj1, hj2⟩ := no_coupled_no000_above_v2 hc25
    rw [hbit i (by omega)] at hi1
    rw [hbit j (by omega)] at hj0
    rw [hbit (j + 1) (by omega), show j + 1 + 1 = j + 2 by omega] at hj1
    rw [hbit (j + 2) (by omega), show j + 2 + 1 = j + 3 by omega] at hj2
    exact ⟨i, j, hij, hj25, hi1, hj0, hj1, hj2⟩
  · obtain ⟨j, hj3, hj58, hb0, hb1, hb2⟩ := no_coupled_no111_above_2 hc58
    rw [hbit j (by omega)] at hb0
    rw [hbit (j + 1) (by omega), show j + 1 + 1 = j + 2 by omega] at hb1
    rw [hbit (j + 2) (by omega), show j + 2 + 1 = j + 3 by omega] at hb2
    exact ⟨j, hj3, hj58, hb0, hb1, hb2⟩

end Ruliology.CellularAutomata.Rule30PeriodThreeCoupledArithmetic
