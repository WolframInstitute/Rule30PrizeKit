module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftReset
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30FrontLaw
public import Ruliology.CellularAutomata.Rule30WhiteSpacing

/-!
Author: Jamie McGhee

# LeftSettling

rule30-delayed-obstructions, Section 4.7 (v1.2.0): left-diagonal settling bounds for
single-seed Rule 30, built on WolframInstitute/Rule30PrizeKit.

Included here, self-contained, from rule30-delayed-obstructions (`lean/LeftSettling.lean`,
commit 123a73fe).

The following results are proved in the namespace `Ruliology.CellularAutomata.Rule30LeftSettlingGap7`:

1. no_white_gap_six: no two eventually white left diagonals are at distance 6.
2. no_white_gap_seven: no two eventually white left diagonals are at distance 7.
3. white_spacing_eight: for i < j with i != 2, EvWhite (D i) and EvWhite (D j) imply i + 8 <= j.
4. whiteCount_bound_eight: 8 * whiteCount j <= j + 9 for all j.
5. frontBound_le_pow_div_eight: frontBound k <= 16 * 2 ^ ((k + 8) / 8) for all k.
6. left_settling_log_lower_bound_eight: for s >= 32 and j + 1 <= 8 * Nat.log2 (s / 16),
   frontBound j <= s and D j is settled from row s onward with period 2 ^ whiteCount j.
7. The corresponding bounds obtained using only the exclusion of gap 6 (coefficient 7):
   white_spacing_seven, whiteCount_bound_seven, frontBound_le_pow_div_seven,
   left_settling_log_lower_bound_seven. These give a better lower bound for some values of s.
-/

@[expose] public section

set_option autoImplicit false



namespace Ruliology.CellularAutomata
namespace Rule30LeftSettlingGap7

open Rule30Prize Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded Rule30FrontLaw Rule30WhiteSpacing

/-- D 2 is eventually white (from t ≥ 2 onward). -/
theorem D_two_white : EvWhite (D 2) := by
  refine ⟨2, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  have hs := D_step 0 (k + 1)
  rw [D_zero, D_one k] at hs
  simpa using hs

/-- Backward form of the left-diagonal recurrence. -/
theorem D_bwd (m t : Nat) :
    D m t = xor (D (m + 2) (t + 1)) (D (m + 1) t || D (m + 2) t) := by
  have hs := D_step m t
  cases a : D m t <;> cases b : D (m + 1) t <;> cases c : D (m + 2) t <;> simp_all

/-- No two eventually white left diagonals are at distance 6. -/
theorem no_white_gap_six (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 6))) := by
  rintro ⟨hw, ⟨U, hU⟩⟩
  obtain ⟨B, hB⟩ := D_black_after_white hw
  let M := max B U
  have hstep : ∀ t, M ≤ t →
      D (j + 4) (t + 1) = !(D (j + 3) t || D (j + 4) t) ∧
      D (j + 4) (t + 1) = xor (D (j + 3) t) (D (j + 4) t) := by
    intro t ht
    have e4 := D_step (j + 2) t
    have e5 := D_step (j + 3) t
    have eq0 : D (j + 4) t = D (j + 5) t := D_white_of_eq (j := j + 4) hU t (by omega)
    have eq1 : D (j + 4) (t + 1) = D (j + 5) (t + 1) :=
      D_white_of_eq (j := j + 4) hU (t + 1) (by omega)
    rw [hB t (by omega)] at e4
    rw [← eq0, ← eq1] at e5
    constructor
    · rw [e4]; cases D (j + 3) t <;> cases D (j + 4) t <;> rfl
    · rw [e5]; cases D (j + 3) t <;> cases D (j + 4) t <;> rfl
  have ⟨h1, h2⟩ := hstep M (Nat.le_refl M)
  have ⟨h3, h4⟩ := hstep (M + 1) (by omega)
  cases a : D (j + 3) M <;> cases b : D (j + 4) M <;>
    cases c : D (j + 3) (M + 1) <;> cases d : D (j + 4) (M + 1) <;> simp_all

/-- Forward automaton for a gap-7 white pair: D (j + 1) is eventually a phase of period-4 1110. -/
theorem gap_seven_profile {j : Nat} (hw : EvWhite (D j)) (h7 : EvWhite (D (j + 7))) :
    ∃ M, ∀ t, M ≤ t →
      D j t = false ∧
      ((D (j + 1) t = true  ∧ D (j + 1) (t + 1) = true  ∧ D (j + 1) (t + 2) = true  ∧ D (j + 1) (t + 3) = false ∧ D (j + 1) (t + 4) = true  ∧ D (j + 1) (t + 5) = true) ∨
       (D (j + 1) t = true  ∧ D (j + 1) (t + 1) = true  ∧ D (j + 1) (t + 2) = false ∧ D (j + 1) (t + 3) = true  ∧ D (j + 1) (t + 4) = true  ∧ D (j + 1) (t + 5) = true) ∨
       (D (j + 1) t = true  ∧ D (j + 1) (t + 1) = false ∧ D (j + 1) (t + 2) = true  ∧ D (j + 1) (t + 3) = true  ∧ D (j + 1) (t + 4) = true  ∧ D (j + 1) (t + 5) = false) ∨
       (D (j + 1) t = false ∧ D (j + 1) (t + 1) = true  ∧ D (j + 1) (t + 2) = true  ∧ D (j + 1) (t + 3) = true  ∧ D (j + 1) (t + 4) = false ∧ D (j + 1) (t + 5) = true)) := by
  obtain ⟨W, hW⟩ := hw
  obtain ⟨B, hB⟩ := D_black_after_white ⟨W, hW⟩
  obtain ⟨U, hU⟩ := h7
  let M := max (max W B) U
  have haut : ∀ t, M ≤ t →
      D (j + 3) t = (D (j + 4) t && D (j + 5) t) ∧
      D (j + 4) (t + 1) = !(D (j + 4) t) ∧
      D (j + 5) (t + 1) = xor (D (j + 4) t) (D (j + 5) t) ∧
      D (j + 1) t = !(D (j + 3) (t + 1)) := by
    intro t ht
    have e3 := D_step (j + 1) t
    have e4 := D_step (j + 2) t
    have e5 := D_step (j + 3) t
    have e6 := D_step (j + 4) t
    have eq0 : D (j + 5) t = D (j + 6) t := D_white_of_eq (j := j + 5) hU t (by omega)
    have eq1 : D (j + 5) (t + 1) = D (j + 6) (t + 1) :=
      D_white_of_eq (j := j + 5) hU (t + 1) (by omega)
    rw [hB t (by omega)] at e3 e4
    rw [← eq0, ← eq1] at e6
    have h3 : D (j + 3) t = (D (j + 4) t && D (j + 5) t) := by
      have heq : xor (D (j + 3) t) (D (j + 4) t || D (j + 5) t) =
          xor (D (j + 4) t) (D (j + 5) t || D (j + 5) t) := by rw [← e5, ← e6]
      cases a : D (j + 3) t <;> cases b : D (j + 4) t <;> cases c : D (j + 5) t <;> simp_all
    refine ⟨h3, ?_, ?_, ?_⟩
    · rw [e4, h3]; cases D (j + 4) t <;> cases D (j + 5) t <;> rfl
    · rw [e6]; cases D (j + 4) t <;> cases D (j + 5) t <;> rfl
    · rw [e3]; cases D (j + 1) t <;> rfl
  refine ⟨M, fun t ht => ⟨hW t (by omega), ?_⟩⟩
  have ⟨a0, b0, c0, d0⟩ := haut t (by omega)
  have ⟨a1, b1, c1, d1⟩ := haut (t + 1) (by omega)
  have ⟨a2, b2, c2, d2⟩ := haut (t + 2) (by omega)
  have ⟨a3, b3, c3, d3⟩ := haut (t + 3) (by omega)
  have ⟨a4, b4, c4, d4⟩ := haut (t + 4) (by omega)
  have ⟨a5, b5, c5, d5⟩ := haut (t + 5) (by omega)
  have ⟨a6, _, _, _⟩ := haut (t + 6) (by omega)
  cases h40 : D (j + 4) t <;> cases h50 : D (j + 5) t <;> simp_all

/-- Five-step backward elimination: a gap-7 white pair at k + 7 forces EvBlack (D (k + 2)). -/
theorem gap_seven_bwd_black {k : Nat} (hw : EvWhite (D (k + 7))) (h7 : EvWhite (D (k + 14))) :
    EvBlack (D (k + 2)) := by
  obtain ⟨M, hM⟩ := gap_seven_profile hw h7
  refine ⟨M, fun t ht => ?_⟩
  have ⟨w0, p0⟩ := hM t (by omega)
  have ⟨w1, _⟩ := hM (t + 1) (by omega)
  have ⟨w2, _⟩ := hM (t + 2) (by omega)
  have ⟨w3, _⟩ := hM (t + 3) (by omega)
  have ⟨w4, _⟩ := hM (t + 4) (by omega)
  have ⟨w5, _⟩ := hM (t + 5) (by omega)
  -- Unroll 5 backward steps from (D (k+7), D (k+8)) down to D (k+2) t.
  have f6_0 := D_bwd (k + 6) t
  have f6_1 := D_bwd (k + 6) (t + 1)
  have f6_2 := D_bwd (k + 6) (t + 2)
  have f6_3 := D_bwd (k + 6) (t + 3)
  have f6_4 := D_bwd (k + 6) (t + 4)
  have f5_0 := D_bwd (k + 5) t
  have f5_1 := D_bwd (k + 5) (t + 1)
  have f5_2 := D_bwd (k + 5) (t + 2)
  have f5_3 := D_bwd (k + 5) (t + 3)
  have f4_0 := D_bwd (k + 4) t
  have f4_1 := D_bwd (k + 4) (t + 1)
  have f4_2 := D_bwd (k + 4) (t + 2)
  have f3_0 := D_bwd (k + 3) t
  have f3_1 := D_bwd (k + 3) (t + 1)
  have f2_0 := D_bwd (k + 2) t
  rcases p0 with ⟨u0, u1, u2, u3, u4, u5⟩ | ⟨u0, u1, u2, u3, u4, u5⟩ |
    ⟨u0, u1, u2, u3, u4, u5⟩ | ⟨u0, u1, u2, u3, u4, u5⟩ <;> simp_all

/-- No two eventually white left diagonals are at distance 7. -/
theorem no_white_gap_seven (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 7))) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rintro ⟨hw, h7⟩
    by_cases hge : 7 ≤ j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 7 := ⟨j - 7, by omega⟩
      have hb : EvBlack (D (k + 2)) := gap_seven_bwd_black hw h7
      have hwk : EvWhite (D k) := white_before_black hb
      exact ih k (by omega) ⟨hwk, hw⟩
    · have hj2 : 2 ≤ j := white_index_ge_two hw
      have hjeq : j = 2 := by
        by_cases hne : j = 2
        · exact hne
        · have hs := white_spacing D_two_white hw (by omega)
          omega
      subst hjeq
      -- At j = 2, D 3 alternates every step from t ≥ 2, contradicting period-4 1110.
      obtain ⟨M, hM⟩ := gap_seven_profile hw h7
      obtain ⟨W2, hW2⟩ := D_two_white
      let t := max (max M W2) 2
      have hflip : ∀ u, t ≤ u → D 3 (u + 1) = !(D 3 u) := by
        intro u hu
        have hs := D_step 1 u
        have hu1 : D 1 u = true := by rw [show u = (u - 1) + 1 by omega]; exact D_one (u - 1)
        rw [hu1, hW2 u (by omega)] at hs
        simpa using hs
      have ⟨_, hp⟩ := hM t (by omega)
      have f0 := hflip t (by omega)
      have f1 := hflip (t + 1) (by omega)
      have f2 := hflip (t + 2) (by omega)
      rcases hp with ⟨u0, u1, u2, u3, _, _⟩ | ⟨u0, u1, u2, u3, _, _⟩ |
        ⟨u0, u1, u2, u3, _, _⟩ | ⟨u0, u1, u2, u3, _, _⟩ <;> simp_all

/-- Any two eventually white left diagonals with the first not at index 2 are at least 8 apart. -/
theorem white_spacing_eight {i j : Nat} (hi : EvWhite (D i)) (hj : EvWhite (D j))
    (hij : i < j) (hfirst : i ≠ 2) : i + 8 ≤ j := by
  have hs := white_spacing_six hi hj hij hfirst
  by_cases h6 : j = i + 6
  · subst h6; exact False.elim (no_white_gap_six i ⟨hi, hj⟩)
  · by_cases h7 : j = i + 7
    · subst h7; exact False.elim (no_white_gap_seven i ⟨hi, hj⟩)
    · omega

/-- Counting lemma for separated eventually white diagonals.
The forward induction records either that at most the diagonal at depth 2 is white,
or the most recent white diagonal beyond depth 2, together with the bound established there. -/
theorem count_of_separated_whites (spacing offset : Nat)
    (separated : ∀ left right : Nat, left < right → left ≠ 2 →
      EvWhite (D left) → EvWhite (D right) → left + spacing ≤ right)
    (secondPosition : ∀ position : Nat, 2 < position → EvWhite (D position) → 7 ≤ position)
    (firstFits : spacing ≤ 2 + offset)
    (secondFits : spacing + spacing ≤ 7 + offset) :
    ∀ depth : Nat, spacing * whiteCount depth ≤ depth + offset := by
  classical
  have invariant : ∀ depth : Nat,
      whiteCount depth = 0 ∨
      (whiteCount depth = 1 ∧ ∀ x, x ≤ depth → EvWhite (D x) → x = 2) ∨
      (∃ latest, latest ≤ depth ∧ 2 < latest ∧ EvWhite (D latest) ∧
        spacing * whiteCount depth ≤ latest + offset) := by
    intro depth
    induction depth with
    | zero => exact Or.inl rfl
    | succ n previous =>
      by_cases appears : EvWhite (D (n + 1))
      · have advance : whiteCount (n + 1) = whiteCount n + 1 := by
          simp [whiteCount, appears]
        have lowerBound : 2 ≤ n + 1 := white_index_ge_two appears
        rcases previous with empty | initial | ⟨latest, latestLe, latestGt, latestWhite, latestBound⟩
        · by_cases atTwo : n + 1 = 2
          · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
            intro x xLe xWhite
            by_cases earlier : x ≤ n
            · -- An earlier white diagonal would have made the previous count positive.
              exfalso
              have detect : ∀ limit, ∀ y, y ≤ limit → EvWhite (D y) → 0 < whiteCount limit := by
                intro limit
                induction limit with
                | zero =>
                  intro y yLe yWhite
                  have := white_index_ge_two yWhite
                  omega
                | succ m prior =>
                  intro y yLe yWhite
                  by_cases last : EvWhite (D (m + 1))
                  · simp [whiteCount, last]
                  · have priorCount := prior y (by
                      by_cases same : y = m + 1
                      · subst same; exact False.elim (last yWhite)
                      · omega) yWhite
                    simp [whiteCount, last]
                    exact priorCount
              have := detect n x earlier xWhite
              omega
            · omega
          · have := secondPosition (n + 1) (by omega) appears
            right; right
            refine ⟨n + 1, Nat.le_refl _, by omega, appears, ?_⟩
            rw [advance, empty]
            omega
        · obtain ⟨one, onlyTwo⟩ := initial
          have beyond : 2 < n + 1 := by
            by_cases same : n + 1 = 2
            · exfalso
              -- Depth 2 occurs only once, so any later white diagonal is beyond it.
              have nOne : n = 1 := by omega
              subst nOne
              have zeroOrNone : whiteCount 1 = 0 := whiteCount_one
              omega
            · omega
          have := secondPosition (n + 1) beyond appears
          right; right
          refine ⟨n + 1, Nat.le_refl _, beyond, appears, ?_⟩
          rw [advance, one, Nat.mul_succ, Nat.mul_one]
          omega
        · have distance := separated latest (n + 1) (by omega) (by omega) latestWhite appears
          right; right
          refine ⟨n + 1, Nat.le_refl _, by omega, appears, ?_⟩
          rw [advance, Nat.mul_succ]
          omega
      · have unchanged : whiteCount (n + 1) = whiteCount n := by
          simp [whiteCount, appears]
        rcases previous with empty | ⟨one, onlyTwo⟩ | ⟨latest, latestLe, latestGt, latestWhite, latestBound⟩
        · exact Or.inl (unchanged.trans empty)
        · refine Or.inr (Or.inl ⟨unchanged.trans one, ?_⟩)
          intro x xLe xWhite
          by_cases same : x = n + 1
          · subst same; exact False.elim (appears xWhite)
          · exact onlyTwo x (by omega) xWhite
        · exact Or.inr (Or.inr ⟨latest, by omega, latestGt, latestWhite, by rw [unchanged]; exact latestBound⟩)
  intro depth
  rcases invariant depth with empty | ⟨one, _⟩ | ⟨latest, latestLe, _, _, latestBound⟩
  · rw [empty, Nat.mul_zero]; exact Nat.zero_le _
  · -- A count of one can only occur from depth 2 onward.
    have atLeastTwo : 2 ≤ depth := by
      match depth with
      | 0 => simp [whiteCount] at one
      | 1 => rw [whiteCount_one] at one; cases one
      | d + 2 => omega
    rw [one, Nat.mul_one]
    omega
  · omega

theorem later_white_at_least_seven (position : Nat) (beyond : 2 < position)
    (white : EvWhite (D position)) : 7 ≤ position :=
  white_spacing D_two_white white beyond

/-- White-diagonal count bound: 8 * whiteCount j ≤ j + 9 for all j (tight at j = 7). -/
theorem whiteCount_bound_eight (j : Nat) : 8 * whiteCount j ≤ j + 9 :=
  count_of_separated_whites 8 9
    (fun _ _ order notTwo leftWhite rightWhite => white_spacing_eight leftWhite rightWhite order notTwo)
    later_white_at_least_seven (by decide) (by decide) j

/-- Geometric-series upper bound on periodSum for f j = 2 ^ ((j + 9) / 8). -/
theorem periodSum_pow_div_eight (k : Nat) :
    periodSum (fun j => 2 ^ ((j + 9) / 8)) k ≤ 16 * 2 ^ ((k + 8) / 8) := by
  have hblock : ∀ m, periodSum (fun j => 2 ^ ((j + 9) / 8)) (8 * m + 7) + 17 = 16 * 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      decide
    | succ m ih =>
      have h8 : ∀ r, r < 8 → (8 * m + 7 + r + 9) / 8 = m + 2 := fun r hr => by omega
      have hstep :
          periodSum (fun j => 2 ^ ((j + 9) / 8)) (8 * (m + 1) + 7) =
            periodSum (fun j => 2 ^ ((j + 9) / 8)) (8 * m + 7) + 8 * 2 ^ (m + 2) := by
        rw [show 8 * (m + 1) + 7 = 8 * m + 7 + 8 by omega]
        simp only [periodSum,
          show (8 * m + 7 + 9) / 8 = m + 2 by omega,
          h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
          h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
        omega
      rw [hstep, Nat.pow_succ]
      omega
  have hmono : ∀ a b, a ≤ b →
      periodSum (fun j => 2 ^ ((j + 9) / 8)) a ≤ periodSum (fun j => 2 ^ ((j + 9) / 8)) b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b _ ih =>
      simp only [periodSum]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  by_cases hk0 : k = 0
  · subst hk0; decide
  · have hm : 1 ≤ (k + 8) / 8 := by omega
    have hk : k ≤ 8 * ((k + 8) / 8 - 1) + 7 := by omega
    have h1 := hmono k (8 * ((k + 8) / 8 - 1) + 7) hk
    have h2 := hblock ((k + 8) / 8 - 1)
    have heq : (k + 8) / 8 - 1 + 1 = (k + 8) / 8 := by omega
    rw [heq] at h2
    omega

/-- Exponential-with-rate-1/8 upper bound on frontBound k. -/
theorem frontBound_le_pow_div_eight (k : Nat) :
    frontBound k ≤ 16 * 2 ^ ((k + 8) / 8) := by
  have hper : ∀ j, ∃ T, ∀ t, T ≤ t → D j (t + 2 ^ ((j + 9) / 8)) = D j t := by
    intro j
    have hwc : whiteCount j ≤ (j + 9) / 8 := by
      have := whiteCount_bound_eight j
      omega
    exact EvPer.of_dvd (D_evper_pow_whiteCount j) (Nat.pow_dvd_pow 2 hwc)
  have hfb := frontBound_le_periodSum (f := fun j => 2 ^ ((j + 9) / 8))
    (fun j => Nat.two_pow_pos _) hper k
  have hps := periodSum_pow_div_eight k
  omega

/-- Unconditional logarithmic lower bound on left-diagonal settling (rate 8 * log2 s). -/
theorem left_settling_log_lower_bound_eight (s j : Nat) (hs : 32 ≤ s)
    (hj : j + 1 ≤ 8 * Nat.log2 (s / 16)) :
    frontBound j ≤ s ∧ ∀ t, s ≤ t → D j (t + 2 ^ whiteCount j) = D j t := by
  have hdiv : (j + 8) / 8 ≤ Nat.log2 (s / 16) := by omega
  have hpow1 : 2 ^ ((j + 8) / 8) ≤ 2 ^ Nat.log2 (s / 16) :=
    Nat.pow_le_pow_right (by decide) hdiv
  have hpos : s / 16 ≠ 0 := by omega
  have hpow2 : 2 ^ Nat.log2 (s / 16) ≤ s / 16 :=
    (Nat.le_log2 hpos).1 (Nat.le_refl _)
  have hfb : frontBound j ≤ s := by
    have h1 := frontBound_le_pow_div_eight j
    have h2 : 16 * 2 ^ ((j + 8) / 8) ≤ 16 * (s / 16) :=
      Nat.mul_le_mul_left 16 (Nat.le_trans hpow1 hpow2)
    omega
  refine ⟨hfb, fun t ht => ?_⟩
  obtain ⟨T, hT⟩ := D_evper_pow_whiteCount j
  exact D_period_from_frontBound hT t (Nat.le_trans hfb ht)


/-! ### Bounds with coefficient 7, based on the exclusion of gap 6

The resulting lower bound on the settled front is sometimes larger than the one with coefficient 8.
-/

/-- Any two eventually white left diagonals with the first not at index 2 are at least 7 apart. -/
theorem white_spacing_seven {i j : Nat} (hi : EvWhite (D i)) (hj : EvWhite (D j))
    (hij : i < j) (hfirst : i ≠ 2) : i + 7 ≤ j := by
  have hs := white_spacing_six hi hj hij hfirst
  by_cases he : j = i + 6
  · subst he
    exact False.elim (no_white_gap_six i ⟨hi, hj⟩)
  · omega

/-- White-diagonal count bound from excluding gap 6: 7 * whiteCount j ≤ j + 7 for all j. -/
theorem whiteCount_bound_seven (j : Nat) : 7 * whiteCount j ≤ j + 7 :=
  count_of_separated_whites 7 7
    (fun _ _ order notTwo leftWhite rightWhite => white_spacing_seven leftWhite rightWhite order notTwo)
    later_white_at_least_seven (by decide) (by decide) j

/-- Geometric-series upper bound on the period sum for f j = 2 ^ (j / 7 + 1). -/
theorem periodSum_pow_div_seven (k : Nat) :
    periodSum (fun j => 2 ^ (j / 7 + 1)) k + 13 ≤ 14 * 2 ^ ((k + 6) / 7) := by
  have hblock : ∀ m, periodSum (fun j => 2 ^ (j / 7 + 1)) (7 * m) + 13 = 14 * 2 ^ m := by
    intro m
    induction m with
    | zero => simp [periodSum]
    | succ m ih =>
      have h70 : (7 * m) / 7 = m := by omega
      have h7 : ∀ r, r < 7 → (7 * m + r) / 7 = m := fun r hr => by omega
      have hstep :
          periodSum (fun j => 2 ^ (j / 7 + 1)) (7 * (m + 1)) =
            periodSum (fun j => 2 ^ (j / 7 + 1)) (7 * m) + 7 * 2 ^ (m + 1) := by
        rw [show 7 * (m + 1) = 7 * m + 7 by omega]
        simp only [periodSum, h70, h7 1 (by omega), h7 2 (by omega),
          h7 3 (by omega), h7 4 (by omega), h7 5 (by omega), h7 6 (by omega)]
        omega
      rw [hstep, Nat.pow_succ]
      omega
  have hmono : ∀ a b, a ≤ b →
      periodSum (fun j => 2 ^ (j / 7 + 1)) a ≤ periodSum (fun j => 2 ^ (j / 7 + 1)) b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step b _ ih =>
      simp only [periodSum]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have hk : k ≤ 7 * ((k + 6) / 7) := by omega
  have h1 := hmono k (7 * ((k + 6) / 7)) hk
  have h2 := hblock ((k + 6) / 7)
  omega

/-- Exponential-with-rate-1/7 upper bound on frontBound k. -/
theorem frontBound_le_pow_div_seven (k : Nat) :
    frontBound k ≤ 14 * 2 ^ ((k + 6) / 7) := by
  have hper : ∀ j, ∃ T, ∀ t, T ≤ t → D j (t + 2 ^ (j / 7 + 1)) = D j t := by
    intro j
    have hwc : whiteCount j ≤ j / 7 + 1 := by
      have := whiteCount_bound_seven j
      omega
    exact EvPer.of_dvd (D_evper_pow_whiteCount j) (Nat.pow_dvd_pow 2 hwc)
  have hfb := frontBound_le_periodSum (f := fun j => 2 ^ (j / 7 + 1))
    (fun j => Nat.two_pow_pos _) hper k
  have hps := periodSum_pow_div_seven k
  omega

/-- Logarithmic lower bound on left-diagonal settling with coefficient 7. -/
theorem left_settling_log_lower_bound_seven (s j : Nat) (hs : 14 ≤ s)
    (hj : j ≤ 7 * Nat.log2 (s / 14)) :
    frontBound j ≤ s ∧ ∀ t, s ≤ t → D j (t + 2 ^ whiteCount j) = D j t := by
  have hdiv : (j + 6) / 7 ≤ Nat.log2 (s / 14) := by omega
  have hpow1 : 2 ^ ((j + 6) / 7) ≤ 2 ^ Nat.log2 (s / 14) :=
    Nat.pow_le_pow_right (by decide) hdiv
  have hpos : s / 14 ≠ 0 := by omega
  have hpow2 : 2 ^ Nat.log2 (s / 14) ≤ s / 14 :=
    (Nat.le_log2 hpos).1 (Nat.le_refl _)
  have hfb : frontBound j ≤ s := by
    have h1 := frontBound_le_pow_div_seven j
    have h2 : 14 * 2 ^ ((j + 6) / 7) ≤ 14 * (s / 14) :=
      Nat.mul_le_mul_left 14 (Nat.le_trans hpow1 hpow2)
    omega
  refine ⟨hfb, fun t ht => ?_⟩
  obtain ⟨T, hT⟩ := D_evper_pow_whiteCount j
  exact D_period_from_frontBound hT t (Nat.le_trans hfb ht)


end Rule30LeftSettlingGap7
end Ruliology.CellularAutomata
