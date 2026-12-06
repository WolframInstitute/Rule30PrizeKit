module

public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30LeftRichness

/-!
# Universal census horizon caps, the six-cell `14/99` hearing bridge, and the `B1` census barrier

1. **Universal horizon and vocabulary caps (`census_horizon_pow`, `census_horizon_bound`,
   `horizon_of_pair_rate`, `pairSum_eq_zero_of_agree_inj`)**: every `Census s N` satisfies
   `4 ^ pairSum c.pairs s ≤ N ^ N` and `2 ^ (2 * pairSum c.pairs s) ≤ (min N (2 ^ (s + 1))) ^ N`,
   forcing `N ^ b ≥ (4 ^ a) ^ s` at mean pair rate `a / b` and `pairSum = 0` whenever the first `N`
   rows are pairwise distinct on `[0, -s + 1]`. Also `problem1_implies_horizontalCap` formalizes
   vacuity of `¬ HorizontalCap`.
2. **Six-cell hearing bridge (`problem1_of_six_cell_pairs`, `fourteen_in_ninety_nine`)**: connects
   the 6-cell `(21/2)^m` strip certificate of `Rule30LeftRichness` to `Rule30TerminalHearing`.
3. **Rule-parametric census and `B1` no-go (`rules_90_150_210_not_pairDensity`)**: lifts
   `Rule30TerminalCensus` to arbitrary left-permutive rules `Rule30Realization.run g`, proving sharp
   per-horizon caps `(4 * s + 1) ^ N` (and `(4 * s) ^ N` for Rule 150) and proving via
   `Rule30Realization.barrier` and `Rule30LeftRichness.rule90/150/210_leftWords_le_4n` that Rules
   90, 150, and 210 fail `RulePairDensity g a b` for every `0 < a` and `0 < b`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HearingSixAndBarriers

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30HorizontalDiversity Rule30TerminalCensus Rule30TerminalHearing

theorem pow_le_of_pow_le {x y N : Nat} (hN : 0 < N) (h : x ^ N ≤ y ^ N) : x ≤ y :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left hlt (by omega))

theorem rate_bound_of_budget {s N B a b P : Nat} (hN : 0 < N)
    (hbud : 4 ^ P ≤ B ^ N) (hm : a * (s * N) ≤ b * P) : (4 ^ a) ^ s ≤ B ^ b := by
  apply pow_le_of_pow_le hN
  calc ((4 ^ a) ^ s) ^ N
      = 4 ^ (a * (s * N)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 4 ^ (b * P) := Nat.pow_le_pow_right (by decide) hm
    _ = (4 ^ P) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (B ^ N) ^ b := Nat.pow_le_pow_left hbud b
    _ = (B ^ b) ^ N := Nat.pow_right_comm B N b

theorem growth_gap (u v A : Nat) (hu : 0 < u) (hv : u < v) :
    ∃ L : Nat, ∀ s ≥ L, A * u ^ s < v ^ s := by
  have linear (s : Nat) : (s + u) * u ^ s ≤ u * v ^ s := by
    induction s with
    | zero => simp
    | succ k ih =>
      have step : (k + 1 + u) * u ≤ (u + 1) * (k + u) := calc
        _ = (k + u) * u + u := by rw [show k + 1 + u = (k + u) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (k + u) * u + (k + u) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [Nat.add_mul u 1 (k + u), Nat.one_mul, Nat.mul_comm u (k + u)]
      calc (k + 1 + u) * u ^ (k + 1)
          = ((k + 1 + u) * u) * u ^ k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((u + 1) * (k + u)) * u ^ k := Nat.mul_le_mul_right _ step
        _ = (u + 1) * ((k + u) * u ^ k) := Nat.mul_assoc ..
        _ ≤ v * (u * v ^ k) := Nat.mul_le_mul (by omega) ih
        _ = u * v ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨u * A + 1, fun s hs => Nat.lt_of_not_ge fun low => ?_⟩
  have h := Nat.le_trans (linear s) (Nat.mul_le_mul_left u low)
  rw [← Nat.mul_assoc] at h
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu))

theorem problem1_implies_horizontalCap (h : Rule30Prize.Problem1) (K p q : Nat) :
    HorizontalCap K p q :=
  fun {T P} hp per => False.elim (h ⟨T, P, hp, per⟩)

theorem not_horizontalCap_implies_not_problem1 {K p q : Nat} (h : ¬ HorizontalCap K p q) :
    ¬ Rule30Prize.Problem1 :=
  fun hp1 => h (problem1_implies_horizontalCap hp1 K p q)

theorem covers_range (s N : Nat) : Rule30TerminalCensus.Covers (List.range N) s N :=
  fun t ht => ⟨t, List.mem_range.mpr ht, fun _ _ => rfl⟩

theorem census_horizon_pow {s N : Nat} (c : Census s N) :
    4 ^ pairSum c.pairs s ≤ N ^ N := by
  simpa using single_width_budget c (List.range N) (covers_range s N)

theorem binaryWords_length : ∀ n : Nat, (binaryWords n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [binaryWords, List.length_append, List.length_map, binaryWords_length n, Nat.pow_succ]
    omega

theorem H_le_two_pow (s : Nat) : H s ≤ 2 ^ (s + 1) := by
  unfold H language
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [binaryWords_length]; exact Nat.le_refl _)

theorem census_min_vocab_bound {s N : Nat} (c : Census s N) :
    4 ^ pairSum c.pairs s ≤ (min N (H s)) ^ N := by
  by_cases h : N ≤ H s
  · rw [Nat.min_eq_left h]; exact census_horizon_pow c
  · rw [Nat.min_eq_right (by omega)]; exact vocabulary_budget c

theorem census_horizon_bound {s N : Nat} (c : Census s N) :
    2 ^ (2 * pairSum c.pairs s) ≤ (min N (2 ^ (s + 1))) ^ N := by
  have h4 : 2 ^ (2 * pairSum c.pairs s) = 4 ^ pairSum c.pairs s := by
    rw [Nat.pow_mul]
  rw [h4]
  by_cases h : N ≤ 2 ^ (s + 1)
  · rw [Nat.min_eq_left h]; exact census_horizon_pow c
  · rw [Nat.min_eq_right (by omega)]
    exact Nat.le_trans (vocabulary_budget c) (Nat.pow_le_pow_left (H_le_two_pow s) N)

theorem horizon_of_pair_rate {s N a b : Nat} (c : Census s N) (hN : 0 < N)
    (hm : a * (s * N) ≤ b * pairSum c.pairs s) : (4 ^ a) ^ s ≤ N ^ b :=
  rate_bound_of_budget hN (census_horizon_pow c) hm

theorem pairSum_eq_zero_of_agree_inj {s N : Nat} (c : Census s N)
    (hinj : ∀ t < N, ∀ u < N, Agree s t u → t = u) : pairSum c.pairs s = 0 := by
  have hempty : ∀ r < s, c.pairs r = [] := by
    intro r hr
    cases hpr : c.pairs r with
    | nil => rfl
    | cons p ps =>
      have hp : p ∈ c.pairs r := by simp [hpr]
      have h1 : p.1 + r < N := c.within r hr p.1 (by simp [hpr, endpoints])
      have h2 : p.2 + r < N := c.within r hr p.2 (by simp [hpr, endpoints])
      have hf := c.split r hr p hp
      have heq := hinj p.1 (by omega) p.2 (by omega) hf.1
      exact False.elim (hf.2 (by rw [heq]))
  have hsum : ∀ r ≤ s, pairSum c.pairs r = 0 := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hrs
      rw [pairSum, ih (by omega), hempty r (by omega)]
      rfl
  exact hsum s (Nat.le_refl s)

theorem seg_eq (f : Nat → Bool) : ∀ t n,
    Rule30Certificates.HorizontalDiversity.segment f t n = Rule30LeftRichnessStripCert.segment f t n
  | _, 0 => rfl
  | t, n + 1 => by
    simp only [Rule30Certificates.HorizontalDiversity.segment, Rule30LeftRichnessStripCert.segment,
      seg_eq f (t + 1) n]

theorem six_covers : Rule30HorizontalDiversity.Covers (Rule30LeftRichness.dfaWords 0) := by
  intro x t n
  rw [seg_eq, seg_eq]
  exact Rule30LeftRichness.strip_or_words_mem x t n

theorem dfaWords_len_pow : ∀ (c : List Bool) (q : Nat),
    (Rule30LeftRichnessStripCert.dfaWords q c).length ≤ 2 ^ c.length
  | [], q => by
    by_cases hq : q < Rule30LeftRichnessStripCert.kM <;> simp [Rule30LeftRichnessStripCert.dfaWords, hq]
  | false :: cs, q => by
    have h1 := dfaWords_len_pow cs (Rule30LeftRichnessStripCert.e00 q)
    have h2 := dfaWords_len_pow cs (Rule30LeftRichnessStripCert.e01 q)
    by_cases hq : q < Rule30LeftRichnessStripCert.kM
    · simp only [Rule30LeftRichnessStripCert.dfaWords, hq, ↓reduceIte, List.length_append,
        List.length_map, List.length_cons, Nat.pow_succ]
      omega
    · simp [Rule30LeftRichnessStripCert.dfaWords, hq]
  | true :: cs, q => by
    have h1 := dfaWords_len_pow cs (Rule30LeftRichnessStripCert.e11 q)
    by_cases hq : q < Rule30LeftRichnessStripCert.kM
    · simp only [Rule30LeftRichnessStripCert.dfaWords, hq, ↓reduceIte, List.length_map,
        List.length_cons, Nat.pow_succ]
      omega
    · simp [Rule30LeftRichnessStripCert.dfaWords, hq]

def sixBudget (n : Nat) : Nat :=
  if n % 12 = 0 then 147 * 21 ^ (n / 12) / (16 * 2 ^ (n / 12)) else 2 ^ n

theorem six_bound (c : List Bool) :
    (Rule30LeftRichness.dfaWords 0 c).length ≤ sixBudget c.length := by
  by_cases h : c.length % 12 = 0
  · simp only [sixBudget, h, ↓reduceIte]
    have hc : c.length = 12 * (c.length / 12) := by omega
    have h' := Rule30LeftRichness.strip_or_word_count (c.length / 12) c hc
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr
    rw [Nat.mul_comm]
    exact h'
  · simp only [sixBudget, h, ↓reduceIte]
    exact dfaWords_len_pow c 0

theorem six_cell_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (m : Nat) :
    16 * 2 ^ m * H (12 * m) ≤ 16 * 2 ^ m * T + P * (147 * 21 ^ m) := by
  have h := horizontal_count_of_channel (Rule30LeftRichness.dfaWords 0) (budget := sixBudget)
    six_bound six_covers hp per (12 * m)
  have hb : sixBudget (12 * m) = 147 * 21 ^ m / (16 * 2 ^ m) := by
    simp [sixBudget, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by decide : 0 < 12)]
  rw [hb] at h
  calc 16 * 2 ^ m * H (12 * m)
      ≤ 16 * 2 ^ m * (T + P * (147 * 21 ^ m / (16 * 2 ^ m))) := Nat.mul_le_mul_left _ h
    _ = 16 * 2 ^ m * T + P * ((147 * 21 ^ m / (16 * 2 ^ m)) * (16 * 2 ^ m)) := by
        rw [Nat.mul_add]; ac_rfl
    _ ≤ 16 * 2 ^ m * T + P * (147 * 21 ^ m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _

theorem row_take {w w' : Nat} (h : w ≤ w') (t : Nat) : (row w' t).take (w + 1) = row w t := by
  unfold row
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

theorem H_mono {w w' : Nat} (h : w ≤ w') : H w ≤ H w' := by
  have hc : ∀ t, row w t ∈ (language w').map (List.take (w + 1)) := fun t =>
    List.mem_map.mpr ⟨row w' t, mem_language.mpr ⟨t, rfl⟩, row_take h t⟩
  simpa [H] using count_le_cover hc

theorem four_pow_twelve (a : Nat) : (4 ^ a) ^ 12 = 2 ^ (24 * a) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; omega

theorem problem1_of_six_cell_pairs {a b : Nat} (gap : 21 ^ b < 2 ^ (24 * a + b))
    (ab : PairDensity a b) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  obtain ⟨L, hL⟩ := growth_gap (21 ^ b) (2 ^ (24 * a + b)) (2 ^ (24 * a) * (16 * T + 147 * P) ^ b)
    (Nat.pow_pos (by decide)) gap
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab (12 * L)
  have hv := rate_bound_of_budget hN (vocabulary_budget c) hm
  have hcap := six_cell_count hP per (s / 12 + 1)
  generalize hk : s / 12 = k at hcap
  have hks : 12 * k ≤ s := by omega
  have hkL : L ≤ k + 1 := by omega
  have hsm : s ≤ 12 * (k + 1) := by omega
  have hpow : 2 ^ (k + 1) ≤ 21 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
  have h1 : H (12 * (k + 1)) * 2 ^ (k + 1) ≤ (16 * T + 147 * P) * 21 ^ (k + 1) := calc
    _ = 2 ^ (k + 1) * H (12 * (k + 1)) := Nat.mul_comm _ _
    _ ≤ 16 * (2 ^ (k + 1) * H (12 * (k + 1))) := Nat.le_mul_of_pos_left _ (by decide)
    _ = 16 * 2 ^ (k + 1) * H (12 * (k + 1)) := (Nat.mul_assoc ..).symm
    _ ≤ 16 * 2 ^ (k + 1) * T + P * (147 * 21 ^ (k + 1)) := hcap
    _ ≤ 16 * 21 ^ (k + 1) * T + P * (147 * 21 ^ (k + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) _
    _ = (16 * T + 147 * P) * 21 ^ (k + 1) := by rw [Nat.add_mul]; ac_rfl
  have h2 : (H (12 * (k + 1))) ^ b * (2 ^ b) ^ (k + 1) ≤ (16 * T + 147 * P) ^ b * (21 ^ b) ^ (k + 1) := by
    have := Nat.pow_le_pow_left h1 b
    rwa [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm 2, Nat.pow_right_comm 21] at this
  have h3 : (4 ^ a) ^ (12 * k) ≤ (H (12 * (k + 1))) ^ b :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hks)
      (Nat.le_trans hv (Nat.pow_le_pow_left (H_mono hsm) b))
  have e : (2 ^ (24 * a + b)) ^ (k + 1) = 2 ^ (24 * a) * ((4 ^ a) ^ (12 * k) * (2 ^ b) ^ (k + 1)) := by
    rw [Nat.pow_mul (4 ^ a) 12 k, four_pow_twelve, Nat.pow_add 2 (24 * a) b,
      Nat.mul_pow (2 ^ (24 * a)) (2 ^ b) (k + 1), Nat.pow_succ (2 ^ (24 * a)) k]
    ac_rfl
  have h4 : (2 ^ (24 * a + b)) ^ (k + 1) ≤ 2 ^ (24 * a) * (16 * T + 147 * P) ^ b * (21 ^ b) ^ (k + 1) := by
    rw [e, Nat.mul_assoc (2 ^ (24 * a))]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h3) h2)
  exact Nat.not_lt_of_ge h4 (hL (k + 1) hkL)

set_option exponentiation.threshold 512 in
theorem fourteen_in_ninety_nine (h : PairDensity 14 99) : Rule30Prize.Problem1 :=
  problem1_of_six_cell_pairs (by decide) h

/-! ### Rule-Parametric Terminal Census & `B1` Separation for Rules 90, 150, and 210 -/

def rBit (g : Bool → Bool → Bool) (t j : Nat) : Bool := run g t (-(j : Int))

def rAgree (g : Bool → Bool → Bool) (s t u : Nat) : Prop := ∀ j < s, rBit g t j = rBit g u j

def rFork (g : Bool → Bool → Bool) (s t u : Nat) : Prop := rAgree g s t u ∧ rBit g t s ≠ rBit g u s

private theorem rTick (g : Bool → Bool → Bool) {t j : Nat} (hj : 0 < j) :
    rBit g (t + 1) j = xor (rBit g t (j + 1)) (g (rBit g t j) (rBit g t (j - 1))) := by
  unfold rBit
  show xor (run g t (-(j : Int) - 1)) (g (run g t (-(j : Int))) (run g t (-(j : Int) + 1))) = _
  congr 1
  · congr 1; omega
  · congr 1; congr 1; omega

private theorem xor_ne_left {a b m : Bool} (h : a ≠ b) : xor a m ≠ xor b m := by
  cases a <;> cases b <;> cases m <;> simp at h ⊢

theorem rFork_step (g : Bool → Bool → Bool) {s t u : Nat} (hs : 0 < s)
    (old : rFork g (s + 1) t u) (hc : rBit g (t + 1) 0 = rBit g (u + 1) 0) :
    rFork g s (t + 1) (u + 1) := by
  obtain ⟨same, diff⟩ := old
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases z : j = 0
    · simpa [z] using hc
    · rw [rTick g (by omega : 0 < j), rTick g (by omega : 0 < j),
        same (j + 1) (by omega), same j (by omega), same (j - 1) (by omega)]
  · rw [rTick g hs, rTick g hs, same s (by omega), same (s - 1) (by omega)]
    exact xor_ne_left diff

theorem rFork_transport (g : Bool → Bool → Bool) {s r t u : Nat} (hr : r < s)
    (old : rFork g s t u) (hc : ∀ j, 0 < j → j ≤ r → rBit g (t + j) 0 = rBit g (u + j) 0) :
    rFork g (s - r) (t + r) (u + r) := by
  induction r with
  | zero => simpa using old
  | succ r ih =>
    have h := ih (by omega) (fun j hj hjr => hc j hj (by omega))
    have h' : rFork g ((s - (r + 1)) + 1) (t + r) (u + r) := by
      rwa [show s - (r + 1) + 1 = s - r by omega]
    exact rFork_step g (by omega) h' (by simpa [Nat.add_assoc] using hc (r + 1) (by omega) (Nat.le_refl _))

structure RuleCensus (g : Bool → Bool → Bool) (s N : Nat) where
  pairs : Nat → List (Nat × Nat)
  disjoint : ∀ r < s, (endpoints (pairs r)).Nodup
  within : ∀ r < s, ∀ t ∈ endpoints (pairs r), t + r < N
  split : ∀ r < s, ∀ p ∈ pairs r, rFork g s p.1 p.2
  future : ∀ r < s, ∀ p ∈ pairs r, ∀ i, 0 < i → i ≤ r → rBit g (p.1 + i) 0 = rBit g (p.2 + i) 0

def rCovers (g : Bool → Bool → Bool) (C : List Nat) (s N : Nat) : Prop :=
  ∀ t < N, ∃ u ∈ C, rAgree g (s + 1) u t

def RulePairDensity (g : Bool → Bool → Bool) (a b : Nat) : Prop :=
  ∀ L : Nat, ∃ s ≥ L, ∃ N > 0, ∃ c : RuleCensus g s N,
    a * (s * N) ≤ b * pairSum c.pairs s

theorem rBit_g30_eq (t j : Nat) : rBit g30 t j = bit t j :=
  run30_eq_cell t (-(j : Int))

theorem rAgree_g30_iff (s t u : Nat) : rAgree g30 s t u ↔ Agree s t u := by
  simp only [rAgree, Agree, rBit_g30_eq]

theorem rFork_g30_iff (s t u : Nat) : rFork g30 s t u ↔ Fork s t u := by
  simp only [rFork, Fork, rAgree_g30_iff, rBit_g30_eq]

theorem rulePairDensity_g30_iff (a b : Nat) : RulePairDensity g30 a b ↔ PairDensity a b := by
  constructor
  · intro h L
    obtain ⟨s, hs, N, hN, c, hm⟩ := h L
    refine ⟨s, hs, N, hN, ⟨c.pairs, c.disjoint, c.within,
      fun r hr p hp => (rFork_g30_iff s p.1 p.2).mp (c.split r hr p hp),
      fun r hr p hp i hi hir => by simpa only [← rBit_g30_eq] using c.future r hr p hp i hi hir⟩, hm⟩
  · intro h L
    obtain ⟨s, hs, N, hN, c, hm⟩ := h L
    refine ⟨s, hs, N, hN, ⟨c.pairs, c.disjoint, c.within,
      fun r hr p hp => (rFork_g30_iff s p.1 p.2).mpr (c.split r hr p hp),
      fun r hr p hp i hi hir => by simpa only [rBit_g30_eq] using c.future r hr p hp i hi hir⟩, hm⟩

noncomputable def rPool (g : Bool → Bool → Bool) (C : List Nat) (j t : Nat) : Nat := by
  classical exact (C.filter fun u => decide (rAgree g j u t)).length

private theorem rCons_pool (g : Bool → Bool → Bool) (a : Nat) (C : List Nat) (j t : Nat) :
    rPool g (a :: C) j t =
      rPool g C j t + (if @decide (rAgree g j a t) (Classical.propDecidable _) then 1 else 0) := by
  classical by_cases h : rAgree g j a t <;> simp [rPool, h]

private theorem rShrink (g : Bool → Bool → Bool) (C : List Nat) (j t : Nat) :
    rPool g C (j + 1) t ≤ rPool g C j t := by
  classical
  induction C with
  | nil => simp [rPool]
  | cons a C ih =>
    have imp (h : rAgree g (j + 1) a t) : rAgree g j a t := fun i hi => h i (by omega)
    by_cases h : rAgree g (j + 1) a t <;> by_cases h' : rAgree g j a t <;>
      simp [rCons_pool, h, h'] <;> grind

private theorem rPool_eq (g : Bool → Bool → Bool) (C : List Nat) {j t u : Nat}
    (same : rAgree g j t u) : rPool g C j t = rPool g C j u := by
  classical
  have ab (k : Nat) : rAgree g j k t ↔ rAgree g j k u :=
    ⟨fun h i hi => (h i hi).trans (same i hi), fun h i hi => (h i hi).trans (same i hi).symm⟩
  simp only [rPool, ab]

private theorem rCapacity (g : Bool → Bool → Bool) (C : List Nat) {j t u : Nat}
    (hf : rFork g j t u) : rPool g C (j + 1) t + rPool g C (j + 1) u ≤ rPool g C j t := by
  classical
  induction C with
  | nil => simp [rPool]
  | cons a C ih =>
    have only (h1 : rAgree g (j + 1) a t) (h2 : rAgree g (j + 1) a u) : False :=
      hf.2 ((h1 j (by omega)).symm.trans (h2 j (by omega)))
    have ht (h1 : rAgree g (j + 1) a t) : rAgree g j a t := fun i hi => h1 i (by omega)
    have hu (h2 : rAgree g (j + 1) a u) : rAgree g j a t :=
      fun i hi => (h2 i (by omega)).trans (hf.1 i hi).symm
    by_cases h1 : rAgree g (j + 1) a t <;> by_cases h2 : rAgree g (j + 1) a u <;>
      by_cases h3 : rAgree g j a t <;> simp [rCons_pool, h1, h2, h3] <;> grind

private theorem geom_four (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have aux (x d : Nat) : 4 * (x * (x + d)) ≤ (x + (x + d)) * (x + (x + d)) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]; omega
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact aux a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa [Nat.add_comm, Nat.mul_comm] using aux b d

private theorem rFork_cost (g : Bool → Bool → Bool) (C : List Nat) {j t u : Nat}
    (hf : rFork g j t u) :
    4 * (rPool g C (j + 1) t * rPool g C (j + 1) u) ≤ rPool g C j t * rPool g C j u := by
  have h := rCapacity g C hf
  rw [← rPool_eq g C hf.1]
  exact Nat.le_trans (geom_four _ _) (Nat.mul_le_mul h h)

private def listProd (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | t :: ts => f t * listProd f ts

private theorem perm_listProd (f : Nat → Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    listProd f xs = listProd f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [listProd, ih]
  | swap _ _ _ => simp [listProd, Nat.mul_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem append_listProd (f : Nat → Nat) (xs ys : List Nat) :
    listProd f (xs ++ ys) = listProd f xs * listProd f ys := by
  induction xs with
  | nil => simp [listProd]
  | cons _ _ ih => simp [listProd, ih, Nat.mul_assoc]

private theorem listProd_mono {f g : Nat → Nat} (xs : List Nat) (h : ∀ t ∈ xs, f t ≤ g t) :
    listProd f xs ≤ listProd g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.mul_le_mul (h _ (by simp)) (ih fun t ht => h _ (by simp [ht]))

private theorem complete_perm (xs ys : List Nat) (hn : xs.Nodup) (hs : xs ⊆ ys) :
    ∃ zs, ys.Perm (xs ++ zs) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, List.Perm.refl _⟩
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have hm : a ∈ ys := hs (by simp)
    obtain ⟨zs, hz⟩ := ih (ys.erase a) hn fun t ht =>
      (List.mem_erase_of_ne (by intro eq; subst eq; exact ha ht)).mpr (hs (by simp [ht]))
    exact ⟨zs, (List.perm_cons_erase hm).trans (hz.cons a)⟩

private theorem rRaw_cost (g : Bool → Bool → Bool) (C : List Nat) (j : Nat)
    (pairs : List (Nat × Nat)) (h : ∀ p ∈ pairs, rFork g j p.1 p.2) :
    4 ^ pairs.length * listProd (rPool g C (j + 1)) (endpoints pairs) ≤
      listProd (rPool g C j) (endpoints pairs) := by
  induction pairs with
  | nil => simp [listProd, endpoints]
  | cons a l ih =>
    have one := rFork_cost g C (h a (by simp))
    have tail := ih fun t ht => h t (by simp [ht])
    have z := Nat.mul_le_mul one tail
    simpa only [List.length_cons, Nat.pow_succ, endpoints, listProd,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using z

private noncomputable def rLedger (g : Bool → Bool → Bool) (C : List Nat) (N j : Nat) : Nat :=
  listProd (rPool g C j) (List.range N)

private theorem rStep_cost (g : Bool → Bool → Bool) (C : List Nat) (N j : Nat)
    (pairs : List (Nat × Nat)) (hn : (endpoints pairs).Nodup)
    (inside : ∀ t ∈ endpoints pairs, t < N) (h : ∀ p ∈ pairs, rFork g j p.1 p.2) :
    4 ^ pairs.length * rLedger g C N (j + 1) ≤ rLedger g C N j := by
  obtain ⟨rest, perm⟩ := complete_perm (endpoints pairs) (List.range N) hn
    fun t ht => List.mem_range.mpr (inside t ht)
  unfold rLedger
  rw [perm_listProd _ perm, perm_listProd (rPool g C j) perm,
    append_listProd, append_listProd, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (rRaw_cost g C j pairs h) (listProd_mono rest fun t _ => rShrink g C j t)

private def rMoved (r : Nat) (pairs : List (Nat × Nat)) := pairs.map fun p => (p.1 + r, p.2 + r)

private theorem rMoved_ends (r : Nat) (l : List (Nat × Nat)) :
    endpoints (rMoved r l) = (endpoints l).map (fun t => t + r) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa only [rMoved, List.map_cons, endpoints, List.cons.injEq, true_and] using ih

private theorem rOne_level {g : Bool → Bool → Bool} {s N : Nat} (c : RuleCensus g s N)
    (C : List Nat) {r : Nat} (hr : r < s) :
    4 ^ (c.pairs r).length * rLedger g C N (s - r + 1) ≤ rLedger g C N (s - r) := by
  let l := rMoved r (c.pairs r)
  have sz : l.length = (c.pairs r).length := by simp [l, rMoved]
  rw [← sz]
  apply rStep_cost g C N (s - r) l
  · rw [rMoved_ends]
    exact List.Pairwise.map (fun t => t + r) (fun _ _ h0 eq => h0 (by omega)) (c.disjoint r hr)
  · intro t ht
    rw [rMoved_ends] at ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact c.within r hr a ha
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact rFork_transport g hr (c.split r hr a ha) (c.future r hr a ha)

private theorem listProd_one (l : List Nat) : listProd (fun _ => 1) l = 1 := by
  induction l with | nil => rfl | cons _ _ ih => simp [listProd, ih]

private theorem listProd_const (l : List Nat) (v : Nat) : listProd (fun _ => v) l = v ^ l.length := by
  induction l with | nil => rfl | cons _ _ ih => simp [listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem rSingle_width_budget {g : Bool → Bool → Bool} {s N : Nat} (c : RuleCensus g s N)
    (C : List Nat) (covers : rCovers g C s N) :
    4 ^ pairSum c.pairs s ≤ C.length ^ N := by
  have sweep : ∀ r ≤ s,
      4 ^ pairSum c.pairs r * rLedger g C N (s + 1) ≤ rLedger g C N (s + 1 - r) := by
    intro r
    induction r with
    | zero => simp [pairSum]
    | succ r ih =>
      intro hr
      have h := Nat.mul_le_mul_left (4 ^ (c.pairs r).length) (ih (by omega))
      have level := rOne_level c C (r := r) (by omega)
      rw [show s - r + 1 = s + 1 - r by omega] at level
      rw [pairSum, Nat.pow_add, show s + 1 - (r + 1) = s - r by omega]
      exact Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h) level
  have init : 1 ≤ rLedger g C N (s + 1) := by
    have h1 : listProd (fun _ => 1) (List.range N) ≤ rLedger g C N (s + 1) := by
      apply listProd_mono
      intro t ht
      obtain ⟨u, hu, ha⟩ := covers t (List.mem_range.mp ht)
      classical
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hu, decide_eq_true ha⟩)
    rwa [listProd_one] at h1
  have last : rLedger g C N 1 ≤ C.length ^ N := by
    have z := listProd_mono (f := rPool g C 1) (g := fun _ => C.length) (List.range N)
      fun _ _ => List.length_filter_le _ _
    simpa [rLedger, listProd_const] using z
  have main := sweep s (Nat.le_refl _)
  rw [show s + 1 - s = 1 by omega] at main
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (4 ^ pairSum c.pairs s) init)
    (Nat.le_trans main last)

theorem rHorizon_pow {g : Bool → Bool → Bool} {s N : Nat} (c : RuleCensus g s N) :
    4 ^ pairSum c.pairs s ≤ N ^ N := by
  simpa using rSingle_width_budget c (List.range N)
    (fun t ht => ⟨t, List.mem_range.mpr ht, fun _ _ => rfl⟩)

def dedupBy {α β : Type} [DecidableEq β] (f : α → β) : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupBy f xs
    if f x ∈ rest.map f then rest else x :: rest

theorem dedupBy_map_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ xs : List α, ((dedupBy f xs).map f).Nodup
  | [] => by simp [dedupBy]
  | x :: xs => by
    simp only [dedupBy]
    by_cases h : f x ∈ (dedupBy f xs).map f
    · simp [h, dedupBy_map_nodup f xs]
    · simp [h, List.nodup_cons, dedupBy_map_nodup f xs]

theorem mem_dedupBy_sub {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {xs : List α} {y : α}, y ∈ dedupBy f xs → y ∈ xs
  | [], _, hy => by simp [dedupBy] at hy
  | x :: xs, y, hy => by
    simp only [dedupBy] at hy
    by_cases h : f x ∈ (dedupBy f xs).map f
    · simp only [h, ↓reduceIte] at hy
      exact List.mem_cons_of_mem x (mem_dedupBy_sub f hy)
    · simp only [h, ↓reduceIte, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_dedupBy_sub f hy')

theorem exists_dedupBy {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {xs : List α} {x : α}, x ∈ xs → ∃ y ∈ dedupBy f xs, f y = f x
  | [], _, hx => by simp at hx
  | a :: xs, x, hx => by
    simp only [dedupBy]
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_cases h : f x ∈ (dedupBy f xs).map f
      · simp only [h, ↓reduceIte]
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h
        exact ⟨y, hy, hfy⟩
      · simp only [h, ↓reduceIte]
        exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨y, hy, hfy⟩ := exists_dedupBy f hx'
      by_cases h : f a ∈ (dedupBy f xs).map f
      · simp only [h, ↓reduceIte]; exact ⟨y, hy, hfy⟩
      · simp only [h, ↓reduceIte]; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem rAgree_of_center_and_leftWord {g : Bool → Bool → Bool} {s u t : Nat}
    (hc : run g u 0 = run g t 0)
    (hl : Rule30LeftRichness.rLeftWord g u s = Rule30LeftRichness.rLeftWord g t s) :
    rAgree g (s + 1) u t := by
  intro j hj
  cases j with
  | zero => exact hc
  | succ k =>
    have hk : k ∈ List.range s := List.mem_range.mpr (by omega)
    have h := List.map_inj_left.mp hl k hk
    simpa [rBit, show -((k + 1 : Nat) : Int) = -((k.succ : Nat) : Int) from rfl] using h

theorem run_center_phase {g : Bool → Bool → Bool} {T P : Nat}
    (per : ∀ t, T ≤ t → run g (t + P) 0 = run g t 0) :
    ∀ t, T ≤ t → run g t 0 = run g (T + (t - T) % P) 0 := by
  have shift : ∀ q x, T ≤ x → run g (x + P * q) 0 = run g x 0 := by
    intro q
    induction q with
    | zero => intro x _; simp
    | succ q ih =>
      intro x hx
      rw [show x + P * (q + 1) = (x + P * q) + P by rw [Nat.mul_succ]; omega, per _ (by omega), ih x hx]
  intro t ht
  have hd := Nat.mod_add_div (t - T) P
  have hs := shift ((t - T) / P) (T + (t - T) % P) (by omega)
  rwa [show T + (t - T) % P + P * ((t - T) / P) = t by omega] at hs

def periodicRuleCover (g : Bool → Bool → Bool) (T P s N : Nat) : List Nat :=
  List.range T ++ (List.range P).flatMap fun p =>
    dedupBy (fun t => Rule30LeftRichness.rLeftWord g t s)
      ((List.range N).filter fun t => decide (T ≤ t ∧ (t - T) % P = p))

theorem periodicRuleCover_covers {g : Bool → Bool → Bool} {T P s N : Nat} (hP : 0 < P)
    (per : ∀ t, T ≤ t → run g (t + P) 0 = run g t 0) :
    rCovers g (periodicRuleCover g T P s N) s N := by
  intro t ht
  unfold periodicRuleCover
  by_cases hT : t < T
  · exact ⟨t, List.mem_append_left _ (List.mem_range.mpr hT), fun _ _ => rfl⟩
  · have hmem : t ∈ (List.range N).filter (fun x => decide (T ≤ x ∧ (x - T) % P = (t - T) % P)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ht, decide_eq_true ⟨by omega, rfl⟩⟩
    obtain ⟨u, hu, hlu⟩ := exists_dedupBy (fun x => Rule30LeftRichness.rLeftWord g x s) hmem
    have hu_filt := mem_dedupBy_sub (fun x => Rule30LeftRichness.rLeftWord g x s) hu
    have hu_prop : T ≤ u ∧ (u - T) % P = (t - T) % P := of_decide_eq_true (List.mem_filter.mp hu_filt).2
    refine ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(t - T) % P, List.mem_range.mpr (Nat.mod_lt _ hP), hu⟩), ?_⟩
    apply rAgree_of_center_and_leftWord _ hlu
    rw [run_center_phase per u hu_prop.1, run_center_phase per t (by omega), hu_prop.2]

theorem periodicRuleCover_length {g : Bool → Bool → Bool} {T P K s N : Nat}
    (hlw : ∀ ts : List Nat,
      (ts.map (fun t => Rule30LeftRichness.rLeftWord g t s)).Nodup → ts.length ≤ K * s) :
    (periodicRuleCover g T P s N).length ≤ T + P * (K * s) := by
  unfold periodicRuleCover
  rw [List.length_append, List.length_range]
  have hfm := Rule30LeftRichness.flatMap_length_le (List.range P)
    (fun p => dedupBy (fun t => Rule30LeftRichness.rLeftWord g t s)
      ((List.range N).filter fun t => decide (T ≤ t ∧ (t - T) % P = p)))
    (K * s) fun p _ => hlw _ (dedupBy_map_nodup _ _)
  rw [List.length_range] at hfm
  omega

theorem rule90_census_budget {s N : Nat} (hs : 1 ≤ s) (c : RuleCensus g90 s N) :
    4 ^ pairSum c.pairs s ≤ (4 * s + 1) ^ N := by
  have per : ∀ t, 1 ≤ t → run g90 (t + 1) 0 = run g90 t 0 := by
    intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [center90 (k + 1), center90 k]
  have hcov := periodicRuleCover_covers (g := g90) (T := 1) (P := 1) (s := s) (N := N) (by decide) per
  have hlen := periodicRuleCover_length (g := g90) (T := 1) (P := 1) (K := 4) (s := s) (N := N)
    (Rule30LeftRichness.rule90_leftWords_le_4n hs)
  exact Nat.le_trans (rSingle_width_budget c _ hcov)
    (Nat.pow_le_pow_left (by omega) N)

theorem rule150_census_budget {s N : Nat} (hs : 1 ≤ s) (c : RuleCensus g150 s N) :
    4 ^ pairSum c.pairs s ≤ (4 * s) ^ N := by
  have per : ∀ t, 0 ≤ t → run g150 (t + 1) 0 = run g150 t 0 := by
    intro t _; rw [center150 (t + 1), center150 t]
  have hcov := periodicRuleCover_covers (g := g150) (T := 0) (P := 1) (s := s) (N := N) (by decide) per
  have hlen := periodicRuleCover_length (g := g150) (T := 0) (P := 1) (K := 4) (s := s) (N := N)
    (Rule30LeftRichness.rule150_leftWords_le_4n hs)
  exact Nat.le_trans (rSingle_width_budget c _ hcov)
    (Nat.pow_le_pow_left (by omega) N)

theorem rule210_census_budget {s N : Nat} (hs : 1 ≤ s) (c : RuleCensus g210 s N) :
    4 ^ pairSum c.pairs s ≤ (4 * s + 1) ^ N := by
  have per : ∀ t, 1 ≤ t → run g210 (t + 1) 0 = run g210 t 0 := by
    intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    rw [center210 (k + 1), center210 k]
  have hcov := periodicRuleCover_covers (g := g210) (T := 1) (P := 1) (s := s) (N := N) (by decide) per
  have hlen := periodicRuleCover_length (g := g210) (T := 1) (P := 1) (K := 4) (s := s) (N := N)
    (Rule30LeftRichness.rule210_leftWords_le_4n hs)
  exact Nat.le_trans (rSingle_width_budget c _ hcov)
    (Nat.pow_le_pow_left (by omega) N)

private theorem succ_le_two_mul_two_pow : ∀ k : Nat, k + 1 ≤ 2 * 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := succ_le_two_mul_two_pow k
    rw [Nat.pow_succ]
    omega

theorem not_rulePairDensity_of_periodic_and_linear_left {g : Bool → Bool → Bool} {K : Nat}
    (hper : EventuallyPeriodic fun t => run g t 0)
    (hlw : ∀ {n : Nat}, 1 ≤ n → ∀ ts : List Nat,
      (ts.map (fun t => Rule30LeftRichness.rLeftWord g t n)).Nodup → ts.length ≤ K * n)
    {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    ¬ RulePairDensity g a b := by
  intro hab
  obtain ⟨T, P, hP, per⟩ := hper
  let M := T + P * K + 1
  let C := M * b
  obtain ⟨L, hL⟩ := growth_gap 2 4 (2 * C) (by decide) (by decide)
  obtain ⟨s, hs, N, hN, c, hm⟩ := hab (b * (L + 1) + 1)
  have hs1 : 1 ≤ s := by omega
  let k := s / b
  have hbk : b * k ≤ s := Nat.mul_div_le s b
  have hsb : s ≤ b * (k + 1) := by
    dsimp [k]
    have hmod := Nat.mod_add_div s b
    have hlt := Nat.mod_lt s hb
    rw [Nat.mul_succ]
    omega
  have hkL : L ≤ k := by
    dsimp [k]
    have : b * (L + 1) ≤ s := by omega
    have hdiv := Nat.div_le_div_right (c := b) this
    rw [Nat.mul_div_cancel_left _ hb] at hdiv
    omega
  have hcov := periodicRuleCover_covers (g := g) (T := T) (P := P) (s := s) (N := N) hP per
  have hlen := periodicRuleCover_length (g := g) (T := T) (P := P) (K := K) (s := s) (N := N) (hlw hs1)
  have hM : T + P * (K * s) ≤ M * s := by
    have : T ≤ T * s := Nat.le_mul_of_pos_right T hs1
    dsimp [M]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc P K s]
    omega
  have hbud : 4 ^ pairSum c.pairs s ≤ (M * s) ^ N :=
    Nat.le_trans (rSingle_width_budget c _ hcov)
      (Nat.pow_le_pow_left (Nat.le_trans hlen hM) N)
  have hvocab : (4 ^ a) ^ s ≤ (M * s) ^ b := rate_bound_of_budget hN hbud hm
  have h4a : 4 ≤ 4 ^ a := by
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hlo : (4 ^ k) ^ b ≤ (4 ^ a) ^ s := calc
    (4 ^ k) ^ b = 4 ^ (b * k) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (4 ^ a) ^ (b * k) := Nat.pow_le_pow_left h4a (b * k)
    _ ≤ (4 ^ a) ^ s := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hbk
  have hhi_base : M * s ≤ (2 * C) * 2 ^ k := calc
    M * s ≤ M * (b * (k + 1)) := Nat.mul_le_mul_left M hsb
    _ = C * (k + 1) := by dsimp [C]; rw [Nat.mul_assoc]
    _ ≤ C * (2 * 2 ^ k) := Nat.mul_le_mul_left C (succ_le_two_mul_two_pow k)
    _ = (2 * C) * 2 ^ k := by ac_rfl
  have hpow_le : (4 ^ k) ^ b ≤ ((2 * C) * 2 ^ k) ^ b :=
    Nat.le_trans hlo (Nat.le_trans hvocab (Nat.pow_le_pow_left hhi_base b))
  have hle : 4 ^ k ≤ (2 * C) * 2 ^ k := pow_le_of_pow_le hb hpow_le
  exact Nat.not_lt_of_ge hle (hL k hkL)

theorem rules_90_150_210_not_pairDensity {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    ¬ RulePairDensity g90 a b ∧ ¬ RulePairDensity g150 a b ∧ ¬ RulePairDensity g210 a b := by
  obtain ⟨_, hp90, hp150, hp210⟩ := Rule30Realization.barrier
  exact ⟨
    not_rulePairDensity_of_periodic_and_linear_left hp90
      (fun hn => Rule30LeftRichness.rule90_leftWords_le_4n hn) ha hb,
    not_rulePairDensity_of_periodic_and_linear_left hp150
      (fun hn => Rule30LeftRichness.rule150_leftWords_le_4n hn) ha hb,
    not_rulePairDensity_of_periodic_and_linear_left hp210
      (fun hn => Rule30LeftRichness.rule210_leftWords_le_4n hn) ha hb⟩

end Ruliology.CellularAutomata.Rule30HearingSixAndBarriers
