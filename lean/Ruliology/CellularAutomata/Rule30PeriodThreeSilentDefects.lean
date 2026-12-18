module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodThreeDepthTwelve
public import Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables

/-!
# Maximal-Depth Silent Defects, All-Column Non-Constancy, and Infinitely-Often Clearing

1. **Maximal-Depth Silent-Defect Reduction and Step Laws (`∀ d, r : Nat`)**:
   - `exists_maximal_silent_defect`: any depth-1 disagreement invisible on `(c_d, c_{d+1})` (`d ≥ 2`)
     has a unique maximal disagreement depth `1 ≤ r < d` (`IsMaximalSilentDefect L₁ L₂ r`).
   - `silent_defect_black_shield`: a silent defect `δ_r(t) = true` invisible at `(c_{r+1}, c_{r+2})`
     requires `c_{r+1}(t) = true`.
   - `silent_defect_step`, `silent_defect_self_quench`, `silent_defect_west_inject`: exact 1-step
     update laws for `δ_r` under agreement at column `r + 1`.
   - `silent_defect_depth_one_const`, `no_silent_defect_at_depth_one` (`FinSupp L₁`),
     `no_silent_defect_at_depth_one_of_skeleton`, and
     `exists_infinite_support_depth_one_silent_defect`: elimination of depth-1 silent defects for
     finitely supported starts vs. infinite-support realization.
2. **Non-Constancy of All `(0, u_m, 1)`-Skeleton Columns (`∀ k ≥ 1`) and Infinitely-Often Clearing (`∀ r : Nat`)**:
   - `bare_skeleton_no_eventually_const_col`: no zero-boundary column `k ≥ 1` on an eventual
     `(0, u_m, 1)` depth-1 skeleton is eventually constant.
   - `silent_defect_quenches_infinitely_often`: every silent defect `δ_r` (`r : Nat`) clears
     (`δ_r(t) = false`) at infinitely many steps.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeSilentDefects

open Rule30Jen (cell rule EventuallyPeriodic periodic_mul)
open Rule30Prize (center)
open Rule30ZeroBoundary (zrow zrow_inv zrow_wall zrow_shift zrow_fin last_black
  history_eq_recon lam realization col_not_eventually_periodic FinSupp leftRow leftRow_fin left_half_is_zbl)
open Rule30EtherThree (fits3 wordAt3 w001 wordAt3_001 colPattern001s fits3_001s col_m1_001_skeleton)
open Rule30PeriodThreeDepthTwelve (tripleBit)
open Rule30PeriodThreeJointDecoders (agree_deeper_of_adjacent_agree)

/-! ### Part 1: Maximal-Depth Silent-Defect Reduction and Step Laws (`∀ d, r : Nat`) -/

/-- Depth-`r` column difference (silent defect) `δ_r(t) = c_r(L₁, t) ⊕ c_r(L₂, t)` between two ZBL evolutions. -/
def silentDefect (L₁ L₂ : Nat → Bool) (r t : Nat) : Bool :=
  xor (zrow L₁ t r) (zrow L₂ t r)

/-- `r` is the maximal disagreement depth of `(L₁, L₂)`: `r ≥ 1`, `δ_r` is nonzero at some tick,
and all deeper columns `k > r` agree identically at every tick `t ∈ ℕ`. -/
def IsMaximalSilentDefect (L₁ L₂ : Nat → Bool) (r : Nat) : Prop :=
  1 ≤ r ∧ (∃ t : Nat, silentDefect L₁ L₂ r t = true) ∧
    (∀ k : Nat, r < k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k)

theorem agree_all_ge_of_adjacent_agree (L₁ L₂ : Nat → Bool) (d : Nat)
    (hobs : ∀ t : Nat, zrow L₁ t d = zrow L₂ t d ∧ zrow L₁ t (d + 1) = zrow L₂ t (d + 1)) :
    ∀ k : Nat, d ≤ k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k := by
  intro k hk t
  have h := (agree_deeper_of_adjacent_agree L₁ L₂ t (k - d + 1) d
    (fun i _ => hobs (t + i)) (k - d) 0 (by omega)).1
  rwa [Nat.add_zero, show d + (k - d) = k by omega] at h

private theorem find_maximal_silent_defect (L₁ L₂ : Nat → Bool)
    (hdis : ∃ t₀ : Nat, zrow L₁ t₀ 1 ≠ zrow L₂ t₀ 1) :
    ∀ n : Nat, (∀ k : Nat, n < k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k) →
      ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ IsMaximalSilentDefect L₁ L₂ r
  | 0, hgt => by
    obtain ⟨t₀, ht₀⟩ := hdis
    exact absurd (hgt 1 (by omega) t₀) ht₀
  | n + 1, hgt => by
    by_cases hex : ∃ t : Nat, silentDefect L₁ L₂ (n + 1) t = true
    · exact ⟨n + 1, by omega, Nat.le_refl _, by omega, hex, hgt⟩
    · have h_eq : ∀ t : Nat, zrow L₁ t (n + 1) = zrow L₂ t (n + 1) := by
        intro t
        cases hsd : silentDefect L₁ L₂ (n + 1) t
        · unfold silentDefect at hsd; revert hsd
          cases zrow L₁ t (n + 1) <;> cases zrow L₂ t (n + 1) <;> decide
        · exact absurd ⟨t, hsd⟩ hex
      have hgt' : ∀ k : Nat, n < k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k := by
        intro k hk t
        by_cases hke : k = n + 1
        · subst hke; exact h_eq t
        · exact hgt k (by omega) t
      obtain ⟨r, hr1, hrn, hmax⟩ := find_maximal_silent_defect L₁ L₂ hdis n hgt'
      exact ⟨r, hr1, by omega, hmax⟩

/-- **Existence and Uniqueness of the Maximal Silent-Defect Depth (`∀ d ≥ 2`).**
If two ZBL evolutions disagree on column `1` at some tick yet have identical `(c_d, c_{d+1})` for all
`t ∈ ℕ` (`d ≥ 2`), there exists a unique maximal disagreement depth `1 ≤ r < d`. -/
theorem exists_maximal_silent_defect (L₁ L₂ : Nat → Bool) (d : Nat) (hd : 2 ≤ d)
    (hdis : ∃ t₀ : Nat, zrow L₁ t₀ 1 ≠ zrow L₂ t₀ 1)
    (hobs : ∀ t : Nat, zrow L₁ t d = zrow L₂ t d ∧ zrow L₁ t (d + 1) = zrow L₂ t (d + 1)) :
    ∃ r : Nat, 1 ≤ r ∧ r < d ∧ IsMaximalSilentDefect L₁ L₂ r ∧
      ∀ r' : Nat, IsMaximalSilentDefect L₁ L₂ r' → r' = r := by
  have hall := agree_all_ge_of_adjacent_agree L₁ L₂ d hobs
  obtain ⟨r, hr1, hrle, hmax⟩ := find_maximal_silent_defect L₁ L₂ hdis (d - 1)
    (fun k hk t => hall k (by omega) t)
  refine ⟨r, hr1, by omega, hmax, fun r' hmax' => ?_⟩
  rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
  · obtain ⟨t, ht⟩ := hmax.2.1
    have he := hmax'.2.2 r hlt t
    unfold silentDefect at ht; rw [he, Bool.xor_self] at ht; cases ht
  · exact heq
  · obtain ⟨t, ht⟩ := hmax'.2.1
    have he := hmax.2.2 r' hgt t
    unfold silentDefect at ht; rw [he, Bool.xor_self] at ht; cases ht

private theorem zrow_step_of_inv (L : Nat → Bool) (t m : Nat) :
    zrow L (t + 1) (m + 1) = xor (zrow L t (m + 2)) (zrow L t (m + 1) || zrow L t m) := by
  have h := zrow_inv L t m
  revert h
  cases zrow L t (m + 2) <;> cases zrow L (t + 1) (m + 1) <;> cases (zrow L t (m + 1) || zrow L t m) <;> decide

/-- **Eastern Black-Shield Screening Law (`silent_defect_black_shield`).**
Whenever `(c_{r+1}, c_{r+2})` agree on `L₁, L₂`, a silent defect `δ_r(t) = true` can survive at tick
`t` ONLY under an active eastern black shield `c_{r+1}(L₁, t) = true`. -/
theorem silent_defect_black_shield (L₁ L₂ : Nat → Bool) (r : Nat)
    (h1 : ∀ t : Nat, zrow L₁ t (r + 1) = zrow L₂ t (r + 1))
    (h2 : ∀ t : Nat, zrow L₁ t (r + 2) = zrow L₂ t (r + 2)) :
    ∀ t : Nat, silentDefect L₁ L₂ r t = true → zrow L₁ t (r + 1) = true := by
  intro t hsd
  have i1 := zrow_inv L₁ t r
  have i2 := zrow_inv L₂ t r
  rw [← h2 t, ← h1 (t + 1), ← h1 t] at i2
  have heq := i1.symm.trans i2
  unfold silentDefect at hsd
  revert heq hsd
  cases zrow L₁ (t + 1) (r + 1) <;> cases zrow L₁ t (r + 1) <;>
    cases zrow L₁ t r <;> cases zrow L₂ t r <;> decide

/-- **Exact 1-Step Silent-Defect Evolution Law (`silent_defect_step`).** -/
theorem silent_defect_step (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (h1 : ∀ t : Nat, zrow L₁ t (r + 1) = zrow L₂ t (r + 1)) (t : Nat) :
    silentDefect L₁ L₂ r (t + 1) =
      xor (zrow L₁ t r || zrow L₁ t (r - 1)) (zrow L₂ t r || zrow L₂ t (r - 1)) := by
  unfold silentDefect
  have hr' : r = (r - 1) + 1 := by omega
  have hr2 : (r - 1) + 2 = r + 1 := by omega
  have s1 := zrow_step_of_inv L₁ t (r - 1)
  have s2 := zrow_step_of_inv L₂ t (r - 1)
  rw [← hr', hr2] at s1 s2
  rw [s1, s2, h1 t]
  cases zrow L₂ t (r + 1) <;> cases (zrow L₁ t r || zrow L₁ t (r - 1)) <;>
    cases (zrow L₂ t r || zrow L₂ t (r - 1)) <;> rfl

/-- **Self-Quenching Corollary (`silent_defect_self_quench`).**
If `δ_r(t) = false` and `c_r(L₁, t) = true`, both branches screen their western inputs (`1 || _ = 1`),
forcing `δ_r(t + 1) = false`. -/
theorem silent_defect_self_quench (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (h1 : ∀ t : Nat, zrow L₁ t (r + 1) = zrow L₂ t (r + 1)) (t : Nat) :
    silentDefect L₁ L₂ r t = false → zrow L₁ t r = true →
      silentDefect L₁ L₂ r (t + 1) = false := by
  intro hsd hc1
  rw [silent_defect_step L₁ L₂ r hr h1 t]
  unfold silentDefect at hsd
  rw [hc1] at hsd ⊢
  revert hsd
  cases zrow L₂ t r <;> cases zrow L₁ t (r - 1) <;> cases zrow L₂ t (r - 1) <;> decide

/-- **Western Injection Corollary (`silent_defect_west_inject`).**
If `δ_r(t) = false` and `c_r(L₁, t) = false`, the western defect injects cleanly:
`δ_r(t + 1) = δ_{r-1}(t)`. -/
theorem silent_defect_west_inject (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (h1 : ∀ t : Nat, zrow L₁ t (r + 1) = zrow L₂ t (r + 1)) (t : Nat) :
    silentDefect L₁ L₂ r t = false → zrow L₁ t r = false →
      silentDefect L₁ L₂ r (t + 1) = silentDefect L₁ L₂ (r - 1) t := by
  intro hsd hc1
  rw [silent_defect_step L₁ L₂ r hr h1 t]
  unfold silentDefect at hsd ⊢
  rw [hc1] at hsd ⊢
  revert hsd
  cases zrow L₂ t r <;> cases zrow L₁ t (r - 1) <;> cases zrow L₂ t (r - 1) <;> decide

/-- **Depth-1 Conservation Against the Zero-Boundary Wall (`silent_defect_depth_one_const`).**
Because `c_0 ≡ false`, `silent_defect_step` at `r = 1` gives `δ_1(t + 1) = δ_1(t)` for all `t ∈ ℕ`. -/
theorem silent_defect_depth_one_const (L₁ L₂ : Nat → Bool)
    (h2 : ∀ t : Nat, zrow L₁ t 2 = zrow L₂ t 2) :
    ∀ t : Nat, silentDefect L₁ L₂ 1 t = silentDefect L₁ L₂ 1 0
  | 0 => rfl
  | t + 1 => by
    rw [silent_defect_step L₁ L₂ 1 (Nat.le_refl 1) h2 t]
    show xor (zrow L₁ t 1 || zrow L₁ t 0) (zrow L₂ t 1 || zrow L₂ t 0) = _
    rw [zrow_wall, zrow_wall, Bool.or_false, Bool.or_false]
    exact silent_defect_depth_one_const L₁ L₂ h2 t

/-- **No Silent Defect at Depth 1 on Finitely Supported ZBL Starts (`no_silent_defect_at_depth_one`).**
Under `FinSupp L₁`, agreement on `(c_2, c_3)` forces `δ_1(t) = false` for every `t ∈ ℕ` (`r ≥ 2` forced). -/
theorem no_silent_defect_at_depth_one (L₁ L₂ : Nat → Bool)
    (hfin : FinSupp L₁)
    (h2 : ∀ t : Nat, zrow L₁ t 2 = zrow L₂ t 2)
    (h3 : ∀ t : Nat, zrow L₁ t 3 = zrow L₂ t 3) :
    ∀ t : Nat, silentDefect L₁ L₂ 1 t = false := by
  intro t
  cases h0 : silentDefect L₁ L₂ 1 0
  · rw [silent_defect_depth_one_const L₁ L₂ h2 t, h0]
  · exfalso
    have hall1 : ∀ s : Nat, silentDefect L₁ L₂ 1 s = true := fun s => by
      rw [silent_defect_depth_one_const L₁ L₂ h2 s, h0]
    have hc2 : ∀ s : Nat, zrow L₁ s 2 = true := fun s =>
      silent_defect_black_shield L₁ L₂ 1 h2 h3 s (hall1 s)
    have hflip : ∀ s : Nat, zrow L₁ (s + 1) 1 = !zrow L₁ s 1 := by
      intro s
      have hs := zrow_step_of_inv L₁ s 0
      rw [hc2 s, zrow_wall, Bool.or_false] at hs
      rw [hs]; cases zrow L₁ s 1 <;> rfl
    have hper2 : ∀ s : Nat, zrow L₁ (s + 2) 1 = zrow L₁ s 1 := fun s => by
      rw [show s + 2 = (s + 1) + 1 by omega, hflip (s + 1), hflip s, Bool.not_not]
    obtain ⟨W, hW⟩ := hfin
    have hex_blk : ∃ s₀ : Nat, zrow L₁ s₀ 1 = true := by
      cases hb : zrow L₁ 0 1
      · exact ⟨1, by rw [hflip 0, hb]; rfl⟩
      · exact ⟨0, hb⟩
    obtain ⟨s₀, hs₀⟩ := hex_blk
    let L' := zrow L₁ s₀
    have hL'fin : ∀ k : Nat, W + s₀ < k → L' k = false := zrow_fin hW s₀
    obtain ⟨m, hm, hedge, hz⟩ := last_black hs₀ (W + s₀) hL'fin
    refine col_not_eventually_periodic hm hedge hz ⟨0, 2, by decide, fun u _ => ?_⟩
    show zrow (zrow L₁ s₀) (u + 2) 1 = zrow (zrow L₁ s₀) u 1
    rw [← zrow_shift L₁ s₀ (u + 2) 1, ← zrow_shift L₁ s₀ u 1,
        show s₀ + (u + 2) = (s₀ + u) + 2 by omega]
    exact hper2 (s₀ + u)

/-- **No Silent Defect at Depth 1 Under Eventual Bare-Skeleton Phase Alignment.** -/
theorem no_silent_defect_at_depth_one_of_skeleton (L₁ L₂ : Nat → Bool)
    (h2 : ∀ t : Nat, zrow L₁ t 2 = zrow L₂ t 2)
    (hskel : ∃ T₀ : Nat, fits3 colPattern001s 0 (zrow L₁ T₀ 1) = true ∧
                         fits3 colPattern001s 0 (zrow L₂ T₀ 1) = true) :
    ∀ t : Nat, silentDefect L₁ L₂ 1 t = false := by
  obtain ⟨T₀, f1, f2⟩ := hskel
  rw [fits3_001s] at f1 f2
  have b1 : zrow L₁ T₀ 1 = false := by simpa using f1
  have b2 : zrow L₂ T₀ 1 = false := by simpa using f2
  have hT₀ : silentDefect L₁ L₂ 1 T₀ = false := by unfold silentDefect; rw [b1, b2]; rfl
  have h0 : silentDefect L₁ L₂ 1 0 = false := by
    rw [← silent_defect_depth_one_const L₁ L₂ h2 T₀]; exact hT₀
  intro t; rw [silent_defect_depth_one_const L₁ L₂ h2 t, h0]

/-- **Infinite-Support Sharpness Witness (`exists_infinite_support_depth_one_silent_defect`).**
Without `FinSupp` or bare-skeleton alignment, infinite-support ZBL starts realizing opposite-phase
period-2 columns at depth `1` exhibit a permanent depth-1 silent defect (`δ_1 ≡ true`) while
agreeing identically at EVERY column `k ≥ 2` and every tick `t ∈ ℕ` (`c_2 ≡ true, c_k ≡ false` for `k ≥ 3`). -/
theorem exists_infinite_support_depth_one_silent_defect :
    ∃ L₁ L₂ : Nat → Bool,
      (∀ t : Nat, silentDefect L₁ L₂ 1 t = true) ∧
      (∀ k : Nat, 2 ≤ k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k) ∧
      IsMaximalSilentDefect L₁ L₂ 1 := by
  let f₁ : Nat → Bool := fun t => decide (t % 2 = 0)
  let f₂ : Nat → Bool := fun t => decide (t % 2 = 1)
  let L₁ := lam f₁
  let L₂ := lam f₂
  have hc₁ : ∀ t, zrow L₁ t 1 = f₁ t := (realization f₁).1
  have hc₂ : ∀ t, zrow L₂ t 1 = f₂ t := (realization f₂).1
  have hsd : ∀ t : Nat, silentDefect L₁ L₂ 1 t = true := by
    intro t; unfold silentDefect; rw [hc₁ t, hc₂ t]; unfold f₁ f₂
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> simp [h]
  have hc2_1 : ∀ t : Nat, zrow L₁ t 2 = true := by
    intro t; rw [zrow_inv L₁ t 0, zrow_wall, Bool.or_false, hc₁ (t + 1), hc₁ t]
    unfold f₁; rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h']
  have hc2_2 : ∀ t : Nat, zrow L₂ t 2 = true := by
    intro t; rw [zrow_inv L₂ t 0, zrow_wall, Bool.or_false, hc₂ (t + 1), hc₂ t]
    unfold f₂; rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h']
  have hc3_1 : ∀ t : Nat, zrow L₁ t 3 = false := fun t => by
    rw [zrow_inv L₁ t 1, hc2_1 (t + 1), hc2_1 t, Bool.true_or]; rfl
  have hc3_2 : ∀ t : Nat, zrow L₂ t 3 = false := fun t => by
    rw [zrow_inv L₂ t 1, hc2_2 (t + 1), hc2_2 t, Bool.true_or]; rfl
  have hag : ∀ k : Nat, 2 ≤ k → ∀ t : Nat, zrow L₁ t k = zrow L₂ t k :=
    agree_all_ge_of_adjacent_agree L₁ L₂ 2 (fun t => ⟨by rw [hc2_1, hc2_2], by rw [hc3_1, hc3_2]⟩)
  exact ⟨L₁, L₂, hsd, hag, Nat.le_refl 1, ⟨0, hsd 0⟩, fun k hk t => hag k (by omega) t⟩


/-! ### Part 2: Non-Constancy of All Bare-Skeleton Columns (`∀ k ≥ 1`) & Infinitely-Often Quenching -/

private theorem not_period_two_col1_of_bare_skeleton (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ n : Nat, fits3 colPattern001s (n % 3) (zrow L (T₀ + n) 1) = true) :
    ¬ (∃ T : Nat, ∀ t : Nat, T ≤ t → zrow L (t + 2) 1 = zrow L t 1) := by
  rintro ⟨T, hper⟩
  obtain ⟨T₀, hT₀⟩ := hskel
  let m := T + 1
  let t := T₀ + 3 * m
  have heq := hper t (by dsimp [t, m]; omega)
  have f0 := hT₀ (3 * m)
  have f2 := hT₀ (3 * m + 2)
  rw [show (3 * m) % 3 = 0 by omega, fits3_001s] at f0
  rw [show (3 * m + 2) % 3 = 2 by omega, fits3_001s] at f2
  have b0 : zrow L t 1 = false := by simpa [t] using f0
  have b2 : zrow L (t + 2) 1 = true := by
    rw [show T₀ + (3 * m + 2) = t + 2 by dsimp [t]; omega] at f2
    simpa using f2
  rw [b0, b2] at heq; cases heq

theorem eventually_zero_of_rank (S : Nat → Nat) (P : Nat → Prop) (M : Nat)
    (h0 : ∀ n, S n = 0 → P n ∧ S (n + 1) = 0)
    (hdec : ∀ n, 0 < S n → S (n + 1) < S n)
    (hM : S 0 ≤ M) : ∀ n, M ≤ n → P n := by
  have stay : ∀ k n, S n = 0 → S (n + k) = 0 := by
    intro k
    induction k with
    | zero => intro n hs; rwa [Nat.add_zero]
    | succ k ih =>
      intro n hs
      rw [show n + (k + 1) = (n + 1) + k by omega]
      exact ih (n + 1) (h0 n hs).2
  have reach : ∀ r n, S n ≤ r → S (n + r) = 0 := by
    intro r
    induction r with
    | zero =>
      intro n hr
      have hz : S n = 0 := by omega
      rwa [Nat.add_zero]
    | succ r ih =>
      intro n hr
      by_cases hz : S n = 0
      · exact stay (r + 1) n hz
      · have hlt := hdec n (by omega)
        have hstep := ih (n + 1) (by omega)
        rwa [show n + 1 + r = n + (r + 1) by omega] at hstep
  have hSM : S M = 0 := by
    have h0M := reach M 0 hM
    rwa [Nat.zero_add] at h0M
  intro n hn
  have hSn : S n = 0 := by
    have := stay (n - M) M hSM
    rwa [show M + (n - M) = n by omega] at this
  exact (h0 n hSn).1

private def rkW2 : Bool → Bool → Nat
  | false, false => 2 | true, false => 1 | false, true => 0 | true, true => 3

private theorem rkW2_spec : ∀ b0 b1 : Bool,
    let n0 := xor true (b0 || b1)
    let n1 := xor b0 b1
    (rkW2 b0 b1 = 0 → b1 = true ∧ rkW2 n0 n1 = 0) ∧
    (0 < rkW2 b0 b1 → rkW2 n0 n1 < rkW2 b0 b1) ∧ rkW2 b0 b1 ≤ 3 := by
  intro b0 b1; cases b0 <;> cases b1 <;> decide

private def rkW3 : Bool → Bool → Bool → Nat
  | false, false, false => 2 | true, false, false => 1 | false, true, false => 0 | true, true, false => 5
  | false, false, true  => 4 | true, false, true  => 5 | false, true, true  => 0 | true, true, true  => 3

private theorem rkW3_spec : ∀ b0 b1 b2 : Bool,
    let n0 := xor true (b0 || b1)
    let n1 := xor b0 (b1 || b2)
    let n2 := xor b1 b2
    (rkW3 b0 b1 b2 = 0 → b1 = true ∧ rkW3 n0 n1 n2 = 0) ∧
    (0 < rkW3 b0 b1 b2 → rkW3 n0 n1 n2 < rkW3 b0 b1 b2) ∧ rkW3 b0 b1 b2 ≤ 5 := by
  intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide

def rkW4 : Bool → Bool → Bool → Bool → Nat
  | false, false, false, false => 2 | true, false, false, false => 1 | false, true, false, false => 0 | true, true, false, false => 5
  | false, false, true,  false => 4 | true, false, true,  false => 9 | false, true, true,  false => 0 | true, true, true,  false => 7
  | false, false, false, true  => 6 | true, false, false, true  => 1 | false, true, false, true  => 0 | true, true, false, true  => 7
  | false, false, true,  true  => 8 | true, false, true,  true  => 5 | false, true, true,  true  => 0 | true, true, true,  true  => 3

private theorem rkW4_spec : ∀ b0 b1 b2 b3 : Bool,
    let n0 := xor true (b0 || b1)
    let n1 := xor b0 (b1 || b2)
    let n2 := xor b1 (b2 || b3)
    let n3 := xor b2 b3
    (rkW4 b0 b1 b2 b3 = 0 → b1 = true ∧ rkW4 n0 n1 n2 n3 = 0) ∧
    (0 < rkW4 b0 b1 b2 b3 → rkW4 n0 n1 n2 n3 < rkW4 b0 b1 b2 b3) ∧ rkW4 b0 b1 b2 b3 ≤ 9 := by
  intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

def rkW5 : Bool → Bool → Bool → Bool → Bool → Nat
  | b0, b1, b2, b3, false => rkW4 b0 b1 b2 b3
  | false, false, false, false, true => 2 | true, false, false, false, true => 1
  | false, true,  false, false, true => 0 | true, true,  false, false, true => 9
  | false, false, true,  false, true => 4 | true, false, true,  false, true => 5
  | false, true,  true,  false, true => 0 | true, true,  true,  false, true => 3
  | false, false, false, true,  true => 6 | true, false, false, true,  true => 1
  | false, true,  false, true,  true => 0 | true, true,  false, true,  true => 7
  | false, false, true,  true,  true => 8 | true, false, true,  true,  true => 5
  | false, true,  true,  true,  true => 0 | true, true,  true,  true,  true => 3

theorem rkW5_spec : ∀ b0 b1 b2 b3 b4 e : Bool,
    let n0 := xor true (b0 || b1)
    let n1 := xor b0 (b1 || b2)
    let n2 := xor b1 (b2 || b3)
    let n3 := xor b2 (b3 || b4)
    let n4 := xor b3 (b4 || e)
    (rkW5 b0 b1 b2 b3 b4 = 0 → b1 = true ∧ rkW5 n0 n1 n2 n3 n4 = 0) ∧
    (0 < rkW5 b0 b1 b2 b3 b4 → rkW5 n0 n1 n2 n3 n4 < rkW5 b0 b1 b2 b3 b4) ∧
    rkW5 b0 b1 b2 b3 b4 ≤ 9 := by
  intro b0 b1 b2 b3 b4 e
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases e <;> decide

private theorem no_const_col_le (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ n : Nat, fits3 colPattern001s (n % 3) (zrow L (T₀ + n) 1) = true) :
    ∀ K k : Nat, 1 ≤ k → k ≤ K → ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → zrow L t k = b) := by
  intro K
  induction K with
  | zero =>
    intro k hk1 hk0; omega
  | succ K ih =>
    intro k hk1 hkK
    by_cases hlt : k ≤ K
    · exact ih k hk1 hlt
    · have hke : k = K + 1 := by omega
      subst hke
      rintro ⟨T, b, hT⟩
      rcases K with _ | m
      · exact not_period_two_col1_of_bare_skeleton L hskel
          ⟨T, fun t ht => by rw [hT (t + 2) (by omega), hT t ht]⟩
      · cases b with
        | false =>
          have hmono : ∀ t : Nat, T ≤ t →
              zrow L (t + 1) (m + 1) = (zrow L t (m + 1) || zrow L t m) := by
            intro t ht
            rw [zrow_step_of_inv L t m, hT t ht]
            cases (zrow L t (m + 1) || zrow L t m) <;> rfl
          by_cases hex : ∃ t₁ : Nat, T ≤ t₁ ∧ zrow L t₁ (m + 1) = true
          · obtain ⟨t₁, ht₁, htrue⟩ := hex
            have hstay : ∀ j : Nat, zrow L (t₁ + j) (m + 1) = true := by
              intro j
              induction j with
              | zero => rwa [Nat.add_zero]
              | succ j ihj =>
                rw [show t₁ + (j + 1) = (t₁ + j) + 1 by omega,
                    hmono (t₁ + j) (by omega), ihj, Bool.true_or]
            refine ih (m + 1) (by omega) (Nat.le_refl _) ⟨t₁, true, fun t ht => ?_⟩
            have := hstay (t - t₁)
            rwa [show t₁ + (t - t₁) = t by omega] at this
          · refine ih (m + 1) (by omega) (Nat.le_refl _) ⟨T, false, fun t ht => ?_⟩
            cases hv : zrow L t (m + 1)
            · rfl
            · exact absurd ⟨t, ht, hv⟩ hex
        | true =>
          match m with
          | 0 =>
            have hflip : ∀ t : Nat, T ≤ t → zrow L (t + 1) 1 = !zrow L t 1 := by
              intro t ht
              rw [zrow_step_of_inv L t 0, hT t ht, zrow_wall, Bool.or_false]
              cases zrow L t 1 <;> rfl
            refine not_period_two_col1_of_bare_skeleton L hskel ⟨T, fun t ht => ?_⟩
            rw [show t + 2 = (t + 1) + 1 by omega, hflip (t + 1) (by omega), hflip t ht, Bool.not_not]
          | 1 =>
            let S : Nat → Nat := fun n => rkW2 (zrow L (T + n) 2) (zrow L (T + n) 1)
            have hstep : ∀ n,
                (S n = 0 → zrow L (T + n) 1 = true ∧ S (n + 1) = 0) ∧
                (0 < S n → S (n + 1) < S n) := by
              intro n
              have sp := rkW2_spec (zrow L (T + n) 2) (zrow L (T + n) 1)
              have e2 : zrow L (T + (n + 1)) 2 = xor true (zrow L (T + n) 2 || zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 1, hT (T + n) (by omega)]
              have e1 : zrow L (T + (n + 1)) 1 = xor (zrow L (T + n) 2) (zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 0, zrow_wall, Bool.or_false]
              dsimp only [S]; rw [e2, e1]; exact ⟨sp.1, sp.2.1⟩
            have hev := eventually_zero_of_rank S (fun n => zrow L (T + n) 1 = true) 3
              (fun n => (hstep n).1) (fun n => (hstep n).2)
              (rkW2_spec (zrow L (T + 0) 2) (zrow L (T + 0) 1)).2.2
            refine ih 1 (Nat.le_refl 1) (by omega) ⟨T + 3, true, fun t ht => ?_⟩
            have := hev (t - T) (by omega)
            rwa [show T + (t - T) = t by omega] at this
          | 2 =>
            let S : Nat → Nat := fun n => rkW3 (zrow L (T + n) 3) (zrow L (T + n) 2) (zrow L (T + n) 1)
            have hstep : ∀ n,
                (S n = 0 → zrow L (T + n) 2 = true ∧ S (n + 1) = 0) ∧
                (0 < S n → S (n + 1) < S n) := by
              intro n
              have sp := rkW3_spec (zrow L (T + n) 3) (zrow L (T + n) 2) (zrow L (T + n) 1)
              have e3 : zrow L (T + (n + 1)) 3 = xor true (zrow L (T + n) 3 || zrow L (T + n) 2) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 2, hT (T + n) (by omega)]
              have e2 : zrow L (T + (n + 1)) 2 = xor (zrow L (T + n) 3) (zrow L (T + n) 2 || zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 1]
              have e1 : zrow L (T + (n + 1)) 1 = xor (zrow L (T + n) 2) (zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 0, zrow_wall, Bool.or_false]
              dsimp only [S]; rw [e3, e2, e1]; exact ⟨sp.1, sp.2.1⟩
            have hev := eventually_zero_of_rank S (fun n => zrow L (T + n) 2 = true) 5
              (fun n => (hstep n).1) (fun n => (hstep n).2)
              (rkW3_spec (zrow L (T + 0) 3) (zrow L (T + 0) 2) (zrow L (T + 0) 1)).2.2
            refine ih 2 (by omega) (by omega) ⟨T + 5, true, fun t ht => ?_⟩
            have := hev (t - T) (by omega)
            rwa [show T + (t - T) = t by omega] at this
          | 3 =>
            let S : Nat → Nat := fun n =>
              rkW4 (zrow L (T + n) 4) (zrow L (T + n) 3) (zrow L (T + n) 2) (zrow L (T + n) 1)
            have hstep : ∀ n,
                (S n = 0 → zrow L (T + n) 3 = true ∧ S (n + 1) = 0) ∧
                (0 < S n → S (n + 1) < S n) := by
              intro n
              have sp := rkW4_spec (zrow L (T + n) 4) (zrow L (T + n) 3) (zrow L (T + n) 2) (zrow L (T + n) 1)
              have e4 : zrow L (T + (n + 1)) 4 = xor true (zrow L (T + n) 4 || zrow L (T + n) 3) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 3, hT (T + n) (by omega)]
              have e3 : zrow L (T + (n + 1)) 3 = xor (zrow L (T + n) 4) (zrow L (T + n) 3 || zrow L (T + n) 2) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 2]
              have e2 : zrow L (T + (n + 1)) 2 = xor (zrow L (T + n) 3) (zrow L (T + n) 2 || zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 1]
              have e1 : zrow L (T + (n + 1)) 1 = xor (zrow L (T + n) 2) (zrow L (T + n) 1) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega, zrow_step_of_inv L (T + n) 0, zrow_wall, Bool.or_false]
              dsimp only [S]; rw [e4, e3, e2, e1]; exact ⟨sp.1, sp.2.1⟩
            have hev := eventually_zero_of_rank S (fun n => zrow L (T + n) 3 = true) 9
              (fun n => (hstep n).1) (fun n => (hstep n).2)
              (rkW4_spec (zrow L (T + 0) 4) (zrow L (T + 0) 3) (zrow L (T + 0) 2) (zrow L (T + 0) 1)).2.2
            refine ih 3 (by omega) (by omega) ⟨T + 9, true, fun t ht => ?_⟩
            have := hev (t - T) (by omega)
            rwa [show T + (t - T) = t by omega] at this
          | r + 4 =>
            let S : Nat → Nat := fun n =>
              rkW5 (zrow L (T + n) (r + 5)) (zrow L (T + n) (r + 4)) (zrow L (T + n) (r + 3))
                   (zrow L (T + n) (r + 2)) (zrow L (T + n) (r + 1))
            have hstep : ∀ n,
                (S n = 0 → zrow L (T + n) (r + 4) = true ∧ S (n + 1) = 0) ∧
                (0 < S n → S (n + 1) < S n) := by
              intro n
              have sp := rkW5_spec (zrow L (T + n) (r + 5)) (zrow L (T + n) (r + 4))
                (zrow L (T + n) (r + 3)) (zrow L (T + n) (r + 2)) (zrow L (T + n) (r + 1))
                (zrow L (T + n) r)
              have e5 : zrow L (T + (n + 1)) (r + 5) =
                  xor true (zrow L (T + n) (r + 5) || zrow L (T + n) (r + 4)) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega,
                    show r + 5 = (r + 4) + 1 by omega,
                    zrow_step_of_inv L (T + n) (r + 4),
                    show (r + 4) + 2 = (r + 4) + 1 + 1 by omega,
                    hT (T + n) (by omega)]
              have e4 : zrow L (T + (n + 1)) (r + 4) =
                  xor (zrow L (T + n) (r + 5)) (zrow L (T + n) (r + 4) || zrow L (T + n) (r + 3)) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega,
                    show r + 4 = (r + 3) + 1 by omega,
                    zrow_step_of_inv L (T + n) (r + 3),
                    show (r + 3) + 2 = r + 5 by omega]
              have e3 : zrow L (T + (n + 1)) (r + 3) =
                  xor (zrow L (T + n) (r + 4)) (zrow L (T + n) (r + 3) || zrow L (T + n) (r + 2)) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega,
                    show r + 3 = (r + 2) + 1 by omega,
                    zrow_step_of_inv L (T + n) (r + 2),
                    show (r + 2) + 2 = r + 4 by omega]
              have e2 : zrow L (T + (n + 1)) (r + 2) =
                  xor (zrow L (T + n) (r + 3)) (zrow L (T + n) (r + 2) || zrow L (T + n) (r + 1)) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega,
                    show r + 2 = (r + 1) + 1 by omega,
                    zrow_step_of_inv L (T + n) (r + 1),
                    show (r + 1) + 2 = r + 3 by omega]
              have e1 : zrow L (T + (n + 1)) (r + 1) =
                  xor (zrow L (T + n) (r + 2)) (zrow L (T + n) (r + 1) || zrow L (T + n) r) := by
                rw [show T + (n + 1) = (T + n) + 1 by omega,
                    zrow_step_of_inv L (T + n) r]
              dsimp only [S]; rw [e5, e4, e3, e2, e1]; exact ⟨sp.1, sp.2.1⟩
            have hev := eventually_zero_of_rank S (fun n => zrow L (T + n) (r + 4) = true) 9
              (fun n => (hstep n).1) (fun n => (hstep n).2)
              (rkW5_spec (zrow L (T + 0) (r + 5)) (zrow L (T + 0) (r + 4))
                (zrow L (T + 0) (r + 3)) (zrow L (T + 0) (r + 2))
                (zrow L (T + 0) (r + 1)) (zrow L (T + 0) r)).2.2
            refine ih (r + 4) (by omega) (by omega) ⟨T + 9, true, fun t ht => ?_⟩
            have := hev (t - T) (by omega)
            rwa [show T + (t - T) = t by omega] at this

/-- **No Bare-Skeleton ZBL Column `k ≥ 1` Is Ever Eventually Constant (`∀ k ≥ 1`).** -/
theorem bare_skeleton_no_eventually_const_col (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ n : Nat, fits3 colPattern001s (n % 3) (zrow L (T₀ + n) 1) = true) :
    ∀ k : Nat, 1 ≤ k → ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → zrow L t k = b) :=
  fun k hk => no_const_col_le L hskel k k hk (Nat.le_refl k)

/-- **Infinitely-Often Silent-Defect Quenching (`silent_defect_quenches_infinitely_often`).**
On any eventual bare `(0, u_m, 1)` skeleton, every silent defect `δ_r` (`∀ r ∈ ℕ`) is forced to
quench (`δ_r(t) = false`) at infinitely many ticks `t ≥ T`. -/
theorem silent_defect_quenches_infinitely_often (L₁ L₂ : Nat → Bool) (r : Nat)
    (hskel : ∃ T₀ : Nat, ∀ n : Nat, fits3 colPattern001s (n % 3) (zrow L₁ (T₀ + n) 1) = true)
    (h1 : ∀ t : Nat, zrow L₁ t (r + 1) = zrow L₂ t (r + 1))
    (h2 : ∀ t : Nat, zrow L₁ t (r + 2) = zrow L₂ t (r + 2)) :
    ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ silentDefect L₁ L₂ r t = false := by
  intro T
  by_cases hex : ∃ t : Nat, T ≤ t ∧ silentDefect L₁ L₂ r t = false
  · exact hex
  · exfalso
    refine bare_skeleton_no_eventually_const_col L₁ hskel (r + 1) (by omega) ⟨T, true, fun t ht => ?_⟩
    apply silent_defect_black_shield L₁ L₂ r h1 h2 t
    cases hsd : silentDefect L₁ L₂ r t
    · exact absurd ⟨t, ht, hsd⟩ hex
    · rfl


end Ruliology.CellularAutomata.Rule30PeriodThreeSilentDefects
