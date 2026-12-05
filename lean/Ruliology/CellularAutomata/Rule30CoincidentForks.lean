module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Coincident-Fork Earliest Arrivals, All-Width Consecutive-White Obstructions, and Capture Classification

This module formalizes exact characteristic-arrival constraints for coincident spatial forks in
Rule 30 across arbitrary periods and widths, together with the alternating last-two-tick capture
classification. Contributed by bair82 with ChatGPT and Gemini:

1. **Characteristic Earliest-Arrival Law (`east_earliest_arrival_diff_iff`,
   `west_before_east_impossible`, `coincident_fork_requires_white_and_live`):**
   - For any two physical Rule 30 histories `u, v` matching on the center column `0` through
     tick `n`, with nearest strict-west disagreement at `-(n + 1)` and nearest strict-east
     disagreement at `+(n + 1)`:
     - matching center at tick `n + 1` requires `u n 0 = false` AND the extreme inward eastern
       diagonal to be completely white (`liveDiag u n : ∀ i < n, u i (n - i) = false`);
     - if the west disagreement is strictly nearer than the east disagreement (`d_L < d_R`),
       matching centers through `d_L + 1` is impossible.

2. **Simultaneous Maximal-Speed Gate Identities (`liveDiag_consecutive_forces_white`,
   `liveDiag_gap2_forces_equal_wall`, `alt_liveDiag_no_gap2`):**
   - For every `n ≥ 1`, `liveDiag u n ∧ liveDiag u (n + 1) → u (n - 1) 0 = false`, and
     `liveDiag u n ∧ liveDiag u (n + 2) → u (n - 1) 0 = u n 0`.
   - Hence on any alternating center column, `liveDiag u n` and `liveDiag u (n + 2)` cannot
     both hold (earliest live white-phase arrivals have spacing at least `4`).

3. **All-Width Consecutive-White Gap Exclusion & Universal No-Three-Consecutive-White Theorem
   (`consec_white_live_only_gap5`, `no_three_consec_white_live`):**
   - Combining a kernel-verified shrinking-cone check for gaps `1 ≤ d ≤ 11` with the nine-black
     shield for ALL `d ≥ 12`, proves that two consecutive white center ticks `n, n + d` starting
     with a white preceded by black (`u (n - 1) 0 = true`) can both satisfy `liveDiag` **only**
     at gap `d = 5`, with unique 6-bit near-wall east prefix `0 1 1 1 1 0` at tick `n - 1`.
   - Extending the unique `d = 5` word by 5 bits proves that **no three consecutive white ticks**
     starting with a white preceded by black can EVER all satisfy `liveDiag`, for **any** Rule 30
     evolution (arbitrary center word, arbitrary period or aperiodic).

4. **Direct Singleton Coincident-Fork Obstructions (`singleton_coincident_fork_gap2_kills_alt`,
   `singleton_coincident_fork_triple_kills_periodic`):**
   - Applied directly to `Rule30Jen.cell` and `Rule30Prize.center`: three same-parity singleton
     cuts with coincident forks at `n` and `n + 2` exclude an alternating center through `n + 3`;
     for any nonconstant periodic wall, three coincident forks on three consecutive white phases
     starting after black are impossible after onset.

5. **Alternating Last-Two-Tick Capture & Return-Gap Parity Classification (`alt_capture_ne_one`,
   `alt_next_kick_dist_parity`, `alt_return_gap_parity_iff_capture`):**
   - For a surviving alternating western fork at depth `n ≥ 2`, zero capture (`e_{n-1} = 0`)
     holds iff the eastern adjacent bits at the preceding black tick `n - 1` disagree, and
     capture length `1` is impossible (if `u (n-1) 1 = v (n-1) 1`, then `u (n-2) 1 = v (n-2) 1`
     and `u (n-2) 2 = v (n-2) 2`, forcing `e_{n-2} ≥ 2`).
   - Along any alternating white-sample run ending at a kick (`u (t + 2*d) 1 = true`, `d ≥ 1`),
     `u t 2 = decide (d % 2 = 0)` and `u (t + 1) 1 = decide (d % 2 = 0)`. Consequently, for two
     competing alternating return gaps `g < h` diverging at white tick `n`, zero capture
     (`u (n - 1) 1 ≠ v (n - 1) 1`) holds **iff** `g` and `h` have opposite parity, and positive
     capture (`a ≥ 2`, `u (n - 2) 2 = v (n - 2) 2 ∧ u (n - 2) 3 ≠ v (n - 2) 3`) holds **iff**
     `g` and `h` have the same parity. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CoincidentForks

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-! ## Section 1: General Rule 30 Histories & Characteristic Earliest-Arrival Law -/

/-- A bi-infinite spacetime array `u : Nat → Int → Bool` obeys Rule 30 everywhere. -/
def IsR30 (u : Nat → Int → Bool) : Prop :=
  ∀ t p, u (t + 1) p = rule (u t (p - 1)) (u t p) (u t (p + 1))

/-- Any time-shift of the official singleton `Rule30Jen.cell` obeys `IsR30`. -/
theorem singleton_shift_isR30 (t₀ : Nat) : IsR30 (fun t p => cell (t₀ + t) p) := by
  intro t p
  dsimp only
  have h : t₀ + (t + 1) = (t₀ + t) + 1 := by omega
  rw [h]; rfl

/-- The extreme inward eastern diagonal at depth `n` is completely white (`G_n = 1`):
`u i (n - i) = false` for every `i < n`. -/
def liveDiag (u : Nat → Int → Bool) (n : Nat) : Prop :=
  ∀ i < n, u i ((n - i : Nat) : Int) = false

/-- Nearest strict-west disagreement between `u` and `v` at time `t` is at site `-(d + 1)`
(0-based near-wall bit index `d`, i.e., `v₂(L_u ⊕ L_v) = d`). -/
def westFirstDiff (u v : Nat → Int → Bool) (t d : Nat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ d → u t (-(j : Int)) = v t (-(j : Int))) ∧
  u t (-((d + 1 : Nat) : Int)) ≠ v t (-((d + 1 : Nat) : Int))

/-- Nearest strict-east disagreement between `u` and `v` at time `t` is at site `+(d + 1)`
(0-based near-wall bit index `d`, i.e., `v₂(R_u ⊕ R_v) = d`). -/
def eastFirstDiff (u v : Nat → Int → Bool) (t d : Nat) : Prop :=
  (∀ j, 1 ≤ j → j ≤ d → u t (j : Int) = v t (j : Int)) ∧
  u t ((d + 1 : Nat) : Int) ≠ v t ((d + 1 : Nat) : Int)

/-- Inward speed-1 transport of `westFirstDiff` while the center column matches. -/
theorem westFirstDiff_step (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (t d : Nat) (hwd : westFirstDiff u v t (d + 1)) (hc : u t 0 = v t 0) :
    westFirstDiff u v (t + 1) d := by
  rcases hwd with ⟨heq, hne⟩
  refine ⟨?_, ?_⟩
  · intro j hj1 hjd
    rw [hu, hv]
    have hL : u t (-(j : Int) - 1) = v t (-(j : Int) - 1) := by
      have h := heq (j + 1) (by omega) (by omega)
      have he : -((j + 1 : Nat) : Int) = -(j : Int) - 1 := by omega
      rwa [he] at h
    have hC : u t (-(j : Int)) = v t (-(j : Int)) := heq j hj1 (by omega)
    have hR : u t (-(j : Int) + 1) = v t (-(j : Int) + 1) := by
      by_cases hj : j = 1
      · subst hj; simpa using hc
      · have h := heq (j - 1) (by omega) (by omega)
        have he : -((j - 1 : Nat) : Int) = -(j : Int) + 1 := by omega
        rwa [he] at h
    rw [hL, hC, hR]
  · rw [hu, hv]
    have hL : u t (-((d + 1 : Nat) : Int) - 1) ≠ v t (-((d + 1 : Nat) : Int) - 1) := by
      have he : -((d + 1 : Nat) : Int) - 1 = -((d + 1 + 1 : Nat) : Int) := by omega
      rwa [he]
    have hC : u t (-((d + 1 : Nat) : Int)) = v t (-((d + 1 : Nat) : Int)) :=
      heq (d + 1) (by omega) (Nat.le_refl (d + 1))
    have hR : u t (-((d + 1 : Nat) : Int) + 1) = v t (-((d + 1 : Nat) : Int) + 1) := by
      by_cases hd0 : d = 0
      · subst hd0; simpa using hc
      · have h := heq d (by omega) (by omega)
        have he : -(d : Int) = -((d + 1 : Nat) : Int) + 1 := by omega
        rwa [he] at h
    rw [hC, hR]
    intro hrule
    apply hL
    cases h1 : u t (-((d + 1 : Nat) : Int) - 1) <;>
    cases h2 : v t (-((d + 1 : Nat) : Int) - 1) <;>
    cases h3 : v t (-((d + 1 : Nat) : Int)) <;>
    cases h4 : v t (-((d + 1 : Nat) : Int) + 1) <;>
    simp_all [rule]

/-- Multi-step inward transport of `westFirstDiff` through `k ≤ d` ticks. -/
theorem westFirstDiff_march (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (d k : Nat) (hk : k ≤ d) (hwd : westFirstDiff u v 0 d)
    (hc : ∀ i < k, u i 0 = v i 0) :
    westFirstDiff u v k (d - k) := by
  induction k generalizing d with
  | zero => simpa using hwd
  | succ k ih =>
    have hprev := ih d (by omega) hwd (fun i hi => hc i (by omega))
    have hsub : d - k = (d - (k + 1)) + 1 := by omega
    rw [hsub] at hprev
    exact westFirstDiff_step u v hu hv k (d - (k + 1)) hprev (hc k (by omega))

/-- Exact eastern agreement propagation: if `u` and `v` agree on sites `1 .. n` at tick `0` and
on the center column `0` for ticks `< k` (`k ≤ n`), then they agree on `1 .. n - k` at tick `k`. -/
theorem eastAgree_march (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (n k : Nat) (hk : k ≤ n)
    (heq0 : ∀ j, 1 ≤ j → j ≤ n → u 0 (j : Int) = v 0 (j : Int))
    (hc : ∀ i < k, u i 0 = v i 0) :
    ∀ j, 1 ≤ j → j ≤ n - k → u k (j : Int) = v k (j : Int) := by
  induction k with
  | zero => simpa using heq0
  | succ k ih =>
    have hprev := ih (by omega) (fun i hi => hc i (by omega))
    intro j hj1 hjk
    rw [hu, hv]
    have hL : u k ((j : Int) - 1) = v k ((j : Int) - 1) := by
      by_cases hj : j = 1
      · subst hj; simpa using hc k (by omega)
      · have h := hprev (j - 1) (by omega) (by omega)
        have he : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by omega
        rwa [he] at h
    have hC : u k (j : Int) = v k (j : Int) := hprev j hj1 (by omega)
    have hR : u k ((j : Int) + 1) = v k ((j : Int) + 1) := by
      have h := hprev (j + 1) (by omega) (by omega)
      have he : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rwa [he] at h
    rw [hL, hC, hR]

/-- **Exact Characteristic Earliest-Arrival Law (`east_earliest_arrival_diff_iff`):**
If `u` and `v` agree on the center through `< n` and have `eastFirstDiff u v 0 n`, then for
every `k ≤ n` the extreme inward diagonal site `n - k + 1` disagrees at tick `k` **if and only if**
every gate cell `u i (n - i)` along the diagonal for `i < k` is white. In particular at `k = n`,
`u n 1 ≠ v n 1 ↔ liveDiag u n`. -/
theorem east_earliest_arrival_diff_iff (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (n k : Nat) (hk : k ≤ n)
    (hed : eastFirstDiff u v 0 n)
    (hc : ∀ i < k, u i 0 = v i 0) :
    u k ((n - k + 1 : Nat) : Int) ≠ v k ((n - k + 1 : Nat) : Int) ↔
      (∀ i < k, u i ((n - i : Nat) : Int) = false) := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; exact hed.2
  | succ k ih =>
    have hprev_iff := ih (by omega) (fun i hi => hc i (by omega))
    have hagree := eastAgree_march u v hu hv n k (by omega) hed.1 (fun i hi => hc i (by omega))
    have hL : u k (((n - (k + 1) + 1 : Nat) : Int) - 1) =
              v k (((n - (k + 1) + 1 : Nat) : Int) - 1) := by
      by_cases hkn : k + 1 = n
      · have hz : ((n - (k + 1) + 1 : Nat) : Int) - 1 = 0 := by omega
        rw [hz]; exact hc k (by omega)
      · have h := hagree (n - k - 1) (by omega) (by omega)
        have he : ((n - k - 1 : Nat) : Int) = ((n - (k + 1) + 1 : Nat) : Int) - 1 := by omega
        rwa [he] at h
    have hC : u k ((n - (k + 1) + 1 : Nat) : Int) = v k ((n - (k + 1) + 1 : Nat) : Int) := by
      have h := hagree (n - k) (by omega) (by omega)
      have he : ((n - k : Nat) : Int) = ((n - (k + 1) + 1 : Nat) : Int) := by omega
      rwa [he] at h
    have hR_idx : ((n - (k + 1) + 1 : Nat) : Int) + 1 = ((n - k + 1 : Nat) : Int) := by omega
    have hstep_iff :
        u (k + 1) ((n - (k + 1) + 1 : Nat) : Int) ≠ v (k + 1) ((n - (k + 1) + 1 : Nat) : Int) ↔
        (u k ((n - k : Nat) : Int) = false ∧
         u k ((n - k + 1 : Nat) : Int) ≠ v k ((n - k + 1 : Nat) : Int)) := by
      rw [hu, hv, hL, hC, hR_idx]
      have hC_eq : ((n - (k + 1) + 1 : Nat) : Int) = ((n - k : Nat) : Int) := by omega
      rw [hC_eq] at hC ⊢
      cases hl : v k (((n - k : Nat) : Int) - 1) <;>
      cases hcu : u k ((n - k : Nat) : Int) <;>
      cases hcv : v k ((n - k : Nat) : Int) <;>
      cases hru : u k ((n - k + 1 : Nat) : Int) <;>
      cases hrv : v k ((n - k + 1 : Nat) : Int) <;>
      simp_all [rule]
    rw [hstep_iff, hprev_iff]
    constructor
    · intro ⟨hkf, hlt⟩ i hi
      by_cases hik : i = k
      · subst hik; exact hkf
      · exact hlt i (by omega)
    · intro hall
      exact ⟨hall k (by omega), fun i hi => hall i (by omega)⟩

/-- **West-Before-East Impossibility (`west_before_east_impossible`):**
If `westFirstDiff u v 0 d` and the east rays agree on `1 .. d + 1` (i.e., `d_L < d_R`), then
`u` and `v` CANNOT share the same center column through tick `d + 1`. -/
theorem west_before_east_impossible (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (d : Nat) (hwd : westFirstDiff u v 0 d)
    (heq_east : ∀ j, 1 ≤ j → j ≤ d + 1 → u 0 (j : Int) = v 0 (j : Int))
    (hc : ∀ i ≤ d, u i 0 = v i 0) :
    u (d + 1) 0 ≠ v (d + 1) 0 := by
  have hw := westFirstDiff_march u v hu hv d d (Nat.le_refl d) hwd (fun i hi => hc i (by omega))
  have hw_ne : u d (-1) ≠ v d (-1) := by simpa [westFirstDiff] using hw.2
  have he : u d 1 = v d 1 := eastAgree_march u v hu hv (d + 1) d (by omega) heq_east
    (fun i hi => hc i (by omega)) 1 (Nat.le_refl 1) (by omega)
  have hc_d : u d 0 = v d 0 := hc d (Nat.le_refl d)
  rw [hu, hv]
  have h1 : (0 : Int) - 1 = -1 := by omega
  have h2 : (0 : Int) + 1 = 1 := by omega
  rw [h1, h2, hc_d, he]
  intro hrule
  apply hw_ne
  cases a : u d (-1) <;> cases b : v d (-1) <;> cases c : v d 0 <;> cases e : v d 1 <;>
  simp_all [rule]

/-- **Coincident-Fork Necessary Condition (`coincident_fork_requires_white_and_live`):**
If `westFirstDiff u v 0 n` and `eastFirstDiff u v 0 n` and `u, v` share the center column through
tick `n + 1`, then necessarily `u n 0 = false` AND `liveDiag u n` holds. -/
theorem coincident_fork_requires_white_and_live (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (n : Nat) (hwd : westFirstDiff u v 0 n) (hed : eastFirstDiff u v 0 n)
    (hc : ∀ i ≤ n + 1, u i 0 = v i 0) :
    u n 0 = false ∧ liveDiag u n := by
  have hw := westFirstDiff_march u v hu hv n n (Nat.le_refl n) hwd (fun i hi => hc i (by omega))
  have hw_ne : u n (-1) ≠ v n (-1) := by simpa [westFirstDiff] using hw.2
  have hc_n : u n 0 = v n 0 := hc n (by omega)
  have hc_n1 : u (n + 1) 0 = v (n + 1) 0 := hc (n + 1) (Nat.le_refl (n + 1))
  rw [hu, hv] at hc_n1
  have h1 : (0 : Int) - 1 = -1 := by omega
  have h2 : (0 : Int) + 1 = 1 := by omega
  rw [h1, h2] at hc_n1
  have hcancel : u n 0 = false ∧ u n 1 ≠ v n 1 := by
    cases a : u n (-1) <;> cases b : v n (-1) <;>
    cases c1 : u n 0 <;> cases c2 : v n 0 <;>
    cases r1 : u n 1 <;> cases r2 : v n 1 <;>
    simp_all [rule]
  have hlive : liveDiag u n := by
    have hiff := east_earliest_arrival_diff_iff u v hu hv n n (Nat.le_refl n) hed
      (fun i hi => hc i (by omega))
    have h1 : ((n - n + 1 : Nat) : Int) = 1 := by omega
    rw [h1] at hiff
    exact hiff.mp hcancel.2
  exact ⟨hcancel.1, hlive⟩

/-! ## Section 2: Simultaneous Maximal-Speed Gate Identities -/

/-- If `liveDiag u n` and `liveDiag u (n + 1)` both hold (`n ≥ 1`), then `u (n - 1) 0 = false`. -/
theorem liveDiag_consecutive_forces_white (u : Nat → Int → Bool) (hu : IsR30 u) (n : Nat) (hn : 1 ≤ n)
    (h1 : liveDiag u n) (h2 : liveDiag u (n + 1)) :
    u (n - 1) 0 = false := by
  have ha : u (n - 1) 1 = false := by
    have h := h1 (n - 1) (by omega)
    simpa [show n - (n - 1) = 1 by omega] using h
  have hb : u (n - 1) 2 = false := by
    have h := h2 (n - 1) (by omega)
    simpa [show n + 1 - (n - 1) = 2 by omega] using h
  have hc : u n 1 = false := by
    have h := h2 n (by omega)
    simpa [show n + 1 - n = 1 by omega] using h
  have hstep := hu (n - 1) 1
  rw [show n - 1 + 1 = n by omega, show (1 : Int) - 1 = 0 by omega,
      show (1 : Int) + 1 = 2 by omega, ha, hb, hc] at hstep
  cases hw : u (n - 1) 0 <;> rw [hw] at hstep <;> simp [rule] at hstep ⊢

/-- If `liveDiag u n` and `liveDiag u (n + 2)` both hold (`n ≥ 1`), then `u (n - 1) 0 = u n 0`. -/
theorem liveDiag_gap2_forces_equal_wall (u : Nat → Int → Bool) (hu : IsR30 u) (n : Nat) (hn : 1 ≤ n)
    (h1 : liveDiag u n) (h2 : liveDiag u (n + 2)) :
    u (n - 1) 0 = u n 0 := by
  have ha : u (n - 1) 1 = false := by
    have h := h1 (n - 1) (by omega)
    simpa [show n - (n - 1) = 1 by omega] using h
  have hb : u (n - 1) 3 = false := by
    have h := h2 (n - 1) (by omega)
    simpa [show n + 2 - (n - 1) = 3 by omega] using h
  have hc : u n 2 = false := by
    have h := h2 n (by omega)
    simpa [show n + 2 - n = 2 by omega] using h
  have hd : u (n + 1) 1 = false := by
    have h := h2 (n + 1) (by omega)
    simpa [show n + 2 - (n + 1) = 1 by omega] using h
  have hmid : u (n - 1) 2 = false := by
    have hstep := hu (n - 1) 2
    rw [show n - 1 + 1 = n by omega, show (2 : Int) - 1 = 1 by omega,
        show (2 : Int) + 1 = 3 by omega, ha, hb, hc] at hstep
    cases hm : u (n - 1) 2 <;> rw [hm] at hstep <;> simp [rule] at hstep ⊢
  have hnext1 : u n 1 = u (n - 1) 0 := by
    have hstep := hu (n - 1) 1
    rw [show n - 1 + 1 = n by omega, show (1 : Int) - 1 = 0 by omega,
        show (1 : Int) + 1 = 2 by omega, ha, hmid] at hstep
    cases hw : u (n - 1) 0 <;> rw [hw] at hstep <;> simpa [rule] using hstep
  have hstep2 := hu n 1
  rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hnext1, hc, hd] at hstep2
  cases hw1 : u (n - 1) 0 <;> cases hw2 : u n 0 <;> rw [hw1, hw2] at hstep2 <;> simp [rule] at hstep2 ⊢

/-- On an alternating center column (`u (n - 1) 0 ≠ u n 0`), `liveDiag u n` and `liveDiag u (n + 2)`
cannot both hold. -/
theorem alt_liveDiag_no_gap2 (u : Nat → Int → Bool) (hu : IsR30 u) (n : Nat) (hn : 1 ≤ n)
    (halt : u (n - 1) 0 ≠ u n 0) :
    ¬ (liveDiag u n ∧ liveDiag u (n + 2)) := by
  intro ⟨h1, h2⟩
  exact halt (liveDiag_gap2_forces_equal_wall u hu n hn h1 h2)

/-! ## Section 3: All-Width Consecutive-White Gap Exclusion & Universal No-Three-Consecutive-White -/

/-- Fast bitwise shrinking-cone step with left wall bit `w` and width `m`.
Bit `j` (`0 ≤ j < m`) represents physical site `+(j + 1)`. -/
def coneStep (w : Bool) (m : Nat) (mask : Nat) : Nat :=
  (((mask <<< 1) ||| (if w then 1 else 0)) ^^^ (mask ||| (mask >>> 1))) % (2 ^ m)

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false :=
  Nat.testBit_lt_two_pow (by
    have : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
    omega)

private theorem testBit_coneStep (w : Bool) (m mask j : Nat) (hj : j < m) :
    (coneStep w m mask).testBit j =
      rule (if j = 0 then w else mask.testBit (j - 1)) (mask.testBit j) (mask.testBit (j + 1)) := by
  unfold coneStep
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  cases j with
  | zero =>
    have hbit : (if w then 1 else 0).testBit 0 = w := by cases w <;> rfl
    simp [hbit, rule]
  | succ j =>
    have hbit : (if w then 1 else 0).testBit (j + 1) = false := by
      cases w
      · exact Nat.zero_testBit (j + 1)
      · exact testBit_one_succ j
    have h1 : decide (1 ≤ j + 1) = true := decide_eq_true (by omega)
    rw [hbit, h1, Bool.true_and, Bool.or_false, Nat.add_sub_cancel, show 1 + (j + 1) = j + 2 by omega]
    simp [rule]

/-- Pack `m` consecutive eastern cells `u t 1 .. u t m` into an `m`-bit `Nat`. -/
def packEast (u : Nat → Int → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => packEast u t m + (if u t ((m + 1 : Nat) : Int) then 2 ^ m else 0)

private theorem packEast_lt (u : Nat → Int → Bool) (t m : Nat) :
    packEast u t m < 2 ^ m := by
  induction m with
  | zero => unfold packEast; decide
  | succ m ih =>
    unfold packEast
    rw [Nat.pow_succ, Nat.mul_two]
    cases u t ((m + 1 : Nat) : Int) <;> simp <;> omega

private theorem testBit_packEast_ge (u : Nat → Int → Bool) (t m j : Nat) (hj : m ≤ j) :
    (packEast u t m).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have h1 := packEast_lt u t m
  have h2 : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  omega

private theorem testBit_packEast (u : Nat → Int → Bool) (t m j : Nat) (hj : j < m) :
    (packEast u t m).testBit j = u t ((j + 1 : Nat) : Int) := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold packEast
    have hlt := packEast_lt u t m
    by_cases hjm : j = m
    · subst hjm
      cases hb : u t ((j + 1 : Nat) : Int)
      · simp [testBit_packEast_ge u t j j (Nat.le_refl j)]
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
        rfl
    · have hjlt : j < m := by omega
      cases hb : u t ((m + 1 : Nat) : Int)
      · simp [ih hjlt]
      · simp only [↓reduceIte]
        have hpow_m : 2 ^ m = 2 ^ (m - j) * 2 ^ j := by
          rw [← Nat.pow_add, show m - j + j = m by omega]
        have hdiv : (packEast u t m + 2 ^ m) / 2 ^ j = packEast u t m / 2 ^ j + 2 ^ (m - j) := by
          rw [hpow_m, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (m - j) % 2 = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show m - j ≠ 0 by omega)
          rw [hq, Nat.pow_succ]; omega
        have hmod : (packEast u t m / 2 ^ j + 2 ^ (m - j)) % 2 = (packEast u t m / 2 ^ j) % 2 := by omega
        rw [← ih hjlt, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]

private theorem packEast_step (u : Nat → Int → Bool) (hu : IsR30 u) (t m : Nat) :
    packEast u (t + 1) m = coneStep (u t 0) m (packEast u t (m + 1)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · rw [testBit_packEast u (t + 1) m j hj, testBit_coneStep _ m _ j hj, hu]
    rw [testBit_packEast u t (m + 1) j (by omega),
        testBit_packEast u t (m + 1) (j + 1) (by omega)]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · simp only [hj0, ↓reduceIte]
      rw [testBit_packEast u t (m + 1) (j - 1) (by omega)]
      have he1 : ((j - 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) - 1 := by omega
      have he2 : ((j + 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 := by omega
      rw [he1, he2]
  · rw [testBit_packEast_ge u (t + 1) m j (by omega)]
    unfold coneStep
    rw [Nat.testBit_mod_two_pow, decide_eq_false hj, Bool.false_and]

/-- Run the shrinking cone along a wall list `ws`, shrinking by 1 bit each step. -/
def runCone : List Bool → Nat → Nat → Nat
  | [], _, mask => mask
  | w :: ws, m, mask => runCone ws (m - 1) (coneStep w (m - 1) mask)

private theorem runCone_packEast (u : Nat → Int → Bool) (hu : IsR30 u)
    (t m : Nat) (ws : List Bool) (hm : ws.length ≤ m)
    (hw : ∀ k (hk : k < ws.length), u (t + k) 0 = ws[k]) :
    runCone ws m (packEast u t m) = packEast u (t + ws.length) (m - ws.length) := by
  induction ws generalizing t m with
  | nil => simp [runCone]
  | cons w ws ih =>
    simp only [runCone, List.length_cons] at hm ⊢
    have hw0 : u t 0 = w := by have h := hw 0 (by simp); simpa using h
    have hstep : coneStep w (m - 1) (packEast u t m) = packEast u (t + 1) (m - 1) := by
      rw [← hw0]
      have hps := packEast_step u hu t (m - 1)
      rw [show m - 1 + 1 = m by omega] at hps
      exact hps.symm
    rw [hstep]
    have hih := ih (t + 1) (m - 1) (by omega) (fun k hk => by
      have h := hw (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.sub_sub] using hih

/-- **Nine-Black Shield (Col +2 Black):**
If `u (s + k) 0 = true` for `0 ≤ k < 9`, then `u (s + 9) 2 = true`. -/
private def nineBlackCheck : Bool :=
  (List.range 2048).all (fun mask =>
    (runCone (List.replicate 9 true) 11 mask).testBit 1)

private theorem nineBlackCheck_true : nineBlackCheck = true := by decide +kernel

theorem nine_black_col2_true (u : Nat → Int → Bool) (hu : IsR30 u) (s : Nat)
    (hblk : ∀ k < 9, u (s + k) 0 = true) :
    u (s + 9) 2 = true := by
  have hm := packEast_lt u s 11
  have hmem : packEast u s 11 ∈ List.range 2048 := List.mem_range.mpr (by simpa using hm)
  have hbit := List.all_eq_true.mp nineBlackCheck_true (packEast u s 11) hmem
  have hrun := runCone_packEast u hu s 11 (List.replicate 9 true) (by decide) (fun k hk => by
    have hk9 : k < 9 := by simpa using hk
    rw [List.getElem_replicate]
    exact hblk k hk9)
  simp only [List.length_replicate] at hrun
  rw [hrun, testBit_packEast u (s + 9) 2 1 (by omega)] at hbit
  exact hbit

/-- Check whether the inward diagonal starting at the top bit `m - 1` stays white along wall `ws`. -/
def diagWhiteAlong : List Bool → Nat → Nat → Bool
  | [], m, mask => !(mask.testBit (m - 1))
  | w :: ws, m, mask => !(mask.testBit (m - 1)) && diagWhiteAlong ws (m - 1) (coneStep w (m - 1) mask)

private theorem diagWhiteAlong_of_packEast (u : Nat → Int → Bool) (hu : IsR30 u)
    (t m : Nat) (ws : List Bool) (hm : ws.length + 1 ≤ m)
    (hw : ∀ k (hk : k < ws.length), u (t + k) 0 = ws[k])
    (hdiag : ∀ k ≤ ws.length, u (t + k) ((m - k : Nat) : Int) = false) :
    diagWhiteAlong ws m (packEast u t m) = true := by
  induction ws generalizing t m with
  | nil =>
    simp only [diagWhiteAlong]
    rw [testBit_packEast u t m (m - 1) (by omega), show m - 1 + 1 = m by omega]
    have h0 := hdiag 0 (Nat.le_refl 0)
    simp at h0
    simp [h0]
  | cons w ws ih =>
    simp only [diagWhiteAlong, List.length_cons] at hm ⊢
    have h0 : (packEast u t m).testBit (m - 1) = false := by
      rw [testBit_packEast u t m (m - 1) (by omega), show m - 1 + 1 = m by omega]
      simpa using hdiag 0 (by simp)
    have hw0 : u t 0 = w := by have h := hw 0 (by simp); simpa using h
    have hstep : coneStep w (m - 1) (packEast u t m) = packEast u (t + 1) (m - 1) := by
      rw [← hw0]
      have hps := packEast_step u hu t (m - 1)
      rw [show m - 1 + 1 = m by omega] at hps
      exact hps.symm
    rw [h0, hstep]
    simp only [Bool.not_false, Bool.true_and]
    exact ih (t + 1) (m - 1) (by omega)
      (fun k hk => by
        have h := hw (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
      (fun k hk => by
        have h := hdiag (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.sub_sub] using h)

/-- The length-`d` wall list `[true, false, true, ..., true]` starting at tick `n - 1`
(for `d = 1`, `[true]`; for `d ≥ 2`, `true :: false :: List.replicate (d - 2) true`). -/
def whiteGapWall (d : Nat) : List Bool :=
  match d with
  | 0 => []
  | 1 => [true]
  | d + 2 => true :: false :: List.replicate d true

private theorem whiteGapWall_length (d : Nat) : (whiteGapWall d).length = d := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => simp [whiteGapWall]

private def smallGapsCheck : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).all (fun d =>
    (List.range (2 ^ (d + 1))).all (fun mask =>
      if !(mask.testBit 0) && diagWhiteAlong (whiteGapWall d) (d + 1) mask then
        (d == 5) && (mask == 30)
      else true))

private theorem smallGapsCheck_true : smallGapsCheck = true := by decide +kernel

/-- **All-Width Consecutive-White Gap Exclusion (`consec_white_live_only_gap5`):**
In ANY Rule 30 evolution `u`, let `n ≥ 1` be a white center tick preceded by black
(`u (n - 1) 0 = true, u n 0 = false`), and let `n + d` (`d ≥ 1`) be the next white center tick
(`∀ j, 1 ≤ j → j < d → u (n + j) 0 = true` and `u (n + d) 0 = false`).
If BOTH `liveDiag u n` and `liveDiag u (n + d)` hold, then **necessarily `d = 5`** and
`packEast u (n - 1) 6 = 30` (near-wall east prefix `0 1 1 1 1 0`). -/
theorem consec_white_live_only_gap5 (u : Nat → Int → Bool) (hu : IsR30 u)
    (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hprev : u (n - 1) 0 = true)
    (hw1 : u n 0 = false)
    (hmid : ∀ j, 1 ≤ j → j < d → u (n + j) 0 = true)
    (hL1 : liveDiag u n) (hL2 : liveDiag u (n + d)) :
    d = 5 ∧ packEast u (n - 1) 6 = 30 := by
  by_cases hd12 : 12 ≤ d
  · -- For all d ≥ 12, wall inputs at (n - 1 + d - 10) .. (n - 1 + d - 2) are 9 consecutive blacks!
    exfalso
    have hblk : ∀ k < 9, u ((n + d - 11) + k) 0 = true := by
      intro k hk
      have h := hmid (d - 11 + k) (by omega) (by omega)
      rwa [show n + (d - 11 + k) = n + d - 11 + k by omega] at h
    have hcol2 : u (n + d - 11 + 9) 2 = true := nine_black_col2_true u hu (n + d - 11) hblk
    have hdiag2 : u (n + d - 2) 2 = false := by
      have h := hL2 (n + d - 2) (by omega)
      simpa [show n + d - (n + d - 2) = 2 by omega] using h
    rw [show n + d - 11 + 9 = n + d - 2 by omega, hdiag2] at hcol2
    cases hcol2
  · -- For 1 ≤ d ≤ 11, apply the kernel-verified exact shrinking-cone certificate!
    have hd_mem : d ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat) := by
      have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
             d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hmask_lt : packEast u (n - 1) (d + 1) < 2 ^ (d + 1) := packEast_lt u (n - 1) (d + 1)
    have hmask_mem : packEast u (n - 1) (d + 1) ∈ List.range (2 ^ (d + 1)) :=
      List.mem_range.mpr hmask_lt
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp smallGapsCheck_true d hd_mem)
      (packEast u (n - 1) (d + 1)) hmask_mem
    have hbit0 : (packEast u (n - 1) (d + 1)).testBit 0 = false := by
      rw [testBit_packEast u (n - 1) (d + 1) 0 (by omega)]
      have h := hL1 (n - 1) (by omega)
      simpa [show n - (n - 1) = 1 by omega] using h
    have hwall : ∀ k (hk : k < (whiteGapWall d).length),
        u ((n - 1) + k) 0 = (whiteGapWall d)[k] := by
      intro k hk
      rw [whiteGapWall_length] at hk
      cases d with
      | zero => omega
      | succ d' =>
        cases d' with
        | zero =>
          have hk0 : k = 0 := by omega
          subst hk0; simpa [whiteGapWall] using hprev
        | succ d'' =>
          cases k with
          | zero => simpa [whiteGapWall] using hprev
          | succ k =>
            cases k with
            | zero => simpa [whiteGapWall, show n - 1 + 1 = n by omega] using hw1
            | succ k =>
              have h := hmid (k + 1) (by omega) (by omega)
              rw [show n + (k + 1) = n - 1 + (k + 2) by omega] at h
              simpa [whiteGapWall] using h
    have hdiag_all : ∀ k ≤ (whiteGapWall d).length,
        u ((n - 1) + k) (((d + 1) - k : Nat) : Int) = false := by
      intro k hk
      rw [whiteGapWall_length] at hk
      have h := hL2 (n - 1 + k) (by omega)
      simpa [show n + d - (n - 1 + k) = d + 1 - k by omega] using h
    have hdw := diagWhiteAlong_of_packEast u hu (n - 1) (d + 1) (whiteGapWall d)
      (by rw [whiteGapWall_length]; exact Nat.le_refl _) hwall hdiag_all
    rw [hbit0, hdw] at hchk
    simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hd5, hmask30⟩ := hchk
    subst hd5
    exact ⟨rfl, hmask30⟩

/-- Kernel check for the 32 11-bit extensions of the unique `d = 5` prefix `30 = 011110`
under the 10-step wall `1, 0, 1, 1, 1, 1, 0, 1, 1, 1`: NONE survives! -/
private def tripleGap5Wall : List Bool :=
  [true, false, true, true, true, true, false, true, true, true]

private def tripleGap5Check : Bool :=
  (List.range 32).all (fun hi =>
    !(diagWhiteAlong tripleGap5Wall 11 (30 ||| (hi <<< 6))))

private theorem tripleGap5Check_true : tripleGap5Check = true := by decide +kernel

private theorem packEast_split_6_5 (u : Nat → Int → Bool) (t : Nat)
    (hlow : packEast u t 6 = 30) :
    ∃ hi < 32, packEast u t 11 = 30 ||| (hi <<< 6) := by
  let hi := (packEast u t 11) >>> 6
  have hlt : hi < 32 := by
    have h := packEast_lt u t 11
    have hpow : 2 ^ 11 = 32 * 2 ^ 6 := by decide
    have hdiv : packEast u t 11 / 2 ^ 6 < 32 := by omega
    simpa [hi, Nat.shiftRight_eq_div_pow] using hdiv
  refine ⟨hi, hlt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj6 : j < 6
  · have hge : decide (6 ≤ j) = false := decide_eq_false (by omega)
    simp only [hge, Bool.false_and, Bool.or_false]
    rw [← hlow, testBit_packEast u t 11 j (by omega), testBit_packEast u t 6 j hj6]
  · have h30 : (30 : Nat).testBit j = false := Nat.testBit_lt_two_pow (by
      have : 64 ≤ 2 ^ j := by
        rw [show j = 6 + (j - 6) by omega, Nat.pow_add]
        exact Nat.le_mul_of_pos_right 64 (Nat.two_pow_pos (j - 6))
      omega)
    have hge : decide (6 ≤ j) = true := decide_eq_true (by omega)
    simp only [h30, hge, Bool.false_or, Bool.true_and, hi, Nat.testBit_shiftRight]
    congr 1; omega

/-- **Universal No-Three-Consecutive-White Earliest-Live Theorem (`no_three_consec_white_live`):**
In ANY Rule 30 evolution `u` (arbitrary center word, arbitrary period or aperiodic), three
consecutive white center ticks `n, n + d₁, n + d₁ + d₂` (`n ≥ 1, d₁ ≥ 1, d₂ ≥ 1`) starting with
a white preceded by black (`u (n - 1) 0 = true`) can **NEVER** all satisfy `liveDiag`. -/
theorem no_three_consec_white_live (u : Nat → Int → Bool) (hu : IsR30 u)
    (n d₁ d₂ : Nat) (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hprev : u (n - 1) 0 = true)
    (hw1 : u n 0 = false)
    (hmid1 : ∀ j, 1 ≤ j → j < d₁ → u (n + j) 0 = true)
    (hw2 : u (n + d₁) 0 = false)
    (hmid2 : ∀ j, 1 ≤ j → j < d₂ → u (n + d₁ + j) 0 = true) :
    ¬ (liveDiag u n ∧ liveDiag u (n + d₁) ∧ liveDiag u (n + d₁ + d₂)) := by
  intro ⟨hL1, hL2, hL3⟩
  have ⟨hd1_eq, hpack6⟩ := consec_white_live_only_gap5 u hu n d₁ hn hd₁ hprev hw1 hmid1 hL1 hL2
  subst hd1_eq
  have hprev2 : u (n + 5 - 1) 0 = true := by
    have h := hmid1 4 (by omega) (by omega)
    rwa [show n + 4 = n + 5 - 1 by omega] at h
  have ⟨hd2_eq, _⟩ := consec_white_live_only_gap5 u hu (n + 5) d₂ (by omega) hd₂ hprev2 hw2 hmid2 hL2 hL3
  subst hd2_eq
  obtain ⟨hi, hhi, hpack11⟩ := packEast_split_6_5 u (n - 1) hpack6
  have hwall : ∀ k (hk : k < tripleGap5Wall.length),
      u ((n - 1) + k) 0 = tripleGap5Wall[k] := by
    intro k hk
    have hk10 : k < 10 := by simpa [tripleGap5Wall] using hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
                  k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [tripleGap5Wall] using hprev
    · simpa [tripleGap5Wall, show n - 1 + 1 = n by omega] using hw1
    · simpa [tripleGap5Wall, show n - 1 + 2 = n + 1 by omega] using hmid1 1 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 3 = n + 2 by omega] using hmid1 2 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 4 = n + 3 by omega] using hmid1 3 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 5 = n + 4 by omega] using hmid1 4 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 6 = n + 5 by omega] using hw2
    · simpa [tripleGap5Wall, show n - 1 + 7 = n + 5 + 1 by omega] using hmid2 1 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 8 = n + 5 + 2 by omega] using hmid2 2 (by omega) (by omega)
    · simpa [tripleGap5Wall, show n - 1 + 9 = n + 5 + 3 by omega] using hmid2 3 (by omega) (by omega)
  have hdiag : ∀ k ≤ tripleGap5Wall.length,
      u ((n - 1) + k) ((11 - k : Nat) : Int) = false := by
    intro k hk
    have hk10 : k ≤ 10 := by simpa [tripleGap5Wall] using hk
    have h := hL3 (n - 1 + k) (by omega)
    simpa [show n + 5 + 5 - (n - 1 + k) = 11 - k by omega] using h
  have hdw := diagWhiteAlong_of_packEast u hu (n - 1) 11 tripleGap5Wall (by decide) hwall hdiag
  rw [hpack11] at hdw
  have hchk := List.all_eq_true.mp tripleGap5Check_true hi (List.mem_range.mpr hhi)
  rw [hdw] at hchk
  cases hchk

/-! ## Section 4: Direct Singleton Coincident-Fork Periodicity Obstructions -/

/-- A coincident spatial fork of depth `n` between singleton cuts `t` and `s`:
nearest strict-west disagreement at `-(n + 1)` AND nearest strict-east disagreement at `+(n + 1)`. -/
def SingletonCoincidentFork (t s n : Nat) : Prop :=
  westFirstDiff (fun k p => cell (t + k) p) (fun k p => cell (s + k) p) 0 n ∧
  eastFirstDiff (fun k p => cell (t + k) p) (fun k p => cell (s + k) p) 0 n

/-- **Three-Cut Alternating-Center Obstruction (`singleton_coincident_fork_gap2_kills_alt`):**
If a singleton cut `t` has coincident forks at depths `n` and `n + 2` (`n ≥ 1`) with partners
`s` and `r`, then `t, s, r` CANNOT all follow a common alternating center through `n + 3` ticks. -/
theorem singleton_coincident_fork_gap2_kills_alt (t s r n : Nat) (hn : 1 ≤ n)
    (h1 : SingletonCoincidentFork t s n)
    (h2 : SingletonCoincidentFork t r (n + 2))
    (hs : ∀ i ≤ n + 1, center (t + i) = center (s + i))
    (hr : ∀ i ≤ n + 3, center (t + i) = center (r + i)) :
    center (t + (n - 1)) = center (t + n) := by
  have ⟨_, hL1⟩ := coincident_fork_requires_white_and_live
    (fun k p => cell (t + k) p) (fun k p => cell (s + k) p)
    (singleton_shift_isR30 t) (singleton_shift_isR30 s) n h1.1 h1.2 hs
  have ⟨_, hL2⟩ := coincident_fork_requires_white_and_live
    (fun k p => cell (t + k) p) (fun k p => cell (r + k) p)
    (singleton_shift_isR30 t) (singleton_shift_isR30 r) (n + 2) h2.1 h2.2 hr
  exact liveDiag_gap2_forces_equal_wall (fun k p => cell (t + k) p)
    (singleton_shift_isR30 t) n hn hL1 hL2

/-- **All-Period Singleton Three-White Coincident-Fork Obstruction
(`singleton_coincident_fork_triple_kills_periodic`):**
If `center` is eventually `P`-periodic from `T`, then for NO anchor `t ≥ T`, NO three same-phase
partners `s₁, s₂, s₃ ≥ T` (`s_i % P = t % P`), and NO three consecutive white ticks
`n, n + d₁, n + d₁ + d₂` starting with a white preceded by black (`center (t + n - 1) = true`)
can `t` have coincident forks with `s₁, s₂, s₃` at depths `n, n + d₁, n + d₁ + d₂`. -/
theorem singleton_coincident_fork_triple_kills_periodic (T P : Nat) (_hP : 0 < P)
    (hper : ∀ k, T ≤ k → center (k + P) = center k)
    (t s₁ s₂ s₃ n d₁ d₂ : Nat) (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (ht : T ≤ t) (hs1 : T ≤ s₁) (hs2 : T ≤ s₂) (hs3 : T ≤ s₃)
    (hp1 : s₁ % P = t % P) (hp2 : s₂ % P = t % P) (hp3 : s₃ % P = t % P)
    (hprev : center (t + (n - 1)) = true)
    (hw1 : center (t + n) = false)
    (hmid1 : ∀ j, 1 ≤ j → j < d₁ → center (t + (n + j)) = true)
    (hw2 : center (t + (n + d₁)) = false)
    (hmid2 : ∀ j, 1 ≤ j → j < d₂ → center (t + (n + d₁ + j)) = true) :
    ¬ (SingletonCoincidentFork t s₁ n ∧
       SingletonCoincidentFork t s₂ (n + d₁) ∧
       SingletonCoincidentFork t s₃ (n + d₁ + d₂)) := by
  have hper_mul : ∀ a m, T ≤ a → center (a + m * P) = center a := by
    intro a m ha
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hper (a + m * P) (by omega), ih]
  have hsame : ∀ a b, T ≤ a → T ≤ b → b % P = a % P → ∀ i, center (a + i) = center (b + i) := by
    intro a b ha hb hmod i
    have ha_dm := Nat.div_add_mod a P
    have hb_dm := Nat.div_add_mod b P
    by_cases hab : a ≤ b
    · have hqle : a / P ≤ b / P := Nat.div_le_div_right hab
      have hdiff : b = a + (b / P - a / P) * P := by
        rw [Nat.sub_mul]
        have hle : a / P * P ≤ b / P * P := Nat.mul_le_mul_right P hqle
        have h1 : P * (a / P) = a / P * P := Nat.mul_comm P (a / P)
        have h2 : P * (b / P) = b / P * P := Nat.mul_comm P (b / P)
        omega
      have heq : b + i = (a + i) + (b / P - a / P) * P := by omega
      rw [heq, hper_mul (a + i) (b / P - a / P) (by omega)]
    · have hba : b ≤ a := by omega
      have hqle : b / P ≤ a / P := Nat.div_le_div_right hba
      have hdiff : a = b + (a / P - b / P) * P := by
        rw [Nat.sub_mul]
        have hle : b / P * P ≤ a / P * P := Nat.mul_le_mul_right P hqle
        have h1 : P * (a / P) = a / P * P := Nat.mul_comm P (a / P)
        have h2 : P * (b / P) = b / P * P := Nat.mul_comm P (b / P)
        omega
      have heq : a + i = (b + i) + (a / P - b / P) * P := by omega
      rw [heq, hper_mul (b + i) (a / P - b / P) (by omega)]
  intro ⟨hf1, hf2, hf3⟩
  have ⟨_, hL1⟩ := coincident_fork_requires_white_and_live
    (fun k p => cell (t + k) p) (fun k p => cell (s₁ + k) p)
    (singleton_shift_isR30 t) (singleton_shift_isR30 s₁) n hf1.1 hf1.2
    (fun i _ => hsame t s₁ ht hs1 hp1 i)
  have ⟨_, hL2⟩ := coincident_fork_requires_white_and_live
    (fun k p => cell (t + k) p) (fun k p => cell (s₂ + k) p)
    (singleton_shift_isR30 t) (singleton_shift_isR30 s₂) (n + d₁) hf2.1 hf2.2
    (fun i _ => hsame t s₂ ht hs2 hp2 i)
  have ⟨_, hL3⟩ := coincident_fork_requires_white_and_live
    (fun k p => cell (t + k) p) (fun k p => cell (s₃ + k) p)
    (singleton_shift_isR30 t) (singleton_shift_isR30 s₃) (n + d₁ + d₂) hf3.1 hf3.2
    (fun i _ => hsame t s₃ ht hs3 hp3 i)
  exact no_three_consec_white_live (fun k p => cell (t + k) p) (singleton_shift_isR30 t)
    n d₁ d₂ hn hd₁ hd₂ hprev hw1 hmid1 hw2 hmid2 ⟨hL1, hL2, hL3⟩

/-! ## Section 5: Alternating Last-Two-Tick Capture Classification -/

/-- **Exact Alternating Last-Two-Tick Capture Dichotomy (`alt_capture_ne_one`):**
Consider two Rule 30 histories `u, v` with a surviving alternating western fork arriving at
depth `n ≥ 2`: common center `u (n - 2) 0 = false`, `u (n - 1) 0 = true`, `u n 0 = false`,
`u (n + 1) 0 = true` (same for `v`), west agrees through `n - 1` (`u (n - 2) (-1) = v (n - 2) (-1)`,
`u (n - 1) (-1) = v (n - 1) (-1)`) and disagrees at `n` (`u n (-1) ≠ v n (-1)`).
Then:
1. At tick `n - 2`, BOTH eastern adjacent bits are white (`u (n - 2) 1 = false` and `v (n - 2) 1 = false`).
2. Capture length `1` is **impossible**: if the eastern adjacent bits AGREE at the black tick `n - 1`
   (`u (n - 1) 1 = v (n - 1) 1`), then the site `+2` cells at tick `n - 2` MUST ALSO AGREE
   (`u (n - 2) 2 = v (n - 2) 2`), so the eastern disagreement at `n - 2` is at distance `≥ 3`
   (0-based index `e_{n-2} ≥ 2`, forcing capture length `a ≥ 2`, never `a = 1`). -/
theorem alt_capture_ne_one (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (n : Nat) (hn : 2 ≤ n)
    (hc0u : u (n - 2) 0 = false) (hc0v : v (n - 2) 0 = false)
    (hc1u : u (n - 1) 0 = true) (hc1v : v (n - 1) 0 = true)
    (hc2u : u n 0 = false) (hc2v : v n 0 = false)
    (hc3u : u (n + 1) 0 = true) (hc3v : v (n + 1) 0 = true)
    (hw0 : u (n - 2) (-1) = v (n - 2) (-1))
    (hw2 : u n (-1) ≠ v n (-1)) :
    (u (n - 2) 1 = false ∧ v (n - 2) 1 = false) ∧
    (u (n - 1) 1 = v (n - 1) 1 → u (n - 2) 2 = v (n - 2) 2 ∧ u (n - 2) 3 ≠ v (n - 2) 3) := by
  have hstep_c1u := hu (n - 2) 0
  have hstep_c1v := hv (n - 2) 0
  have hstep_c3u := hu n 0
  have hstep_c3v := hv n 0
  have hstep_e1u := hu (n - 2) 1
  have hstep_e1v := hv (n - 2) 1
  have hstep_e2u := hu (n - 1) 1
  have hstep_e2v := hv (n - 1) 1
  have hstep_e12u := hu (n - 2) 2
  have hstep_e12v := hv (n - 2) 2
  rw [show n - 2 + 1 = n - 1 by omega] at hstep_c1u hstep_c1v hstep_e1u hstep_e1v hstep_e12u hstep_e12v
  rw [show n - 1 + 1 = n by omega] at hstep_e2u hstep_e2v
  -- First, east heads at n must disagree (cancellation of hw2 at white center n)
  have he2_ne : u n 1 ≠ v n 1 := by
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega,
        hc2u, hc3u] at hstep_c3u
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega,
        hc2v, hc3v] at hstep_c3v
    cases a : u n (-1) <;> cases b : v n (-1) <;>
    cases c : u n 1 <;> cases d : v n 1 <;>
    rw [a, c] at hstep_c3u <;> rw [b, d] at hstep_c3v <;>
    rw [a, b] at hw2 <;> simp [rule] at hstep_c3u hstep_c3v hw2 ⊢
  -- Second, east heads at n - 2 must agree (since west -1 and centers at n-2, n-1 agree)
  have he0_eq : u (n - 2) 1 = v (n - 2) 1 := by
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega,
        hc0u, hc1u, hw0] at hstep_c1u
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega,
        hc0v, hc1v] at hstep_c1v
    cases a : v (n - 2) (-1) <;> cases c : u (n - 2) 1 <;> cases d : v (n - 2) 1 <;>
    rw [a, c] at hstep_c1u <;> rw [a, d] at hstep_c1v <;>
    simp [rule] at hstep_c1u hstep_c1v ⊢
  -- Third, if east head at n - 2 were true, BOTH u n 1 and v n 1 would be forced false!
  have he0_false : u (n - 2) 1 = false := by
    cases h : u (n - 2) 1
    · rfl
    · exfalso; apply he2_ne
      have hv1 : v (n - 2) 1 = true := by rw [← he0_eq, h]
      have hu_mid : u (n - 1) 1 = true := by
        rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc0u, h] at hstep_e1u
        cases h2 : u (n - 2) 2 <;> rw [h2] at hstep_e1u <;> simpa [rule] using hstep_e1u
      have hv_mid : v (n - 1) 1 = true := by
        rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc0v, hv1] at hstep_e1v
        cases h2 : v (n - 2) 2 <;> rw [h2] at hstep_e1v <;> simpa [rule] using hstep_e1v
      have hu_n1 : u n 1 = false := by
        rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc1u, hu_mid] at hstep_e2u
        cases h2 : u (n - 1) 2 <;> rw [h2] at hstep_e2u <;> simpa [rule] using hstep_e2u
      have hv_n1 : v n 1 = false := by
        rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc1v, hv_mid] at hstep_e2v
        cases h2 : v (n - 1) 2 <;> rw [h2] at hstep_e2v <;> simpa [rule] using hstep_e2v
      rw [hu_n1, hv_n1]
  have hv0_false : v (n - 2) 1 = false := by rw [← he0_eq, he0_false]
  refine ⟨⟨he0_false, hv0_false⟩, ?_⟩
  intro he1_eq
  have hu_e1 : u (n - 1) 1 = u (n - 2) 2 := by
    rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc0u, he0_false] at hstep_e1u
    cases h2 : u (n - 2) 2 <;> rw [h2] at hstep_e1u <;> simpa [rule] using hstep_e1u
  have hv_e1 : v (n - 1) 1 = v (n - 2) 2 := by
    rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc0v, hv0_false] at hstep_e1v
    cases h2 : v (n - 2) 2 <;> rw [h2] at hstep_e1v <;> simpa [rule] using hstep_e1v
  have he02_eq : u (n - 2) 2 = v (n - 2) 2 := by rw [← hu_e1, ← hv_e1, he1_eq]
  refine ⟨he02_eq, ?_⟩
  intro he03_eq
  apply he2_ne
  have hu_e12 : u (n - 1) 2 = (u (n - 2) 2 || u (n - 2) 3) := by
    rw [show (2 : Int) - 1 = 1 by omega, show (2 : Int) + 1 = 3 by omega, he0_false] at hstep_e12u
    cases h2 : u (n - 2) 2 <;> cases h3 : u (n - 2) 3 <;> rw [h2, h3] at hstep_e12u <;>
    simpa [rule] using hstep_e12u
  have hv_e12 : v (n - 1) 2 = (v (n - 2) 2 || v (n - 2) 3) := by
    rw [show (2 : Int) - 1 = 1 by omega, show (2 : Int) + 1 = 3 by omega, hv0_false] at hstep_e12v
    cases h2 : v (n - 2) 2 <;> cases h3 : v (n - 2) 3 <;> rw [h2, h3] at hstep_e12v <;>
    simpa [rule] using hstep_e12v
  rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc1u, hu_e1, hu_e12] at hstep_e2u
  rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hc1v, hv_e1, hv_e12] at hstep_e2v
  rw [hstep_e2u, hstep_e2v, he02_eq, he03_eq]

/-- **Alternating Next-Kick Distance Parity Law (`alt_next_kick_dist_parity`):**
In any Rule 30 evolution `u` with alternating center starting at white tick `t`
(`u (t + 2*k) 0 = false` for `k ≤ d`, `u (t + 2*k + 1) 0 = true` for `k < d`),
if there are no eastern kicks for `0 ≤ k < d` (`u (t + 2*k) 1 = false`) and a kick occurs at
`d ≥ 1` (`u (t + 2*d) 1 = true`), then BOTH `u t 2 = decide (d % 2 = 0)` AND
`u (t + 1) 1 = decide (d % 2 = 0)`. -/
theorem alt_next_kick_dist_parity (u : Nat → Int → Bool) (hu : IsR30 u)
    (t d : Nat) (hd : 1 ≤ d)
    (hcw : ∀ k ≤ d, u (t + 2 * k) 0 = false)
    (hcb : ∀ k < d, u (t + 2 * k + 1) 0 = true)
    (hnokick : ∀ k < d, u (t + 2 * k) 1 = false)
    (hkick : u (t + 2 * d) 1 = true) :
    u t 2 = decide (d % 2 = 0) ∧ u (t + 1) 1 = decide (d % 2 = 0) := by
  have h1 : ∀ t, u t 0 = false → u t 1 = false → u (t + 1) 1 = u t 2 := by
    intro s hs0 hs1
    have h := hu s 1
    rw [show (1 : Int) - 1 = 0 by omega, show (1 : Int) + 1 = 2 by omega, hs0, hs1] at h
    cases hx : u s 2 <;> rw [hx] at h <;> simpa [rule] using h
  have hstep_base : ∀ s, u s 0 = false → u (s + 1) 0 = true → u s 1 = false →
      u (s + 2) 1 = true → u s 2 = false := by
    intro s hs0 hs1 he0 he2
    have ha := h1 s hs0 he0
    have hb := hu (s + 1) 1
    rw [show s + 1 + 1 = s + 2 by omega, show (1 : Int) - 1 = 0 by omega,
        show (1 : Int) + 1 = 2 by omega, hs1, ha, he2] at hb
    cases hx : u s 2 <;> cases hy : u (s + 1) 2 <;> rw [hx, hy] at hb <;> simp [rule] at hb ⊢
  have hstep_flip : ∀ s, u s 0 = false → u (s + 1) 0 = true → u s 1 = false →
      u (s + 2) 1 = false → u (s + 2) 2 = !u s 2 := by
    intro s hs0 hs1 he0 he2
    have ha := h1 s hs0 he0
    have hb := hu (s + 1) 1
    rw [show s + 1 + 1 = s + 2 by omega, show (1 : Int) - 1 = 0 by omega,
        show (1 : Int) + 1 = 2 by omega, hs1, ha, he2] at hb
    have hmid : (u s 2 || u (s + 1) 2) = true := by
      cases hx : u s 2 <;> cases hy : u (s + 1) 2 <;> rw [hx, hy] at hb <;> simp [rule] at hb ⊢
    --Wait: u (s+1) 2 = rule (u s 1) (u s 2) (u s 3) = u s 2 || u s 3, so u s 2 || u (s+1) 2 = u (s+1) 2!
    have hc := hu s 2
    rw [show (2 : Int) - 1 = 1 by omega, show (2 : Int) + 1 = 3 by omega, he0] at hc
    have h2true : u (s + 1) 2 = true := by
      cases hx : u s 2 <;> cases hz : u s 3 <;> rw [hx, hz] at hc <;>
      simp [rule] at hc <;> rw [hc, hx] at hmid <;> simp at hmid <;> exact hc
    have hd2 := hu (s + 1) 2
    rw [show s + 1 + 1 = s + 2 by omega, show (2 : Int) - 1 = 1 by omega,
        show (2 : Int) + 1 = 3 by omega, ha, h2true] at hd2
    cases hx : u s 2 <;> cases hw : u (s + 1) 3 <;> rw [hx, hw] at hd2 <;> simpa [rule] using hd2
  have hmain : ∀ m t, 1 ≤ m →
      (∀ k ≤ m, u (t + 2 * k) 0 = false) →
      (∀ k < m, u (t + 2 * k + 1) 0 = true) →
      (∀ k < m, u (t + 2 * k) 1 = false) →
      u (t + 2 * m) 1 = true →
      u t 2 = decide (m % 2 = 0) := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro s _ hcw' hcb' hnk' hk'
      cases m with
      | zero =>
        have h := hstep_base s (by simpa using hcw' 0 (by omega))
          (by simpa using hcb' 0 (by omega)) (by simpa using hnk' 0 (by omega))
          (by simpa using hk')
        simpa using h
      | succ m =>
        have hflip := hstep_flip s (by simpa using hcw' 0 (by omega))
          (by simpa using hcb' 0 (by omega)) (by simpa using hnk' 0 (by omega))
          (by simpa using hnk' 1 (by omega))
        have hnext := ih (s + 2) (by omega)
          (fun k hk => by simpa [show s + 2 + 2 * k = s + 2 * (k + 1) by omega] using hcw' (k + 1) (by omega))
          (fun k hk => by simpa [show s + 2 + 2 * k + 1 = s + 2 * (k + 1) + 1 by omega] using hcb' (k + 1) (by omega))
          (fun k hk => by simpa [show s + 2 + 2 * k = s + 2 * (k + 1) by omega] using hnk' (k + 1) (by omega))
          (by simpa [show s + 2 + 2 * (m + 1) = s + 2 * (m + 2) by omega] using hk')
        rw [hnext] at hflip
        have hpar : decide ((m + 2) % 2 = 0) = !decide ((m + 1) % 2 = 0) := by
          by_cases hev : m % 2 = 0
          · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        rw [hpar]
        cases h : u s 2 <;> rw [h] at hflip <;> simp at hflip ⊢ <;> exact hflip
  have hu2 := hmain d t hd hcw hcb hnokick hkick
  refine ⟨hu2, ?_⟩
  rw [h1 t (by simpa using hcw 0 (by omega)) (by simpa using hnokick 0 (by omega)), hu2]

/-- **Return-Gap Parity Classification of Alternating Capture (`alt_return_gap_parity_iff_capture`):**
In the setting of `alt_capture_ne_one` (a surviving alternating western fork arriving at white tick
`n ≥ 2`), suppose `u` has its kick at `n` (`u n 1 = true`, shorter gap `g`) while `v` does not
kick at `n` and instead has its next kick `Δ ≥ 1` white samples later (`v (n + 2*Δ) 1 = true`,
longer gap `h = g + Δ`, with alternating center and no intermediate kicks for `v`). Then:
1. **Zero capture (`u (n - 1) 1 ≠ v (n - 1) 1`)** holds **if and only if** `Δ` is ODD
   (competing return gaps `g, h` have **opposite** parity);
2. **Positive capture (`a ≥ 2`: `u (n - 1) 1 = v (n - 1) 1 ∧ u (n - 2) 2 = v (n - 2) 2 ∧
   u (n - 2) 3 ≠ v (n - 2) 3`)** holds **if and only if** `Δ` is EVEN (`g, h` have the **same** parity). -/
theorem alt_return_gap_parity_iff_capture (u v : Nat → Int → Bool) (hu : IsR30 u) (hv : IsR30 v)
    (n Δ : Nat) (hn : 2 ≤ n) (hΔ : 1 ≤ Δ)
    (hc0u : u (n - 2) 0 = false) (hc1u : u (n - 1) 0 = true)
    (hc2u : u n 0 = false) (hc3u : u (n + 1) 0 = true)
    (hcwv : ∀ k ≤ Δ + 1, v (n - 2 + 2 * k) 0 = false)
    (hcbv : ∀ k < Δ + 1, v (n - 2 + 2 * k + 1) 0 = true)
    (hw0 : u (n - 2) (-1) = v (n - 2) (-1))
    (hw2 : u n (-1) ≠ v n (-1))
    (hu_kick : u n 1 = true)
    (hv_nokick : ∀ k, 1 ≤ k → k < Δ + 1 → v (n - 2 + 2 * k) 1 = false)
    (hv_kick : v (n - 2 + 2 * (Δ + 1)) 1 = true) :
    (u (n - 1) 1 ≠ v (n - 1) 1 ↔ Δ % 2 = 1) ∧
    ((u (n - 1) 1 = v (n - 1) 1 ∧ u (n - 2) 2 = v (n - 2) 2 ∧ u (n - 2) 3 ≠ v (n - 2) 3) ↔
      Δ % 2 = 0) := by
  have hc0v : v (n - 2) 0 = false := by simpa using hcwv 0 (by omega)
  have hc1v : v (n - 1) 0 = true := by
    simpa [show n - 2 + 1 = n - 1 by omega] using hcbv 0 (by omega)
  have hc2v : v n 0 = false := by
    simpa [show n - 2 + 2 = n by omega] using hcwv 1 (by omega)
  have hc3v : v (n + 1) 0 = true := by
    simpa [show n - 2 + 2 + 1 = n + 1 by omega] using hcbv 1 (by omega)
  have ⟨⟨hu0, hv0⟩, hcap2⟩ :=
    alt_capture_ne_one u v hu hv n hn hc0u hc0v hc1u hc1v hc2u hc2v hc3u hc3v hw0 hw2
  have hu_par := alt_next_kick_dist_parity u hu (n - 2) 1 (Nat.le_refl 1)
    (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hc0u
      · simpa [show n - 2 + 2 = n by omega] using hc2u)
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simpa [show n - 2 + 1 = n - 1 by omega] using hc1u)
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; simpa using hu0)
    (by simpa [show n - 2 + 2 = n by omega] using hu_kick)
  have hv_par := alt_next_kick_dist_parity v hv (n - 2) (Δ + 1) (by omega) hcwv hcbv
    (fun k hk => by
      cases k with
      | zero => simpa using hv0
      | succ k => exact hv_nokick (k + 1) (by omega) hk)
    hv_kick
  have hu1 : u (n - 1) 1 = false := by
    simpa [show n - 2 + 1 = n - 1 by omega] using hu_par.2
  have hv1 : v (n - 1) 1 = decide ((Δ + 1) % 2 = 0) := by
    simpa [show n - 2 + 1 = n - 1 by omega] using hv_par.2
  constructor
  · rw [hu1, hv1]
    by_cases hodd : Δ % 2 = 1
    · have h1 : decide ((Δ + 1) % 2 = 0) = true := decide_eq_true (by omega)
      simp [hodd, h1]
    · have h0 : decide ((Δ + 1) % 2 = 0) = false := decide_eq_false (by omega)
      simp [hodd, h0]
  · constructor
    · intro ⟨heq, _, _⟩
      rw [hu1, hv1] at heq
      by_cases hev : Δ % 2 = 0
      · exact hev
      · have h1 : decide ((Δ + 1) % 2 = 0) = true := decide_eq_true (by omega)
        rw [h1] at heq; cases heq
    · intro hev
      have heq : u (n - 1) 1 = v (n - 1) 1 := by
        rw [hu1, hv1]
        have h0 : decide ((Δ + 1) % 2 = 0) = false := decide_eq_false (by omega)
        rw [h0]
      exact ⟨heq, hcap2 heq⟩

end Ruliology.CellularAutomata.Rule30CoincidentForks
