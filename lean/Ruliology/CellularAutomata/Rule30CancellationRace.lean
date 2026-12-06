module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Defect Race, Bounded-Step Cancellation Termination (`Problem1`), and Inherited-Gap Return Formula

This module formalizes the all-lag west-defect race, its computable bounded-step
cancellation-return map equivalent to `Rule30Prize.Problem1`, the general opposite-parity
discrepancy dichotomy for `G(x) = (x >>> 1) ^^^ (x ||| (x <<< 1))`, and the exact
alternating period-2 inherited-gap return formula `u - s = v₂(L_s ^^^ L_{s+2} ^^^ 3)`.

Contributed by bair82 with ChatGPT and Gemini:

1. **All-Lag Deterministic West-Defect Race & Official `Problem1` Termination Equivalence:**
   - `singleton_west_disagreement_exists`: for every `t` and every lag `p > 0`, the singleton rows
     `cell t` and `cell (t + p)` disagree strictly west of `0` at some minimal distance `1 ≤ d ≤ t + p`.
   - `west_defect_march`: while centers match, the nearest strict-west disagreement marches inward
     at exact speed `1` (`westDiff (t₁ + k) (t₂ + k) (d - k)`).
   - `west_arrival_cancellation_iff`: when the disagreement reaches site `-1` (`d = 1`) with matching
     centers, the next center tick matches **iff** the common center is white AND the immediate
     eastern neighbors disagree (`isCancel`).
   - `bounded_step_next_cancellation_or_mismatch`: for every `(t, p)` with `p > 0`, in at most
     `d ≤ t + p` steps either the center comparison mismatches or hits a cancellation at exact age
     `t + d - 1`.
   - `problem1_iff_cancellation_race_terminates`: official `Rule30Prize.Problem1` holds **iff** the
     computable bounded-step return map `nextCancelStep` terminates (`∃ n, iterCancel n t p = none`)
     for every start `t` and every lag `p > 0`.

2. **General Opposite-Parity Discrepancy Dichotomy for `G`:**
   - For `G(x) = (x >>> 1) ^^^ (x ||| (x <<< 1))` and any `A, B` of opposite parity agreeing under `G`
     on bits `0 .. d - 1`:
     - `G_discrepancy_zero_spacing`: before any consecutive-zero merge `(m - 1, m)`, bits `0` and `1`
       of `A ^^^ B` are both `1`, and every zero bit `k` is followed by two `1` bits `k + 1, k + 2`
       (successive zeros separated by `≥ 3`, forcing `≥ ⌈2h/3⌉` ones in the prefix).
     - `G_discrepancy_after_merge`: once two consecutive bits `(m - 1, m)` of `A ^^^ B` are zero
       (`1 ≤ m ≤ d`), ALL bits `m .. d` of `A ^^^ B` vanish, and if `(G A).testBit d ≠ (G B).testBit d`,
       then `A.testBit (d + 1) ≠ B.testBit (d + 1)` (next nonzero discrepancy is exactly `d + 1`).

3. **Alternating Period-2 Cancellation Anatomy & Exact Inherited-Gap Formula `u - s = v₂(L_s ^^^ L_{s+2} ^^^ 3)`:**
   - `singleton_leftInt_step`: `leftInt (t + 1) = G (leftInt t) ^^^ (if center t && center (t + 1) then 1 else 0)`.
   - `alt_rise_forces_immediate_fall`: in a surviving alternating lag-2 episode, an eastern rise
     (`cell s 1 = false, cell (s + 2) 1 = true`) forces an immediate cancellation (`isCancel (s + 2) 2`).
   - `alt_long_return_mod8_eq_6_5`: any surviving alternating cancellation with no cancellation at
     `s + 2` must be a fall with `leftInt s % 8 = 6` and `leftInt (s + 2) % 8 = 5`.
   - `alt_long_return_odd_gap_mismatches`: if `e = v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)` is odd,
     the alternating comparison MUST fail by tick `s + e + 1`.
   - `alt_long_return_inherited_gap_exact`: for any surviving alternating cancellation at `s` with no
     cancellation at `s + 2`, `e := v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)` satisfies `4 ≤ e`,
     `e % 2 = 0`, no cancellation occurs at `s + k` for `1 ≤ k < e`, and the **exact** next
     cancellation occurs at age `u = s + e` (`isCancel (s + e) 2`, i.e., `u - s = v₂(L_s ^^^ L_{s+2} ^^^ 3)`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CancellationRace

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-! ## Section 1: Exact West-Defect Race & Official `Problem1` Termination Equivalence -/

/-- Nearest strict-west disagreement between rows `t₁` and `t₂` is at distance `d ≥ 1` (site `-d`). -/
def westDiff (t₁ t₂ d : Nat) : Prop :=
  1 ≤ d ∧
  (∀ j, 1 ≤ j → j < d → cell t₁ (-(j : Int)) = cell t₂ (-(j : Int))) ∧
  cell t₁ (-(d : Int)) ≠ cell t₂ (-(d : Int))

/-- A lag-`p` cancellation at age `s`: common white center, opposite west-`-1`, opposite east-`+1`. -/
def isCancel (s p : Nat) : Prop :=
  center s = false ∧
  center (s + p) = false ∧
  cell s (-1) ≠ cell (s + p) (-1) ∧
  cell s 1 ≠ cell (s + p) 1

theorem singleton_left_zero (t : Nat) : ∀ p : Int, p < -(t : Int) → cell t p = false := by
  induction t with
  | zero =>
    intro p hp
    show (p == 0) = false
    exact beq_false_of_ne (by omega)
  | succ t ih =>
    intro p hp
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
    rfl

theorem singleton_left_edge (t : Nat) : cell t (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule (cell t (-((t + 1 : Nat) : Int) - 1)) (cell t (-((t + 1 : Nat) : Int)))
      (cell t (-((t + 1 : Nat) : Int) + 1)) = true
    rw [singleton_left_zero t _ (by omega), singleton_left_zero t _ (by omega)]
    have h1 : -((t + 1 : Nat) : Int) + 1 = -(t : Int) := by omega
    rw [h1, ih]
    rfl

private theorem exists_min_nat (P : Nat → Prop) [DecidablePred P] (n : Nat) (hn : P n) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ k < m, ¬ P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprev : ∃ k < n, P k
    · obtain ⟨k, hkn, hk⟩ := hprev
      obtain ⟨m, hmk, hm, hmin⟩ := ih k hkn hk
      exact ⟨m, Nat.le_trans hmk (Nat.le_of_lt hkn), hm, hmin⟩
    · refine ⟨n, Nat.le_refl n, hn, ?_⟩
      intro k hkn hpk
      exact hprev ⟨k, hkn, hpk⟩

/-- For every age `t` and every lag `p > 0`, `cell t` and `cell (t + p)` have a nearest
strict-west disagreement at some distance `1 ≤ d ≤ t + p`. -/
theorem singleton_west_disagreement_exists (t p : Nat) (hp : 0 < p) :
    ∃ d, 1 ≤ d ∧ d ≤ t + p ∧ westDiff t (t + p) d := by
  have hne_edge : cell t (-((t + p : Nat) : Int)) ≠ cell (t + p) (-((t + p : Nat) : Int)) := by
    rw [singleton_left_zero t _ (by omega), singleton_left_edge (t + p)]
    decide
  let Q : Nat → Prop := fun j => 1 ≤ j ∧ cell t (-(j : Int)) ≠ cell (t + p) (-(j : Int))
  obtain ⟨d, hd_le, ⟨hd1, hd_ne⟩, hd_min⟩ := exists_min_nat Q (t + p) ⟨by omega, hne_edge⟩
  refine ⟨d, hd1, hd_le, hd1, ?_, hd_ne⟩
  intro j hj1 hjd
  apply Classical.byContradiction
  intro hne
  exact hd_min j hjd ⟨hj1, hne⟩

/-- One-step inward march of the nearest strict-west disagreement when centers match. -/
theorem west_defect_step (t₁ t₂ d : Nat) (hd : 2 ≤ d)
    (hwd : westDiff t₁ t₂ d) (hc : center t₁ = center t₂) :
    westDiff (t₁ + 1) (t₂ + 1) (d - 1) := by
  rcases hwd with ⟨_, heq, hne⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro j hj1 hjd
    show rule (cell t₁ (-(j : Int) - 1)) (cell t₁ (-(j : Int))) (cell t₁ (-(j : Int) + 1)) =
         rule (cell t₂ (-(j : Int) - 1)) (cell t₂ (-(j : Int))) (cell t₂ (-(j : Int) + 1))
    have hL : cell t₁ (-(j : Int) - 1) = cell t₂ (-(j : Int) - 1) := by
      have h := heq (j + 1) (by omega) (by omega)
      have he1 : -((j + 1 : Nat) : Int) = -(j : Int) - 1 := by omega
      rwa [he1] at h
    have hC : cell t₁ (-(j : Int)) = cell t₂ (-(j : Int)) := heq j hj1 (by omega)
    have hR : cell t₁ (-(j : Int) + 1) = cell t₂ (-(j : Int) + 1) := by
      by_cases hj : j = 1
      · subst hj; simpa [center] using hc
      · have h := heq (j - 1) (by omega) (by omega)
        have he2 : -((j - 1 : Nat) : Int) = -(j : Int) + 1 := by omega
        rwa [he2] at h
    rw [hL, hC, hR]
  · show rule (cell t₁ (-((d - 1 : Nat) : Int) - 1)) (cell t₁ (-((d - 1 : Nat) : Int)))
           (cell t₁ (-((d - 1 : Nat) : Int) + 1)) ≠
         rule (cell t₂ (-((d - 1 : Nat) : Int) - 1)) (cell t₂ (-((d - 1 : Nat) : Int)))
           (cell t₂ (-((d - 1 : Nat) : Int) + 1))
    have hL : cell t₁ (-((d - 1 : Nat) : Int) - 1) ≠ cell t₂ (-((d - 1 : Nat) : Int) - 1) := by
      have he1 : -((d - 1 : Nat) : Int) - 1 = -(d : Int) := by omega
      rwa [he1]
    have hC : cell t₁ (-((d - 1 : Nat) : Int)) = cell t₂ (-((d - 1 : Nat) : Int)) :=
      heq (d - 1) (by omega) (by omega)
    have hR : cell t₁ (-((d - 1 : Nat) : Int) + 1) = cell t₂ (-((d - 1 : Nat) : Int) + 1) := by
      by_cases hd2 : d = 2
      · subst hd2; simpa [center] using hc
      · have h := heq (d - 2) (by omega) (by omega)
        have he2 : -((d - 2 : Nat) : Int) = -((d - 1 : Nat) : Int) + 1 := by omega
        rwa [he2] at h
    rw [hC, hR]
    intro hrule
    apply hL
    cases h1 : cell t₁ (-((d - 1 : Nat) : Int) - 1) <;>
    cases h2 : cell t₂ (-((d - 1 : Nat) : Int) - 1) <;>
    cases h3 : cell t₂ (-((d - 1 : Nat) : Int)) <;>
    cases h4 : cell t₂ (-((d - 1 : Nat) : Int) + 1) <;>
    simp [rule, h1, h2, h3, h4] at hrule ⊢

/-- Multi-step deterministic inward march of the nearest strict-west disagreement at exact speed `1`. -/
theorem west_defect_march (t₁ t₂ d k : Nat) (hk : k < d)
    (hwd : westDiff t₁ t₂ d) (hc : ∀ i < k, center (t₁ + i) = center (t₂ + i)) :
    westDiff (t₁ + k) (t₂ + k) (d - k) := by
  induction k generalizing t₁ t₂ d with
  | zero => simpa using hwd
  | succ k ih =>
    have h1 : westDiff (t₁ + 1) (t₂ + 1) (d - 1) :=
      west_defect_step t₁ t₂ d (by omega) hwd (hc 0 (by omega))
    have h2 := ih (t₁ + 1) (t₂ + 1) (d - 1) (by omega) h1 (fun i hi => by
      have := hc (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.sub_sub] using h2

/-- At west arrival (`d = 1`) with matching centers, the next center tick matches iff the common
center is white AND the immediate eastern neighbors disagree. -/
theorem west_arrival_cancellation_iff (t₁ t₂ : Nat)
    (hwd : westDiff t₁ t₂ 1) (hc : center t₁ = center t₂) :
    center (t₁ + 1) = center (t₂ + 1) ↔ (center t₁ = false ∧ cell t₁ 1 ≠ cell t₂ 1) := by
  have hne : cell t₁ (-1) ≠ cell t₂ (-1) := by simpa using hwd.2.2
  have hc' : cell t₁ 0 = cell t₂ 0 := hc
  change rule (cell t₁ (-1)) (cell t₁ 0) (cell t₁ 1) =
         rule (cell t₂ (-1)) (cell t₂ 0) (cell t₂ 1) ↔
         (cell t₁ 0 = false ∧ cell t₁ 1 ≠ cell t₂ 1)
  cases hl1 : cell t₁ (-1) <;> cases hl2 : cell t₂ (-1) <;>
  cases hc1 : cell t₁ 0 <;> cases hc2 : cell t₂ 0 <;>
  cases hr1 : cell t₁ 1 <;> cases hr2 : cell t₂ 1 <;>
  simp_all [rule]

/-- **Bounded-Step Next-Cancellation-or-Mismatch Law:**
If `westDiff t (t + p) d` and the center comparison survives through `k ≤ d`, then a cancellation
occurs at exact age `t + d - 1` (and no earlier west arrival occurs for `k < d - 1`). -/
theorem bounded_step_next_cancellation_or_mismatch (t p d : Nat)
    (hwd : westDiff t (t + p) d)
    (hmatch : ∀ k ≤ d, center (t + k) = center (t + p + k)) :
    isCancel (t + d - 1) p ∧ (∀ k < d - 1, cell (t + k) (-1) = cell (t + p + k) (-1)) := by
  have hd1 : 1 ≤ d := hwd.1
  have hm := west_defect_march t (t + p) d (d - 1) (by omega) hwd (fun i hi => hmatch i (by omega))
  have hm1 : westDiff (t + (d - 1)) (t + p + (d - 1)) 1 := by
    have hsub : d - (d - 1) = 1 := by omega
    rwa [hsub] at hm
  have hc_arr : center (t + (d - 1)) = center (t + p + (d - 1)) := hmatch (d - 1) (by omega)
  have hc_next : center (t + (d - 1) + 1) = center (t + p + (d - 1) + 1) := by
    have := hmatch d (Nat.le_refl d)
    have he1 : t + (d - 1) + 1 = t + d := by omega
    have he2 : t + p + (d - 1) + 1 = t + p + d := by omega
    rwa [he1, he2]
  have ⟨hw, hr⟩ := (west_arrival_cancellation_iff _ _ hm1 hc_arr).mp hc_next
  have htsub : t + d - 1 = t + (d - 1) := by omega
  have htsubp : t + d - 1 + p = t + p + (d - 1) := by omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [htsub]
  · rw [htsubp, ← hc_arr]; exact hw
  · rw [htsubp, htsub]; exact hm1.2.2
  · rw [htsubp, htsub]; exact hr
  · intro k hk
    have hmk := west_defect_march t (t + p) d k (by omega) hwd (fun i hi => hmatch i (by omega))
    exact hmk.2.1 1 (Nat.le_refl 1) (by omega)

/-- Computable nearest strict-west disagreement distance `d ∈ [1, t + p]` for `p > 0`. -/
def westDiffDist (t p : Nat) : Nat :=
  let rec go (j fuel : Nat) : Nat :=
    match fuel with
    | 0 => j
    | fuel + 1 =>
      if cell t (-(j : Int)) != cell (t + p) (-(j : Int)) then j else go (j + 1) fuel
  go 1 (t + p)

private theorem westDiffDist_go_spec (t p j fuel : Nat) (hj : 1 ≤ j)
    (hprev : ∀ i, 1 ≤ i → i < j → cell t (-(i : Int)) = cell (t + p) (-(i : Int)))
    (hex : ∃ k, j ≤ k ∧ k ≤ j + fuel ∧ cell t (-(k : Int)) ≠ cell (t + p) (-(k : Int))) :
    let d := westDiffDist.go t p j fuel
    d ≤ j + fuel ∧ westDiff t (t + p) d := by
  induction fuel generalizing j with
  | zero =>
    obtain ⟨k, hjk, hkj, hne⟩ := hex
    have hkeq : k = j := by omega
    subst hkeq
    exact ⟨Nat.le_refl _, hj, hprev, hne⟩
  | succ fuel ih =>
    unfold westDiffDist.go
    by_cases hne : cell t (-(j : Int)) ≠ cell (t + p) (-(j : Int))
    · have hb : (cell t (-(j : Int)) != cell (t + p) (-(j : Int))) = true := by
        cases h1 : cell t (-(j : Int)) <;> cases h2 : cell (t + p) (-(j : Int)) <;> simp_all
      simp only [hb, ↓reduceIte]
      exact ⟨by omega, hj, hprev, hne⟩
    · have heq : cell t (-(j : Int)) = cell (t + p) (-(j : Int)) := Classical.byContradiction hne
      have hb : (cell t (-(j : Int)) != cell (t + p) (-(j : Int))) = false := by
        cases h1 : cell t (-(j : Int)) <;> cases h2 : cell (t + p) (-(j : Int)) <;> simp_all
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hprev' : ∀ i, 1 ≤ i → i < j + 1 → cell t (-(i : Int)) = cell (t + p) (-(i : Int)) := by
        intro i hi1 hij
        by_cases hij' : i = j
        · subst hij'; exact heq
        · exact hprev i hi1 (by omega)
      have hex' : ∃ k, j + 1 ≤ k ∧ k ≤ (j + 1) + fuel ∧ cell t (-(k : Int)) ≠ cell (t + p) (-(k : Int)) := by
        obtain ⟨k, hjk, hkj, hkne⟩ := hex
        have hkj' : j + 1 ≤ k := by
          by_cases h : k = j
          · subst h; exact absurd heq hkne
          · omega
        exact ⟨k, hkj', by omega, hkne⟩
      have hres := ih (j + 1) (by omega) hprev' hex'
      exact ⟨by omega, hres.2⟩

theorem westDiffDist_spec (t p : Nat) (hp : 0 < p) :
    1 ≤ westDiffDist t p ∧ westDiffDist t p ≤ t + p ∧ westDiff t (t + p) (westDiffDist t p) := by
  unfold westDiffDist
  obtain ⟨d, hd1, hd_le, hwd⟩ := singleton_west_disagreement_exists t p hp
  have hgo := westDiffDist_go_spec t p 1 (t + p) (Nat.le_refl 1) (fun i hi1 hi => by omega)
    ⟨d, hd1, by omega, hwd.2.2⟩
  refine ⟨hgo.2.1, ?_, hgo.2⟩
  by_cases hlt : westDiffDist.go t p 1 (t + p) ≤ d
  · omega
  · exact absurd (hgo.2.2.1 d hd1 (by omega)) hwd.2.2

/-- Exact computable bounded-step return map: checks center agreement for `k = 0 .. d` where
`d = westDiffDist t p`; returns `some (t + d)` (the exact post-cancellation age) if all match,
or `none` if a mismatch is witnessed within `d ≤ t + p` ticks. -/
def nextCancelStep (t p : Nat) : Option Nat :=
  let d := westDiffDist t p
  if (List.range (d + 1)).all (fun k => center (t + k) == center (t + p + k)) then
    some (t + d)
  else
    none

/-- `n`-fold iteration of the bounded-step cancellation return map. -/
def iterCancel : Nat → Nat → Nat → Option Nat
  | 0, t, _ => some t
  | n + 1, t, p =>
    match iterCancel n t p with
    | none => none
    | some u => nextCancelStep u p

theorem nextCancelStep_some_iff (t p u : Nat) :
    nextCancelStep t p = some u ↔
      (u = t + westDiffDist t p ∧ ∀ k ≤ westDiffDist t p, center (t + k) = center (t + p + k)) := by
  unfold nextCancelStep
  dsimp only
  let d := westDiffDist t p
  change (if ((List.range (d + 1)).all (fun k => center (t + k) == center (t + p + k))) = true
          then some (t + d) else none) = some u ↔
         (u = t + d ∧ ∀ k ≤ d, center (t + k) = center (t + p + k))
  by_cases hall : (List.range (d + 1)).all (fun k => center (t + k) == center (t + p + k)) = true
  · simp only [hall, ↓reduceIte, Option.some.injEq]
    constructor
    · intro hu
      refine ⟨hu.symm, ?_⟩
      intro k hk
      have hmem : k ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
      have hb := List.all_eq_true.mp hall k hmem
      exact beq_iff_eq.mp hb
    · intro ⟨hu, _⟩; exact hu.symm
  · have hfalse : (List.range (d + 1)).all (fun k => center (t + k) == center (t + p + k)) = false := by
      cases h : (List.range (d + 1)).all (fun k => center (t + k) == center (t + p + k))
      · rfl
      · exact absurd h hall
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro ⟨_, hmatch⟩
      exfalso
      apply hall
      apply List.all_eq_true.mpr
      intro k hk
      exact beq_iff_eq.mpr (hmatch k (by have := List.mem_range.mp hk; omega))

theorem nextCancelStep_some_spec (t p u : Nat) (hp : 0 < p) (h : nextCancelStep t p = some u) :
    t < u ∧ u ≤ 2 * t + p ∧
    (∀ k, t ≤ k → k ≤ u → center k = center (k + p)) ∧
    isCancel (u - 1) p := by
  obtain ⟨hu, hmatch⟩ := (nextCancelStep_some_iff t p u).mp h
  have ⟨hd1, hd_le, hwd⟩ := westDiffDist_spec t p hp
  have ⟨hcan, _⟩ := bounded_step_next_cancellation_or_mismatch t p (westDiffDist t p) hwd hmatch
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro k htk hku
    have hm := hmatch (k - t) (by omega)
    have he1 : t + (k - t) = k := by omega
    have he2 : t + p + (k - t) = k + p := by omega
    rwa [he1, he2] at hm
  · rwa [hu]

private theorem iterCancel_never_none_grows (t p : Nat) (hp : 0 < p)
    (hnever : ∀ n, iterCancel n t p ≠ none) :
    ∀ n, ∃ u, iterCancel n t p = some u ∧ t + n ≤ u ∧
      (∀ k, t ≤ k → k ≤ u → center k = center (k + p)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨t, rfl, Nat.le_refl t, ?_⟩
    intro k h1 h2
    have hkt : k = t := by omega
    rw [hkt]
    cases h1s : nextCancelStep t p with
    | none => exact absurd h1s (hnever 1)
    | some u1 =>
      have hs := nextCancelStep_some_spec t p u1 hp h1s
      exact hs.2.2.1 t (Nat.le_refl t) (by omega)
  | succ n ih =>
    obtain ⟨u, hiu, hge, hcov⟩ := ih
    have hstep : iterCancel (n + 1) t p = nextCancelStep u p := by simp [iterCancel, hiu]
    cases hnext : nextCancelStep u p with
    | none => exact absurd (hstep.trans hnext) (hnever (n + 1))
    | some v =>
      have hs := nextCancelStep_some_spec u p v hp hnext
      refine ⟨v, hstep.trans hnext, by omega, ?_⟩
      intro k htk hkv
      by_cases hku : k ≤ u
      · exact hcov k htk hku
      · exact hs.2.2.1 k (by omega) hkv

/-- **Official `Rule30Prize.Problem1` Termination Equivalence:**
`Rule30Prize.Problem1` holds if and only if the computable bounded-step cancellation return map
`nextCancelStep` terminates (`∃ n, iterCancel n t p = none`) for every start `t` and every lag `p > 0`. -/
theorem problem1_iff_cancellation_race_terminates :
    Problem1 ↔ ∀ t p, 0 < p → ∃ n, iterCancel n t p = none := by
  constructor
  · intro hp1 t p hp
    apply Classical.byContradiction
    intro hno
    have hnever : ∀ n, iterCancel n t p ≠ none := fun n hn => hno ⟨n, hn⟩
    apply hp1
    refine ⟨t, p, hp, ?_⟩
    intro k hk
    obtain ⟨u, _, hge, hcov⟩ := iterCancel_never_none_grows t p hp hnever (k - t)
    exact (hcov k hk (by omega)).symm
  · intro hterm hev
    obtain ⟨t, p, hp, hper⟩ := hev
    obtain ⟨n, hn⟩ := hterm t p hp
    have hall : ∀ m, ∃ u, iterCancel m t p = some u ∧ t ≤ u := by
      intro m
      induction m with
      | zero => exact ⟨t, rfl, Nat.le_refl t⟩
      | succ m ih =>
        obtain ⟨u, hiu, htu⟩ := ih
        have hstep : nextCancelStep u p = some (u + westDiffDist u p) := by
          apply (nextCancelStep_some_iff u p (u + westDiffDist u p)).mpr
          refine ⟨rfl, ?_⟩
          intro k _
          have hk := hper (u + k) (by omega)
          have he : u + k + p = u + p + k := by omega
          rw [he] at hk
          exact hk.symm
        refine ⟨u + westDiffDist u p, ?_, by omega⟩
        simp [iterCancel, hiu, hstep]
    obtain ⟨u, hu, _⟩ := hall n
    rw [hn] at hu
    cases hu

/-! ## Section 2: General Opposite-Parity Discrepancy Dichotomy for `G` -/

/-- The autonomous left-half integer map `G(x) = (x >>> 1) ^^^ (x ||| (x <<< 1))`. -/
def G (x : Nat) : Nat := (x >>> 1) ^^^ (x ||| (x <<< 1))

theorem testBit_G (x i : Nat) :
    (G x).testBit i = xor (x.testBit (i + 1)) (x.testBit i || (decide (0 < i) && x.testBit (i - 1))) := by
  unfold G
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  rw [show 1 + i = i + 1 by omega]
  by_cases hi : i = 0
  · subst hi; simp
  · have h1 : decide (1 ≤ i) = true := decide_eq_true (by omega)
    have h2 : decide (0 < i) = true := decide_eq_true (by omega)
    simp [h1, h2]

theorem testBit_G_zero (x : Nat) : (G x).testBit 0 = xor (x.testBit 1) (x.testBit 0) := by
  simpa using testBit_G x 0

theorem testBit_G_succ (x i : Nat) :
    (G x).testBit (i + 1) = xor (x.testBit (i + 2)) (x.testBit (i + 1) || x.testBit i) := by
  have h := testBit_G x (i + 1)
  simpa using h

/-- **Post-Merge Collapse & Exact Next-Discrepancy Law (opposite-parity `G`-profile):**
If `G A` and `G B` agree on bits `0 .. d - 1` and `A, B` agree at two consecutive bits `m - 1, m`
(`1 ≤ m ≤ d`), then `A` and `B` agree at EVERY bit `j` with `m - 1 ≤ j ≤ d`. Moreover, if
`(G A).testBit d ≠ (G B).testBit d`, then `A.testBit (d + 1) ≠ B.testBit (d + 1)`. -/
theorem G_discrepancy_after_merge (A B d m : Nat) (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (hg : ∀ i < d, (G A).testBit i = (G B).testBit i)
    (hm_prev : A.testBit (m - 1) = B.testBit (m - 1))
    (hm_curr : A.testBit m = B.testBit m) :
    (∀ j, m - 1 ≤ j → j ≤ d → A.testBit j = B.testBit j) ∧
    ((G A).testBit d ≠ (G B).testBit d → A.testBit (d + 1) ≠ B.testBit (d + 1)) := by
  have hall : ∀ k, m + k ≤ d → A.testBit (m - 1 + k) = B.testBit (m - 1 + k) ∧
      A.testBit (m + k) = B.testBit (m + k) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hm_prev, hm_curr⟩
    | succ k ih =>
      intro hle
      have ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by rwa [show m - 1 + (k + 1) = m + k by omega], ?_⟩
      have hgi := hg (m + k) (by omega)
      have hsub : m + k = (m - 1 + k) + 1 := by omega
      rw [hsub, testBit_G_succ, testBit_G_succ] at hgi
      rw [show m - 1 + k + 1 = m + k by omega, show m - 1 + k + 2 = m + (k + 1) by omega] at hgi
      rw [h1, h2] at hgi
      cases ha : A.testBit (m + (k + 1)) <;> cases hb : B.testBit (m + (k + 1)) <;>
      cases hbm : B.testBit (m + k) <;> cases hbp : B.testBit (m - 1 + k) <;>
      simp only [ha, hb, hbm, hbp, Bool.or_false, Bool.or_true, Bool.xor_false, Bool.xor_true] at hgi ⊢
      all_goals (first | rfl | cases hgi)
  have hrange : ∀ j, m - 1 ≤ j → j ≤ d → A.testBit j = B.testBit j := by
    intro j hjlo hjhi
    by_cases hjm : j = m - 1
    · subst hjm; exact hm_prev
    · have h := (hall (j - m) (by omega)).2
      rwa [show m + (j - m) = j by omega] at h
  refine ⟨hrange, ?_⟩
  intro hne heq
  have h1 : A.testBit (d - 1) = B.testBit (d - 1) := hrange (d - 1) (by omega) (by omega)
  have h2 : A.testBit d = B.testBit d := hrange d (by omega) (Nat.le_refl d)
  apply hne
  have hsub : d = (d - 1) + 1 := by omega
  rw [hsub, testBit_G_succ, testBit_G_succ]
  rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega]
  rw [h1, h2, heq]

/-- **Pre-Merge Zero-Spacing Law (opposite-parity `G`-profile):**
For opposite-parity `A, B` with `G A` and `G B` agreeing on bits `0 .. d - 1`:
1. Bit `0` of `A ^^^ B` is `true`, and if `1 ≤ d` then bit `1` of `A ^^^ B` is also `true`
   (so no zero discrepancy can occur at indices `0` or `1`).
2. Before any consecutive-zero merge (`(A.testBit j = B.testBit j ∧ A.testBit (j+1) = B.testBit (j+1))`),
   whenever `A.testBit k = B.testBit k` (`1 ≤ k < d`), the next bit satisfies `A.testBit (k+1) ≠ B.testBit (k+1)`,
   and if `k + 1 < d` and no merge occurs at `k + 1`, then `A.testBit (k+2) ≠ B.testBit (k+2)` as well
   (hence consecutive zeros before merge are separated by at least `3` positions). -/
theorem G_discrepancy_zero_spacing (A B d : Nat)
    (hopp : A.testBit 0 ≠ B.testBit 0)
    (hg : ∀ i < d, (G A).testBit i = (G B).testBit i) :
    ((A ^^^ B).testBit 0 = true) ∧
    (1 ≤ d → (A ^^^ B).testBit 1 = true) ∧
    (∀ k, 1 ≤ k → k < d →
      (∀ j < k, ¬ (A.testBit j = B.testBit j ∧ A.testBit (j + 1) = B.testBit (j + 1))) →
      A.testBit k = B.testBit k →
      (A.testBit (k - 1) ≠ B.testBit (k - 1)) →
      -- Either a merge occurs at (k, k+1), or BOTH k+1 and (if k+1<d) k+2 are discrepancies!
      (A.testBit (k + 1) ≠ B.testBit (k + 1) →
        (k + 1 < d → A.testBit (k + 2) ≠ B.testBit (k + 2))) ∧
      -- In fact, A.testBit k = B.testBit k with A.testBit (k-1) ≠ B.testBit (k-1) forces:
      -- if A.testBit k = false (pair 02), then A.testBit (k+1) ≠ B.testBit (k+1) ALWAYS!
      -- if A.testBit k = true (pair 13), then A.testBit (k+1) = B.testBit (k+1) (immediate merge!).
      (A.testBit k = false → A.testBit (k + 1) ≠ B.testBit (k + 1)) ∧
      (A.testBit k = true → A.testBit (k + 1) = B.testBit (k + 1))) := by
  have hbit0 : (A ^^^ B).testBit 0 = true := by
    rw [Nat.testBit_xor]
    cases h1 : A.testBit 0 <;> cases h2 : B.testBit 0 <;> simp_all
  have hbit1 : 1 ≤ d → (A ^^^ B).testBit 1 = true := by
    intro hd1
    have hg0 := hg 0 (by omega)
    rw [testBit_G_zero, testBit_G_zero] at hg0
    rw [Nat.testBit_xor]
    cases ha0 : A.testBit 0 <;> cases hb0 : B.testBit 0 <;>
    cases ha1 : A.testBit 1 <;> cases hb1 : B.testBit 1 <;> simp_all
  refine ⟨hbit0, hbit1, ?_⟩
  intro k hk1 hkd _ heq hprev_ne
  have hgk := hg k hkd
  have hsub : k = (k - 1) + 1 := by omega
  rw [hsub, testBit_G_succ, testBit_G_succ] at hgk
  rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hgk
  have hpair_false : A.testBit k = false → A.testBit (k + 1) ≠ B.testBit (k + 1) := by
    intro hkf
    have hbf : B.testBit k = false := by rw [← heq, hkf]
    cases ha0 : A.testBit (k - 1) <;> cases hb0 : B.testBit (k - 1) <;>
    cases ha1 : A.testBit (k + 1) <;> cases hb1 : B.testBit (k + 1) <;>
    simp only [ha0, hb0, ha1, hb1, hkf, hbf, Bool.or_false, Bool.or_true, Bool.xor_false, Bool.xor_true] at hgk hprev_ne ⊢
    all_goals (first | contradiction | decide | cases hgk)
  have hpair_true : A.testBit k = true → A.testBit (k + 1) = B.testBit (k + 1) := by
    intro hkt
    have hbt : B.testBit k = true := by rw [← heq, hkt]
    cases ha0 : A.testBit (k - 1) <;> cases hb0 : B.testBit (k - 1) <;>
    cases ha1 : A.testBit (k + 1) <;> cases hb1 : B.testBit (k + 1) <;>
    simp only [ha0, hb0, ha1, hb1, hkt, hbt, Bool.or_false, Bool.or_true, Bool.xor_true] at hgk hprev_ne ⊢
    all_goals (first | rfl | contradiction | cases hgk)
  refine ⟨?_, hpair_false, hpair_true⟩
  intro hne1 hk1d
  have hkf : A.testBit k = false := by
    cases h : A.testBit k
    · rfl
    · exact absurd (hpair_true h) hne1
  have hbf : B.testBit k = false := by rw [← heq, hkf]
  have hgk1 := hg (k + 1) hk1d
  rw [testBit_G_succ, testBit_G_succ] at hgk1
  cases ha1 : A.testBit (k + 1) <;> cases hb1 : B.testBit (k + 1) <;>
  cases ha2 : A.testBit (k + 2) <;> cases hb2 : B.testBit (k + 2) <;>
  simp only [ha1, hb1, ha2, hb2, hkf, hbf, Bool.or_false, Bool.xor_false, Bool.xor_true] at hgk1 hne1 ⊢
  all_goals (first | contradiction | decide | cases hgk1)

/-! ## Section 3: Alternating Period-2 Cancellation Anatomy & Inherited-Gap Formula `v₂(L_s ^^^ L_{s+2} ^^^ 3)` -/

/-- Exact strict-west left-half integer `L_t = ∑_{j=0}^{t-1} 2^j cell t (-(j+1))`. -/
def leftInt (t : Nat) : Nat :=
  (List.range t).foldl (fun acc j => if cell t (-((j + 1 : Nat) : Int)) then acc ||| (1 <<< j) else acc) 0

private theorem testBit_one_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false :=
  Nat.testBit_lt_two_pow (by
    have : 2 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
    omega)

private theorem testBit_foldl_range (f : Nat → Bool) (n init idx : Nat) :
    ((List.range n).foldl (fun acc j => if f j then acc ||| (1 <<< j) else acc) init).testBit idx =
    (init.testBit idx || (decide (idx < n) && f idx)) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hfn : f n = true
    · simp only [hfn, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [ih init]
      by_cases hidx : idx = n
      · subst hidx; simp [hfn]
      · by_cases hlt : idx < n
        · have h1 : decide (idx < n) = true := decide_eq_true hlt
          have h2 : decide (idx < n + 1) = true := decide_eq_true (by omega)
          have h3 : decide (n ≤ idx) = false := decide_eq_false (by omega)
          simp [h1, h2, h3]
        · have h1 : decide (idx < n) = false := decide_eq_false hlt
          have h2 : decide (idx < n + 1) = false := decide_eq_false (by omega)
          have h3 : idx - n ≠ 0 := by omega
          have h4 : (1 : Nat).testBit (idx - n) = false := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h3
            rw [hm]; exact testBit_one_succ m
          simp [h1, h2, h4]
    · have hfn' : f n = false := by cases h : f n <;> simp_all
      simp only [hfn', Bool.false_eq_true, ↓reduceIte]
      rw [ih init]
      by_cases hidx : idx = n
      · subst hidx; simp [hfn']
      · by_cases hlt : idx < n
        · simp [decide_eq_true hlt, decide_eq_true (show idx < n + 1 by omega)]
        · simp [decide_eq_false hlt, decide_eq_false (show ¬ idx < n + 1 by omega)]

theorem testBit_leftInt (t idx : Nat) :
    (leftInt t).testBit idx = cell t (-((idx + 1 : Nat) : Int)) := by
  unfold leftInt
  rw [testBit_foldl_range]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hlt : idx < t
  · simp [hlt]
  · rw [decide_eq_false hlt, Bool.false_and]
    exact (singleton_left_zero t _ (by omega)).symm

/-- Exact driven-left update `L_{t+1} = G(L_t) ^^^ (c_t && c_{t+1})` for the official singleton. -/
theorem singleton_leftInt_step (t : Nat) :
    leftInt (t + 1) = G (leftInt t) ^^^ (if center t && center (t + 1) then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_leftInt, Nat.testBit_xor, testBit_G, testBit_leftInt, testBit_leftInt]
  cases i with
  | zero =>
    have h0 : cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (cell t 0) := rfl
    have hc1 : center (t + 1) = rule (cell t (-1)) (cell t 0) (cell t 1) := rfl
    have hbit : (if center t && center (t + 1) then 1 else 0).testBit 0 = (center t && center (t + 1)) := by
      cases center t && center (t + 1) <;> rfl
    rw [hbit]
    change cell (t + 1) (-1) = xor (xor (cell t (-2)) (cell t (-1) || false)) (cell t 0 && center (t + 1))
    rw [h0, hc1]
    cases cell t (-2) <;> cases cell t (-1) <;> cases cell t 0 <;> cases cell t 1 <;> rfl
  | succ i =>
    have hbit : (if center t && center (t + 1) then 1 else 0).testBit (i + 1) = false := by
      cases center t && center (t + 1)
      · exact Nat.zero_testBit (i + 1)
      · exact testBit_one_succ i
    rw [hbit, Bool.xor_false, testBit_leftInt]
    have h1 : decide (0 < i + 1) = true := decide_eq_true (by omega)
    simp only [h1, Bool.true_and, Nat.add_sub_cancel]
    show rule (cell t (-((i + 1 + 1 : Nat) : Int) - 1)) (cell t (-((i + 1 + 1 : Nat) : Int)))
           (cell t (-((i + 1 + 1 : Nat) : Int) + 1)) =
         xor (cell t (-((i + 1 + 1 + 1 : Nat) : Int)))
           (cell t (-((i + 1 + 1 : Nat) : Int)) || cell t (-((i + 1 : Nat) : Int)))
    have he1 : -((i + 1 + 1 : Nat) : Int) - 1 = -((i + 1 + 1 + 1 : Nat) : Int) := by omega
    have he2 : -((i + 1 + 1 : Nat) : Int) + 1 = -((i + 1 : Nat) : Int) := by omega
    rw [he1, he2]; rfl

/-- When the center has no `11` at `t`, the singleton left-half update is pure autonomous `G`. -/
theorem singleton_leftInt_step_no11 (t : Nat) (hno : (center t && center (t + 1)) = false) :
    leftInt (t + 1) = G (leftInt t) := by
  rw [singleton_leftInt_step t, hno]; simp

/-- Alternating-center predicate from start age `s` through `s + len` (`c_{s+k} = (k % 2 == 1)`). -/
def AltCenter (s len : Nat) : Prop :=
  ∀ k ≤ len, center (s + k) = decide (k % 2 = 1)

/-- In an alternating episode, `L_{s+1} = G (L_s)` and `L_{s+3} = G (L_{s+2})`. -/
theorem alt_leftInt_step (s len k : Nat) (hk : k + 1 ≤ len) (halt : AltCenter s len) :
    leftInt (s + k + 1) = G (leftInt (s + k)) := by
  apply singleton_leftInt_step_no11
  have h1 := halt k (by omega)
  have h2 := halt (k + 1) (by omega)
  rw [show s + k + 1 = s + (k + 1) by omega, h1, h2]
  by_cases hp : k % 2 = 0
  · have h1' : decide (k % 2 = 1) = false := decide_eq_false (by omega)
    simp [h1']
  · have h2' : decide ((k + 1) % 2 = 1) = false := decide_eq_false (by omega)
    simp [h2']

/-- **Rise-Forces-Immediate-Fall Lemma:**
In an alternating lag-2 episode from cancellation age `s` (`AltCenter s 5`), if the cancellation
at `s` is an eastern RISE (`cell s 1 = false ∧ cell (s + 2) 1 = true`), then an immediate eastern
FALL cancellation occurs at `s + 2` (`isCancel (s + 2) 2`). -/
theorem alt_rise_forces_immediate_fall (s : Nat) (halt : AltCenter s 5)
    (hrise : cell s 1 = false ∧ cell (s + 2) 1 = true) :
    isCancel (s + 2) 2 := by
  have hc2 : center (s + 2) = false := by simpa using halt 2 (by omega)
  have hc3 : center (s + 3) = true := by simpa using halt 3 (by omega)
  have hc4 : center (s + 4) = false := by simpa using halt 4 (by omega)
  have hc5 : center (s + 5) = true := by simpa using halt 5 (by omega)
  -- cell (s+3) 1 = rule (cell (s+2) 0) (cell (s+2) 1) (cell (s+2) 2) = rule false true _ = true
  have hr3 : cell (s + 3) 1 = true := by
    show rule (cell (s + 2) 0) (cell (s + 2) 1) (cell (s + 2) 2) = true
    rw [show cell (s + 2) 0 = false from hc2, hrise.2]
    cases cell (s + 2) 2 <;> rfl
  -- cell (s+4) 1 = rule (cell (s+3) 0) (cell (s+3) 1) (cell (s+3) 2) = rule true true _ = false
  have hr4 : cell (s + 4) 1 = false := by
    show rule (cell (s + 3) 0) (cell (s + 3) 1) (cell (s + 3) 2) = false
    rw [show cell (s + 3) 0 = true from hc3, hr3]
    cases cell (s + 3) 2 <;> rfl
  -- Deduce west bits at s+2 and s+4 from center (s+3) = true and center (s+5) = true
  have hl2 : cell (s + 2) (-1) = false := by
    have h : rule (cell (s + 2) (-1)) (cell (s + 2) 0) (cell (s + 2) 1) = true := hc3
    rw [show cell (s + 2) 0 = false from hc2, hrise.2] at h
    cases hl : cell (s + 2) (-1) <;> simp [rule, hl] at h ⊢
  have hl4 : cell (s + 4) (-1) = true := by
    have h : rule (cell (s + 4) (-1)) (cell (s + 4) 0) (cell (s + 4) 1) = true := hc5
    rw [show cell (s + 4) 0 = false from hc4, hr4] at h
    cases hl : cell (s + 4) (-1) <;> simp [rule, hl] at h ⊢
  refine ⟨hc2, hc4, ?_, ?_⟩
  · rw [hl2, hl4]; decide
  · rw [hrise.2, hr4]; decide

private theorem testBit_mod8 (x i : Nat) (hi : i < 3) : (x % 8).testBit i = x.testBit i := by
  have h := Nat.testBit_mod_two_pow x 3 i
  simpa [hi] using h

private theorem mod8_of_G_trace_011 (x : Nat)
    (h0 : x.testBit 0 = false)
    (h1 : (G x).testBit 0 = true)
    (h2 : (G (G x)).testBit 0 = true) :
    x % 8 = 6 := by
  have hmod : ∀ r < 8,
      r.testBit 0 = false →
      (G r).testBit 0 = true →
      (G (G r)).testBit 0 = true →
      r = 6 := by decide
  have hb0 : (x % 8).testBit 0 = false := by rw [testBit_mod8 x 0 (by omega)]; exact h0
  have hb1 : (G (x % 8)).testBit 0 = true := by
    rw [testBit_G_zero, testBit_mod8 x 1 (by omega), testBit_mod8 x 0 (by omega)]
    rw [testBit_G_zero] at h1; exact h1
  have hb2 : (G (G (x % 8))).testBit 0 = true := by
    rw [testBit_G_zero, testBit_G_succ, testBit_G_zero] at h2 ⊢
    rw [testBit_mod8 x 2 (by omega), testBit_mod8 x 1 (by omega), testBit_mod8 x 0 (by omega)]
    exact h2
  exact hmod (x % 8) (Nat.mod_lt x (by omega)) hb0 hb1 hb2

private theorem mod8_of_G_trace_111 (x : Nat)
    (h0 : x.testBit 0 = true)
    (h1 : (G x).testBit 0 = true)
    (h2 : (G (G x)).testBit 0 = true) :
    x % 8 = 5 := by
  have hmod : ∀ r < 8,
      r.testBit 0 = true →
      (G r).testBit 0 = true →
      (G (G r)).testBit 0 = true →
      r = 5 := by decide
  have hb0 : (x % 8).testBit 0 = true := by rw [testBit_mod8 x 0 (by omega)]; exact h0
  have hb1 : (G (x % 8)).testBit 0 = true := by
    rw [testBit_G_zero, testBit_mod8 x 1 (by omega), testBit_mod8 x 0 (by omega)]
    rw [testBit_G_zero] at h1; exact h1
  have hb2 : (G (G (x % 8))).testBit 0 = true := by
    rw [testBit_G_zero, testBit_G_succ, testBit_G_zero] at h2 ⊢
    rw [testBit_mod8 x 2 (by omega), testBit_mod8 x 1 (by omega), testBit_mod8 x 0 (by omega)]
    exact h2
  exact hmod (x % 8) (Nat.mod_lt x (by omega)) hb0 hb1 hb2

/-- **Exact `(6, 5) mod 8` Residue Theorem for Long Alternating Returns:**
At any lag-2 cancellation `s` in a surviving alternating episode (`AltCenter s 5`) where NO
cancellation occurs at `s + 2`, the event at `s` is an eastern FALL (`cell s 1 = true, cell (s+2) 1 = false`),
`cell (s + 4) 1 = false`, AND the strict-west integers satisfy `leftInt s % 8 = 6` and `leftInt (s + 2) % 8 = 5`. -/
theorem alt_long_return_mod8_eq_6_5 (s : Nat) (halt : AltCenter s 5)
    (hcan : isCancel s 2) (hno2 : ¬ isCancel (s + 2) 2) :
    cell s 1 = true ∧ cell (s + 2) 1 = false ∧ cell (s + 4) 1 = false ∧
    leftInt s % 8 = 6 ∧ leftInt (s + 2) % 8 = 5 := by
  have hc0 : center s = false := by simpa using halt 0 (by omega)
  have hc1 : center (s + 1) = true := by simpa using halt 1 (by omega)
  have hc2 : center (s + 2) = false := by simpa using halt 2 (by omega)
  have hc3 : center (s + 3) = true := by simpa using halt 3 (by omega)
  have hc4 : center (s + 4) = false := by simpa using halt 4 (by omega)
  have hc5 : center (s + 5) = true := by simpa using halt 5 (by omega)
  -- Since hno2, cannot be a rise!
  have hfall : cell s 1 = true ∧ cell (s + 2) 1 = false := by
    cases h1 : cell s 1 <;> cases h2 : cell (s + 2) 1
    · exact absurd (h1.trans h2.symm) hcan.2.2.2
    · exact absurd (alt_rise_forces_immediate_fall s halt ⟨h1, h2⟩) hno2
    · exact ⟨rfl, rfl⟩
    · exact absurd (h1.trans h2.symm) hcan.2.2.2
  -- Deduce west bits at s, s+1, s+2, s+3, s+4:
  have hl0 : cell s (-1) = false := by
    have h : rule (cell s (-1)) (cell s 0) (cell s 1) = true := hc1
    rw [show cell s 0 = false from hc0, hfall.1] at h
    cases hl : cell s (-1) <;> simp [rule, hl] at h ⊢
  have hl1 : cell (s + 1) (-1) = true := by
    have h : rule (cell (s + 1) (-1)) (cell (s + 1) 0) (cell (s + 1) 1) = false := hc2
    rw [show cell (s + 1) 0 = true from hc1] at h
    cases hl : cell (s + 1) (-1) <;> cases cell (s + 1) 1 <;> simp [rule, hl] at h ⊢
  have hl2 : cell (s + 2) (-1) = true := by
    have h : rule (cell (s + 2) (-1)) (cell (s + 2) 0) (cell (s + 2) 1) = true := hc3
    rw [show cell (s + 2) 0 = false from hc2, hfall.2] at h
    cases hl : cell (s + 2) (-1) <;> simp [rule, hl] at h ⊢
  have hl3 : cell (s + 3) (-1) = true := by
    have h : rule (cell (s + 3) (-1)) (cell (s + 3) 0) (cell (s + 3) 1) = false := hc4
    rw [show cell (s + 3) 0 = true from hc3] at h
    cases hl : cell (s + 3) (-1) <;> cases cell (s + 3) 1 <;> simp [rule, hl] at h ⊢
  have hr4 : cell (s + 4) 1 = false := by
    cases h4 : cell (s + 4) 1
    · rfl
    · exfalso; apply hno2
      have hl4 : cell (s + 4) (-1) = false := by
        have h : rule (cell (s + 4) (-1)) (cell (s + 4) 0) (cell (s + 4) 1) = true := hc5
        rw [show cell (s + 4) 0 = false from hc4, h4] at h
        cases hl : cell (s + 4) (-1) <;> simp [rule, hl] at h ⊢
      refine ⟨hc2, hc4, ?_, ?_⟩
      · rw [hl2, hl4]; decide
      · rw [hfall.2, h4]; decide
  have hl4 : cell (s + 4) (-1) = true := by
    have h : rule (cell (s + 4) (-1)) (cell (s + 4) 0) (cell (s + 4) 1) = true := hc5
    rw [show cell (s + 4) 0 = false from hc4, hr4] at h
    cases hl : cell (s + 4) (-1) <;> simp [rule, hl] at h ⊢
  -- Connect leftInt bits to G and G^2 via alt_leftInt_step:
  have hL1 : leftInt (s + 1) = G (leftInt s) := by
    simpa using alt_leftInt_step s 5 0 (by omega) halt
  have hL2 : leftInt (s + 2) = G (G (leftInt s)) := by
    rw [show s + 2 = s + 1 + 1 by omega, alt_leftInt_step s 5 1 (by omega) halt, hL1]
  have hL3 : leftInt (s + 3) = G (leftInt (s + 2)) := by
    rw [show s + 3 = s + 2 + 1 by omega, alt_leftInt_step s 5 2 (by omega) halt]
  have hL4 : leftInt (s + 4) = G (G (leftInt (s + 2))) := by
    rw [show s + 4 = s + 3 + 1 by omega, alt_leftInt_step s 5 3 (by omega) halt, hL3]
  have hA0 : (leftInt s).testBit 0 = false := by rw [testBit_leftInt]; exact hl0
  have hA1 : (G (leftInt s)).testBit 0 = true := by rw [← hL1, testBit_leftInt]; exact hl1
  have hA2 : (G (G (leftInt s))).testBit 0 = true := by rw [← hL2, testBit_leftInt]; exact hl2
  have hB0 : (leftInt (s + 2)).testBit 0 = true := by rw [testBit_leftInt]; exact hl2
  have hB1 : (G (leftInt (s + 2))).testBit 0 = true := by rw [← hL3, testBit_leftInt]; exact hl3
  have hB2 : (G (G (leftInt (s + 2)))).testBit 0 = true := by rw [← hL4, testBit_leftInt]; exact hl4
  exact ⟨hfall.1, hfall.2, hr4, mod8_of_G_trace_011 _ hA0 hA1 hA2, mod8_of_G_trace_111 _ hB0 hB1 hB2⟩

/-- Exact `5/6` local merger identity: if `A % 8 = 6`, then `G (A ^^^ 3) = G A`. -/
theorem G_mod8_6_eq_xor3 (A : Nat) (hA : A % 8 = 6) : G (A ^^^ 3) = G A := by
  have hb0 : A.testBit 0 = false := by rw [← testBit_mod8 A 0 (by omega), hA]; rfl
  have hb1 : A.testBit 1 = true := by rw [← testBit_mod8 A 1 (by omega), hA]; rfl
  have hb2 : A.testBit 2 = true := by rw [← testBit_mod8 A 2 (by omega), hA]; rfl
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_G, testBit_G]
  have hx : ∀ k, (A ^^^ 3).testBit k = xor (A.testBit k) (decide (k = 0 ∨ k = 1)) := by
    intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        have h3 : (3 : Nat).testBit (k + 2) = false := by
          have hlt : 3 < 2 ^ (k + 2) := by
            have : 4 ≤ 2 ^ (k + 2) := by
              rw [show k + 2 = 2 + k by omega, Nat.pow_add]
              exact Nat.le_mul_of_pos_right 4 (Nat.two_pow_pos k)
            omega
          exact Nat.testBit_lt_two_pow hlt
        simp [h3]
  cases i with
  | zero => simp [hx, hb0, hb1]
  | succ i =>
    cases i with
    | zero => simp [hx, hb0, hb1, hb2]
    | succ i =>
      cases i with
      | zero => simp [hx, hb1, hb2]
      | succ i => simp [hx]

/-- 2-adic valuation `v₂(n)` = index of the least significant set bit (`0` when `n = 0`). -/
def v2 (n : Nat) : Nat :=
  if n = 0 then 0 else
    let rec go (m acc : Nat) : Nat :=
      if m = 0 then acc
      else if m % 2 = 1 then acc
      else go (m / 2) (acc + 1)
    termination_by m
    go n 0

private theorem v2_go_spec (m acc : Nat) (hm : m ≠ 0) :
    let k := v2.go m acc
    acc ≤ k ∧ m.testBit (k - acc) = true ∧ ∀ j < k - acc, m.testBit j = false := by
  induction m using Nat.strongRecOn generalizing acc with
  | ind m ih =>
    unfold v2.go
    by_cases hodd : m % 2 = 1
    · simp only [hm, ↓reduceIte, hodd]
      refine ⟨Nat.le_refl acc, ?_, fun j hj => by omega⟩
      simp [Nat.testBit_zero, hodd]
    · simp only [hm, ↓reduceIte, hodd]
      have hm2 : m / 2 ≠ 0 := by omega
      have hres := ih (m / 2) (by omega) (acc + 1) hm2
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : v2.go (m / 2) (acc + 1) - acc = (v2.go (m / 2) (acc + 1) - (acc + 1)) + 1 := by omega
        rw [hsub, Nat.testBit_succ]
        exact hres.2.1
      · intro j hj
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ]
          exact hres.2.2 j (by omega)

theorem v2_spec (n : Nat) (hn : n ≠ 0) :
    n.testBit (v2 n) = true ∧ ∀ j < v2 n, n.testBit j = false := by
  unfold v2
  simp only [hn, ↓reduceIte]
  have h := v2_go_spec n 0 hn
  simpa using h.2

/-- **Inherited-Gap Post-Hit West-Defect Theorem:**
At any long alternating lag-2 cancellation `s` (`leftInt s % 8 = 6`, `leftInt (s + 2) % 8 = 5`,
with `L_{s+1} = G(L_s)` and `L_{s+3} = G(L_{s+2})`), let `D' := leftInt s ^^^ leftInt (s + 2) ^^^ 3`.
Then `D' ≠ 0`, `3 ≤ v2 D'`, and the post-hit rows `(s + 1, s + 3)` have nearest strict-west
disagreement at **exact distance `e = v2 D'`** (`westDiff (s + 1) (s + 3) (v2 D')`)! -/
theorem alt_long_return_posthit_westDiff (s : Nat) (halt : AltCenter s 5)
    (hcan : isCancel s 2) (hno2 : ¬ isCancel (s + 2) 2) :
    let D' := leftInt s ^^^ leftInt (s + 2) ^^^ 3
    D' ≠ 0 ∧ 3 ≤ v2 D' ∧ westDiff (s + 1) (s + 3) (v2 D') := by
  have ⟨_, _, _, hA6, hB5⟩ := alt_long_return_mod8_eq_6_5 s halt hcan hno2
  let A := leftInt s
  let B := leftInt (s + 2)
  let A' := A ^^^ 3
  -- Show A' ≠ B: at bit index s + 1, cell s (-(s+2)) = false while cell (s+2) (-(s+2)) = true!
  have hA'_ne_B : A' ≠ B := by
    intro heq
    have hbit := congrArg (fun x => x.testBit (s + 1)) heq
    have h3 : (3 : Nat).testBit (s + 1) = false := by
      have hs1 : 1 ≤ s := by
        cases s with
        | zero => exfalso; exact Bool.noConfusion hcan.1
        | succ _ => omega
      have hlt : 3 < 2 ^ (s + 1) := by
        have : 4 ≤ 2 ^ (s + 1) := by
          rw [show s + 1 = 2 + (s - 1) by omega, Nat.pow_add]
          exact Nat.le_mul_of_pos_right 4 (Nat.two_pow_pos (s - 1))
        omega
      exact Nat.testBit_lt_two_pow hlt
    rw [show A'.testBit (s + 1) = xor (A.testBit (s + 1)) ((3 : Nat).testBit (s + 1)) from Nat.testBit_xor A 3 (s + 1),
        h3, Bool.xor_false] at hbit
    have hbit' : cell s (-((s + 1 + 1 : Nat) : Int)) = cell (s + 2) (-((s + 1 + 1 : Nat) : Int)) := by
      simpa [A, B, testBit_leftInt] using hbit
    have hL : cell s (-((s + 1 + 1 : Nat) : Int)) = false := singleton_left_zero s _ (by omega)
    have hR : cell (s + 2) (-((s + 1 + 1 : Nat) : Int)) = true := by
      simpa [show s + 1 + 1 = s + 2 by omega] using singleton_left_edge (s + 2)
    rw [hL, hR] at hbit'
    cases hbit'
  have hD'_eq : A ^^^ B ^^^ 3 = A' ^^^ B := by
    apply Nat.eq_of_testBit_eq; intro i
    simp [A', Nat.testBit_xor, Bool.xor_comm]
  have hD'_ne : A ^^^ B ^^^ 3 ≠ 0 := by
    intro h0
    apply hA'_ne_B
    apply Nat.eq_of_testBit_eq; intro i
    have hi := congrArg (fun x => x.testBit i) (hD'_eq.symm.trans h0)
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases h1 : A'.testBit i <;> cases h2 : B.testBit i <;> simp_all
  -- Show A' and B agree on bits 0, 1, 2 (since A' % 8 = 5 = B % 8)
  have hA'5 : A' % 8 = 5 := by
    have hmod : ∀ r < 8, r = 6 → (r ^^^ 3) % 8 = 5 := by decide
    have hx : A' % 8 = ((A % 8) ^^^ 3) % 8 := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 3
      · rw [testBit_mod8 _ i hi, testBit_mod8 _ i hi, Nat.testBit_xor, Nat.testBit_xor,
            testBit_mod8 A i hi]
      · have h1 : (A' % 8).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 8 ≤ 2 ^ i := by
            rw [show i = 3 + (i - 3) by omega, Nat.pow_add]
            exact Nat.le_mul_of_pos_right 8 (Nat.two_pow_pos (i - 3))
          have := Nat.mod_lt A' (by omega : 0 < 8); omega)
        have h2 : (((A % 8) ^^^ 3) % 8).testBit i = false := Nat.testBit_lt_two_pow (by
          have : 8 ≤ 2 ^ i := by
            rw [show i = 3 + (i - 3) by omega, Nat.pow_add]
            exact Nat.le_mul_of_pos_right 8 (Nat.two_pow_pos (i - 3))
          have := Nat.mod_lt ((A % 8) ^^^ 3) (by omega : 0 < 8); omega)
        rw [h1, h2]
    rw [hx]; exact hmod (A % 8) (Nat.mod_lt A (by omega)) hA6
  have hlow3 : ∀ j < 3, A'.testBit j = B.testBit j := by
    intro j hj
    rw [← testBit_mod8 A' j hj, ← testBit_mod8 B j hj, hA'5, hB5]
  obtain ⟨hv_true, hv_zero⟩ := v2_spec (A ^^^ B ^^^ 3) hD'_ne
  have he3 : 3 ≤ v2 (A ^^^ B ^^^ 3) := by
    apply Classical.byContradiction
    intro hlt
    have heq := hlow3 (v2 (A ^^^ B ^^^ 3)) (by omega)
    rw [hD'_eq] at heq hv_true
    rw [Nat.testBit_xor, heq, Bool.xor_self] at hv_true
    cases hv_true
  have hA'B_eq : ∀ j < v2 (A ^^^ B ^^^ 3), A'.testBit j = B.testBit j := by
    intro j hj
    have hz := hv_zero j hj
    rw [hD'_eq, Nat.testBit_xor] at hz
    cases h1 : A'.testBit j <;> cases h2 : B.testBit j <;> simp_all
  have hA'B_ne : A'.testBit (v2 (A ^^^ B ^^^ 3)) ≠ B.testBit (v2 (A ^^^ B ^^^ 3)) := by
    intro heq
    rw [hD'_eq] at heq hv_true
    rw [Nat.testBit_xor, heq, Bool.xor_self] at hv_true
    cases hv_true
  -- Now G(A) = G(A'), so L_{s+1} = G(A') and L_{s+3} = G(B)!
  have hL1 : leftInt (s + 1) = G A' := by
    rw [show leftInt (s + 1) = G A by simpa using alt_leftInt_step s 5 0 (by omega) halt,
        G_mod8_6_eq_xor3 A hA6]
  have hL3 : leftInt (s + 3) = G B := by
    rw [show s + 3 = s + 2 + 1 by omega, alt_leftInt_step s 5 2 (by omega) halt]
  dsimp only
  change (A ^^^ B ^^^ 3) ≠ 0 ∧ 3 ≤ v2 (A ^^^ B ^^^ 3) ∧ westDiff (s + 1) (s + 3) (v2 (A ^^^ B ^^^ 3))
  refine ⟨hD'_ne, he3, by omega, ?_, ?_⟩
  · intro j hj1 hje
    have h1 := testBit_leftInt (s + 1) (j - 1)
    have h2 := testBit_leftInt (s + 3) (j - 1)
    rw [show j - 1 + 1 = j by omega] at h1 h2
    rw [← h1, ← h2, hL1, hL3, testBit_G, testBit_G]
    rw [hA'B_eq (j - 1 + 1) (by omega), hA'B_eq (j - 1) (by omega)]
    by_cases hj : j = 1
    · subst hj; simp
    · rw [hA'B_eq (j - 1 - 1) (by omega)]
  · have h1 := testBit_leftInt (s + 1) (v2 (A ^^^ B ^^^ 3) - 1)
    have h2 := testBit_leftInt (s + 3) (v2 (A ^^^ B ^^^ 3) - 1)
    rw [show v2 (A ^^^ B ^^^ 3) - 1 + 1 = v2 (A ^^^ B ^^^ 3) by omega] at h1 h2
    rw [← h1, ← h2, hL1, hL3]
    have hsub : v2 (A ^^^ B ^^^ 3) - 1 = (v2 (A ^^^ B ^^^ 3) - 2) + 1 := by omega
    rw [hsub, testBit_G_succ, testBit_G_succ]
    rw [show v2 (A ^^^ B ^^^ 3) - 2 + 1 = v2 (A ^^^ B ^^^ 3) - 1 by omega,
        show v2 (A ^^^ B ^^^ 3) - 2 + 2 = v2 (A ^^^ B ^^^ 3) by omega]
    rw [hA'B_eq (v2 (A ^^^ B ^^^ 3) - 1) (by omega), hA'B_eq (v2 (A ^^^ B ^^^ 3) - 2) (by omega)]
    intro heq
    apply hA'B_ne
    cases ha : A'.testBit (v2 (A ^^^ B ^^^ 3)) <;> cases hb : B.testBit (v2 (A ^^^ B ^^^ 3)) <;>
    cases hb1 : B.testBit (v2 (A ^^^ B ^^^ 3) - 1) <;> cases hb2 : B.testBit (v2 (A ^^^ B ^^^ 3) - 2) <;>
    simp only [ha, hb, hb1, hb2, Bool.or_false, Bool.or_true, Bool.xor_false, Bool.xor_true] at heq ⊢
    all_goals (first | rfl | cases heq)

/-- **Odd Inherited-Gap Obstruction:**
At a long alternating lag-2 cancellation `s`, if `e := v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)` is
ODD (including `e = 3`), the alternating lag-2 comparison CANNOT survive through `s + max 5 (e + 3)`
(the west defect arrives at the BLACK phase `s + e` and forces a mismatch at `s + e + 1`). -/
theorem alt_long_return_odd_gap_mismatches (s : Nat)
    (hcan : isCancel s 2) (hno2 : ¬ isCancel (s + 2) 2)
    (hodd : v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) % 2 = 1) :
    ¬ AltCenter s (max 5 (v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) + 3)) := by
  intro halt
  have halt5 : AltCenter s 5 := fun k hk => halt k (by omega)
  have ⟨_, he3, hwd⟩ := alt_long_return_posthit_westDiff s halt5 hcan hno2
  have hmatch : ∀ k ≤ v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3),
      center (s + 1 + k) = center (s + 1 + 2 + k) := by
    intro k hk
    have h1 := halt (1 + k) (by omega)
    have h2 := halt (3 + k) (by omega)
    rw [show s + 1 + k = s + (1 + k) by omega, show s + 1 + 2 + k = s + (3 + k) by omega, h1, h2]
    rw [show (1 + k) % 2 = (3 + k) % 2 by omega]
  have ⟨hcan_e, _⟩ := bounded_step_next_cancellation_or_mismatch (s + 1) 2
    (v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)) hwd hmatch
  have hc_false : center (s + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)) = false := by
    simpa [show s + 1 + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) - 1 =
      s + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) by omega] using hcan_e.1
  have hc_true : center (s + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)) = true := by
    have h := halt (v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)) (by omega)
    rw [hodd] at h
    exact h
  rw [hc_false] at hc_true
  cases hc_true

/-- **Exact Inherited-Gap Return Formula (`u - s = v₂(L_s ^^^ L_{s+2} ^^^ 3)`):**
For any lag-2 cancellation `s` in a surviving alternating episode (`AltCenter s (max 5 (e + 3))`)
where no immediate return occurs at `s + 2`, let `D' := leftInt s ^^^ leftInt (s + 2) ^^^ 3` and
`e := v2 D'`. Then:
1. `D' ≠ 0`, `4 ≤ e`, and `e % 2 = 0`;
2. No cancellation occurs at `s + k` for any `1 ≤ k < e`;
3. The **exact** next cancellation occurs at age `u = s + e` (`isCancel (s + e) 2`),
   so the return length is identically `u - s = v₂(L_s ^^^ L_{s+2} ^^^ 3)`. -/
theorem alt_long_return_inherited_gap_exact (s : Nat)
    (hcan : isCancel s 2) (hno2 : ¬ isCancel (s + 2) 2)
    (halt : AltCenter s (max 5 (v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) + 3))) :
    let D' := leftInt s ^^^ leftInt (s + 2) ^^^ 3
    let e := v2 D'
    D' ≠ 0 ∧ 4 ≤ e ∧ e % 2 = 0 ∧
    (∀ k, 1 ≤ k → k < e → ¬ isCancel (s + k) 2) ∧
    isCancel (s + e) 2 := by
  dsimp only
  have halt5 : AltCenter s 5 := fun k hk => halt k (by omega)
  have ⟨hD'_ne, he3, hwd⟩ := alt_long_return_posthit_westDiff s halt5 hcan hno2
  have heven : v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) % 2 = 0 := by
    by_cases hodd : v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) % 2 = 1
    · exact absurd halt (alt_long_return_odd_gap_mismatches s hcan hno2 hodd)
    · omega
  have he4 : 4 ≤ v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) := by omega
  have hmatch : ∀ k ≤ v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3),
      center (s + 1 + k) = center (s + 1 + 2 + k) := by
    intro k hk
    have h1 := halt (1 + k) (by omega)
    have h2 := halt (3 + k) (by omega)
    rw [show s + 1 + k = s + (1 + k) by omega, show s + 1 + 2 + k = s + (3 + k) by omega, h1, h2]
    rw [show (1 + k) % 2 = (3 + k) % 2 by omega]
  have ⟨hcan_e, hno_mid⟩ := bounded_step_next_cancellation_or_mismatch (s + 1) 2
    (v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3)) hwd hmatch
  refine ⟨hD'_ne, he4, heven, ?_, ?_⟩
  · intro k hk1 hke hck
    have hmid := hno_mid (k - 1) (by omega)
    have he1 : s + 1 + (k - 1) = s + k := by omega
    have he2 : s + 1 + 2 + (k - 1) = s + k + 2 := by omega
    rw [he1, he2] at hmid
    exact hck.2.2.1 hmid
  · simpa [show s + 1 + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) - 1 =
      s + v2 (leftInt s ^^^ leftInt (s + 2) ^^^ 3) by omega] using hcan_e

end Ruliology.CellularAutomata.Rule30CancellationRace
