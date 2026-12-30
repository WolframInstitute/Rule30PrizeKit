module

public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Wait bounds on finite stretches of periodic Rule 30 diagonals

Along left-moving diagonals satisfying
`b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)`,
suppose a finite stretch of `N` diagonals `m < N` are each nonzero and share a positive period
`P ≥ 1` (for example, a common multiple of the individual diagonal periods on that stretch), with
phases `p` and first-hit wait times `1 ≤ w m ≤ P` (`PeriodicDiagTraj`).

Then `periodic_diagonal_recoil_five` establishes:
1. Every adjacent pair with `m + 3 ≤ N` obeys `w m + w (m + 1) ≤ 2 * P - 1`.
2. Every five consecutive wait times with `m + 5 ≤ N` obey
   `w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2`.
3. For every `m` and `n` with `m + 5 * n ≤ N`, `waitSum w m (5 * n) ≤ n * (3 * P + 2)`.

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalWaits

set_option autoImplicit false

open Rule30Jen (rule)

/-- A finite stretch of `N` nonzero `P`-periodic Rule 30 diagonals (`1 ≤ P`) satisfying
`b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)` for `m + 2 < N`,
together with phases `p` and first-hit wait times `1 ≤ w m ≤ P` for `m < N`. -/
def PeriodicDiagTraj (N P : Nat) (b : Nat → Nat → Bool) (p w : Nat → Nat) : Prop :=
  1 ≤ P ∧
  (∀ m, m < N → ∀ t, b m (t + P) = b m t) ∧
  (∀ m, m < N → ∃ t, b m t = true) ∧
  (∀ m, m + 2 < N → ∀ t, b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)) ∧
  (∀ m, m < N → 1 ≤ w m) ∧
  (∀ m, m < N → w m ≤ P) ∧
  (∀ m, m + 1 < N → p (m + 1) = p m + w m) ∧
  (∀ m, m < N → ∀ j, j < w m - 1 → b m (p m + j) = false) ∧
  (∀ m, m < N → b m (p m + w m - 1) = true)

/-- Sum of `L` consecutive wait times starting at index `m₀`. -/
def waitSum (w : Nat → Nat) (m₀ : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => waitSum w m₀ L + w (m₀ + L)

private theorem traj_per_mod {N P : Nat} {b : Nat → Nat → Bool} (hP : 1 ≤ P)
    (hPer : ∀ m, m < N → ∀ t, b m (t + P) = b m t)
    (m : Nat) (hm : m < N) (t₁ t₂ : Nat) (h : t₁ % P = t₂ % P) :
    b m t₁ = b m t₂ := by
  have h1 := Rule30Jen.periodic_mul (f := b m) (T := 0) (P := P)
    (fun t _ => hPer m hm t) (t₁ / P) (t₁ % P) (Nat.zero_le _)
  have h2 := Rule30Jen.periodic_mul (f := b m) (T := 0) (P := P)
    (fun t _ => hPer m hm t) (t₂ / P) (t₂ % P) (Nat.zero_le _)
  have hP0 : 0 < P := by omega
  rw [show t₁ % P + t₁ / P * P = t₁ by
    have := Nat.div_add_mod t₁ P; rw [Nat.mul_comm] at this; omega] at h1
  rw [show t₂ % P + t₂ / P * P = t₂ by
    have := Nat.div_add_mod t₂ P; rw [Nat.mul_comm] at this; omega] at h2
  rw [h1, h2, h]

private theorem traj_zero_gap_cap {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (m : Nat) (hm : m + 3 ≤ N) :
    w m + w (m + 1) ≤ 2 * P - 1 := by
  obtain ⟨hP, hPer, hNz, hR30, _, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm : w m = P := by have := hw_le m (by omega); have := hw_le (m + 1) (by omega); omega
  have hwm1 : w (m + 1) = P := by have := hw_le m (by omega); have := hw_le (m + 1) (by omega); omega
  have hp1 : p (m + 1) = p m + P := by rw [hp_next m (by omega), hwm]
  have h1m : b m (p m + P - 1) = true := by
    have := hb_one m (by omega); rwa [hwm] at this
  have h1m1 : b (m + 1) (p m + P - 1) = true := by
    have := hb_one (m + 1) (by omega); rw [hp1, hwm1] at this
    have hm' : (p m + P + P - 1) % P = (p m + P - 1) % P := by
      rw [show p m + P + P - 1 = (p m + P - 1) + P by omega]
      exact Nat.add_mod_right _ P
    rwa [traj_per_mod hP hPer (m + 1) (by omega) _ _ hm'] at this
  have hz0 : b (m + 2) (p m + P) = false := by
    have hr := hR30 m (by omega) (p m + P - 1)
    rw [show p m + P - 1 + 1 = p m + P by omega, h1m, h1m1] at hr
    simpa [rule] using hr
  have hzAll : ∀ j, j ≤ P - 1 → b (m + 2) (p m + P + j) = false := by
    intro j
    induction j with
    | zero => intro _; simpa using hz0
    | succ j ih =>
      intro hj
      have hbm : b m (p m + P + j) = false := by
        rw [show p m + P + j = (p m + j) + P by omega, hPer m (by omega)]
        exact hb_zero m (by omega) j (by omega)
      have hbm1 : b (m + 1) (p m + P + j) = false := by
        rw [← hp1]
        exact hb_zero (m + 1) (by omega) j (by omega)
      have hr := hR30 m (by omega) (p m + P + j)
      rw [show p m + P + j + 1 = p m + P + (j + 1) by omega, hbm, hbm1, ih (by omega)] at hr
      simpa [rule] using hr
  obtain ⟨t, ht⟩ := hNz (m + 2) (by omega)
  let j := (t + P - (p m + P) % P) % P
  have hj : j ≤ P - 1 := by
    have := Nat.mod_lt (t + P - (p m + P) % P) (by omega : 0 < P); omega
  have hmod : (p m + P + j) % P = t % P := by
    have hlt : (p m + P) % P < P := Nat.mod_lt _ (by omega)
    have hsum : (p m + P) % P + (t + P - (p m + P) % P) = t + P := by omega
    calc (p m + P + j) % P
        = ((p m + P) % P + (t + P - (p m + P) % P) % P % P) % P := by rw [Nat.add_mod]
      _ = ((p m + P) % P % P + (t + P - (p m + P) % P) % P) % P := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = ((p m + P) % P + (t + P - (p m + P) % P)) % P := by rw [← Nat.add_mod]
      _ = (t + P) % P := by rw [hsum]
      _ = t % P := Nat.add_mod_right t P
  have hfalse := hzAll j hj
  rw [traj_per_mod hP hPer (m + 2) (by omega) _ _ hmod, ht] at hfalse
  exact absurd hfalse (by decide)

private theorem traj_no_P_then_1 {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (m : Nat) (hm : m + 3 ≤ N) (h1 : w (m + 2) = 1) :
    w (m + 1) ≤ P - 1 := by
  obtain ⟨hP, hPer, _, hR30, hw_ge, hw_le, hp_next, _, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm1 : w (m + 1) = P := by have := hw_le (m + 1) (by omega); omega
  have hbm : b m (p (m + 1) - 1) = true := by
    have := hb_one m (by omega); rw [← hp_next m (by omega)] at this; exact this
  have hbm1 : b (m + 1) (p (m + 1) - 1) = true := by
    have := hb_one (m + 1) (by omega); rw [hwm1] at this
    have hmod : (p (m + 1) + P - 1) % P = (p (m + 1) - 1) % P := by
      have : 1 ≤ p (m + 1) := by have := hp_next m (by omega); have := hw_ge m (by omega); omega
      rw [show p (m + 1) + P - 1 = (p (m + 1) - 1) + P by omega]
      exact Nat.add_mod_right _ P
    rwa [traj_per_mod hP hPer (m + 1) (by omega) _ _ hmod] at this
  have hbm2 : b (m + 2) (p (m + 1)) = false := by
    have hge1 : 1 ≤ p (m + 1) := by have := hp_next m (by omega); have := hw_ge m (by omega); omega
    have hr := hR30 m (by omega) (p (m + 1) - 1)
    rw [show p (m + 1) - 1 + 1 = p (m + 1) by omega, hbm, hbm1] at hr
    simpa [rule] using hr
  have hbm2_one : b (m + 2) (p (m + 1)) = true := by
    have := hb_one (m + 2) (by omega)
    rw [h1, show p (m + 2) + 1 - 1 = p (m + 2) by omega, hp_next (m + 1) (by omega), hwm1,
        hPer (m + 2) (by omega)] at this
    exact this
  rw [hbm2] at hbm2_one
  exact absurd hbm2_one (by decide)

private theorem traj_arc_A {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (m : Nat) (hm : m + 3 ≤ N)
    (h2 : 2 ≤ w (m + 2)) (hlt : w (m + 1) ≤ P - 1) :
    w m + w (m + 1) ≤ P := by
  obtain ⟨hP, hPer, _, hR30, hw_ge, _, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hbm2 : b (m + 2) (p (m + 2)) = false := by
    have := hb_zero (m + 2) (by omega) 0 (by omega); simpa using this
  have hge1 : 1 ≤ p (m + 2) := by
    have hp2 : p (m + 2) = p (m + 1) + w (m + 1) := hp_next (m + 1) (by omega)
    have := hw_ge (m + 1) (by omega); omega
  have hbm1 : b (m + 1) (p (m + 2) - 1) = true := by
    have := hb_one (m + 1) (by omega); rw [← hp_next (m + 1) (by omega)] at this; exact this
  have hr := hR30 m (by omega) (p (m + 2) - 1)
  rw [show p (m + 2) - 1 + 1 = p (m + 2) by omega, hbm2, hbm1] at hr
  have hbm_one : b m (p (m + 2) - 1) = true := by
    cases hb : b m (p (m + 2) - 1)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  let d := w m + w (m + 1) - P - 1
  have hd_lt : d < w m - 1 := by omega
  have hbm_zero : b m (p m + d) = false := hb_zero m (by omega) d hd_lt
  have hmod : (p (m + 2) - 1) % P = (p m + d) % P := by
    have hp2 : p (m + 2) = p m + w m + w (m + 1) := by
      rw [hp_next (m + 1) (by omega), hp_next m (by omega)]
    rw [hp2, show p m + w m + w (m + 1) - 1 = (p m + d) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer m (by omega) _ _ hmod, hbm_zero] at hbm_one
  exact absurd hbm_one (by decide)

private theorem traj_arc_B {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (m : Nat) (hm : m + 3 ≤ N)
    (h2 : 2 ≤ w (m + 2)) (heq : w (m + 1) = P) :
    w m + w (m + 2) ≤ P + 1 := by
  have hgap := traj_zero_gap_cap tr m hm
  obtain ⟨hP, hPer, _, hR30, _, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm2_le : w (m + 2) ≤ P := hw_le (m + 2) (by omega)
  have hwm_le : w m ≤ P - 1 := by omega
  have hbm1_zero : b (m + 1) (p (m + 2) + w (m + 2) - 2) = false := by
    have hp2 : p (m + 2) = p (m + 1) + P := by rw [hp_next (m + 1) (by omega), heq]
    rw [hp2, show p (m + 1) + P + w (m + 2) - 2 = (p (m + 1) + (w (m + 2) - 2)) + P by omega,
        hPer (m + 1) (by omega)]
    exact hb_zero (m + 1) (by omega) (w (m + 2) - 2) (by omega)
  have hbm2_zero : b (m + 2) (p (m + 2) + w (m + 2) - 2) = false := by
    rw [show p (m + 2) + w (m + 2) - 2 = p (m + 2) + (w (m + 2) - 2) by omega]
    exact hb_zero (m + 2) (by omega) (w (m + 2) - 2) (by omega)
  have hbm2_one : b (m + 2) (p (m + 2) + w (m + 2) - 1) = true := hb_one (m + 2) (by omega)
  have hr := hR30 m (by omega) (p (m + 2) + w (m + 2) - 2)
  rw [show p (m + 2) + w (m + 2) - 2 + 1 = p (m + 2) + w (m + 2) - 1 by omega,
      hbm2_one, hbm1_zero, hbm2_zero] at hr
  have hbm_one : b m (p (m + 2) + w (m + 2) - 2) = true := by
    cases hb : b m (p (m + 2) + w (m + 2) - 2)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  let d := w m + w (m + 2) - P - 2
  have hd_lt : d < w m - 1 := by omega
  have hbm_zero : b m (p m + d) = false := hb_zero m (by omega) d hd_lt
  have hmod : (p (m + 2) + w (m + 2) - 2) % P = (p m + d) % P := by
    have hp2 : p (m + 2) = p m + w m + P := by
      rw [hp_next (m + 1) (by omega), hp_next m (by omega), heq]
    rw [hp2, show p m + w m + P + w (m + 2) - 2 = ((p m + d) + P) + P by omega]
    rw [Nat.add_mod_right, Nat.add_mod_right]
  rw [traj_per_mod hP hPer m (by omega) _ _ hmod, hbm_zero] at hbm_one
  exact absurd hbm_one (by decide)

private theorem recoil5_subcase {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (hN : 5 ≤ N)
    (hw2 : w 2 = 1) (hw3_lt : w 3 < P) (hw4_ge : 2 ≤ w 4) :
    w 1 + w 3 + w 4 ≤ 2 * P := by
  have hw1_le : w 1 ≤ P - 1 := traj_no_P_then_1 tr 0 (by omega) hw2
  obtain ⟨hP, hPer, _, hR30, hw_ge, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hw4_le : w 4 ≤ P := hw_le 4 (by omega)
  have hp3 : p 3 = p 2 + 1 := by rw [hp_next 2 (by omega), hw2]
  have hp4 : p 4 = p 2 + 1 + w 3 := by rw [hp_next 3 (by omega), hp3]
  have hp2 : p 2 = p 1 + w 1 := hp_next 1 (by omega)
  have hb4_p2 : b 4 (p 2) = false := by
    let j := P - 1 - w 3
    have hj : j < w 4 - 1 := by omega
    have h0 := hb_zero 4 (by omega) j hj
    have hmod : (p 4 + j) % P = p 2 % P := by
      rw [hp4, show p 2 + 1 + w 3 + j = p 2 + P by omega]
      exact Nat.add_mod_right _ P
    rw [← traj_per_mod hP hPer 4 (by omega) _ _ hmod]; exact h0
  have hb4_p2_1 : b 4 (p 2 + 1) = false := by
    let j := P - w 3
    have hj : j < w 4 - 1 := by omega
    have h0 := hb_zero 4 (by omega) j hj
    have hmod : (p 4 + j) % P = (p 2 + 1) % P := by
      rw [hp4, show p 2 + 1 + w 3 + j = (p 2 + 1) + P by omega]
      exact Nat.add_mod_right _ P
    rw [← traj_per_mod hP hPer 4 (by omega) _ _ hmod]; exact h0
  have hb2_p2 : b 2 (p 2) = true := by
    have := hb_one 2 (by omega); rw [hw2] at this; simpa using this
  have hb3_p2 : b 3 (p 2) = true := by
    have hr := hR30 2 (by omega) (p 2)
    rw [hb4_p2_1, hb2_p2, hb4_p2] at hr
    cases hb : b 3 (p 2)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  have hge1 : 1 ≤ p 2 := by have := hw_ge 1 (by omega); omega
  have hb1_m1 : b 1 (p 2 - 1) = true := by
    have := hb_one 1 (by omega); rw [← hp2] at this; exact this
  have hb3_m1 : b 3 (p 2 - 1) = false := by
    have hr := hR30 1 (by omega) (p 2 - 1)
    rw [show p 2 - 1 + 1 = p 2 by omega, hb3_p2, hb1_m1] at hr
    cases h2 : b 2 (p 2 - 1) <;> cases h3 : b 3 (p 2 - 1) <;>
      rw [h2, h3] at hr <;> first | rfl | exact absurd hr (by decide)
  have hb3_arc : ∀ k, 1 ≤ k → k ≤ w 1 → b 3 (p 2 - k) = false := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k' ih =>
      intro hkle
      cases k' with
      | zero => exact hb3_m1
      | succ k'' =>
        have hprev := ih (by omega) (by omega)
        have hbm1 : b 1 (p 2 - (k'' + 2)) = false := by
          have : p 2 - (k'' + 2) = p 1 + (w 1 - (k'' + 2)) := by omega
          rw [this]
          exact hb_zero 1 (by omega) (w 1 - (k'' + 2)) (by omega)
        have hr := hR30 1 (by omega) (p 2 - (k'' + 2))
        rw [show p 2 - (k'' + 2) + 1 = p 2 - (k'' + 1) by omega, hprev, hbm1] at hr
        cases h2 : b 2 (p 2 - (k'' + 2)) <;> cases h3 : b 3 (p 2 - (k'' + 2)) <;>
          rw [h2, h3] at hr <;> first | rfl | exact absurd hr (by decide)
  have hzero := hb3_arc (P - w 3) (by omega) (by omega)
  have hone : b 3 (p 4 - 1) = true := by
    have := hb_one 3 (by omega); rw [← hp_next 3 (by omega)] at this; exact this
  have hmod : (p 4 - 1) % P = (p 2 - (P - w 3)) % P := by
    rw [hp4, show p 2 + 1 + w 3 - 1 = (p 2 - (P - w 3)) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer 3 (by omega) _ _ hmod, hzero] at hone
  exact absurd hone (by decide)

private theorem recoil5_subcase_w3P {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (hN : 5 ≤ N)
    (hw2 : w 2 = 1) (hw3 : w 3 = P) (hw4_ge : 2 ≤ w 4) :
    w 1 + w 4 ≤ P := by
  obtain ⟨hP, hPer, _, hR30, hw_ge, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  have hp2 : p 2 = p 1 + w 1 := hp_next 1 (by omega)
  have hp3 : p 3 = p 2 + 1 := by rw [hp_next 2 (by omega), hw2]
  have hp4 : p 4 = p 3 + P := by rw [hp_next 3 (by omega), hw3]
  have hP2 : 2 ≤ P := by have := hw_le 4 (by omega); omega
  have hge1 : 1 ≤ p 2 := by have := hw_ge 1 (by omega); omega
  have hw4_le : w 4 ≤ P - 1 := by
    apply Nat.le_of_not_lt; intro hgt
    have hw4P : w 4 = P := by have := hw_le 4 (by omega); omega
    have hb3_p2 : b 3 (p 2) = true := by
      have h1 := hb_one 3 (by omega)
      rw [hp3, hw3, show p 2 + 1 + P - 1 = p 2 + P by omega, hPer 3 (by omega)] at h1
      exact h1
    have hb3_m1 : b 3 (p 2 - 1) = false := by
      have h0 := hb_zero 3 (by omega) (P - 2) (by omega)
      rw [hp3, show p 2 + 1 + (P - 2) = (p 2 - 1) + P by omega, hPer 3 (by omega)] at h0
      exact h0
    have hb4_p2 : b 4 (p 2) = true := by
      have h1 := hb_one 4 (by omega)
      rw [hp4, hp3, hw4P, show p 2 + 1 + P + P - 1 = (p 2 + P) + P by omega,
          hPer 4 (by omega), hPer 4 (by omega)] at h1
      exact h1
    have hb4_m1 : b 4 (p 2 - 1) = false := by
      have h0 := hb_zero 4 (by omega) (P - 2) (by omega)
      rw [hp4, hp3, show p 2 + 1 + P + (P - 2) = ((p 2 - 1) + P) + P by omega,
          hPer 4 (by omega), hPer 4 (by omega)] at h0
      exact h0
    have hb2_m1 : b 2 (p 2 - 1) = true := by
      have hr := hR30 2 (by omega) (p 2 - 1)
      rw [show p 2 - 1 + 1 = p 2 by omega, hb4_p2, hb3_m1, hb4_m1] at hr
      cases h2 : b 2 (p 2 - 1)
      · rw [h2] at hr; simp [rule] at hr
      · rfl
    have hb1_m1 : b 1 (p 2 - 1) = true := by
      have := hb_one 1 (by omega); rw [← hp2] at this; exact this
    have hr1 := hR30 1 (by omega) (p 2 - 1)
    rw [show p 2 - 1 + 1 = p 2 by omega, hb3_p2, hb1_m1, hb2_m1, hb3_m1] at hr1
    simp [rule] at hr1
  apply Nat.le_of_not_lt; intro h
  let t := p 3 + w 4 - 2
  have hb3_t : b 3 t = false := by
    rw [show t = p 3 + (w 4 - 2) by omega]
    exact hb_zero 3 (by omega) (w 4 - 2) (by omega)
  have hb3_t1 : b 3 (t + 1) = false := by
    rw [show t + 1 = p 3 + (w 4 - 1) by omega]
    exact hb_zero 3 (by omega) (w 4 - 1) (by omega)
  have hb4_t : b 4 t = false := by
    have h0 := hb_zero 4 (by omega) (w 4 - 2) (by omega)
    rw [hp4, show p 3 + P + (w 4 - 2) = t + P by omega, hPer 4 (by omega)] at h0
    exact h0
  have hb4_t1 : b 4 (t + 1) = true := by
    have h1 := hb_one 4 (by omega)
    rw [hp4, show p 3 + P + w 4 - 1 = (t + 1) + P by omega, hPer 4 (by omega)] at h1
    exact h1
  have hb2_t : b 2 t = true := by
    have hr := hR30 2 (by omega) t
    rw [hb4_t1, hb3_t, hb4_t] at hr
    cases h2 : b 2 t
    · rw [h2] at hr; simp [rule] at hr
    · rfl
  have hb1_t : b 1 t = true := by
    have hr := hR30 1 (by omega) t
    rw [hb3_t1, hb2_t, hb3_t] at hr
    cases h1 : b 1 t
    · rw [h1] at hr; simp [rule] at hr
    · rfl
  let d := w 1 + w 4 - P - 1
  have hd_lt : d < w 1 - 1 := by omega
  have hb1_zero : b 1 (p 1 + d) = false := hb_zero 1 (by omega) d hd_lt
  have hmod : t % P = (p 1 + d) % P := by
    rw [show t = (p 1 + d) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer 1 (by omega) _ _ hmod, hb1_zero] at hb1_t
  exact absurd hb1_t (by decide)

private theorem recoil5_bound_zero {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (hN : 5 ≤ N) :
    w 0 + w 1 + w 2 + w 3 + w 4 ≤ 3 * P + 2 := by
  have ⟨hP, _, _, _, hw_ge, hw_le, _, _, _⟩ := tr
  have hw0 := hw_le 0 (by omega); have hw1 := hw_le 1 (by omega); have hw2 := hw_le 2 (by omega)
  have hw3 := hw_le 3 (by omega); have hw4 := hw_le 4 (by omega)
  have hg0 := hw_ge 0 (by omega); have hg1 := hw_ge 1 (by omega); have hg2 := hw_ge 2 (by omega)
  have hg3 := hw_ge 3 (by omega); have hg4 := hw_ge 4 (by omega)
  by_cases h2 : 2 ≤ w 2
  · by_cases h1P : w 1 = P
    · have hB : w 0 + w 2 ≤ P + 1 := traj_arc_B tr 0 (by omega) h2 h1P
      have hw2_lt : w 2 ≤ P - 1 := by
        have h12 : w 1 + w 2 ≤ 2 * P - 1 := traj_zero_gap_cap tr 1 (by omega); omega
      have hw3_1 : w 3 = 1 := by
        apply Nat.le_antisymm _ hg3
        apply Nat.le_of_not_lt; intro h3
        have hA : w 1 + w 2 ≤ P := traj_arc_A tr 1 (by omega) h3 hw2_lt
        omega
      omega
    · have hA : w 0 + w 1 ≤ P := traj_arc_A tr 0 (by omega) h2 (show w 1 ≤ P - 1 by omega)
      by_cases h4 : 2 ≤ w 4
      · by_cases h3P : w 3 = P
        · have hB : w 2 + w 4 ≤ P + 1 := traj_arc_B tr 2 (by omega) h4 h3P; omega
        · have hA2 : w 2 + w 3 ≤ P := traj_arc_A tr 2 (by omega) h4 (show w 3 ≤ P - 1 by omega); omega
      · have h23 := traj_zero_gap_cap tr 2 (by omega); omega
  · have hw2_1 : w 2 = 1 := by omega
    by_cases h4 : 2 ≤ w 4
    · by_cases h3_1 : w 3 = 1
      · have h01 := traj_zero_gap_cap tr 0 (by omega); omega
      · by_cases h3P : w 3 = P
        · have h14 := recoil5_subcase_w3P tr hN hw2_1 h3P h4; omega
        · have h134 := recoil5_subcase tr hN hw2_1 (by omega) h4; omega
    · have h01 := traj_zero_gap_cap tr 0 (by omega); omega

private theorem traj_shift {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) (k : Nat) :
    PeriodicDiagTraj (N - k) P (fun m => b (m + k)) (fun m => p (m + k)) (fun m => w (m + k)) := by
  obtain ⟨hP, hPer, hNz, hR30, hw_ge, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  refine ⟨hP, fun m hm => hPer (m + k) (by omega), fun m hm => hNz (m + k) (by omega),
          fun m hm t => ?_, fun m hm => hw_ge (m + k) (by omega),
          fun m hm => hw_le (m + k) (by omega), fun m hm => ?_,
          fun m hm => hb_zero (m + k) (by omega), fun m hm => hb_one (m + k) (by omega)⟩
  · have := hR30 (m + k) (by omega) t
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · have := hp_next (m + k) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- Two-step zero-gap cap, five-step recoil bound, and block-sum bound for any finite stretch of
`N` nonzero `P`-periodic Rule 30 diagonals (`1 ≤ P`):
for every `m` with `m + 3 ≤ N`, `w m + w (m + 1) ≤ 2 * P - 1`;
for every `m` with `m + 5 ≤ N`, `w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2`;
and for every `m` and `n` with `m + 5 * n ≤ N`, `waitSum w m (5 * n) ≤ n * (3 * P + 2)`. -/
theorem periodic_diagonal_recoil_five {N P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj N P b p w) :
    (∀ m, m + 3 ≤ N → w m + w (m + 1) ≤ 2 * P - 1) ∧
    (∀ m, m + 5 ≤ N → w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2) ∧
    (∀ m n, m + 5 * n ≤ N → waitSum w m (5 * n) ≤ n * (3 * P + 2)) := by
  have h5 : ∀ m, m + 5 ≤ N → w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2 := by
    intro m hm
    have h := recoil5_bound_zero (traj_shift tr m) (by omega)
    simpa [Nat.zero_add, Nat.add_comm] using h
  refine ⟨traj_zero_gap_cap tr, h5, ?_⟩
  intro m n
  induction n with
  | zero => intro _; simp [waitSum]
  | succ n ih =>
    intro hmn
    have hprev := ih (by omega)
    have hblk := h5 (m + 5 * n) (by omega)
    have hmul : (n + 1) * (3 * P + 2) = n * (3 * P + 2) + (3 * P + 2) := Nat.succ_mul n (3 * P + 2)
    have hstep : waitSum w m (5 * (n + 1)) =
        waitSum w m (5 * n) + w (m + 5 * n) + w (m + 5 * n + 1) +
        w (m + 5 * n + 2) + w (m + 5 * n + 3) + w (m + 5 * n + 4) := by
      rw [show 5 * (n + 1) = 5 * n + 5 by omega]
      simp only [waitSum]
      rw [show m + (5 * n + 1) = m + 5 * n + 1 by omega,
          show m + (5 * n + 2) = m + 5 * n + 2 by omega,
          show m + (5 * n + 3) = m + 5 * n + 3 by omega,
          show m + (5 * n + 4) = m + 5 * n + 4 by omega]
    omega

end Ruliology.CellularAutomata.Rule30DiagonalWaits
