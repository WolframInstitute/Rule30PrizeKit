module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30RightWall
public import Ruliology.CellularAutomata.Rule30WedgeParity
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Backward right-edge Lucas ANF and five-step periodic diagonal recoil for Rule 30

Three theorems concern Rule 30 in moving coordinates. At the right edge we
reconstruct earlier rows. Along left-moving diagonals we bound the wait for a black cell.

1. Backward right-edge uniqueness and exact Lucas top-monomial ANF:
   `Rule30RightWall.previous` inverts `Rule30RightWall.step`. Its `s`-fold iterate is
   `Rule30RightWall.previousN s`. Any two right-edge rows `e₁, e₂` with `e₁ 0 = e₂ 0`
   that satisfy the same backward-shrinking boundary values `previousN (B - j / 2) e j = target j`
   for `1 ≤ j ≤ B` agree on all indices `0 ≤ j ≤ B` (`east_half_unique`). Summing over variables
   `1, …, j - 2` via `Rule30WedgeParity.psum` with bit `0` black and all bits above `j - 2` white defines the top-monomial
   algebraic normal form coefficient `anfTop s j`. It satisfies the two-term Pascal recurrence
   `anfTop (s + 2) j = xor (anfTop (s + 1) (j - 2)) (anfTop s j)` for `j ≥ 5` and equals the exact
   modulo-2 binomial coefficient `Rule30MahlerLucasEastAlgebra.binom2 (s + k) (2 * k - 1)` for even
   `j = 2 * k` and `binom2 (s + k - 1) (2 * k)` for odd `j = 2 * k + 1` (`s ≥ 1`, `k ≥ 2`), giving
   `anfTop (m + 1) (2 * m + 1) = true` and `anfTop m (2 * m) = false` for all `m ≥ 2`
   (`east_lucas_anf`).

2. Five-step recoil bound on periodic Rule 30 diagonal trajectories:
   For `P ≥ 4`, let each diagonal be `P`-periodic in time and contain a black cell. Assume
   `b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)` with wait times
   `1 ≤ w m ≤ P` as defined by `PeriodicDiagTraj`. Every adjacent pair
   obeys `w m + w (m + 1) ≤ 2 * P - 1`, every five consecutive wait times obey
   `w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2`, and every `L`-periodic wait
   sequence obeys `5 * waitSum w 0 L ≤ L * (3 * P + 2)` (`periodic_diagonal_recoil_five`).

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastLucasAnfAndRecoilFive

set_option autoImplicit false

open Rule30Jen (rule)
open Rule30RightWall (previous previousN)
open Rule30WedgeParity (upd upd_same upd_other upd_comm psum psum_xor Indep psum_indep psum_const)
open Rule30MahlerLucasEastAlgebra (binom2 subset_bits pascal degree_outside diagonal_unit basis_period)

/-! ### Part 1: Backward right-edge uniqueness and exact Lucas top-monomial ANF -/

/-- Top-monomial ANF coefficient of `Rule30RightWall.previousN s (upd e 0 true) j` over
variables `1, ..., j - 2` (with variables above `j - 2` fixed to `false`). -/
def anfTop (s j : Nat) : Bool :=
  psum 1 (j - 2) (fun e => Rule30RightWall.previousN s (upd e 0 true) j)

private theorem previous_dep_le (p₁ p₂ : Nat → Bool) :
    ∀ j, (∀ i, i ≤ j → p₁ i = p₂ i) → previous p₁ j = previous p₂ j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro h
    cases j with
    | zero => exact h 0 (Nat.le_refl 0)
    | succ j' =>
      cases j' with
      | zero =>
        simp only [previous]
        rw [h 1 (by omega), h 0 (by omega)]
      | succ j'' =>
        simp only [previous]
        rw [h (j'' + 2) (by omega),
            ih (j'' + 1) (by omega) (fun i hi => h i (by omega)),
            ih j'' (by omega) (fun i hi => h i (by omega))]

private theorem previousN_dep_le (s : Nat) :
    ∀ (j : Nat) (e₁ e₂ : Nat → Bool),
      (∀ i, i ≤ j → e₁ i = e₂ i) → previousN s e₁ j = previousN s e₂ j := by
  induction s with
  | zero =>
    intro j e₁ e₂ h
    exact h j (Nat.le_refl j)
  | succ s ih =>
    intro j e₁ e₂ h
    exact previous_dep_le _ _ j (fun i hi => ih i e₁ e₂ (fun k hk => h k (by omega)))

private theorem previous_linear_last (p₁ p₂ : Nat → Bool) (j : Nat) (hj : 1 ≤ j)
    (h : ∀ i, i < j → p₁ i = p₂ i) :
    xor (previous p₁ j) (previous p₂ j) = xor (p₁ j) (p₂ j) := by
  cases j with
  | zero => omega
  | succ j' =>
    cases j' with
    | zero =>
      simp only [previous]
      rw [h 0 (by omega)]
      cases p₁ 1 <;> cases p₂ 1 <;> cases p₂ 0 <;> rfl
    | succ j'' =>
      simp only [previous]
      have h1 := previous_dep_le p₁ p₂ (j'' + 1) (fun i hi => h i (by omega))
      have h0 := previous_dep_le p₁ p₂ j'' (fun i hi => h i (by omega))
      rw [h1, h0]
      cases p₁ (j'' + 2) <;> cases p₂ (j'' + 2) <;>
        cases (previous p₂ (j'' + 1) || previous p₂ j'') <;> rfl

private theorem previousN_linear_last (s : Nat) :
    ∀ (j : Nat) (e₁ e₂ : Nat → Bool),
      1 ≤ j → (∀ i, i < j → e₁ i = e₂ i) →
      xor (previousN s e₁ j) (previousN s e₂ j) = xor (e₁ j) (e₂ j) := by
  induction s with
  | zero =>
    intro j e₁ e₂ _ _
    rfl
  | succ s ih =>
    intro j e₁ e₂ hj h
    have hstep := previous_linear_last (Rule30RightWall.previousN s e₁) (Rule30RightWall.previousN s e₂) j hj
      (fun i hi => previousN_dep_le s i e₁ e₂ (fun k hk => h k (by omega)))
    rw [Rule30RightWall.previousN, Rule30RightWall.previousN, hstep]
    exact ih j e₁ e₂ hj h

/-- Uniqueness of the backward-shrinking right-edge boundary system for all `B : Nat`:
any two right-edge rows `e₁, e₂` with `e₁ 0 = e₂ 0` satisfying
`Rule30RightWall.previousN (B - j / 2) e j = target j` for all `1 ≤ j ≤ B` agree on `0 ≤ j ≤ B`. -/
theorem east_half_unique (B : Nat) (target : Nat → Bool) (e₁ e₂ : Nat → Bool)
    (h0 : e₁ 0 = e₂ 0)
    (h₁ : ∀ j, 1 ≤ j → j ≤ B → Rule30RightWall.previousN (B - j / 2) e₁ j = target j)
    (h₂ : ∀ j, 1 ≤ j → j ≤ B → Rule30RightWall.previousN (B - j / 2) e₂ j = target j) :
    ∀ j, j ≤ B → e₁ j = e₂ j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjB
    cases j with
    | zero => exact h0
    | succ j' =>
      have hlin := previousN_linear_last (B - (j' + 1) / 2) (j' + 1) e₁ e₂ (by omega)
        (fun i hi => ih i hi (by omega))
      rw [h₁ (j' + 1) (by omega) hjB, h₂ (j' + 1) (by omega) hjB] at hlin
      cases h1v : e₁ (j' + 1) <;> cases h2v : e₂ (j' + 1) <;> simp [h1v, h2v] at hlin ⊢

private theorem binom2_pascal2 (n r : Nat) :
    binom2 (n + 2) (r + 2) = xor (binom2 n r) (binom2 n (r + 2)) := by
  rw [pascal (n + 1) (r + 1), pascal n (r + 1), pascal n r]
  cases binom2 n (r + 2) <;> cases binom2 n (r + 1) <;> cases binom2 n r <;> rfl

private theorem binom2_pred_even (m : Nat) (hm : 1 ≤ m) :
    binom2 (2 * m) (2 * m - 1) = false := by
  cases hb : binom2 (2 * m) (2 * m - 1)
  · rfl
  · have h0 := (subset_bits (2 * m) (2 * m - 1)).mp hb 0
      (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))
    have hev := Nat.mod_two_eq_zero_iff_testBit_zero.mp (show (2 * m) % 2 = 0 by omega)
    rw [hev] at h0
    exact absurd h0 (by decide)

private theorem psum1_congr (m : Nat) (f g : (Nat → Bool) → Bool)
    (h : ∀ e, e 0 = false → (∀ i, m < i → e i = false) → f e = g e) :
    psum 1 m f = psum 1 m g := by
  induction m generalizing f g with
  | zero => exact h (fun _ => false) rfl (fun _ _ => rfl)
  | succ m ih =>
    simp only [psum]
    have h0 : psum 1 m (fun e => f (upd e (1 + m) false)) =
              psum 1 m (fun e => g (upd e (1 + m) false)) := by
      apply ih
      intro e h0e he
      apply h
      · rw [upd_other e (by omega)]; exact h0e
      · intro i hi
        rw [upd_other e (by omega)]
        exact he i (by omega)
    have h1 : psum 1 m (fun e => f (upd e (1 + m) true)) =
              psum 1 m (fun e => g (upd e (1 + m) true)) := by
      apply ih
      intro e h0e he
      apply h
      · rw [upd_other e (by omega)]; exact h0e
      · intro i hi
        rw [upd_other e (by omega)]
        exact he i (by omega)
    rw [h0, h1]

private theorem previousN_shift (s : Nat) (x : Nat → Bool) :
    previousN (s + 1) x = previousN s (previous x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show previous (previousN (s + 1) x) = previous (previousN s (previous x))
    rw [ih]

private def phi1 (e : Nat → Bool) : Nat → Bool :=
  previous (upd e 0 true)

private theorem phi1_zero (e : Nat → Bool) : phi1 e 0 = true := by
  simp [phi1, previous, upd]

private theorem upd_phi1_zero (e : Nat → Bool) : upd (phi1 e) 0 true = phi1 e := by
  funext i
  cases i with
  | zero => simp [upd, phi1_zero]
  | succ i' => rw [upd_other _ (by omega)]

private theorem previousN_upd_shift (s j : Nat) (e : Nat → Bool) :
    previousN (s + 1) (upd e 0 true) j = previousN s (phi1 e) j := by
  rw [previousN_shift]
  rfl

private theorem psum1_phi1 (m : Nat) (f : (Nat → Bool) → Bool)
    (hdep : ∀ e₁ e₂, e₁ 0 = true → e₂ 0 = true →
      (∀ i, 1 ≤ i → i ≤ m → e₁ i = e₂ i) → f e₁ = f e₂) :
    psum 1 m (fun e => f (phi1 e)) = psum 1 m (fun e => f (upd e 0 true)) := by
  induction m generalizing f with
  | zero =>
    simp only [psum]
    exact hdep _ _ (phi1_zero _) (upd_same _ 0 true) (fun _ h1 h2 => by omega)
  | succ m ih =>
    simp only [psum]
    have hpair : ∀ e : Nat → Bool,
        xor (f (phi1 (upd e (1 + m) false))) (f (phi1 (upd e (1 + m) true))) =
        xor (f (upd (phi1 e) (1 + m) false)) (f (upd (phi1 e) (1 + m) true)) := by
      intro e
      let ef := upd e (1 + m) false
      let et := upd e (1 + m) true
      have hpre_f : ∀ i, 1 ≤ i → i ≤ m → phi1 ef i = phi1 e i := fun i h1 h2 =>
        previous_dep_le (upd ef 0 true) (upd e 0 true) i (fun k hk => by
          cases k with
          | zero => simp [upd]
          | succ k' =>
            rw [upd_other _ (by omega), upd_other _ (by omega)]
            exact upd_other e (by omega) false)
      have hpre_t : ∀ i, 1 ≤ i → i ≤ m → phi1 et i = phi1 e i := fun i h1 h2 =>
        previous_dep_le (upd et 0 true) (upd e 0 true) i (fun k hk => by
          cases k with
          | zero => simp [upd]
          | succ k' =>
            rw [upd_other _ (by omega), upd_other _ (by omega)]
            exact upd_other e (by omega) true)
      have hlin := previous_linear_last (upd ef 0 true) (upd et 0 true) (1 + m) (by omega) (fun k hk => by
        cases k with
        | zero => simp [upd]
        | succ k' =>
          rw [upd_other _ (by omega), upd_other _ (by omega)]
          dsimp only [ef, et]
          rw [upd_other e (by omega) false, upd_other e (by omega) true])
      have hflip : xor (phi1 ef (1 + m)) (phi1 et (1 + m)) = true := by
        show xor (previous (upd ef 0 true) (1 + m)) (previous (upd et 0 true) (1 + m)) = true
        rw [hlin, upd_other _ (by omega), upd_other _ (by omega)]
        simp [ef, et, upd]
      have h0f : upd (phi1 e) (1 + m) false 0 = true := by
        rw [upd_other _ (by omega)]; exact phi1_zero e
      have h0t : upd (phi1 e) (1 + m) true 0 = true := by
        rw [upd_other _ (by omega)]; exact phi1_zero e
      cases hv : phi1 ef (1 + m)
      · have hvt : phi1 et (1 + m) = true := by
          rw [hv] at hflip; cases h2 : phi1 et (1 + m) <;> simp_all
        have h1 := hdep (phi1 ef) (upd (phi1 e) (1 + m) false) (phi1_zero ef) h0f (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; rw [upd_same, hv]
          · rw [upd_other _ heq]; exact hpre_f i h1 (by omega))
        have h2 := hdep (phi1 et) (upd (phi1 e) (1 + m) true) (phi1_zero et) h0t (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; rw [upd_same, hvt]
          · rw [upd_other _ heq]; exact hpre_t i h1 (by omega))
        rw [h1, h2]
      · have hvt : phi1 et (1 + m) = false := by
          rw [hv] at hflip; cases h2 : phi1 et (1 + m) <;> simp_all
        have h1 := hdep (phi1 ef) (upd (phi1 e) (1 + m) true) (phi1_zero ef) h0t (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; rw [upd_same, hv]
          · rw [upd_other _ heq]; exact hpre_f i h1 (by omega))
        have h2 := hdep (phi1 et) (upd (phi1 e) (1 + m) false) (phi1_zero et) h0f (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; rw [upd_same, hvt]
          · rw [upd_other _ heq]; exact hpre_t i h1 (by omega))
        rw [h1, h2, Bool.xor_comm]
    rw [← psum_xor]
    have hcongr : psum 1 m (fun e => xor (f (phi1 (upd e (1 + m) false))) (f (phi1 (upd e (1 + m) true)))) =
        psum 1 m (fun e => xor (f (upd (phi1 e) (1 + m) false)) (f (upd (phi1 e) (1 + m) true))) :=
      psum1_congr m _ _ (fun e _ _ => hpair e)
    rw [hcongr, psum_xor]
    have ih0 := ih (fun e => f (upd e (1 + m) false)) (fun e₁ e₂ h0₁ h0₂ h =>
      hdep _ _ (by rw [upd_other _ (by omega)]; exact h0₁) (by rw [upd_other _ (by omega)]; exact h0₂)
        (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; simp [upd]
          · rw [upd_other _ heq, upd_other _ heq]; exact h i h1 (by omega)))
    have ih1 := ih (fun e => f (upd e (1 + m) true)) (fun e₁ e₂ h0₁ h0₂ h =>
      hdep _ _ (by rw [upd_other _ (by omega)]; exact h0₁) (by rw [upd_other _ (by omega)]; exact h0₂)
        (fun i h1 h2 => by
          by_cases heq : i = 1 + m
          · subst heq; simp [upd]
          · rw [upd_other _ heq, upd_other _ heq]; exact h i h1 (by omega)))
    rw [ih0, ih1]
    have hc0 : psum 1 m (fun e => f (upd (upd e 0 true) (1 + m) false)) =
               psum 1 m (fun e => f (upd (upd e (1 + m) false) 0 true)) :=
      psum1_congr m _ _ (fun e _ _ => by rw [upd_comm e (by omega : 0 ≠ 1 + m)])
    have hc1 : psum 1 m (fun e => f (upd (upd e 0 true) (1 + m) true)) =
               psum 1 m (fun e => f (upd (upd e (1 + m) true) 0 true)) :=
      psum1_congr m _ _ (fun e _ _ => by rw [upd_comm e (by omega : 0 ≠ 1 + m)])
    rw [hc0, hc1]

private def derivPrev : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => false
  | s + 1, j, e => xor (derivPrev s j e) (!(previousN (s + 1) e (j - 2)))

private theorem previousN_derivPrev (s j : Nat) (hj : 2 ≤ j) (e : Nat → Bool) :
    xor (previousN s (upd e (j - 1) true) j) (previousN s (upd e (j - 1) false) j) =
    derivPrev s j e := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  induction s with
  | zero =>
    simp [previousN, derivPrev, upd]
  | succ s ih =>
    simp only [previousN, derivPrev, show j' + 2 - 2 = j' by omega]
    let et := upd e (j' + 1) true
    let ef := upd e (j' + 1) false
    have h0t : previousN (s + 1) et j' = previousN (s + 1) e j' :=
      previousN_dep_le (s + 1) j' et e (fun i hi => upd_other e (by omega) true)
    have h0f : previousN (s + 1) ef j' = previousN (s + 1) e j' :=
      previousN_dep_le (s + 1) j' ef e (fun i hi => upd_other e (by omega) false)
    have hlin := previousN_linear_last (s + 1) (j' + 1) et ef (by omega)
      (fun i hi => by dsimp only [et, ef]; rw [upd_other e (by omega) true, upd_other e (by omega) false])
    have hflip : xor (previousN (s + 1) et (j' + 1)) (previousN (s + 1) ef (j' + 1)) = true := by
      simpa [et, ef, upd] using hlin
    have hprev_eq : ∀ y, previous (previousN s y) (j' + 2) =
        xor (previousN s y (j' + 2))
            (previous (previousN s y) (j' + 1) || previous (previousN s y) j') :=
      fun _ => rfl
    rw [hprev_eq, hprev_eq]
    have het_sub : j' + 2 - 1 = j' + 1 := by omega
    rw [het_sub] at ih ⊢
    change xor (xor (previousN s et (j' + 2)) (previousN (s + 1) et (j' + 1) || previousN (s + 1) et j'))
               (xor (previousN s ef (j' + 2)) (previousN (s + 1) ef (j' + 1) || previousN (s + 1) ef j')) =
           xor (derivPrev s (j' + 2) e) (!(previousN (s + 1) e j'))
    rw [h0t, h0f]
    have hih : xor (previousN s et (j' + 2)) (previousN s ef (j' + 2)) = derivPrev s (j' + 2) e := ih
    cases ha : previousN s et (j' + 2) <;> cases hb : previousN s ef (j' + 2) <;>
    cases hc : previousN (s + 1) et (j' + 1) <;> cases hd : previousN (s + 1) ef (j' + 1) <;>
    cases he : previousN (s + 1) e j' <;> simp_all

private theorem psum1_peel2 (k : Nat) (f : (Nat → Bool) → Bool) :
    psum 1 (k + 2) f =
      psum 1 k (fun e =>
        xor (xor (f (upd (upd e (k + 1) false) (k + 2) false))
                 (f (upd (upd e (k + 1) true) (k + 2) false)))
            (xor (f (upd (upd e (k + 1) false) (k + 2) true))
                 (f (upd (upd e (k + 1) true) (k + 2) true)))) := by
  have h1 : psum 1 (k + 2) f =
      xor (psum 1 (k + 1) (fun e => f (upd e (1 + (k + 1)) false)))
          (psum 1 (k + 1) (fun e => f (upd e (1 + (k + 1)) true))) := rfl
  have h2 : psum 1 (k + 1) (fun e => f (upd e (1 + (k + 1)) false)) =
      xor (psum 1 k (fun e => f (upd (upd e (1 + k) false) (1 + (k + 1)) false)))
          (psum 1 k (fun e => f (upd (upd e (1 + k) true) (1 + (k + 1)) false))) := rfl
  have h3 : psum 1 (k + 1) (fun e => f (upd e (1 + (k + 1)) true)) =
      xor (psum 1 k (fun e => f (upd (upd e (1 + k) false) (1 + (k + 1)) true)))
          (psum 1 k (fun e => f (upd (upd e (1 + k) true) (1 + (k + 1)) true))) := rfl
  rw [h1, h2, h3, ← psum_xor, ← psum_xor, ← psum_xor]
  rw [show 1 + k = k + 1 by omega, show 1 + (k + 1) = k + 2 by omega]

private theorem psum1_or_and_previousN (r j : Nat) (hj : 5 ≤ j) :
    psum 1 (j - 2) (fun y => (y (j - 2) || y (j - 3)) && previousN r (upd y 0 true) (j - 2)) =
      anfTop r (j - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 5 := ⟨j - 5, by omega⟩
  simp only [anfTop, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
             show m + 3 - 2 = m + 1 by omega]
  rw [psum1_peel2 (m + 1)]
  refine psum1_congr (m + 1) _ _ (fun e _ he => ?_)
  let e00 := upd (upd e (m + 2) false) (m + 3) false
  let e01 := upd (upd e (m + 2) false) (m + 3) true
  let e10 := upd (upd e (m + 2) true) (m + 3) false
  let e11 := upd (upd e (m + 2) true) (m + 3) true
  have h10_11 : xor (previousN r (upd e10 0 true) (m + 3)) (previousN r (upd e11 0 true) (m + 3)) = true := by
    have hlin := previousN_linear_last r (m + 3) (upd e10 0 true) (upd e11 0 true) (by omega) (fun i hi => by
      cases i with
      | zero => simp [upd]
      | succ i' =>
        rw [upd_other _ (by omega), upd_other _ (by omega)]
        dsimp only [e10, e11]
        rw [upd_other _ (by omega : i' + 1 ≠ m + 3), upd_other _ (by omega : i' + 1 ≠ m + 3)])
    rw [hlin, upd_other _ (by omega), upd_other _ (by omega)]
    simp [e10, e11, upd]
  have h00_01 : xor (previousN r (upd e00 0 true) (m + 3)) (previousN r (upd e01 0 true) (m + 3)) = true := by
    have hlin := previousN_linear_last r (m + 3) (upd e00 0 true) (upd e01 0 true) (by omega) (fun i hi => by
      cases i with
      | zero => simp [upd]
      | succ i' =>
        rw [upd_other _ (by omega), upd_other _ (by omega)]
        dsimp only [e00, e01]
        rw [upd_other _ (by omega : i' + 1 ≠ m + 3), upd_other _ (by omega : i' + 1 ≠ m + 3)])
    rw [hlin, upd_other _ (by omega), upd_other _ (by omega)]
    simp [e00, e01, upd]
  have heq00 : previousN r (upd e00 0 true) (m + 3) = previousN r (upd e 0 true) (m + 3) :=
    previousN_dep_le r (m + 3) (upd e00 0 true) (upd e 0 true) (fun i _ => by
      cases i with
      | zero => simp [upd]
      | succ i' =>
        rw [upd_other _ (by omega), upd_other _ (by omega)]
        dsimp only [e00]
        by_cases h3 : i' + 1 = m + 3
        · rw [h3, upd_same, he (m + 3) (by omega)]
        · rw [upd_other _ h3]
          by_cases h2 : i' + 1 = m + 2
          · rw [h2, upd_same, he (m + 2) (by omega)]
          · rw [upd_other _ h2])
  have hvals : e00 (m + 3) = false ∧ e00 (m + 2) = false ∧
               e10 (m + 3) = false ∧ e10 (m + 2) = true ∧
               e01 (m + 3) = true ∧ e01 (m + 2) = false ∧
               e11 (m + 3) = true ∧ e11 (m + 2) = true := by
    simp [e00, e01, e10, e11, upd]
  change xor (xor ((e00 (m + 3) || e00 (m + 2)) && previousN r (upd e00 0 true) (m + 3))
                  ((e10 (m + 3) || e10 (m + 2)) && previousN r (upd e10 0 true) (m + 3)))
             (xor ((e01 (m + 3) || e01 (m + 2)) && previousN r (upd e01 0 true) (m + 3))
                  ((e11 (m + 3) || e11 (m + 2)) && previousN r (upd e11 0 true) (m + 3))) =
         previousN r (upd e 0 true) (m + 3)
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1,
      hvals.2.2.2.2.1, hvals.2.2.2.2.2.1, hvals.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2, ← heq00]
  cases h00 : previousN r (upd e00 0 true) (m + 3) <;>
  cases h01 : previousN r (upd e01 0 true) (m + 3) <;>
  cases h10 : previousN r (upd e10 0 true) (m + 3) <;>
  cases h11 : previousN r (upd e11 0 true) (m + 3) <;> simp_all

private def sumAnfPrev : Nat → Nat → Bool
  | 0, _ => false
  | s + 1, j => xor (sumAnfPrev s j) (anfTop (s + 1) j)

private theorem anfTop_cumul (s j : Nat) (hj : 5 ≤ j) :
    anfTop (s + 1) j = xor (anfTop s j) (sumAnfPrev s (j - 2)) := by
  unfold anfTop
  have h1 : psum 1 (j - 2) (fun e => previousN (s + 1) (upd e 0 true) j) =
            psum 1 (j - 2) (fun e => previousN s (phi1 e) j) :=
    psum1_congr (j - 2) _ _ (fun e _ _ => previousN_upd_shift s j e)
  rw [h1]
  have hphi_w : ∀ e : Nat → Bool, e 0 = false → (∀ i, j - 2 < i → e i = false) →
      previousN s (phi1 e) j =
        xor (phi1 e (j - 2) || phi1 e (j - 3))
          (xor (previousN s (upd (upd (phi1 e) j false) (j - 1) false) j)
               ((phi1 e (j - 2) || phi1 e (j - 3)) && derivPrev s j (phi1 e))) := by
    intro e _ he
    let w := phi1 e (j - 2) || phi1 e (j - 3)
    have hjm1 : phi1 e (j - 1) = w := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 5 := ⟨j - 5, by omega⟩
      have hz : upd e 0 true (j' + 4) = false := by
        rw [upd_other e (by omega)]; exact he (j' + 4) (by omega)
      show previous (upd e 0 true) (j' + 4) =
           (previous (upd e 0 true) (j' + 3) || previous (upd e 0 true) (j' + 2))
      rw [previous, hz, Bool.false_xor]
    have hj0 : phi1 e j = w := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 5 := ⟨j - 5, by omega⟩
      have hz1 : upd e 0 true (j' + 5) = false := by
        rw [upd_other e (by omega)]; exact he (j' + 5) (by omega)
      have hz2 : upd e 0 true (j' + 4) = false := by
        rw [upd_other e (by omega)]; exact he (j' + 4) (by omega)
      show previous (upd e 0 true) (j' + 5) =
           (previous (upd e 0 true) (j' + 3) || previous (upd e 0 true) (j' + 2))
      rw [previous, previous, hz1, hz2, Bool.false_xor, Bool.false_xor]
      cases previous (upd e 0 true) (j' + 3) <;>
      cases previous (upd e 0 true) (j' + 2) <;> rfl
    let y0 := upd (phi1 e) j false
    let y00 := upd y0 (j - 1) false
    let y01 := upd y0 (j - 1) true
    have hlin_j := previousN_linear_last s j (phi1 e) y0 (by omega)
      (fun i hi => (upd_other (phi1 e) (by omega) false).symm)
    have hstep_j : previousN s (phi1 e) j = xor w (previousN s y0 j) := by
      have hy0j : y0 j = false := upd_same (phi1 e) j false
      have hlj : xor (previousN s (phi1 e) j) (previousN s y0 j) = w := by
        rw [hlin_j, hj0, hy0j, Bool.xor_false]
      cases ha : previousN s (phi1 e) j <;> cases hb : previousN s y0 j <;> cases hw' : w <;>
        rw [ha, hb, hw'] at hlj <;> first | rfl | exact absurd hlj (by decide)
    rw [hstep_j]
    have hd := previousN_derivPrev s j (by omega) y0
    have hd_eq : derivPrev s j y0 = derivPrev s j (phi1 e) := by
      clear h1 hstep_j hlin_j hd
      induction s with
      | zero => rfl
      | succ s' ihs =>
        simp only [derivPrev]
        rw [ihs]
        have heq := previousN_dep_le (s' + 1) (j - 2) y0 (phi1 e)
          (fun i hi => upd_other (phi1 e) (by omega) false)
        rw [heq]
    rw [hd_eq] at hd
    cases hw : w
    · have hy0_eq : previousN s y0 j = previousN s y00 j :=
        previousN_dep_le s j y0 y00 (fun i _ => by
          dsimp only [y00]
          by_cases h2 : i = j - 1
          · rw [h2, upd_same, show y0 (j - 1) = phi1 e (j - 1) from upd_other _ (by omega) false, hjm1, hw]
          · exact (upd_other y0 h2 false).symm)
      change xor false (previousN s y0 j) =
             xor w (xor (previousN s y00 j) (w && derivPrev s j (phi1 e)))
      rw [hw, hy0_eq]; simp
    · have hy0_eq : previousN s y0 j = previousN s y01 j :=
        previousN_dep_le s j y0 y01 (fun i _ => by
          dsimp only [y01]
          by_cases h2 : i = j - 1
          · rw [h2, upd_same, show y0 (j - 1) = phi1 e (j - 1) from upd_other _ (by omega) false, hjm1, hw]
          · exact (upd_other y0 h2 true).symm)
      change xor true (previousN s y0 j) =
             xor w (xor (previousN s y00 j) (w && derivPrev s j (phi1 e)))
      rw [hw, hy0_eq]
      have hd' : xor (previousN s y01 j) (previousN s y00 j) = derivPrev s j (phi1 e) := hd
      cases ha : previousN s y01 j <;> cases hb : previousN s y00 j <;>
        cases hc : derivPrev s j (phi1 e) <;>
        rw [ha, hb, hc] at hd' <;> first | rfl | exact absurd hd' (by decide)
  rw [psum1_congr (j - 2) _ _ hphi_w]
  have hbi := psum1_phi1 (j - 2)
    (fun y => xor (y (j - 2) || y (j - 3))
      (xor (previousN s (upd (upd y j false) (j - 1) false) j)
           ((y (j - 2) || y (j - 3)) && derivPrev s j y)))
    (fun y₁ y₂ h0₁ h0₂ h => by
      have hall : ∀ i, i ≤ j - 2 → y₁ i = y₂ i := fun i hi => by
        cases i with
        | zero => exact h0₁.trans h0₂.symm
        | succ i' => exact h (i' + 1) (by omega) hi
      have h1' : y₁ (j - 2) = y₂ (j - 2) := hall (j - 2) (Nat.le_refl _)
      have h2' : y₁ (j - 3) = y₂ (j - 3) := hall (j - 3) (by omega)
      have h3' : previousN s (upd (upd y₁ j false) (j - 1) false) j =
                 previousN s (upd (upd y₂ j false) (j - 1) false) j :=
        previousN_dep_le s j _ _ (fun i hi => by
          by_cases hb : i = j - 1
          · subst hb; simp [upd]
          · by_cases ha : i = j
            · subst ha; rw [upd_other _ hb, upd_other _ hb, upd_same, upd_same]
            · rw [upd_other _ hb, upd_other _ hb, upd_other _ ha, upd_other _ ha]
              exact hall i (by omega))
      have h4' : derivPrev s j y₁ = derivPrev s j y₂ := by
        have haux : ∀ r, derivPrev r j y₁ = derivPrev r j y₂ := by
          intro r; induction r with
          | zero => rfl
          | succ r' ihr => simp only [derivPrev, previousN_dep_le (r' + 1) (j - 2) y₁ y₂ hall]; rw [ihr]
        exact haux s
      rw [h1', h2', h3', h4'])
  rw [hbi, psum_xor, psum_xor]
  have hw_zero : psum 1 (j - 2) (fun y => upd y 0 true (j - 2) || upd y 0 true (j - 3)) = false := by
    apply psum_indep 1 (j - 2) 1 _ (Nat.le_refl 1) (by omega)
    intro y b
    dsimp only
    rw [upd_other _ (by omega : j - 2 ≠ 0), upd_other _ (by omega : j - 3 ≠ 0),
        upd_other _ (by omega : j - 2 ≠ 0), upd_other _ (by omega : j - 3 ≠ 0),
        upd_other y (by omega : j - 2 ≠ 1), upd_other y (by omega : j - 3 ≠ 1)]
  have hmid : psum 1 (j - 2) (fun y => previousN s (upd (upd (upd y 0 true) j false) (j - 1) false) j) =
              psum 1 (j - 2) (fun y => previousN s (upd y 0 true) j) :=
    psum1_congr (j - 2) _ _ (fun y _ hy => previousN_dep_le s j _ _ (fun i _ => by
      by_cases hb : i = j - 1
      · rw [hb, upd_same, upd_other y (by omega : j - 1 ≠ 0)]
        exact (hy (j - 1) (by omega)).symm
      · by_cases ha : i = j
        · rw [ha, upd_other _ (by omega : j ≠ j - 1), upd_same, upd_other y (by omega : j ≠ 0)]
          exact (hy j (by omega)).symm
        · rw [upd_other _ hb, upd_other _ ha]))
  have hder : psum 1 (j - 2) (fun y =>
      (upd y 0 true (j - 2) || upd y 0 true (j - 3)) && derivPrev s j (upd y 0 true)) =
      sumAnfPrev s (j - 2) := by
    clear h1 hphi_w hbi hmid
    induction s with
    | zero =>
      simp only [derivPrev, Bool.and_false, sumAnfPrev]
      rw [show j - 2 = (j - 3) + 1 by omega]
      exact psum_const 1 (j - 3) false
    | succ s' ihs =>
      simp only [derivPrev, sumAnfPrev]
      have hdist : psum 1 (j - 2) (fun y =>
          (upd y 0 true (j - 2) || upd y 0 true (j - 3)) &&
            xor (derivPrev s' j (upd y 0 true)) (!(previousN (s' + 1) (upd y 0 true) (j - 2)))) =
          xor (psum 1 (j - 2) (fun y =>
                (upd y 0 true (j - 2) || upd y 0 true (j - 3)) && derivPrev s' j (upd y 0 true)))
              (xor (psum 1 (j - 2) (fun y => upd y 0 true (j - 2) || upd y 0 true (j - 3)))
                   (psum 1 (j - 2) (fun y =>
                     (upd y 0 true (j - 2) || upd y 0 true (j - 3)) &&
                       previousN (s' + 1) (upd y 0 true) (j - 2)))) := by
        rw [← psum_xor, ← psum_xor]
        apply psum1_congr (j - 2)
        intro y _ _
        cases (upd y 0 true (j - 2) || upd y 0 true (j - 3)) <;>
        cases derivPrev s' j (upd y 0 true) <;>
        cases previousN (s' + 1) (upd y 0 true) (j - 2) <;> rfl
      have hstrip : psum 1 (j - 2) (fun y =>
          (upd y 0 true (j - 2) || upd y 0 true (j - 3)) &&
            previousN (s' + 1) (upd y 0 true) (j - 2)) =
          psum 1 (j - 2) (fun y => (y (j - 2) || y (j - 3)) && previousN (s' + 1) (upd y 0 true) (j - 2)) :=
        psum1_congr (j - 2) _ _ (fun y _ _ => by
          rw [upd_other y (by omega : j - 2 ≠ 0), upd_other y (by omega : j - 3 ≠ 0)])
      rw [hdist, ihs, hw_zero, Bool.false_xor, hstrip, psum1_or_and_previousN (s' + 1) j hj]
  rw [hw_zero, hmid, hder, Bool.false_xor]

private theorem anfTop_pascal (s j : Nat) (hj : 5 ≤ j) :
    anfTop (s + 2) j = xor (anfTop (s + 1) (j - 2)) (anfTop s j) := by
  have h1 := anfTop_cumul (s + 1) j hj
  have h2 := anfTop_cumul s j hj
  simp only [sumAnfPrev] at h1
  rw [h1, h2]
  cases anfTop s j <;> cases sumAnfPrev s (j - 2) <;> cases anfTop (s + 1) (j - 2) <;> rfl

private theorem previousN_0_true (s : Nat) (e : Nat → Bool) :
    previousN s (upd e 0 true) 0 = true := by
  induction s with
  | zero => simp [previousN, upd]
  | succ s ih => exact ih

private theorem previousN_3_period4 (s : Nat) (e : Nat → Bool) :
    previousN (s + 4) (upd e 0 true) 3 = previousN s (upd e 0 true) 3 := by
  have h0 : ∀ r, previousN r (upd e 0 true) 0 = true := fun r => previousN_0_true r e
  have hstep : ∀ u3 u2 u1 : Bool,
      let u1_1 := xor u1 true; let u2_1 := xor u2 (u1_1 || true); let u3_1 := xor u3 (u2_1 || u1_1)
      let u1_2 := xor u1_1 true; let u2_2 := xor u2_1 (u1_2 || true); let u3_2 := xor u3_1 (u2_2 || u1_2)
      let u1_3 := xor u1_2 true; let u2_3 := xor u2_2 (u1_3 || true); let u3_3 := xor u3_2 (u2_3 || u1_3)
      let u1_4 := xor u1_3 true; let u2_4 := xor u2_3 (u1_4 || true); let u3_4 := xor u3_3 (u2_4 || u1_4)
      u3_4 = u3 := by
    intro u3 u2 u1; cases u3 <;> cases u2 <;> cases u1 <;> rfl
  simpa [previousN, previous, h0] using
    hstep (previousN s (upd e 0 true) 3) (previousN s (upd e 0 true) 2) (previousN s (upd e 0 true) 1)

private def delta4 (u3 u2 u1 : Bool) : Bool :=
  let u1_1 := xor u1 true; let u2_1 := xor u2 (u1_1 || true); let u3_1 := xor u3 (u2_1 || u1_1)
  let u1_2 := xor u1_1 true; let u2_2 := xor u2_1 (u1_2 || true); let u3_2 := xor u3_1 (u2_2 || u1_2)
  let u1_3 := xor u1_2 true; let u2_3 := xor u2_2 (u1_3 || true); let u3_3 := xor u3_2 (u2_3 || u1_3)
  let u1_4 := xor u1_3 true; let u2_4 := xor u2_3 (u1_4 || true); let u3_4 := xor u3_3 (u2_4 || u1_4)
  xor (xor (u3_1 || u2_1) (u3_2 || u2_2)) (xor (u3_3 || u2_3) (u3_4 || u2_4))

private theorem previousN_4_step4 (r : Nat) (e : Nat → Bool) :
    previousN (r + 4) (upd e 0 true) 4 =
      xor (previousN r (upd e 0 true) 4)
        (delta4 (previousN r (upd e 0 true) 3) (previousN r (upd e 0 true) 2) (previousN r (upd e 0 true) 1)) := by
  have h0 : ∀ s, previousN s (upd e 0 true) 0 = true := fun s => previousN_0_true s e
  have hcheck : ∀ u4 u3 u2 u1 : Bool,
      let u1_1 := xor u1 true; let u2_1 := xor u2 (u1_1 || true); let u3_1 := xor u3 (u2_1 || u1_1); let u4_1 := xor u4 (u3_1 || u2_1)
      let u1_2 := xor u1_1 true; let u2_2 := xor u2_1 (u1_2 || true); let u3_2 := xor u3_1 (u2_2 || u1_2); let u4_2 := xor u4_1 (u3_2 || u2_2)
      let u1_3 := xor u1_2 true; let u2_3 := xor u2_2 (u1_3 || true); let u3_3 := xor u3_2 (u2_3 || u1_3); let u4_3 := xor u4_2 (u3_3 || u2_3)
      let u1_4 := xor u1_3 true; let u2_4 := xor u2_3 (u1_4 || true); let u3_4 := xor u3_3 (u2_4 || u1_4); let u4_4 := xor u4_3 (u3_4 || u2_4)
      u4_4 = xor u4 (delta4 u3 u2 u1) := by
    intro u4 u3 u2 u1; cases u4 <;> cases u3 <;> cases u2 <;> cases u1 <;> rfl
  simpa [previousN, previous, h0] using
    hcheck (previousN r (upd e 0 true) 4) (previousN r (upd e 0 true) 3)
           (previousN r (upd e 0 true) 2) (previousN r (upd e 0 true) 1)

private theorem anfTop_base_j4 (s : Nat) (hs : 1 ≤ s) :
    anfTop s 4 = binom2 (s + 2) 3 := by
  have h0 : ∀ r e, previousN r (upd e 0 true) 0 = true := previousN_0_true
  have h1p : ∀ r e, previousN (r + 4) (upd e 0 true) 1 = previousN r (upd e 0 true) 1 := by
    intro r e
    simp only [previousN, previous, h0]
    cases previousN r (upd e 0 true) 1 <;> rfl
  have h2p : ∀ r e, previousN (r + 4) (upd e 0 true) 2 = previousN r (upd e 0 true) 2 := by
    intro r e
    simp only [previousN, previous, h0, Bool.or_true]
    cases previousN r (upd e 0 true) 2 <;> rfl
  have hdel_zero : ∀ r, psum 1 2 (fun e =>
      delta4 (previousN r (upd e 0 true) 3) (previousN r (upd e 0 true) 2) (previousN r (upd e 0 true) 1)) = false := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases hlt : r < 4
      · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · rw [show r = (r - 4) + 4 by omega]
        have heq : psum 1 2 (fun e =>
              delta4 (previousN (r - 4 + 4) (upd e 0 true) 3)
                     (previousN (r - 4 + 4) (upd e 0 true) 2)
                     (previousN (r - 4 + 4) (upd e 0 true) 1)) =
            psum 1 2 (fun e =>
              delta4 (previousN (r - 4) (upd e 0 true) 3)
                     (previousN (r - 4) (upd e 0 true) 2)
                     (previousN (r - 4) (upd e 0 true) 1)) :=
          psum1_congr 2 _ _ (fun e _ _ => by rw [previousN_3_period4, h2p, h1p])
        rw [heq, ih (r - 4) (by omega)]
  have hper : ∀ r, anfTop (r + 4) 4 = anfTop r 4 := by
    intro r
    unfold anfTop
    rw [psum1_congr 2 _ _ (fun e _ _ => previousN_4_step4 r e), psum_xor, hdel_zero r, Bool.xor_false]
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlt : s < 5
    · have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have := ih (s - 4) (by omega) (by omega)
      rw [show s = (s - 4) + 4 by omega, hper,
          show (s - 4) + 4 + 2 = ((s - 4) + 2) + 2 ^ 2 by omega,
          basis_period 2 ((s - 4) + 2) 3 (by decide)]
      exact this

private theorem anfTop_base_j5 (s : Nat) (hs : 1 ≤ s) :
    anfTop s 5 = binom2 (s + 1) 4 := by
  have h1 : ∀ r, anfTop (r + 2) 5 = xor (anfTop (r + 1) 3) (anfTop r 5) :=
    fun r => anfTop_pascal r 5 (by omega)
  have h3p : ∀ r, anfTop (r + 4) 3 = anfTop r 3 := by
    intro r; unfold anfTop; exact psum1_congr 1 _ _ (fun e _ _ => previousN_3_period4 r e)
  have h3val : ∀ r, anfTop r 3 = ((r % 4 == 2) || (r % 4 == 3)) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      by_cases hlt : r < 4
      · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · rw [show r = (r - 4) + 4 by omega, h3p, ih (r - 4) (by omega),
            show ((r - 4) + 4) % 4 = (r - 4) % 4 by omega]
  have hc2 : ∀ r, binom2 (r + 3) 4 = xor (binom2 (r + 1) 2) (binom2 (r + 1) 4) :=
    fun r => binom2_pascal2 (r + 1) 2
  have hc2val : ∀ n, binom2 n 2 = ((n % 4 == 2) || (n % 4 == 3)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < 4
      · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · rw [show n = (n - 4) + 2 ^ 2 by omega, basis_period 2 (n - 4) 2 (by decide),
            ih (n - 4) (by omega), show ((n - 4) + 2 ^ 2) % 4 = (n - 4) % 4 by omega]
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hlt : s < 3
    · have : s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [show s = (s - 2) + 2 by omega, h1 (s - 2), h3val,
          show (s - 2) + 2 + 1 = (s - 2) + 3 by omega, hc2 (s - 2), hc2val,
          ih (s - 2) (by omega) (by omega)]

private theorem anfTop_s0 (j : Nat) (hj : 4 ≤ j) : anfTop 0 j = false := by
  unfold anfTop
  apply psum_indep 1 (j - 2) 1 _ (Nat.le_refl 1) (by omega)
  intro e b
  simp only [previousN]
  rw [upd_other _ (by omega : j ≠ 0), upd_other _ (by omega : j ≠ 0), upd_other e (by omega : j ≠ 1)]

private theorem anfTop_s1 (j : Nat) (hj : 5 ≤ j) : anfTop 1 j = false := by
  have hc := anfTop_cumul 0 j hj
  simp only [sumAnfPrev, Bool.xor_false] at hc
  rw [hc, anfTop_s0 j (by omega)]

/-- Exact two-term Pascal recurrence and closed-form Lucas modulo-2 binomial formula for `anfTop`:
for `j ≥ 5`, `anfTop (s + 2) j = xor (anfTop (s + 1) (j - 2)) (anfTop s j)`;
for all `s ≥ 1` and `k ≥ 2`, `anfTop s (2 * k) = binom2 (s + k) (2 * k - 1)` and
`anfTop s (2 * k + 1) = binom2 (s + k - 1) (2 * k)`; and for all `m ≥ 2`,
`anfTop (m + 1) (2 * m + 1) = true` while `anfTop m (2 * m) = false`. -/
theorem east_lucas_anf :
    (∀ s j, 5 ≤ j → anfTop (s + 2) j = xor (anfTop (s + 1) (j - 2)) (anfTop s j)) ∧
    (∀ s k, 1 ≤ s → 2 ≤ k → anfTop s (2 * k) = binom2 (s + k) (2 * k - 1)) ∧
    (∀ s k, 1 ≤ s → 2 ≤ k → anfTop s (2 * k + 1) = binom2 (s + k - 1) (2 * k)) ∧
    (∀ m, 2 ≤ m → anfTop (m + 1) (2 * m + 1) = true) ∧
    (∀ m, 2 ≤ m → anfTop m (2 * m) = false) := by
  have hEven : ∀ k s, 2 ≤ k → 1 ≤ s → anfTop s (2 * k) = binom2 (s + k) (2 * k - 1) := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k' ihk =>
      intro s hk hs
      by_cases hk2 : k' + 1 = 2
      · rw [hk2]; exact anfTop_base_j4 s hs
      · have hk' : 2 ≤ k' := by omega
        induction s using Nat.strongRecOn with
        | ind s ihs =>
          by_cases hs1 : s = 1
          · subst hs1
            rw [anfTop_s1 (2 * (k' + 1)) (by omega)]
            exact (degree_outside (by omega)).symm
          · by_cases hs2 : s = 2
            · subst hs2
              have hp := anfTop_pascal 0 (2 * (k' + 1)) (by omega)
              rw [show 2 * (k' + 1) - 2 = 2 * k' by omega, anfTop_s0 _ (by omega), Bool.xor_false] at hp
              rw [hp, ihk 1 hk' (by omega)]
              have hc := binom2_pascal2 (k' + 1) (2 * k' - 1)
              rw [degree_outside (t := k' + 1) (a := 2 * k' - 1 + 2) (by omega), Bool.xor_false] at hc
              rw [show 2 + (k' + 1) = k' + 1 + 2 by omega,
                  show 2 * (k' + 1) - 1 = 2 * k' - 1 + 2 by omega, hc,
                  show 1 + k' = k' + 1 by omega]
            · have hp := anfTop_pascal (s - 2) (2 * (k' + 1)) (by omega)
              rw [show s - 2 + 2 = s by omega, show s - 2 + 1 = s - 1 by omega,
                  show 2 * (k' + 1) - 2 = 2 * k' by omega] at hp
              rw [hp, ihk (s - 1) hk' (by omega), ihs (s - 2) (by omega) (by omega)]
              have hc := binom2_pascal2 (s + k' - 1) (2 * k' - 1)
              have h1 : s + k' - 1 + 2 = s + (k' + 1) := by omega
              have h2 : 2 * k' - 1 + 2 = 2 * (k' + 1) - 1 := by omega
              have h3 : s - 1 + k' = s + k' - 1 := by omega
              have h4 : s - 2 + (k' + 1) = s + k' - 1 := by omega
              rw [h1, h2] at hc
              rw [h3, h4]
              exact hc.symm
  have hOdd : ∀ k s, 2 ≤ k → 1 ≤ s → anfTop s (2 * k + 1) = binom2 (s + k - 1) (2 * k) := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k' ihk =>
      intro s hk hs
      by_cases hk2 : k' + 1 = 2
      · rw [hk2]; exact anfTop_base_j5 s hs
      · have hk' : 2 ≤ k' := by omega
        induction s using Nat.strongRecOn with
        | ind s ihs =>
          by_cases hs1 : s = 1
          · subst hs1
            rw [anfTop_s1 (2 * (k' + 1) + 1) (by omega)]
            exact (degree_outside (by omega)).symm
          · by_cases hs2 : s = 2
            · subst hs2
              have hp := anfTop_pascal 0 (2 * (k' + 1) + 1) (by omega)
              rw [show 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 by omega, anfTop_s0 _ (by omega), Bool.xor_false] at hp
              rw [hp, ihk 1 hk' (by omega)]
              have hc := binom2_pascal2 k' (2 * k')
              rw [degree_outside (t := k') (a := 2 * k' + 2) (by omega), Bool.xor_false] at hc
              rw [show 2 + (k' + 1) - 1 = k' + 2 by omega,
                  show 2 * (k' + 1) = 2 * k' + 2 by omega, hc,
                  show 1 + k' - 1 = k' by omega]
            · have hp := anfTop_pascal (s - 2) (2 * (k' + 1) + 1) (by omega)
              rw [show s - 2 + 2 = s by omega, show s - 2 + 1 = s - 1 by omega,
                  show 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 by omega] at hp
              rw [hp, ihk (s - 1) hk' (by omega), ihs (s - 2) (by omega) (by omega)]
              have hc := binom2_pascal2 (s + k' - 2) (2 * k')
              have h1 : s + k' - 2 + 2 = s + (k' + 1) - 1 := by omega
              have h2 : 2 * k' + 2 = 2 * (k' + 1) := by omega
              have h3 : s - 1 + k' - 1 = s + k' - 2 := by omega
              have h4 : s - 2 + (k' + 1) - 1 = s + k' - 2 := by omega
              rw [h1, h2] at hc
              rw [h3, h4]
              exact hc.symm
  refine ⟨anfTop_pascal,
          fun s k hs hk => hEven k s hk hs,
          fun s k hs hk => hOdd k s hk hs,
          fun m hm => ?_,
          fun m hm => ?_⟩
  · rw [hOdd m (m + 1) hm (by omega), show m + 1 + m - 1 = 2 * m by omega, diagonal_unit]
  · rw [hEven m m hm (by omega), show m + m = 2 * m by omega, binom2_pred_even m (by omega)]

/-! ### Part 2: Five-step recoil bound on periodic Rule 30 diagonal trajectories -/

/-- A nonzero `P`-periodic sequence of Rule 30 diagonals (`P ≥ 4`) satisfying
`b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)`, together with phases
`p` and first-hit wait times `1 ≤ w m ≤ P`. -/
def PeriodicDiagTraj (P : Nat) (b : Nat → Nat → Bool) (p w : Nat → Nat) : Prop :=
  4 ≤ P ∧
  (∀ m t, b m (t + P) = b m t) ∧
  (∀ m, ∃ t, b m t = true) ∧
  (∀ m t, b (m + 2) (t + 1) = Rule30Jen.rule (b m t) (b (m + 1) t) (b (m + 2) t)) ∧
  (∀ m, 1 ≤ w m) ∧
  (∀ m, w m ≤ P) ∧
  (∀ m, p (m + 1) = p m + w m) ∧
  (∀ m j, j < w m - 1 → b m (p m + j) = false) ∧
  (∀ m, b m (p m + w m - 1) = true)

/-- Sum of `L` consecutive wait times starting at index `m₀`. -/
def waitSum (w : Nat → Nat) (m₀ : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => waitSum w m₀ L + w (m₀ + L)

private theorem traj_per_mod {P : Nat} {b : Nat → Nat → Bool} (hP : 4 ≤ P)
    (hPer : ∀ m t, b m (t + P) = b m t) (m t₁ t₂ : Nat) (h : t₁ % P = t₂ % P) :
    b m t₁ = b m t₂ := by
  have h1 := Rule30Jen.periodic_mul (f := b m) (T := 0) (P := P)
    (fun t _ => hPer m t) (t₁ / P) (t₁ % P) (Nat.zero_le _)
  have h2 := Rule30Jen.periodic_mul (f := b m) (T := 0) (P := P)
    (fun t _ => hPer m t) (t₂ / P) (t₂ % P) (Nat.zero_le _)
  have hP0 : 0 < P := by omega
  rw [show t₁ % P + t₁ / P * P = t₁ by
    have := Nat.div_add_mod t₁ P; rw [Nat.mul_comm] at this; omega] at h1
  rw [show t₂ % P + t₂ / P * P = t₂ by
    have := Nat.div_add_mod t₂ P; rw [Nat.mul_comm] at this; omega] at h2
  rw [h1, h2, h]

private theorem traj_zero_gap_cap {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) (m : Nat) :
    w m + w (m + 1) ≤ 2 * P - 1 := by
  obtain ⟨hP, hPer, hNz, hR30, _, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm : w m = P := by have := hw_le m; have := hw_le (m + 1); omega
  have hwm1 : w (m + 1) = P := by have := hw_le m; have := hw_le (m + 1); omega
  have hp1 : p (m + 1) = p m + P := by rw [hp_next, hwm]
  have h1m : b m (p m + P - 1) = true := by
    have := hb_one m; rwa [hwm] at this
  have h1m1 : b (m + 1) (p m + P - 1) = true := by
    have := hb_one (m + 1); rw [hp1, hwm1] at this
    have hm : (p m + P + P - 1) % P = (p m + P - 1) % P := by
      rw [show p m + P + P - 1 = (p m + P - 1) + P by omega]
      exact Nat.add_mod_right _ P
    rwa [traj_per_mod hP hPer (m + 1) _ _ hm] at this
  have hz0 : b (m + 2) (p m + P) = false := by
    have hr := hR30 m (p m + P - 1)
    rw [show p m + P - 1 + 1 = p m + P by omega, h1m, h1m1] at hr
    simpa [rule] using hr
  have hzAll : ∀ j, j ≤ P - 1 → b (m + 2) (p m + P + j) = false := by
    intro j
    induction j with
    | zero => intro _; simpa using hz0
    | succ j ih =>
      intro hj
      have hbm : b m (p m + P + j) = false := by
        rw [show p m + P + j = (p m + j) + P by omega, hPer]
        exact hb_zero m j (by omega)
      have hbm1 : b (m + 1) (p m + P + j) = false := by
        rw [← hp1]
        exact hb_zero (m + 1) j (by omega)
      have hr := hR30 m (p m + P + j)
      rw [show p m + P + j + 1 = p m + P + (j + 1) by omega, hbm, hbm1, ih (by omega)] at hr
      simpa [rule] using hr
  obtain ⟨t, ht⟩ := hNz (m + 2)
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
  rw [traj_per_mod hP hPer (m + 2) _ _ hmod, ht] at hfalse
  exact absurd hfalse (by decide)

private theorem traj_no_P_then_1 {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) (m : Nat) (h1 : w (m + 2) = 1) :
    w (m + 1) ≤ P - 1 := by
  obtain ⟨hP, hPer, _, hR30, hw_ge, hw_le, hp_next, _, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm1 : w (m + 1) = P := by have := hw_le (m + 1); omega
  have hbm : b m (p (m + 1) - 1) = true := by
    have := hb_one m; rw [← hp_next m] at this; exact this
  have hbm1 : b (m + 1) (p (m + 1) - 1) = true := by
    have := hb_one (m + 1); rw [hwm1] at this
    have hmod : (p (m + 1) + P - 1) % P = (p (m + 1) - 1) % P := by
      have : 1 ≤ p (m + 1) := by have := hp_next m; have := hw_ge m; omega
      rw [show p (m + 1) + P - 1 = (p (m + 1) - 1) + P by omega]
      exact Nat.add_mod_right _ P
    rwa [traj_per_mod hP hPer (m + 1) _ _ hmod] at this
  have hbm2 : b (m + 2) (p (m + 1)) = false := by
    have hge1 : 1 ≤ p (m + 1) := by have := hp_next m; have := hw_ge m; omega
    have hr := hR30 m (p (m + 1) - 1)
    rw [show p (m + 1) - 1 + 1 = p (m + 1) by omega, hbm, hbm1] at hr
    simpa [rule] using hr
  have hbm2_one : b (m + 2) (p (m + 1)) = true := by
    have := hb_one (m + 2)
    rw [h1, show p (m + 2) + 1 - 1 = p (m + 2) by omega, hp_next (m + 1), hwm1, hPer] at this
    exact this
  rw [hbm2] at hbm2_one
  exact absurd hbm2_one (by decide)

private theorem traj_arc_A {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) (m : Nat)
    (h2 : 2 ≤ w (m + 2)) (hlt : w (m + 1) ≤ P - 1) :
    w m + w (m + 1) ≤ P := by
  obtain ⟨hP, hPer, _, hR30, hw_ge, _, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hbm2 : b (m + 2) (p (m + 2)) = false := by
    have := hb_zero (m + 2) 0 (by omega); simpa using this
  have hge1 : 1 ≤ p (m + 2) := by
    have hp2 : p (m + 2) = p (m + 1) + w (m + 1) := hp_next (m + 1)
    have := hw_ge (m + 1); omega
  have hbm1 : b (m + 1) (p (m + 2) - 1) = true := by
    have := hb_one (m + 1); rw [← hp_next (m + 1)] at this; exact this
  have hr := hR30 m (p (m + 2) - 1)
  rw [show p (m + 2) - 1 + 1 = p (m + 2) by omega, hbm2, hbm1] at hr
  have hbm_one : b m (p (m + 2) - 1) = true := by
    cases hb : b m (p (m + 2) - 1)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  let d := w m + w (m + 1) - P - 1
  have hd_lt : d < w m - 1 := by omega
  have hbm_zero : b m (p m + d) = false := hb_zero m d hd_lt
  have hmod : (p (m + 2) - 1) % P = (p m + d) % P := by
    have hp2 : p (m + 2) = p m + w m + w (m + 1) := by
      rw [hp_next (m + 1), hp_next m]
    rw [hp2, show p m + w m + w (m + 1) - 1 = (p m + d) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer m _ _ hmod, hbm_zero] at hbm_one
  exact absurd hbm_one (by decide)

private theorem traj_arc_B {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) (m : Nat)
    (h2 : 2 ≤ w (m + 2)) (heq : w (m + 1) = P) :
    w m + w (m + 2) ≤ P + 1 := by
  have hgap := traj_zero_gap_cap tr m
  obtain ⟨hP, hPer, _, hR30, _, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hwm2_le : w (m + 2) ≤ P := hw_le (m + 2)
  have hwm_le : w m ≤ P - 1 := by omega
  have hbm1_zero : b (m + 1) (p (m + 2) + w (m + 2) - 2) = false := by
    have hp2 : p (m + 2) = p (m + 1) + P := by rw [hp_next (m + 1), heq]
    rw [hp2, show p (m + 1) + P + w (m + 2) - 2 = (p (m + 1) + (w (m + 2) - 2)) + P by omega, hPer]
    exact hb_zero (m + 1) (w (m + 2) - 2) (by omega)
  have hbm2_zero : b (m + 2) (p (m + 2) + w (m + 2) - 2) = false := by
    rw [show p (m + 2) + w (m + 2) - 2 = p (m + 2) + (w (m + 2) - 2) by omega]
    exact hb_zero (m + 2) (w (m + 2) - 2) (by omega)
  have hbm2_one : b (m + 2) (p (m + 2) + w (m + 2) - 1) = true := hb_one (m + 2)
  have hr := hR30 m (p (m + 2) + w (m + 2) - 2)
  rw [show p (m + 2) + w (m + 2) - 2 + 1 = p (m + 2) + w (m + 2) - 1 by omega,
      hbm2_one, hbm1_zero, hbm2_zero] at hr
  have hbm_one : b m (p (m + 2) + w (m + 2) - 2) = true := by
    cases hb : b m (p (m + 2) + w (m + 2) - 2)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  let d := w m + w (m + 2) - P - 2
  have hd_lt : d < w m - 1 := by omega
  have hbm_zero : b m (p m + d) = false := hb_zero m d hd_lt
  have hmod : (p (m + 2) + w (m + 2) - 2) % P = (p m + d) % P := by
    have hp2 : p (m + 2) = p m + w m + P := by
      rw [hp_next (m + 1), hp_next m, heq]
    rw [hp2, show p m + w m + P + w (m + 2) - 2 = ((p m + d) + P) + P by omega]
    rw [Nat.add_mod_right, Nat.add_mod_right]
  rw [traj_per_mod hP hPer m _ _ hmod, hbm_zero] at hbm_one
  exact absurd hbm_one (by decide)

private theorem recoil5_subcase {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w)
    (hw2 : w 2 = 1) (hw3_lt : w 3 < P) (hw4_ge : 2 ≤ w 4) :
    w 1 + w 3 + w 4 ≤ 2 * P := by
  have hw1_le : w 1 ≤ P - 1 := traj_no_P_then_1 tr 0 hw2
  obtain ⟨hP, hPer, _, hR30, hw_ge, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hw4_le : w 4 ≤ P := hw_le 4
  have hp3 : p 3 = p 2 + 1 := by rw [hp_next 2, hw2]
  have hp4 : p 4 = p 2 + 1 + w 3 := by rw [hp_next 3, hp3]
  have hp2 : p 2 = p 1 + w 1 := hp_next 1
  have hb4_p2 : b 4 (p 2) = false := by
    let j := P - 1 - w 3
    have hj : j < w 4 - 1 := by omega
    have h0 := hb_zero 4 j hj
    have hmod : (p 4 + j) % P = p 2 % P := by
      rw [hp4, show p 2 + 1 + w 3 + j = p 2 + P by omega]
      exact Nat.add_mod_right _ P
    rw [← traj_per_mod hP hPer 4 _ _ hmod]; exact h0
  have hb4_p2_1 : b 4 (p 2 + 1) = false := by
    let j := P - w 3
    have hj : j < w 4 - 1 := by omega
    have h0 := hb_zero 4 j hj
    have hmod : (p 4 + j) % P = (p 2 + 1) % P := by
      rw [hp4, show p 2 + 1 + w 3 + j = (p 2 + 1) + P by omega]
      exact Nat.add_mod_right _ P
    rw [← traj_per_mod hP hPer 4 _ _ hmod]; exact h0
  have hb2_p2 : b 2 (p 2) = true := by
    have := hb_one 2; rw [hw2] at this; simpa using this
  have hb3_p2 : b 3 (p 2) = true := by
    have hr := hR30 2 (p 2)
    rw [hb4_p2_1, hb2_p2, hb4_p2] at hr
    cases hb : b 3 (p 2)
    · rw [hb] at hr; simp [rule] at hr
    · rfl
  have hge1 : 1 ≤ p 2 := by have := hw_ge 1; omega
  have hb1_m1 : b 1 (p 2 - 1) = true := by
    have := hb_one 1; rw [← hp2] at this; exact this
  have hb3_m1 : b 3 (p 2 - 1) = false := by
    have hr := hR30 1 (p 2 - 1)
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
          exact hb_zero 1 (w 1 - (k'' + 2)) (by omega)
        have hr := hR30 1 (p 2 - (k'' + 2))
        rw [show p 2 - (k'' + 2) + 1 = p 2 - (k'' + 1) by omega, hprev, hbm1] at hr
        cases h2 : b 2 (p 2 - (k'' + 2)) <;> cases h3 : b 3 (p 2 - (k'' + 2)) <;>
          rw [h2, h3] at hr <;> first | rfl | exact absurd hr (by decide)
  have hzero := hb3_arc (P - w 3) (by omega) (by omega)
  have hone : b 3 (p 4 - 1) = true := by
    have := hb_one 3; rw [← hp_next 3] at this; exact this
  have hmod : (p 4 - 1) % P = (p 2 - (P - w 3)) % P := by
    rw [hp4, show p 2 + 1 + w 3 - 1 = (p 2 - (P - w 3)) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer 3 _ _ hmod, hzero] at hone
  exact absurd hone (by decide)

private theorem recoil5_subcase_w3P {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w)
    (hw2 : w 2 = 1) (hw3 : w 3 = P) (hw4_ge : 2 ≤ w 4) :
    w 1 + w 4 ≤ P := by
  have h34 : w 3 + w 4 ≤ 2 * P - 1 := traj_zero_gap_cap tr 3
  obtain ⟨hP, hPer, _, hR30, _, _, hp_next, hb_zero, hb_one⟩ := tr
  apply Nat.le_of_not_lt; intro h
  have hw4_le : w 4 ≤ P - 1 := by omega
  have hp3 : p 3 = p 2 + 1 := by rw [hp_next 2, hw2]
  have hp4 : p 4 = p 3 + P := by rw [hp_next 3, hw3]
  have hp2 : p 2 = p 1 + w 1 := hp_next 1
  let t := p 3 + w 4 - 2
  have hb3_t : b 3 t = false := by
    rw [show t = p 3 + (w 4 - 2) by omega]
    exact hb_zero 3 (w 4 - 2) (by omega)
  have hb3_t1 : b 3 (t + 1) = false := by
    rw [show t + 1 = p 3 + (w 4 - 1) by omega]
    exact hb_zero 3 (w 4 - 1) (by omega)
  have hb4_t : b 4 t = false := by
    have h0 := hb_zero 4 (w 4 - 2) (by omega)
    rw [hp4, show p 3 + P + (w 4 - 2) = t + P by omega, hPer] at h0
    exact h0
  have hb4_t1 : b 4 (t + 1) = true := by
    have h1 := hb_one 4
    rw [hp4, show p 3 + P + w 4 - 1 = (t + 1) + P by omega, hPer] at h1
    exact h1
  have hb2_t : b 2 t = true := by
    have hr := hR30 2 t
    rw [hb4_t1, hb3_t, hb4_t] at hr
    cases h2 : b 2 t
    · rw [h2] at hr; simp [rule] at hr
    · rfl
  have hb1_t : b 1 t = true := by
    have hr := hR30 1 t
    rw [hb3_t1, hb2_t, hb3_t] at hr
    cases h1 : b 1 t
    · rw [h1] at hr; simp [rule] at hr
    · rfl
  let d := w 1 + w 4 - P - 1
  have hd_lt : d < w 1 - 1 := by omega
  have hb1_zero : b 1 (p 1 + d) = false := hb_zero 1 d hd_lt
  have hmod : t % P = (p 1 + d) % P := by
    rw [show t = (p 1 + d) + P by omega]
    exact Nat.add_mod_right _ P
  rw [traj_per_mod hP hPer 1 _ _ hmod, hb1_zero] at hb1_t
  exact absurd hb1_t (by decide)

private theorem recoil5_bound_zero {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) :
    w 0 + w 1 + w 2 + w 3 + w 4 ≤ 3 * P + 2 := by
  have ⟨hP, _, _, _, hw_ge, hw_le, _, _, _⟩ := tr
  have hw0 := hw_le 0; have hw1 := hw_le 1; have hw2 := hw_le 2
  have hw3 := hw_le 3; have hw4 := hw_le 4
  have hg0 := hw_ge 0; have hg1 := hw_ge 1; have hg2 := hw_ge 2
  have hg3 := hw_ge 3; have hg4 := hw_ge 4
  by_cases h2 : 2 ≤ w 2
  · by_cases h1P : w 1 = P
    · have hB : w 0 + w 2 ≤ P + 1 := traj_arc_B tr 0 h2 h1P
      have hw2_lt : w 2 ≤ P - 1 := by
        have h12 : w 1 + w 2 ≤ 2 * P - 1 := traj_zero_gap_cap tr 1; omega
      have hw3_1 : w 3 = 1 := by
        apply Nat.le_antisymm _ hg3
        apply Nat.le_of_not_lt; intro h3
        have hA : w 1 + w 2 ≤ P := traj_arc_A tr 1 h3 hw2_lt
        omega
      omega
    · have hA : w 0 + w 1 ≤ P := traj_arc_A tr 0 h2 (show w 1 ≤ P - 1 by omega)
      by_cases h4 : 2 ≤ w 4
      · by_cases h3P : w 3 = P
        · have hB : w 2 + w 4 ≤ P + 1 := traj_arc_B tr 2 h4 h3P; omega
        · have hA2 : w 2 + w 3 ≤ P := traj_arc_A tr 2 h4 (show w 3 ≤ P - 1 by omega); omega
      · have h23 := traj_zero_gap_cap tr 2; omega
  · have hw2_1 : w 2 = 1 := by omega
    by_cases h4 : 2 ≤ w 4
    · by_cases h3_1 : w 3 = 1
      · have h01 := traj_zero_gap_cap tr 0; omega
      · by_cases h3P : w 3 = P
        · have h14 := recoil5_subcase_w3P tr hw2_1 h3P h4; omega
        · have h134 := recoil5_subcase tr hw2_1 (by omega) h4; omega
    · have h01 := traj_zero_gap_cap tr 0; omega

private theorem traj_shift {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) (k : Nat) :
    PeriodicDiagTraj P (fun m => b (m + k)) (fun m => p (m + k)) (fun m => w (m + k)) := by
  obtain ⟨hP, hPer, hNz, hR30, hw_ge, hw_le, hp_next, hb_zero, hb_one⟩ := tr
  refine ⟨hP, fun m => hPer (m + k), fun m => hNz (m + k), fun m t => ?_,
          fun m => hw_ge (m + k), fun m => hw_le (m + k), fun m => ?_,
          fun m => hb_zero (m + k), fun m => hb_one (m + k)⟩
  · have := hR30 (m + k) t
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  · have := hp_next (m + k)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem waitSum_shift (w : Nat → Nat) (m₀ L : Nat) :
    waitSum w (m₀ + 1) L + w m₀ = waitSum w m₀ L + w (m₀ + L) := by
  induction L with
  | zero => simp [waitSum]
  | succ L ih =>
    simp only [waitSum]
    rw [show m₀ + 1 + L = m₀ + (L + 1) by omega]
    omega

/-- Two-step zero-gap cap, five-step recoil bound, and periodic cycle-rate bound for every
nonzero `P`-periodic Rule 30 diagonal trajectory (`P ≥ 4`): for every `m`,
`w m + w (m + 1) ≤ 2 * P - 1` and `w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2`;
and for every `L`-periodic wait sequence (`∀ m, w (m + L) = w m`),
`5 * waitSum w 0 L ≤ L * (3 * P + 2)`. -/
theorem periodic_diagonal_recoil_five {P : Nat} {b : Nat → Nat → Bool} {p w : Nat → Nat}
    (tr : PeriodicDiagTraj P b p w) :
    (∀ m, w m + w (m + 1) ≤ 2 * P - 1) ∧
    (∀ m, w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2) ∧
    (∀ L, (∀ m, w (m + L) = w m) → 5 * waitSum w 0 L ≤ L * (3 * P + 2)) := by
  have h5 : ∀ m, w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4) ≤ 3 * P + 2 := by
    intro m
    have h := recoil5_bound_zero (traj_shift tr m)
    simpa [Nat.zero_add, Nat.add_comm] using h
  refine ⟨traj_zero_gap_cap tr, h5, ?_⟩
  intro L hCyc
  have h5sum : ∀ n, waitSum (fun m => w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4)) 0 n ≤
      n * (3 * P + 2) := by
    intro n
    induction n with
    | zero => simp [waitSum]
    | succ n ih =>
      simp only [waitSum, Nat.zero_add]
      have hstep := h5 n
      have hmul : (n + 1) * (3 * P + 2) = n * (3 * P + 2) + (3 * P + 2) := Nat.succ_mul n (3 * P + 2)
      omega
  have hrot : ∀ k, waitSum w k L = waitSum w 0 L := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := waitSum_shift w k L
      rw [hCyc k] at hs
      omega
  have hlin : ∀ n, waitSum (fun m => w m + w (m + 1) + w (m + 2) + w (m + 3) + w (m + 4)) 0 n =
      waitSum w 0 n + waitSum w 1 n + waitSum w 2 n + waitSum w 3 n + waitSum w 4 n := by
    intro n
    induction n with
    | zero => simp [waitSum]
    | succ n ih =>
      simp only [waitSum, ih]
      rw [show 0 + n = n by omega, show 1 + n = n + 1 by omega, show 2 + n = n + 2 by omega,
          show 3 + n = n + 3 by omega, show 4 + n = n + 4 by omega]
      omega
  have hbound := h5sum L
  rw [hlin L, hrot 1, hrot 2, hrot 3, hrot 4] at hbound
  omega

end Ruliology.CellularAutomata.Rule30EastLucasAnfAndRecoilFive
