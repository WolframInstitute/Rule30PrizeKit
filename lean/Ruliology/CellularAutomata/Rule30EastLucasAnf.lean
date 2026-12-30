module

public import Ruliology.CellularAutomata.Rule30RightWall
public import Ruliology.CellularAutomata.Rule30WedgeParity
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Backward right-edge reconstruction and Lucas top-monomial ANF for Rule 30

Two results analyze backward iteration `Rule30RightWall.previousN` along the right edge of Rule 30:

1. Arbitrary-depth uniqueness (`east_half_unique`): because bit `j` enters
   `Rule30RightWall.previousN s e j` linearly for every `s`, any two right-edge rows `e₁, e₂` with
   `e₁ 0 = e₂ 0` satisfying `previousN (σ j) e₁ j = previousN (σ j) e₂ j` for all `1 ≤ j ≤ B`
   (for any depth schedule `σ : Nat → Nat`) agree on all indices `0 ≤ j ≤ B`.

2. Exact Lucas top-monomial ANF (`east_lucas_anf`): summing over variables `1, ..., j - 2` via
   `Rule30WedgeParity.psum` with bit `0` black and all bits above `j - 2` white defines the
   top-monomial algebraic normal form coefficient `anfTop s j`. It satisfies the two-term Pascal
   recurrence `anfTop (s + 2) j = xor (anfTop (s + 1) (j - 2)) (anfTop s j)` for `j ≥ 5` and equals
   `Rule30MahlerLucasEastAlgebra.binom2 (s + k) (2 * k - 1)` for even `j = 2 * k` and
   `binom2 (s + k - 1) (2 * k)` for odd `j = 2 * k + 1` (`s ≥ 1`, `k ≥ 2`), giving
   `anfTop (m + 1) (2 * m + 1) = true` and `anfTop m (2 * m) = false` for all `m ≥ 2`.

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastLucasAnf

set_option autoImplicit false

open Rule30RightWall (previous previousN)
open Rule30WedgeParity (upd upd_same upd_other upd_comm psum psum_xor Indep psum_indep psum_const)
open Rule30MahlerLucasEastAlgebra (binom2 subset_bits pascal degree_outside diagonal_unit basis_period)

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

/-- Uniqueness of backward right-edge reconstruction at arbitrary depths `σ : Nat → Nat`:
any two right-edge rows `e₁, e₂` with `e₁ 0 = e₂ 0` satisfying
`Rule30RightWall.previousN (σ j) e₁ j = Rule30RightWall.previousN (σ j) e₂ j` for all
`1 ≤ j ≤ B` agree on `0 ≤ j ≤ B`. -/
theorem east_half_unique (B : Nat) (σ : Nat → Nat) (e₁ e₂ : Nat → Bool)
    (h0 : e₁ 0 = e₂ 0)
    (hEq : ∀ j, 1 ≤ j → j ≤ B →
      Rule30RightWall.previousN (σ j) e₁ j = Rule30RightWall.previousN (σ j) e₂ j) :
    ∀ j, j ≤ B → e₁ j = e₂ j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjB
    cases j with
    | zero => exact h0
    | succ j' =>
      have hlin := previousN_linear_last (σ (j' + 1)) (j' + 1) e₁ e₂ (by omega)
        (fun i hi => ih i hi (by omega))
      rw [hEq (j' + 1) (by omega) hjB] at hlin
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

end Ruliology.CellularAutomata.Rule30EastLucasAnf
