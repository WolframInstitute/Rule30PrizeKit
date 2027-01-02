module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-! A right-half readout of every forced left bit under alternating drive. Dyadic window increments count these bits, and CQ01 is equivalent to unbounded mismatches of a sloping-path parity with an explicit two-cell test. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SidewaysDyadic

open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoCoupled
open Rule30PeriodTwoSideways Rule30Ether

def diag (x : Int → Bool) (a : Int) (t : Nat) := evol x t (a + t)

private theorem diag_step (x : Int → Bool) (a : Int) (t : Nat) :
    diag x a (t + 1) = xor (diag x a t) (diag x (a+1) t || diag x (a+2) t) := by
  unfold diag
  simp only [evol, rule]
  congr 2 <;> (first | congr 1 <;> omega | omega)

private theorem outside (x : Int → Bool) (w : Int) (hw : ∀ a > w, x a = false) :
    ∀ (t : Nat) (a : Int), w < a → diag x a t = false := by
  intro t
  induction t with
  | zero => simpa [diag, evol] using hw
  | succ t ih =>
    intro a ha
    rw [diag_step, ih a ha, ih (a+1) (by omega), ih (a+2) (by omega)]
    rfl

private theorem double_period (b f : Nat → Bool) (p : Nat)
    (step : ∀ t, b (t+1) = xor (b t) (f t)) (per : ∀ t, f (t+p) = f t) (t : Nat) :
    b (t+p+p) = b t := by
  have diff (s : Nat) : xor (b (s+p)) (b s) = xor (b p) (b 0) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show s+1+p = (s+p)+1 by omega, step (s+p), step s, per s, ← ih]
      cases b (s+p) <;> cases b s <;> cases f s <;> decide
  have h := (diff (t+p)).trans (diff t).symm
  rw [Bool.xor_comm (b (t+p)) (b t)] at h
  exact Bool.xor_left_inj.mp h

theorem diagonal_period (x : Int → Bool) (w : Int) (hw : ∀ a > w, x a = false)
    (k : Nat) (a : Int) (ha : w - k ≤ a) (t : Nat) :
    evol x (t+2^k) (a+(t+2^k : Nat)) = evol x t (a+t) := by
  change diag x a (t+2^k) = diag x a t
  induction k generalizing a t with
  | zero =>
    rw [Nat.pow_zero, diag_step, outside x w hw t (a+1) (by omega),
      outside x w hw t (a+2) (by omega)]
    simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc]
    apply double_period (diag x a) (fun s => diag x (a+1) s || diag x (a+2) s)
    · exact diag_step x a
    · intro s
      rw [ih (a+1) (by omega) s, ih (a+2) (by omega) s]

def sample (R : Nat → Bool) (w j : Nat) : Bool :=
  drv altCol R (2^(w+j)) (2^(w+j)-j)

theorem psi_at_epoch (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (j m : Nat) (hj : 0 < j) (hm : w+j ≤ m) :
    Psi R j = drv altCol R (2^m) (2^m-j) := by
  let T := 2^m
  have hT : j < T := by
    have h := Nat.lt_two_pow_self (n := m)
    dsimp [T]
    omega
  have hr (a : Int) (ha : (w : Int) < a) : glue (Psi R) R a = false := by
    have hpos : 0 < a := by omega
    simp [glue, show ¬ a < 0 by omega, show a ≠ 0 by omega, hw a.toNat (by omega)]
  have h := diagonal_period (glue (Psi R) R) w hr m (-(j : Int)) (by omega) 0
  have hd : evol (glue (Psi R) R) T ((T : Int)-j) = Psi R j := by
    rw [show (T : Int)-j = -(j : Int)+T by omega]
    simpa [T, evol, glue, hj] using h
  rw [evol_glue (Psi R) R (Psi_inX R) (Psi_free R)] at hd
  have hp : ¬ (T : Int)-j < 0 := by omega
  unfold gluedRun at hd
  rw [ite_eq_right hp, show ((T : Int)-j).toNat = T-j by omega] at hd
  exact hd.symm

theorem psi_eq_sample (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (j : Nat) (hj : 0 < j) : Psi R j = sample R w j :=
  psi_at_epoch R w hw j (w+j) hj (by omega)

theorem cq01_iff_unbounded_samples :
    CQ01 ↔ ∀ (R : Nat → Bool) (w : Nat), (∀ k > w, R k = false) →
      ∀ J : Nat, ∃ j > J, sample R w j = true := by
  rw [CQ01_iff_Psi]
  constructor
  · intro h R w hw J
    apply Classical.byContradiction
    intro hnone
    apply h R ⟨w, hw⟩
    refine ⟨J, fun j hj => ?_⟩
    rw [psi_eq_sample R w hw j (by omega)]
    cases hv : sample R w j with
    | false => rfl
    | true => exact False.elim (hnone ⟨j, hj, hv⟩)
  · intro h R hR hfin
    obtain ⟨w, hw⟩ := hR
    obtain ⟨J, hJ⟩ := hfin
    obtain ⟨j, hj, hit⟩ := h R w hw J
    rw [← psi_eq_sample R w hw j (by omega), hJ j hj] at hit
    contradiction

def countBits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countBits b n + (b (n+1)).toNat

def windowCount (R : Nat → Bool) (w m : Nat) : Nat :=
  countBits (fun j => drv altCol R (2^m) (2^m-j)) (m-w)

private theorem count_eq (b c : Nat → Bool) (n : Nat)
    (h : ∀ j, 0 < j → j ≤ n → b j = c j) : countBits b n = countBits c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBits, ih (fun j hj hn => h j hj (by omega)), h (n+1) (by omega) (by omega)]

private theorem window_eq (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (m : Nat) : windowCount R w m = countBits (Psi R) (m-w) := by
  apply count_eq
  intro j hj hn
  exact (psi_at_epoch R w hw j m hj (by omega)).symm

theorem window_increment (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (m : Nat) (hm : w ≤ m) :
    windowCount R w (m+1) = windowCount R w m + (Psi R (m-w+1)).toNat := by
  rw [window_eq R w hw, window_eq R w hw, show m+1-w = (m-w)+1 by omega, countBits]

theorem plateau_iff_white_tail (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (d : Nat) :
    (∀ m ≥ w+d, windowCount R w (m+1) = windowCount R w m) ↔
      ∀ j > d, Psi R j = false := by
  constructor
  · intro flat j hj
    let m := w+(j-1)
    have eq := flat m (by dsimp [m]; omega)
    rw [window_increment R w hw m (by dsimp [m]; omega),
      show m-w+1 = j by dsimp [m]; omega] at eq
    cases h : Psi R j with
    | false => rfl
    | true => simp [h] at eq
  · intro white m hm
    rw [window_increment R w hw m (by omega), white _ (by omega)]
    rfl

theorem first_jump_deadline (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (d j : Nat) (hj : d < j)
    (flat : ∀ k, d < k → k < j →
      windowCount R w (w+k) = windowCount R w (w+k-1))
    (jump : windowCount R w (w+j) ≠ windowCount R w (w+j-1)) :
    (∀ t < j, evol (glue (truncate (Psi R) d) R) t 0 = altCol t) ∧
      evol (glue (truncate (Psi R) d) R) j 0 ≠ altCol j := by
  have step (k : Nat) (hk : 0 < k) :
      windowCount R w (w+k) = windowCount R w (w+k-1) + (Psi R k).toNat := by
    have h := window_increment R w hw (w+k-1) (by omega)
    simpa only [show w+k-1+1 = w+k by omega, show w+k-1-w+1 = k by omega] using h
  apply truncation_death R hj
  · cases h : Psi R j with
    | true => rfl
    | false => exact False.elim (jump (by simpa [h] using step j (by omega)))
  · intro k hk hkj
    have h := flat k hk hkj
    rw [step k (by omega)] at h
    cases he : Psi R k with
    | false => rfl
    | true => simp [he] at h

private def contrast (R : Nat → Bool) (j s : Nat) : Bool :=
  let r := drv altCol R (j+1+s)
  xor (r (s+1)) (r s)

def whiteTurn (R : Nat → Bool) (j s : Nat) : Bool :=
  let r := drv altCol R (j+1+s)
  !r (s+2) && xor (r (s+1)) (r (s+3))

def turnParity (R : Nat → Bool) (j : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (turnParity R j n) (whiteTurn R j n)

private theorem contrast_step (R : Nat → Bool) (j s : Nat) :
    contrast R j (s+1) = xor (contrast R j s) (whiteTurn R j s) := by
  unfold contrast whiteTurn
  rw [show j+1+(s+1) = (j+1+s)+1 by omega]
  change xor (rule _ _ _) (rule _ _ _) = _
  unfold rule
  dsimp only
  generalize drv altCol R (j+1+s) s = d
  generalize drv altCol R (j+1+s) (s+1) = a
  generalize drv altCol R (j+1+s) (s+2) = b
  generalize drv altCol R (j+1+s) (s+3) = c
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem contrast_zero (R : Nat → Bool) (j : Nat) :
    contrast R j 0 = !(drv altCol R j 1 || drv altCol R j 2) := by
  have flip : altCol (j+1) = !altCol j := by
    unfold altCol
    by_cases he : j % 2 = 0
    · simp [he, show (j+1)%2 = 1 by omega]
    · simp [he, show (j+1)%2 = 0 by omega]
  unfold contrast
  change xor (rule (drv altCol R j 0) _ _) (altCol (j+1)) = _
  rw [drv_col0, flip]
  unfold rule
  cases altCol j <;> cases drv altCol R j 1 <;> cases drv altCol R j 2 <;> rfl

/-- Over two complete dyadic periods the turn parity vanishes. The complementary
initial segment telescopes to the contrast of diagonals -j-1 and -j at times
0 and j+1. Adding the boundary test cancels the final contrast because the
center flips from j to j+1. Both initial bits survive. -/
theorem psi_adjacent_parity (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (j : Nat) (hj : 0 < j) :
    xor (Psi R j) (Psi R (j+1)) =
      xor (!(drv altCol R j 1 || drv altCol R j 2)) (turnParity R j (2^(w+j+1)-(j+1))) := by
  have sum (s : Nat) : contrast R j s = xor (contrast R j 0) (turnParity R j s) := by
    induction s with
    | zero => simp [turnParity]
    | succ s ih => rw [contrast_step, ih, turnParity, Bool.xor_assoc]
  let m := w+j+1
  let n := 2^m-(j+1)
  have ht : j+1 ≤ 2^m := by have := Nat.lt_two_pow_self (n := m); dsimp [m] at *; omega
  have h := sum n
  rw [contrast_zero] at h
  unfold contrast at h
  rw [show j+1+n = 2^m by dsimp [n]; omega, show n+1 = 2^m-j by dsimp [n]; omega] at h
  rw [psi_at_epoch R w hw j m hj (by dsimp [m]; omega),
    psi_at_epoch R w hw (j+1) m (by omega) (by dsimp [m]; omega)]
  exact h

theorem initial_left_diagonal (R : Nat → Bool) (j : Nat) (hj : 0 < j) :
    diag (glue (Psi R) R) (-(j : Int)) 0 = Psi R j := by
  simp [diag, evol, glue, hj]

theorem turn_boundary_initial (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (j : Nat) (hj : 0 < j) :
    xor (turnParity R j (2^(w+j+1)-(j+1))) (!(drv altCol R j 1 || drv altCol R j 2)) =
      xor (diag (glue (Psi R) R) (-((j+1 : Nat) : Int)) 0)
        (diag (glue (Psi R) R) (-(j : Int)) 0) := by
  rw [initial_left_diagonal R j hj, initial_left_diagonal R (j+1) (by omega),
    Bool.xor_comm (Psi R (j+1)), psi_adjacent_parity R w hw j hj, Bool.xor_comm]

theorem finite_left_forces_agreement (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (hL : FinSupp (Psi R)) :
    ¬ CQ01 ∧ ∃ J : Nat, ∀ j > J,
      turnParity R j (2^(w+j+1)-(j+1)) = !(drv altCol R j 1 || drv altCol R j 2) := by
  refine ⟨fun h => CQ01_iff_Psi.mp h R ⟨w, hw⟩ hL, ?_⟩
  obtain ⟨J, hJ⟩ := hL
  refine ⟨J, fun j hj => ?_⟩
  have h := psi_adjacent_parity R w hw j (by omega)
  rw [hJ j hj, hJ (j+1) (by omega)] at h
  cases he : !(drv altCol R j 1 || drv altCol R j 2) <;>
    cases ht : turnParity R j (2^(w+j+1)-(j+1)) <;> simp_all

private theorem drv_finite (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (t k : Nat) (hk : w+t < k) : drv altCol R t k = false := by
  induction t generalizing k with
  | zero => rw [drv_init _ _ _ (by omega), hw _ (by omega)]
  | succ t ih =>
    obtain ⟨q, rfl⟩ : ∃ q, k = q+1 := ⟨k-1, by omega⟩
    change rule _ _ _ = false
    rw [ih q (by omega), ih (q+1) (by omega), ih (q+2) (by omega)]
    rfl

theorem restart_phase_two (R : Nat → Bool) :
    (∀ s, zrow (zrow (Psi R) 2) (2*s) 1 = true) ∧
    ∀ s, zrow (zrow (Psi R) 2) (2*s+1) 1 = !drv altCol (R2 R) (2*s+1) 1 := by
  constructor
  · intro s
    rw [← zrow_shift, show 2+2*s = 2*(s+1) by omega]
    exact Psi_inX R (s+1)
  · intro s
    rw [← zrow_shift, show 2+(2*s+1) = 2*(s+1)+1 by omega, Psi_free]
    exact congrArg (!·) (u_R2 R s).symm

theorem constant_tail_fails (R : Nat → Bool) (hR : FinSupp R) (J : Nat) (b : Bool)
    (h : ∀ j > J, Psi R j = b) : ¬ CQ01 := by
  intro cq
  obtain ⟨w, hw⟩ := hR
  have dead : ∀ k > J+1, zrow (Psi R) 1 k = false := by
    intro k hk
    obtain ⟨q, rfl⟩ : ∃ q, k = q+1 := ⟨k-1, by omega⟩
    rw [zrow_succ, zrow_zero_of_pos _ (by omega), zrow_zero_of_pos _ (by omega),
      zrow_zero_of_pos _ (by omega), h (q+2) (by omega), h (q+1) (by omega), h q (by omega)]
    cases b <;> rfl
  apply cq
  refine ⟨zrow (Psi R) 2, R2 R, ⟨J+2, ?_⟩, ⟨w+2, drv_finite R w hw 2⟩, restart_phase_two R⟩
  · intro k hk
    rw [zrow_shift (Psi R) 1 1]
    exact zrow_fin dead 1 k (by omega)

theorem cq01_iff_unbounded_changes :
    CQ01 ↔ ∀ R : Nat → Bool, FinSupp R → ∀ J : Nat, ∃ j > J, Psi R j ≠ Psi R (j+1) := by
  constructor
  · intro cq R hR J
    apply Classical.byContradiction
    intro none
    have eqnext (k : Nat) (hk : J < k) : Psi R k = Psi R (k+1) := by
      apply Classical.byContradiction
      exact fun h => none ⟨k, hk, h⟩
    have const (n : Nat) : Psi R (J+1+n) = Psi R (J+1) := by
      induction n with
      | zero => rfl
      | succ n ih => exact (eqnext (J+1+n) (by omega)).symm.trans ih
    apply constant_tail_fails R hR J (Psi R (J+1)) _ cq
    intro j hj
    simpa [show J+1+(j-(J+1)) = j by omega] using const (j-(J+1))
  · intro changes
    apply CQ01_iff_Psi.mpr
    intro R hR ⟨J, hJ⟩
    obtain ⟨j, hj, ne⟩ := changes R hR J
    exact ne ((hJ j hj).trans (hJ (j+1) (by omega)).symm)

private theorem change_iff_turn_mismatch (R : Nat → Bool) (w : Nat) (hw : ∀ k > w, R k = false)
    (j : Nat) (hj : 0 < j) :
    Psi R j ≠ Psi R (j+1) ↔
    turnParity R j (2^(w+j+1)-(j+1)) ≠ !(drv altCol R j 1 || drv altCol R j 2) := by
  have h := psi_adjacent_parity R w hw j hj
  generalize Psi R j = a at *
  generalize Psi R (j+1) = b at *
  generalize (!(drv altCol R j 1 || drv altCol R j 2)) = c at *
  generalize turnParity R j (2^(w+j+1)-(j+1)) = d at *
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cq01_iff_turn_mismatches :
    CQ01 ↔ ∀ (R : Nat → Bool) (w : Nat), (∀ k > w, R k = false) → ∀ J : Nat,
      ∃ j > J, turnParity R j (2^(w+j+1)-(j+1)) ≠ !(drv altCol R j 1 || drv altCol R j 2) := by
  rw [cq01_iff_unbounded_changes]
  constructor
  · intro h R w hw J
    obtain ⟨j, hj, ne⟩ := h R ⟨w, hw⟩ J
    exact ⟨j, hj, (change_iff_turn_mismatch R w hw j (by omega)).mp ne⟩
  · intro h R ⟨w, hw⟩ J
    obtain ⟨j, hj, ne⟩ := h R w hw J
    exact ⟨j, hj, (change_iff_turn_mismatch R w hw j (by omega)).mpr ne⟩

end Ruliology.CellularAutomata.Rule30SidewaysDyadic
