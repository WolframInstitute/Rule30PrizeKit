module

public import Rule30Equivalents.FrozenBoundaryCore

/-! Temporal-column orbit agreement transfers for the white-blinking boundary.
Under `FinConfRows`, matching two adjacent temporal columns transfers all moving
readouts from the white-blinking boundary to an unswitched orbit. -/

@[expose] public section

namespace Rule30Equivalents.FrozenBoundaryOrbitAgreement

open Ruliology.CellularAutomata
open Rule30Equivalents.TFunction (Phi Phi_mod testBit_Phi low)
open Rule30Equivalents.AutomatonGroup (PhiS_one step)
open Rule30Equivalents.FrozenBoundary (FinConfRows genuineFrozen_iff_finConfRows step_b)
open Rule30Equivalents.FrozenBoundaryCore

local notation "boundary" => step true false true
local notation "bStep" => step true false false

def agreesAbove (n x y : Nat) : Prop :=
  ∀ j, n ≤ j → x.testBit j = y.testBit j

private theorem agreesAbove_iff_div (n x y : Nat) :
    agreesAbove n x y ↔ x / 2^n = y / 2^n := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact h _ (by omega)
  · intro h j hj
    have e := congrArg (fun z : Nat => z.testBit (j - n)) h
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.sub_add_cancel hj] at e
    exact e

private theorem phi_agreesAbove {n x y : Nat} (h : agreesAbove n x y) :
    agreesAbove (n+2) (Phi x) (Phi y) := by
  intro j hj
  rw [testBit_Phi, testBit_Phi, h j (by omega)]
  simp only [low, h (j-1) (by omega), h (j-2) (by omega)]

private theorem bstep_eq (x : Nat) : bStep x = Phi x ^^^ 1 := by rw [step_b, PhiS_one]

private theorem bstep_agrees (x : Nat) : agreesAbove 1 (bStep x) (Phi x) := by
  intro j hj
  rw [bstep_eq, Nat.testBit_xor, Nat.testBit_lt_two_pow (x := 1) (by
    obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega)]
  simp

private theorem bstep_mod {n x y : Nat} (h : x % 2^n = y % 2^n) :
    bStep x % 2^n = bStep y % 2^n := by
  have hp := Phi_mod h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have e := congrArg (fun z : Nat => z.testBit j) hp
    simp only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at e ⊢
    rw [bstep_eq, bstep_eq, Nat.testBit_xor, Nat.testBit_xor, e]
  · simp [Nat.testBit_mod_two_pow, hj]

private theorem readout_of_agreement (hΦ : NoPeriodicReadout Phi)
    {seed x n d : Nat} (agree : ∀ t, agreesAbove n (boundary^[t] seed / 4) (Phi^[t] x))
    (hu : ∀ K, ∃ t, K < boundary^[t] seed) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] seed).testBit (t+d)) := by
  let T := n+2
  let M := 4 * 2^n
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.two_pow_pos n)
  have he (t : Nat) : boundary^[t] seed / M = Phi^[t] x / 2^n := by
    dsimp only [M]
    rw [← Nat.div_div_eq_div_mul]
    exact (agreesAbove_iff_div n _ _).mp (agree t)
  intro hper
  refine hΦ (Phi^[T] x) (n+d) (fun K => ?_) ?_
  · obtain ⟨t, ht, htK⟩ := unbounded_after hu T (M*(K+1))
    use t-T
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
    have h1 : K+1 ≤ boundary^[t] seed / M :=
      (Nat.le_div_iff_mul_le hM).mpr (by simpa only [Nat.mul_comm] using Nat.le_of_lt htK)
    have h2 : K+1 ≤ Phi^[t] x / 2^n := he t ▸ h1
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mp h2
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)) this)
  · have hh (t : Nat) :
        (Phi^[t] (Phi^[T] x)).testBit (t+(n+d)) =
          (boundary^[t+T] seed).testBit (t+T+d) := by
      rw [← Function.iterate_add_apply]
      have h := agree (t+T) (t+n+d) (by omega)
      rw [show (4 : Nat) = 2^2 by decide, Nat.testBit_div_two_pow] at h
      change (boundary^[t+T] seed).testBit (t+n+d+2) = _ at h
      convert h.symm using 2 <;> omega
    simpa only [hh, Nat.add_assoc] using eventuallyPeriodic_shift T hper

/-- The integer above the blinking boundary bits, at the actual physical time. -/
def upperAt (x t : Nat) : Nat := boundary^[t] (4*x) / 4

private theorem blinking_low (x : Nat) (t : Nat) :
    boundary^[t] (4*x) = 4*upperAt x t + t%2 := by
  induction t with
  | zero => simp [upperAt]
  | succ t ih =>
    have h (z : Nat) (v : Nat) (hv : v < 4) : (4*z+v)/4 = z := by omega
    unfold upperAt at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · rw [he, Nat.add_zero, step_101_four_mul, h _ 1 (by decide)]
      omega
    · rw [ho, step_101_four_mul_add_one, ← Nat.add_zero (4 * bStep _), h _ 0 (by decide)]
      omega

private theorem upper_step (x t : Nat) :
    upperAt x (t+1) = if t%2=0 then Phi (upperAt x t) else bStep (upperAt x t) := by
  have h (z v : Nat) (hv : v < 4) : (4*z+v)/4 = z := by omega
  change boundary^[t+1] (4*x) / 4 = _
  rw [Function.iterate_succ_apply', blinking_low]
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · rw [he, Nat.add_zero, step_101_four_mul, ite_eq_left rfl, h _ 1 (by decide)]
  · rw [ho, step_101_four_mul_add_one, ite_eq_right (by decide : ¬(1:Nat)=0)]
    omega

/-- Two matching adjacent traces below a shared initial suffix force agreement for all higher
bits, at every physical time. The adjacent columns start at bit `n`. -/
theorem agrees_of_two_columns {x y n : Nat} (start : agreesAbove (n+2) x y)
    (matchColumns : ∀ t, (upperAt x t).testBit n = (Phi^[t] y).testBit n ∧
        (upperAt x t).testBit (n+1) = (Phi^[t] y).testBit (n+1)) :
    ∀ t, agreesAbove n (upperAt x t) (Phi^[t] y) := by
  have extend (t : Nat) (h : agreesAbove (n+2) (upperAt x t) (Phi^[t] y)) :
      agreesAbove n (upperAt x t) (Phi^[t] y) := by
    intro j hj
    by_cases hn : j=n
    · exact hn ▸ (matchColumns t).1
    by_cases hn1 : j=n+1
    · exact hn1 ▸ (matchColumns t).2
    exact h j (by omega)
  intro t
  induction t with
  | zero =>
    apply extend
    simpa [upperAt] using start
  | succ t ih =>
    apply extend
    rw [upper_step, Function.iterate_succ_apply']
    by_cases he : t%2=0
    · simpa only [ite_eq_left he] using phi_agreesAbove ih
    · rw [ite_eq_right he]
      intro j hj
      exact (bstep_agrees _ j (by omega)).trans (phi_agreesAbove ih j hj)

/-- Matching columns may be supplied by a periodic finite certificate. This transfer only uses
their agreement and the common part of the initial seeds. -/
theorem noPeriodicReadout_of_two_columns (hF : FinConfRows) {x y n d : Nat}
    (start : agreesAbove (n+2) x y)
    (matchColumns : ∀ t, (upperAt x t).testBit n = (Phi^[t] y).testBit n ∧
        (upperAt x t).testBit (n+1) = (Phi^[t] y).testBit (n+1))
    (hu : ∀ K, ∃ t, K < boundary^[t] (4*x)) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] (4*x)).testBit (t+d)) :=
  readout_of_agreement (noPeriodicReadout_Phi (genuineFrozen_iff_finConfRows.mpr hF))
    (agrees_of_two_columns start matchColumns) hu

private theorem upper_mod {w x y : Nat} (h : x%2^w = y%2^w) (t : Nat) :
    upperAt x t % 2^w = upperAt y t % 2^w := by
  induction t with
  | zero => simpa [upperAt] using h
  | succ t ih =>
    rw [upper_step, upper_step]
    split <;> first | exact Phi_mod ih | exact bstep_mod ih

private theorem pure_mod {w x y : Nat} (h : x%2^w = y%2^w) (t : Nat) :
    (Phi^[t] x)%2^w = (Phi^[t] y)%2^w := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Phi_mod ih

private theorem upper_period {w x q : Nat} (even : q%2=0)
    (period : upperAt x q %2^w = x%2^w) (t : Nat) :
    upperAt x (t+q) %2^w = upperAt x t %2^w := by
  induction t with
  | zero => simpa [upperAt] using period
  | succ t ih =>
    rw [show t.succ+q = (t+q)+1 by omega, upper_step, upper_step,
      show (t+q)%2 = t%2 by omega]
    split <;> first | exact Phi_mod ih | exact bstep_mod ih

private theorem periodic_mod {α : Type} (f : Nat → α) {q : Nat} (hq : 0 < q)
    (period : ∀ t, f (t+q) = f t) (t : Nat) : f t = f (t%q) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < q
    · rw [Nat.mod_eq_of_lt h]
    · have hq' : q ≤ t := by omega
      have ha := Nat.sub_add_cancel hq'
      have hm : (t-q)%q = t%q := by
        conv_rhs => rw [← ha, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rw [show f t = f (t-q) by rw [← period (t-q), ha], ih (t-q) (by omega), hm]

private theorem bit_of_mod_eq {x y j w : Nat} (hj : j < w) (h : x%2^w = y%2^w) :
    x.testBit j = y.testBit j := by
  have he := congrArg (fun z : Nat => z.testBit j) h
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] using he

/-- A finite return and two matching column traces at bit indices `n,n+1`. -/
def clockMatch (n q r s : Nat) : Prop :=
  upperAt r q %2^(n+2) = r%2^(n+2) ∧ (Phi^[q] s)%2^(n+2) = s%2^(n+2) ∧
  ∀ t : Fin q, (upperAt r t).testBit n = (Phi^[t.val] s).testBit n ∧
    (upperAt r t).testBit (n+1) = (Phi^[t.val] s).testBit (n+1)

instance (n q r s : Nat) : Decidable (clockMatch n q r s) := by
  unfold clockMatch
  infer_instance

/-- A finite certificate at any even clock gives a readout reduction for the entire seed cylinder. -/
theorem noPeriodicReadout_of_clockMatch (hF : FinConfRows) {n q r s x d : Nat}
    (hq : 0 < q) (even : q%2=0) (cert : clockMatch n q r s)
    (res : x%2^(n+2) = r%2^(n+2)) (hu : ∀ K, ∃ t, K < boundary^[t] (4*x)) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] (4*x)).testBit (t+d)) := by
  let M := 2^(n+2)
  have hM : 0 < M := Nat.two_pow_pos _
  let y := M*(x/M)+s%M
  have ymod : y%M = s%M := by simp [y]
  have ydiv : y/M = x/M := by
    dsimp only [y]
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (Nat.mod_lt _ hM), Nat.add_zero]
  have start : agreesAbove (n+2) x y := (agreesAbove_iff_div ..).mpr ydiv.symm
  apply noPeriodicReadout_of_two_columns hF start _ hu
  obtain ⟨hb, hp, traces⟩ := cert
  intro t
  have h1 : upperAt x t %M = upperAt r (t%q) %M :=
    (upper_mod res t).trans
      (periodic_mod (fun u => upperAt r u %M) hq (upper_period even hb) t)
  have h2 : (Phi^[t] y)%M = (Phi^[t%q] s)%M := by
    refine (pure_mod ymod t).trans (periodic_mod (fun u => (Phi^[u] s)%M) hq ?_ t)
    intro u
    rw [Function.iterate_add_apply]
    exact pure_mod hp u
  have hm := traces ⟨t%q, Nat.mod_lt _ hq⟩
  exact ⟨(bit_of_mod_eq (by omega : n < n+2) h1).trans
      (hm.1.trans (bit_of_mod_eq (by omega : n < n+2) h2).symm),
    (bit_of_mod_eq (by omega : n+1 < n+2) h1).trans
      (hm.2.trans (bit_of_mod_eq (by omega : n+1 < n+2) h2).symm)⟩

end Rule30Equivalents.FrozenBoundaryOrbitAgreement
