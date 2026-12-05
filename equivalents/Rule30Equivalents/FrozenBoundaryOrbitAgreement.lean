module

public import Rule30Equivalents.FrozenBoundaryCore

/-! A residue-specific reduction of the white-blinking boundary to an unswitched orbit.
The readout transfer uses every physical step, including the odd phases. -/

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

/-- The good even-phase upper seeds of the white-blinking boundary. -/
def goodTail (x : Nat) : Prop :=
  x % 16 = 2 ∨ x % 16 = 3 ∨ x % 16 = 4 ∨ x % 16 = 5 ∨ x % 16 = 10 ∨ x % 16 = 11

instance (x : Nat) : Decidable (goodTail x) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

private theorem small_check :
    ∀ x y : Fin 32, goodTail x.val → x.val / 2 = y.val / 2 →
      goodTail (bStep (Phi x.val)) ∧
        bStep (Phi x.val) % 32 / 2 = Phi (Phi y.val) % 32 / 2 := by decide +kernel

/-- Two steps preserve the good cylinder and agreement above bit zero. -/
theorem goodTail_two_step {x y : Nat} (hx : goodTail x) (h : agreesAbove 1 x y) :
    goodTail (bStep (Phi x)) ∧ agreesAbove 1 (bStep (Phi x)) (Phi (Phi y)) := by
  have hxy : agreesAbove 1 (x % 32) (y % 32) := by
    intro j hj
    simp only [show (32 : Nat) = 2^5 by decide, Nat.testBit_mod_two_pow, h j hj]
  have hxs : goodTail (x % 32) := by
    simpa [goodTail, Nat.mod_mod_of_dvd _ (show (16:Nat) ∣ 32 by decide)] using hx
  obtain ⟨hs, he⟩ := small_check ⟨x % 32, Nat.mod_lt _ (by decide)⟩
    ⟨y % 32, Nat.mod_lt _ (by decide)⟩ hxs ((agreesAbove_iff_div ..).mp hxy)
  have hc : bStep (Phi (x % 32)) % 32 = bStep (Phi x) % 32 :=
    bstep_mod (Phi_mod (n := 5) (Nat.mod_mod _ _))
  have hd : Phi (Phi (y % 32)) % 32 = Phi (Phi y) % 32 :=
    Phi_mod (n := 5) (Phi_mod (n := 5) (Nat.mod_mod _ _))
  simp only at hs he
  rw [hc, hd] at he
  have hg (z : Nat) : goodTail (z % 32) ↔ goodTail z := by
    simp [goodTail, Nat.mod_mod_of_dvd _ (show (16:Nat) ∣ 32 by decide)]
  constructor
  · exact (hg _).mp (hc ▸ (hg _).mpr hs)
  intro j hj
  by_cases hj5 : j < 5
  · have hm := (agreesAbove_iff_div 1 _ _).mpr he j hj
    change (bStep (Phi x) % 2^5).testBit j = (Phi (Phi y) % 2^5).testBit j at hm
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hj5, Bool.true_and] using hm
  · exact (bstep_agrees _ j (by omega)).trans
      (phi_agreesAbove (phi_agreesAbove h) j (by omega))

/-- The even-phase upper seed stays good and tracks the matching pure orbit. -/
theorem even_agreement {x : Nat} (hx : goodTail x) (k : Nat) :
    ∃ z, boundary^[2*k] (4*x) = 4*z ∧ goodTail z ∧ agreesAbove 1 z (Phi^[2*k] x) := by
  induction k with
  | zero => exact ⟨x, rfl, hx, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, hzGood, hag⟩ := ih
    obtain ⟨hnGood, hnag⟩ := goodTail_two_step hzGood hag
    refine ⟨bStep (Phi z), ?_, hnGood, ?_⟩
    · rw [show 2*(k+1) = 2+2*k by omega, Function.iterate_add_apply, hz, step_101_two_steps]
    · rw [show 2*(k+1) = 2+2*k by omega, Function.iterate_add_apply]
      exact hnag

/-- After removing the two boundary bits, agreement above depth three holds at every tick. -/
theorem physical_agreement {x : Nat} (hx : goodTail x) (t : Nat) :
    agreesAbove 3 (boundary^[t] (4*x) / 4) (Phi^[t] x) := by
  obtain ⟨z, hz, _, ha⟩ := even_agreement hx (t/2)
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · rw [show t = 2*(t/2) by omega, hz, show 4*z/4 = z by omega]
    exact fun j hj => ha j (by omega)
  · rw [show t = (2*(t/2)).succ by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply', hz, step_101_four_mul, show (4*Phi z+1)/4 = Phi z by omega]
    exact phi_agreesAbove ha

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

private theorem reduce_to_pure (hΦ : NoPeriodicReadout Phi) {x d : Nat} (hx : goodTail x)
    (hu : ∀ K, ∃ t, K < boundary^[t] (4*x)) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] (4*x)).testBit (t+d)) :=
  readout_of_agreement hΦ (physical_agreement hx) hu

def additional101 (x : Nat) : Prop :=
  x % 64 = 8 ∨ x % 64 = 12 ∨ x % 64 = 16 ∨ x % 64 = 20 ∨ x % 64 = 21 ∨
    x % 64 = 25 ∨ x % 64 = 40 ∨ x % 64 = 44 ∨ x % 64 = 45 ∨ x % 64 = 49 ∨
    x % 64 = 53 ∨ x % 64 = 57

/-- FinConf excludes all readouts on twelve additional classes modulo 64. -/
theorem noPeriodicReadout_101_additional (hF : FinConfRows) {x d : Nat} (hx : additional101 x)
    (hu : ∀ K, ∃ t, K < boundary^[t] x) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] x).testBit (t+d)) := by
  have hΦ := noPeriodicReadout_Phi (genuineFrozen_iff_finConfRows.mpr hF)
  have hs : (x % 4 = 0 ∧ goodTail (x / 4)) ∨
      (x % 4 = 1 ∧ goodTail (bStep (x / 4))) := by
    have hd : x/4 % 16 = (x%64)/4 := by omega
    have hx4 : x%4 = (x%64)%4 := by omega
    have hf : ∀ r : Fin 64, additional101 r.val →
        (r.val%4 = 0 ∧ goodTail (r.val/4)) ∨
          (r.val%4 = 1 ∧ goodTail (bStep (r.val/4))) := by
      unfold additional101
      decide +kernel
    have hr := hf ⟨x%64, Nat.mod_lt _ (by decide)⟩ (by simpa [additional101] using hx)
    simp only at hr
    rcases hr with ⟨h0,h⟩ | ⟨h1,h⟩
    · exact Or.inl ⟨hx4.trans h0, by unfold goodTail at *; simpa only [hd, Nat.mod_eq_of_lt (by omega : x%64/4 < 16)] using h⟩
    · refine Or.inr ⟨hx4.trans h1, ?_⟩
      have hh := bstep_mod (n := 4) (x := x/4) (y := (x%64)/4) (by omega)
      unfold goodTail at h ⊢
      change bStep (x/4)%16 = bStep ((x%64)/4)%16 at hh
      rwa [hh]
  rcases hs with ⟨h0,h⟩ | ⟨h1,h⟩
  · have ex : x = 4 * (x/4) := by omega
    have hh := reduce_to_pure hΦ (d := d) h (by rwa [← ex])
    simpa only [← ex] using hh
  · have ex : x = 4 * (x/4)+1 := by omega
    have hstep : boundary x = 4 * bStep (x/4) := by
      conv_lhs => rw [ex]
      exact step_101_four_mul_add_one _
    intro hp
    refine reduce_to_pure hΦ (d := 1+d) h (fun K => ?_) ?_
    · obtain ⟨t, ht, htK⟩ := unbounded_after hu 1 K
      use t-1
      rw [← hstep]
      change K < boundary^[t-1] (boundary^[1] x)
      rwa [← Function.iterate_add_apply, show t-1+1 = t by omega]
    · have hp' := eventuallyPeriodic_shift 1 hp
      rw [← hstep]
      change EventuallyPeriodic (fun t => (boundary^[t] (boundary^[1] x)).testBit (t+(1+d)))
      simpa only [← Function.iterate_add_apply, Nat.add_assoc] using hp'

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

/-- An entry records the first matching bit and the two seed representatives. -/
abbrev ClockWitness := Nat × Nat × Nat

/-- Witnesses beyond the twelve classes, generated by the independent temporal-column search. -/
def clockWitnesses : Nat → List ClockWitness
  | 16 => [
      (10, 0x556, 0x556), (10, 0x557, 0x556),
      (10, 0x55e, 0x556), (10, 0x56f, 0x556),
      (10, 0x57e, 0x556), (10, 0x58f, 0x556),
      (10, 0x5f6, 0x556), (10, 0x637, 0x556),
      (10, 0xd56, 0xd56), (10, 0xd57, 0xd56),
      (10, 0xd5e, 0xd56), (10, 0xd6f, 0xd56),
      (10, 0xd7e, 0xd56), (10, 0xd8f, 0xd56),
      (10, 0xdf6, 0xd56), (10, 0xe37, 0xd56),
      (11, 0xaac, 0xaab), (11, 0xaad, 0xaab),
      (11, 0xabc, 0xaab), (11, 0xadd, 0xaab),
      (11, 0xafc, 0xaab), (11, 0xb1d, 0xaab),
      (11, 0xbec, 0xaab), (11, 0xc6d, 0xaab),
      (11, 0x1aac, 0x1aab), (11, 0x1aad, 0x1aab),
      (11, 0x1abc, 0x1aab), (11, 0x1add, 0x1aab),
      (11, 0x1afc, 0x1aab), (11, 0x1b1d, 0x1aab),
      (11, 0x1bec, 0x1aab), (11, 0x1c6d, 0x1aab)]
  | 32 => [
      (27, 0xa5598f, 0xa55556), (27, 0x1e00a37, 0x1e55556),
      (27, 0x3e55237, 0x3e55556), (27, 0x4c5417e, 0x4c55556),
      (27, 0x5c5015e, 0x5c55556), (27, 0x7a5196f, 0x7a55556),
      (27, 0x8e54957, 0x8e55556), (27, 0x98491f6, 0x9855556),
      (27, 0xae0c97e, 0xac55556), (27, 0xae41157, 0xae55556),
      (27, 0xbc5895e, 0xbc55556), (27, 0xbec818f, 0xaa55556),
      (27, 0xc689956, 0xa855556), (27, 0xc855156, 0xc855556),
      (27, 0xda5416f, 0xda55556), (27, 0xf8559f6, 0xf855556),
      (27, 0x10a5598f, 0x10a55556), (27, 0x11e00a37, 0x11e55556),
      (27, 0x13e55237, 0x13e55556), (27, 0x14c5417e, 0x14c55556),
      (27, 0x15c5015e, 0x15c55556), (27, 0x17a5196f, 0x17a55556),
      (27, 0x18e54957, 0x18e55556), (27, 0x198491f6, 0x19855556),
      (27, 0x1ae0c97e, 0x1ac55556), (27, 0x1ae41157, 0x1ae55556),
      (27, 0x1bc5895e, 0x1bc55556), (27, 0x1bec818f, 0x1aa55556),
      (27, 0x1c689956, 0x1a855556), (27, 0x1c855156, 0x1c855556),
      (27, 0x1da5416f, 0x1da55556), (27, 0x1f8559f6, 0x1f855556),
      (28, 0x14ab31d, 0x14aaaab), (28, 0x3c0146d, 0x3caaaab),
      (28, 0x7caa46d, 0x7caaaab), (28, 0x98a82fc, 0x98aaaab),
      (28, 0xb8a02bc, 0xb8aaaab), (28, 0xf4a32dd, 0xf4aaaab),
      (28, 0x11ca92ad, 0x11caaaab), (28, 0x130923ec, 0x130aaaab),
      (28, 0x15c192fc, 0x158aaaab), (28, 0x15c822ad, 0x15caaaab),
      (28, 0x178b12bc, 0x178aaaab), (28, 0x17d9031d, 0x154aaaab),
      (28, 0x18d132ac, 0x150aaaab), (28, 0x190aa2ac, 0x190aaaab),
      (28, 0x1b4a82dd, 0x1b4aaaab), (28, 0x1f0ab3ec, 0x1f0aaaab),
      (28, 0x214ab31d, 0x214aaaab), (28, 0x23c0146d, 0x23caaaab),
      (28, 0x27caa46d, 0x27caaaab), (28, 0x298a82fc, 0x298aaaab),
      (28, 0x2b8a02bc, 0x2b8aaaab), (28, 0x2f4a32dd, 0x2f4aaaab),
      (28, 0x31ca92ad, 0x31caaaab), (28, 0x330923ec, 0x330aaaab),
      (28, 0x35c192fc, 0x358aaaab), (28, 0x35c822ad, 0x35caaaab),
      (28, 0x378b12bc, 0x378aaaab), (28, 0x37d9031d, 0x354aaaab),
      (28, 0x38d132ac, 0x350aaaab), (28, 0x390aa2ac, 0x390aaaab),
      (28, 0x3b4a82dd, 0x3b4aaaab), (28, 0x3f0ab3ec, 0x3f0aaaab)]
  | _ => []

private def checkWitness (q : Nat) (w : ClockWitness) : Bool :=
  decide (clockMatch w.1 q w.2.1 w.2.2)

private theorem checked16 : (clockWitnesses 16).all (checkWitness 16) = true := by
  decide +kernel

private theorem checked32 : (clockWitnesses 32).all (checkWitness 32) = true := by
  decide +kernel

theorem clockMatch_of_witness {q : Nat} {w : ClockWitness} (hw : w ∈ clockWitnesses q) :
    (q=16 ∨ q=32) ∧ clockMatch w.1 q w.2.1 w.2.2 := by
  by_cases h16 : q = 16
  · subst q
    exact ⟨Or.inl rfl, of_decide_eq_true (List.all_eq_true.mp checked16 w hw)⟩
  by_cases h32 : q = 32
  · subst q
    exact ⟨Or.inr rfl, of_decide_eq_true (List.all_eq_true.mp checked32 w hw)⟩
  · have hm : clockWitnesses q = [] := by
      unfold clockWitnesses
      split <;> first | contradiction | rfl
    simp [hm] at hw

/-- The extra cylinders in either phase of the original `(1,0,1)` boundary. -/
def deepCylinder (x : Nat) : Prop :=
  ∃ q, ∃ w ∈ clockWitnesses q,
    (x%4=0 ∧ (x/4)%2^(w.1+2) = w.2.1%2^(w.1+2)) ∨
      (x%4=1 ∧ (bStep (x/4))%2^(w.1+2) = w.2.1%2^(w.1+2))

/-- The kernel-checked deep cylinders transfer the full physical readout under FinConf. -/
theorem noPeriodicReadout_101_clock_cylinders (hF : FinConfRows) {x d : Nat} (hx : deepCylinder x)
    (hu : ∀ K, ∃ t, K < boundary^[t] x) :
    ¬ EventuallyPeriodic (fun t => (boundary^[t] x).testBit (t+d)) := by
  obtain ⟨q, w, hw, hx⟩ := hx
  obtain ⟨hq, cert⟩ := clockMatch_of_witness hw
  have pos : 0 < q := by omega
  have even : q%2=0 := by omega
  rcases hx with ⟨h0, res⟩ | ⟨h1, res⟩
  · have ex : x = 4*(x/4) := by omega
    have hh := noPeriodicReadout_of_clockMatch hF (d := d) pos even cert res (by rwa [← ex])
    simpa only [← ex] using hh
  · have ex : x = 4*(x/4)+1 := by omega
    have hstep : boundary x = 4*bStep (x/4) := by
      conv_lhs => rw [ex]
      exact step_101_four_mul_add_one _
    intro hp
    refine noPeriodicReadout_of_clockMatch hF (d := 1+d) pos even cert res (fun K => ?_) ?_
    · obtain ⟨t, ht, htK⟩ := unbounded_after hu 1 K
      use t-1
      rw [← hstep]
      change K < boundary^[t-1] (boundary^[1] x)
      rwa [← Function.iterate_add_apply, show t-1+1 = t by omega]
    · have hp' := eventuallyPeriodic_shift 1 hp
      rw [← hstep]
      change EventuallyPeriodic (fun t => (boundary^[t] (boundary^[1] x)).testBit (t+(1+d)))
      simpa only [← Function.iterate_add_apply, Nat.add_assoc] using hp'

end Rule30Equivalents.FrozenBoundaryOrbitAgreement
