module

public import Ruliology.CellularAutomata.Rule30ClosingLaw

/-!
# Period doublings and conserved bits of odd right-edge orbits

The OR gate clock is the bit recurrence of the right-edge map
`r ↦ r xor ((r <<< 1) ||| (r <<< 2))`, also for infinite bit strings.
For every seed with low bit one, its first three prefix exponents are
0, 1, 1. This removes the positive-exponent hypothesis from the kit's
closing law. The five-column bound then gives a three-fifths bound
with a fixed additive constant at every prefix length.
Two low-bit conservation identities follow from the local recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OddEdgePeriods

open Rule30GateClocks Rule30ClosingLaw

def gates (_ : Nat) (a b : Bool) : Bool := a || b

/-- The gate-clock update is the packed right-edge update on natural numbers. -/
theorem packed_step (r j : Nat) :
    (r ^^^ ((r <<< 1) ||| (r <<< 2))).testBit j = step gates r.testBit j := by
  rcases j with _ | _ | j
  · simp [step, gates]
  · simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, step, gates]
  · have h1 : 1 ≤ j+2 := by omega
    have h2 : 2 ≤ j+2 := by omega
    have e1 : j+2-1 = j+1 := by omega
    have e2 : j+2-2 = j := by omega
    simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, step, gates, h1, h2, e1, e2]


def I2 (x : Nat → Bool) : Bool := xor (x 1) (x 2)

def I5 (x : Nat → Bool) : Bool := xor (x 5) (x 1 && (x 3 || x 4))

theorem low_bit (x : Nat → Bool) : step gates x 0 = x 0 := by
  simp [step, gates]

theorem I2_step (x : Nat → Bool) (hx : x 0 = true) : I2 (step gates x) = I2 x := by
  cases h1 : x 1 <;> cases h2 : x 2 <;> simp [I2, step, gates, hx, h1, h2]

theorem I5_step (x : Nat → Bool) (hx : x 0 = true) (h : I2 x = false) :
    I5 (step gates x) = I5 x := by
  cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;>
    cases h5 : x 5 <;> simp_all [I2, I5, step, gates]

theorem orbit_invariants (x : Nat → Bool) (hx : x 0 = true) (t : Nat) :
    orbit gates x t 0 = true ∧ I2 (orbit gates x t) = I2 x ∧
      (I2 x = false → I5 (orbit gates x t) = I5 x) := by
  induction t with
  | zero => exact ⟨hx, rfl, fun _ => rfl⟩
  | succ t ih =>
    change step gates (orbit gates x t) 0 = true ∧
      I2 (step gates (orbit gates x t)) = I2 x ∧
      (I2 x = false → I5 (step gates (orbit gates x t)) = I5 x)
    refine ⟨(low_bit _).trans ih.1, (I2_step _ ih.1).trans ih.2.1, ?_⟩
    intro h
    exact (I5_step _ ih.1 (ih.2.1.trans h)).trans (ih.2.2 h)

theorem initial_exponents (x : Nat → Bool) (hx : x 0 = true) :
    prefixExp gates x 1 = 0 ∧ prefixExp gates x 2 = 1 ∧ prefixExp gates x 3 = 1 := by
  cases h : x 1 <;> simp [prefixExp, force, xsum, col, orbit, step, gates, hx, h]

theorem no_three_doublings (x : Nat → Bool) (hx : x 0 = true) (n : Nat) :
    prefixExp gates x (n+1) = prefixExp gates x n ∨
    prefixExp gates x (n+2) = prefixExp gates x (n+1) ∨
    prefixExp gates x (n+3) = prefixExp gates x (n+2) := by
  obtain ⟨h1,h2,h3⟩ := initial_exponents x hx
  rcases n with _ | _ | n
  · exact Or.inl (h1.trans rfl)
  · exact Or.inr (Or.inl (h3.trans h2.symm))
  · have hb := prefixExp_mono gates x 2 n
    rw [h2, Nat.add_comm] at hb
    exact no_three_at gates x (fun _ => quadratic_or) hb

/-- The first prefix of exponent two, if reached, has at least four bits. -/
private theorem before_two_or_reached (x : Nat → Bool) (hx : x 0 = true) (n : Nat) :
    prefixExp gates x n ≤ 1 ∨ ∃ j, 4 ≤ j ∧ j ≤ n ∧ prefixExp gates x j = 2 := by
  induction n with
  | zero => exact Or.inl (by change 0 ≤ 1; omega)
  | succ n ih =>
    rcases ih with h | ⟨j, hj, hjn, he⟩
    · by_cases hnext : prefixExp gates x (n+1) ≤ 1
      · exact Or.inl hnext
      have he : prefixExp gates x (n+1) = 2 := by
        rcases prefixExp_succ_cases gates x n with he | he <;> omega
      have hj : 4 ≤ n+1 := by
        by_cases hsmall : 4 ≤ n+1
        · exact hsmall
        have hm := prefixExp_mono gates x (n+1) (3-(n+1))
        rw [show n+1+(3-(n+1))=3 by omega, he, (initial_exponents x hx).2.2] at hm
        omega
      exact Or.inr ⟨n+1, hj, Nat.le_refl _, he⟩
    · exact Or.inr ⟨j, hj, by omega, he⟩

/-- An unconditional three-fifths bound, including before exponent two. -/
theorem five_mul_prefix_exp_le (x : Nat → Bool) (hx : x 0 = true) (n : Nat) :
    5 * prefixExp gates x n ≤ 3*n+6 := by
  rcases before_two_or_reached x hx n with h | ⟨j, hj, hjn, he⟩
  · omega
  · have hh := five_mul_prefixExp_sub_le gates x (fun _ => quadratic_or)
      (n := j) (by omega) (n-j)
    rw [show j+(n-j)=n by omega, he] at hh
    omega

/-! ## Unique period-2 / period-4 odd OR orbits, seed-free 3/5 quadratic bound, and sub-affine half-degree vanishing -/

open Rule30DifferenceOrder

/-- Alternating odd right-edge stripe `1, 0, 1, 0, 1, 0, ...` (`j % 2 = 0`). -/
def oddStripeA (j : Nat) : Bool := decide (j % 2 = 0)

/-- Partner odd right-edge stripe `1, 1, 0, 1, 0, 1, ...` (`j = 0` or `j % 2 = 1`). -/
def oddStripeB (j : Nat) : Bool := if j = 0 then true else decide (j % 2 = 1)

/-- **Period-`2` Swap of the Alternating Odd Stripes (`step_oddStripe_swap`):** `step gates`
exchanges `oddStripeA` and `oddStripeB`. -/
theorem step_oddStripe_swap :
    step gates oddStripeA = oddStripeB ∧ step gates oddStripeB = oddStripeA := by
  refine ⟨?_, ?_⟩
  · funext j
    rcases j with _ | _ | m
    · decide
    · decide
    · change xor (oddStripeA (m + 2)) (oddStripeA (m + 1) || oddStripeA m) = oddStripeB (m + 2)
      unfold oddStripeA oddStripeB
      rw [ite_eq_right (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]
  · funext j
    rcases j with _ | _ | _ | m
    · decide
    · decide
    · decide
    · change xor (oddStripeB (m + 3)) (oddStripeB (m + 2) || oddStripeB (m + 1)) = oddStripeA (m + 3)
      unfold oddStripeA oddStripeB
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]

/-- **No Fixed Points on Odd Right-Edge Orbits (`no_odd_fixed_point`):** bit `1` flips at every
step whenever bit `0` is `true`, so no odd bit-string has period `1`. -/
theorem no_odd_fixed_point (x : Nat -> Bool) (hx : x 0 = true) :
    step gates x ≠ x := by
  intro heq
  have h1 := congrFun heq 1
  change xor (x 1) (x 0 || false) = x 1 at h1
  rw [hx] at h1
  revert h1
  cases x 1 <;> decide

private theorem orbit_oddStripe (t : Nat) :
    orbit gates oddStripeA t = (if t % 2 = 0 then oddStripeA else oddStripeB) ∧
    orbit gates oddStripeB t = (if t % 2 = 0 then oddStripeB else oddStripeA) := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
      change step gates (orbit gates oddStripeA t) = _ ∧ step gates (orbit gates oddStripeB t) = _
      rw [ih.1, ih.2]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · simp [ht, Nat.add_mod, step_oddStripe_swap.1, step_oddStripe_swap.2]
      · simp [ht, Nat.add_mod, step_oddStripe_swap.1, step_oddStripe_swap.2]

private theorem orbit_congr_prefix (g : Nat -> Bool -> Bool -> Bool) {x y : Nat -> Bool} {m : Nat}
    (hag : forall i, i ≤ m -> x i = y i) :
    forall t i, i ≤ m -> orbit g x t i = orbit g y t i := by
  intro t
  induction t with
  | zero => intro i hi; exact hag i hi
  | succ t ih =>
      intro i hi
      change step g (orbit g x t) i = step g (orbit g y t) i
      rcases i with _ | _ | k
      · simp [step, ih 0 hi]
      · simp [step, ih 1 hi, ih 0 (by omega)]
      · simp [step, ih (k + 2) hi, ih (k + 1) (by omega), ih k (by omega)]

private theorem exists_least_nat {p : Nat -> Prop} (hex : exists n, p n) :
    exists n, p n ∧ forall k, k < n -> ¬ p k := by
  obtain ⟨n, hn⟩ := hex
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hlt : exists k, k < n ∧ p k
      · obtain ⟨k, hkn, hpk⟩ := hlt
        exact ih k hkn hpk
      · exact ⟨n, hn, fun k hkn hpk => hlt ⟨k, hkn, hpk⟩⟩

private theorem stripe_succ_neg (b : Bool) (m : Nat) (hm : 1 ≤ m) :
    (if b then oddStripeB else oddStripeA) (m + 1) = !(if b then oddStripeB else oddStripeA) m := by
  cases b
  · change oddStripeA (m + 1) = !oddStripeA m
    unfold oddStripeA
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.add_mod]
  · change oddStripeB (m + 1) = !oddStripeB m
    unfold oddStripeB
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.add_mod]

private theorem orbit_stripe_flip (b : Bool) (t j : Nat) (hj : 1 ≤ j) :
    orbit gates (if b then oddStripeB else oddStripeA) t j =
      xor ((if b then oddStripeB else oddStripeA) j) (decide (t % 2 = 1)) := by
  cases b
  · change orbit gates oddStripeA t j = xor (oddStripeA j) (decide (t % 2 = 1))
    rw [(orbit_oddStripe t).1]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp [ht]
    · rw [ite_eq_right (by omega), decide_eq_true ht]
      unfold oddStripeA oddStripeB
      rw [ite_eq_right (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;> simp [hj2]
  · change orbit gates oddStripeB t j = xor (oddStripeB j) (decide (t % 2 = 1))
    rw [(orbit_oddStripe t).2]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp [ht]
    · rw [ite_eq_right (by omega), decide_eq_true ht]
      unfold oddStripeA oddStripeB
      rw [ite_eq_right (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;> simp [hj2]

private theorem first_dev_antiperiods {x : Nat -> Bool} (hx : x 0 = true)
    (hneA : x ≠ oddStripeA) (hneB : x ≠ oddStripeB) :
    exists m, 1 ≤ m ∧
      (forall t, orbit gates x (t + 2) (m + 2) = !orbit gates x t (m + 2)) ∧
      (forall t, orbit gates x (t + 4) (m + 3) = !orbit gates x t (m + 3)) := by
  let tgt : Nat -> Bool := if x 1 then oddStripeB else oddStripeA
  have hne : exists k, x k ≠ tgt k := by
    apply Classical.byContradiction
    intro hno
    have hall : x = tgt := funext fun k => Classical.byContradiction fun hk => hno ⟨k, hk⟩
    dsimp [tgt] at hall
    cases hx1 : x 1
    · simp [hx1] at hall; exact hneA hall
    · simp [hx1] at hall; exact hneB hall
  obtain ⟨k, hkne, hkmin⟩ := exists_least_nat hne
  have hk0 : k ≠ 0 := by
    intro rfl; apply hkne; dsimp [tgt]; cases x 1 <;> simpa [oddStripeA, oddStripeB] using hx
  have hk1 : k ≠ 1 := by
    intro rfl; apply hkne; dsimp [tgt]; cases hx1 : x 1 <;> simp [oddStripeA, oddStripeB]
  obtain ⟨m, rfl⟩ : exists m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hag : forall i, i ≤ m -> x i = tgt i := fun i hi =>
    Classical.byContradiction fun hni => hkmin i (by omega) hni
  have hxm1 : x (m + 1) = tgt m := by
    have hsn := stripe_succ_neg (x 1) m hm1
    change tgt (m + 1) = !tgt m at hsn
    rw [hsn] at hkne
    revert hkne; cases x (m + 1) <;> cases tgt m <;> decide
  have horb_le : forall t i, i ≤ m -> orbit gates x t i = orbit gates tgt t i :=
    orbit_congr_prefix gates hag
  have horb_m : forall t, orbit gates x t m = xor (tgt m) (decide (t % 2 = 1)) := by
    intro t; rw [horb_le t m (Nat.le_refl _)]; exact orbit_stripe_flip (x 1) t m hm1
  have hforce_m1 : forall t, (orbit gates x t m || orbit gates x t (m - 1)) = true := by
    intro t
    by_cases hm_eq : m = 1
    · subst hm_eq
      simp only [Nat.sub_self]
      have h0 : orbit gates x t 0 = true := (orbit_invariants x hx t).1
      rw [h0, Bool.or_true]
    · have hm2 : 2 ≤ m := by omega
      have hob1 : orbit gates x t (m - 1) = xor (tgt (m - 1)) (decide (t % 2 = 1)) := by
        rw [horb_le t (m - 1) (by omega)]; exact orbit_stripe_flip (x 1) t (m - 1) (by omega)
      have htm : tgt m = !tgt (m - 1) := by
        have hs := stripe_succ_neg (x 1) (m - 1) (by omega)
        simpa [show m - 1 + 1 = m by omega] using hs
      rw [horb_m t, hob1, htm]
      cases tgt (m - 1) <;> cases decide (t % 2 = 1) <;> rfl
  have horb_m1 : forall t, orbit gates x t (m + 1) = xor (tgt m) (decide (t % 2 = 1)) := by
    intro t
    induction t with
    | zero => simpa [orbit] using hxm1
    | succ t ih =>
        have hst : orbit gates x (t + 1) (m + 1) =
            xor (orbit gates x t (m + 1)) (orbit gates x t m || orbit gates x t (m - 1)) := by
          obtain ⟨r, rfl⟩ : exists r, m = r + 1 := ⟨m - 1, by omega⟩
          rfl
        rw [hst, ih, hforce_m1 t]
        rcases Nat.mod_two_eq_zero_or_one t with ht | ht
        · have ht1 : (t + 1) % 2 = 1 := by omega
          rw [ht, ht1]; cases tgt m <;> rfl
        · have ht1 : (t + 1) % 2 = 0 := by omega
          rw [ht, ht1]; cases tgt m <;> rfl
  have hstep_m2 : forall t, orbit gates x (t + 1) (m + 2) =
      xor (orbit gates x t (m + 2)) (xor (tgt m) (decide (t % 2 = 1))) := by
    intro t
    have hst : orbit gates x (t + 1) (m + 2) =
        xor (orbit gates x t (m + 2)) (orbit gates x t (m + 1) || orbit gates x t m) := rfl
    rw [hst, horb_m1 t, horb_m t, Bool.or_self]
  have hanti2 : forall t, orbit gates x (t + 2) (m + 2) = !orbit gates x t (m + 2) := by
    intro t
    rw [show t + 2 = (t + 1) + 1 by omega, hstep_m2 (t + 1), hstep_m2 t]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have ht1 : (t + 1) % 2 = 1 := by omega
      rw [ht, ht1]; cases orbit gates x t (m + 2) <;> cases tgt m <;> rfl
    · have ht1 : (t + 1) % 2 = 0 := by omega
      rw [ht, ht1]; cases orbit gates x t (m + 2) <;> cases tgt m <;> rfl
  refine ⟨m, hm1, hanti2, fun t => ?_⟩
  have hstep_m3 : forall u, orbit gates x (u + 1) (m + 3) =
      xor (orbit gates x u (m + 3)) (orbit gates x u (m + 2) || xor (tgt m) (decide (u % 2 = 1))) := by
    intro u
    have hst : orbit gates x (u + 1) (m + 3) =
        xor (orbit gates x u (m + 3)) (orbit gates x u (m + 2) || orbit gates x u (m + 1)) := rfl
    rw [hst, horb_m1 u]
  rw [show t + 4 = (((t + 1) + 1) + 1) + 1 by omega,
      hstep_m3 (((t + 1) + 1) + 1), hstep_m3 ((t + 1) + 1), hstep_m3 (t + 1), hstep_m3 t,
      show ((t + 1) + 1) + 1 = (t + 1) + 2 by omega, show (t + 1) + 1 = t + 2 by omega,
      hanti2 (t + 1), hanti2 t]
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have ht1 : (t + 1) % 2 = 1 := by omega
    have ht2 : (t + 2) % 2 = 0 := by omega
    have ht3 : (t + 1 + 2) % 2 = 1 := by omega
    simp only [ht, ht1, ht2, ht3, show (0 = 1) = False by decide, decide_false, decide_true]
    cases orbit gates x t (m + 3) <;> cases orbit gates x t (m + 2) <;> cases orbit gates x (t + 1) (m + 2) <;> cases tgt m <;> rfl
  · have ht1 : (t + 1) % 2 = 0 := by omega
    have ht2 : (t + 2) % 2 = 1 := by omega
    have ht3 : (t + 1 + 2) % 2 = 0 := by omega
    simp only [ht, ht1, ht2, ht3, show (0 = 1) = False by decide, decide_false, decide_true]
    cases orbit gates x t (m + 3) <;> cases orbit gates x t (m + 2) <;> cases orbit gates x (t + 1) (m + 2) <;> cases tgt m <;> rfl

/-- **Exact Period-`2` Classification of Odd OR Right-Edge Orbits (`odd_orbit_period_two_iff`):**
among all infinite bit-strings with `x 0 = true`, `oddStripeA` and `oddStripeB` are the unique
orbits of period `2`. -/
theorem odd_orbit_period_two_iff {x : Nat -> Bool} (hx : x 0 = true) :
    (forall t, orbit gates x (t + 2) = orbit gates x t) ↔ (x = oddStripeA ∨ x = oddStripeB) := by
  constructor
  · intro hper
    apply Classical.byContradiction
    intro hnot
    have hneA : x ≠ oddStripeA := fun h => hnot (Or.inl h)
    have hneB : x ≠ oddStripeB := fun h => hnot (Or.inr h)
    obtain ⟨m, _, hanti2, _⟩ := first_dev_antiperiods hx hneA hneB
    have heq := congrFun (hper 0) (m + 2)
    have han := hanti2 0
    rw [heq] at han
    revert han; cases orbit gates x 0 (m + 2) <;> decide
  · rintro (rfl | rfl) <;> intro t
    · rw [(orbit_oddStripe (t + 2)).1, (orbit_oddStripe t).1, show (t + 2) % 2 = t % 2 by omega]
    · rw [(orbit_oddStripe (t + 2)).2, (orbit_oddStripe t).2, show (t + 2) % 2 = t % 2 by omega]

/-- **Exact Period-`4` Collapse on Odd OR Right-Edge Orbits (`odd_orbit_period_four_iff`):**
no infinite odd bit-string has least period `4`; `orbit gates x` has period dividing `4` iff
`x = oddStripeA ∨ x = oddStripeB`. -/
theorem odd_orbit_period_four_iff {x : Nat -> Bool} (hx : x 0 = true) :
    (forall t, orbit gates x (t + 4) = orbit gates x t) ↔ (x = oddStripeA ∨ x = oddStripeB) := by
  constructor
  · intro hper
    apply Classical.byContradiction
    intro hnot
    have hneA : x ≠ oddStripeA := fun h => hnot (Or.inl h)
    have hneB : x ≠ oddStripeB := fun h => hnot (Or.inr h)
    obtain ⟨m, _, _, hanti4⟩ := first_dev_antiperiods hx hneA hneB
    have heq := congrFun (hper 0) (m + 3)
    have han := hanti4 0
    rw [heq] at han
    revert han; cases orbit gates x 0 (m + 3) <;> decide
  · intro hstr t
    have hp2 := (odd_orbit_period_two_iff hx).mpr hstr
    rw [show t + 4 = (t + 2) + 2 by omega, hp2 (t + 2), hp2 t]

/-- **Exponent-`3` Escape Outside the Alternating Stripes (`odd_prefixExp_ge_three_of_ne_stripe`):**
every odd bit-string `x` distinct from `oddStripeA` and `oddStripeB` reaches `3 <= prefixExp gates x n`.
-/
theorem odd_prefixExp_ge_three_of_ne_stripe {x : Nat -> Bool} (hx : x 0 = true)
    (hneA : x ≠ oddStripeA) (hneB : x ≠ oddStripeB) :
    exists n, 3 ≤ prefixExp gates x n := by
  obtain ⟨m, _, _, hanti4⟩ := first_dev_antiperiods hx hneA hneB
  refine ⟨m + 4, ?_⟩
  apply Classical.byContradiction
  intro hlt
  have hle2 : prefixExp gates x (m + 4) ≤ 2 := by omega
  have hdvd : 2 ^ prefixExp gates x (m + 4) ∣ 4 := by
    have hpow := Nat.pow_dvd_pow 2 hle2
    simpa using hpow
  have hper := (prefix_period_iff gates x (m + 4) 4).mpr hdvd (m + 4) (Nat.le_refl _) 0
  change orbit gates x 4 (m + 3) = orbit gates x 0 (m + 3) at hper
  have han := hanti4 0
  rw [hper] at han
  revert han; cases orbit gates x 0 (m + 3) <;> decide

/-! ### 2. Seed-free `3/5` prefix-exponent bounds across all depth-varying quadratic gate families -/

private theorem before_two_or_reached_all (g : Nat -> Bool -> Bool -> Bool) (x : Nat -> Bool) (n : Nat) :
    prefixExp g x n ≤ 1 ∨ exists j, 2 ≤ j ∧ j ≤ n ∧ prefixExp g x j = 2 := by
  induction n with
  | zero => exact Or.inl (by change 0 ≤ 1; omega)
  | succ n ih =>
      rcases ih with h | ⟨j, hj2, hjn, he⟩
      · by_cases hnext : prefixExp g x (n + 1) ≤ 1
        · exact Or.inl hnext
        · have he2 : prefixExp g x (n + 1) = 2 := by
            rcases prefixExp_succ_cases g x n with hc | hc <;> omega
          have hn1 : 2 ≤ n + 1 := by
            rcases n with _ | n
            · have h0 : prefixExp g x 0 = 0 := rfl
              rcases prefixExp_succ_cases g x 0 with hc | hc <;> omega
            · omega
          exact Or.inr ⟨n + 1, hn1, Nat.le_refl _, he2⟩
      · exact Or.inr ⟨j, hj2, by omega, he⟩

/-- **Universal Seed-Free `3/5`-Slope Bound for Quadratic Gate Clocks (`five_mul_prefixExp_le_quadratic`):**
for every depth-varying quadratic gate family `g`, every seed `x` (odd or even), and every `n`,
`5 * prefixExp g x n <= 3 * n + 12`. -/
theorem five_mul_prefixExp_le_quadratic (g : Nat -> Bool -> Bool -> Bool) (x : Nat -> Bool)
    (hq : forall j, Quadratic (g j)) (n : Nat) :
    5 * prefixExp g x n ≤ 3 * n + 12 := by
  rcases before_two_or_reached_all g x n with h | ⟨j, hj2, hjn, he⟩
  · omega
  · have hh := five_mul_prefixExp_sub_le g x hq (n := j) (by omega) (n - j)
    rw [show j + (n - j) = n by omega, he] at hh
    omega

/-- **Sharpened Seed-Free `3/5` Bound Under Vacuum-Preserving Depth `0` (`five_mul_prefixExp_le_zero_idle`):**
whenever `g 0 false false = false`, `prefixExp g x 1 = 0` for all seeds `x`, sharpening the
universal quadratic bound to `5 * prefixExp g x n <= 3 * n + 9`. -/
theorem five_mul_prefixExp_le_zero_idle (g : Nat -> Bool -> Bool -> Bool) (x : Nat -> Bool)
    (hq : forall j, Quadratic (g j)) (h0 : g 0 false false = false) (n : Nat) :
    prefixExp g x 1 = 0 ∧ 5 * prefixExp g x n ≤ 3 * n + 9 := by
  have hp1 : prefixExp g x 1 = 0 := by
    simp [prefixExp, force, xsum, col, h0]
  refine ⟨hp1, ?_⟩
  rcases before_two_or_reached_all g x n with h | ⟨j, hj2, hjn, he⟩
  · omega
  · have hj3 : 3 ≤ j := by
      by_cases h3 : 3 ≤ j
      · exact h3
      · have hj_eq : j = 2 := by omega
        rw [hj_eq] at he
        have hc2 := prefixExp_succ_cases g x 1
        change prefixExp g x 2 = prefixExp g x 1 ∨ prefixExp g x 2 = prefixExp g x 1 + 1 at hc2
        rcases hc2 with hc | hc <;> omega
    have hh := five_mul_prefixExp_sub_le g x hq (n := j) (by omega) (n - j)
    rw [show j + (n - j) = n by omega, he] at hh
    omega

/-! ### 3. Sub-affine half-degree vanishing and logarithmic prefix exponents inside `Quadratic` -/

/-- The quadratic gate `g210_clock b s = !b && s` and its constant gate family `gates210`. -/
def g210_clock (b s : Bool) : Bool := !b && s
def gates210 (_ : Nat) (b s : Bool) : Bool := g210_clock b s

/-- `g210_clock` is genuinely quadratic (`Quadratic g210_clock`). -/
theorem quadratic_g210_clock : Quadratic g210_clock := by
  unfold Quadratic deriv g210_clock
  decide

/-- Alternating-gap guard chain capturing the `m`-th forward difference of `force gates210 x d`. -/
def guardChain (x : Nat -> Bool) : Nat -> Nat -> Nat -> Bool
  | 0, d, t => !col gates210 x d t && col gates210 x (d - 1) t
  | m + 1, d, t => !col gates210 x d t && guardChain x m (d - 2) t

private theorem col210_step (x : Nat -> Bool) (k t : Nat) :
    col gates210 x (k + 1) (t + 1) =
      xor (col gates210 x (k + 1) t) (!col gates210 x k t && col gates210 x (k - 1) t) :=
  col_step gates210 x k t

private theorem guardChain_zero_depth (x : Nat -> Bool) : forall m t, guardChain x m 0 t = false := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih => intro t; simp [guardChain, ih t]

private theorem guardChain_one_depth (x : Nat -> Bool) : forall m t, guardChain x m 1 t = false := by
  intro m
  induction m with
  | zero =>
      intro t
      change (!col gates210 x 1 t && col gates210 x 0 t) = false
      have h0 : col gates210 x 0 t = false := rfl
      rw [h0, Bool.and_false]
  | succ m _ =>
      intro t
      change (!col gates210 x 1 t && guardChain x m 0 t) = false
      rw [guardChain_zero_depth x m t, Bool.and_false]

private theorem guardChain_next_false_of_true (x : Nat -> Bool) :
    forall m j t, col gates210 x j t = true -> guardChain x m j (t + 1) = false := by
  intro m
  induction m with
  | zero =>
      intro j t hj
      rcases j with _ | _ | r
      · exact Bool.noConfusion hj
      · exact guardChain_one_depth x 0 (t + 1)
      · change (!col gates210 x (r + 2) (t + 1) && col gates210 x (r + 1) (t + 1)) = false
        rw [col210_step x (r + 1) t, col210_step x r t, hj]
        simp only [Nat.add_sub_cancel]
        cases col gates210 x (r + 1) t <;> cases col gates210 x r t <;> cases col gates210 x (r - 1) t <;> rfl
  | succ m ih =>
      intro j t hj
      rcases j with _ | _ | _ | q
      · exact Bool.noConfusion hj
      · exact guardChain_one_depth x (m + 1) (t + 1)
      · change (!col gates210 x 2 (t + 1) && guardChain x m 0 (t + 1)) = false
        rw [guardChain_zero_depth x m (t + 1), Bool.and_false]
      · change (!col gates210 x (q + 3) (t + 1) && guardChain x m (q + 1) (t + 1)) = false
        cases hq1 : col gates210 x (q + 1) t with
        | true => rw [ih (q + 1) t hq1, Bool.and_false]
        | false =>
            have h3 : col gates210 x (q + 3) (t + 1) = true := by
              rw [col210_step x (q + 2) t, hj, show q + 2 - 1 = q + 1 by omega, hq1, Bool.and_false]
              rfl
            rw [h3]; rfl

private theorem guardChain_curr_false_of_true (x : Nat -> Bool) :
    forall m j t, col gates210 x j t = true -> guardChain x m j t = false := by
  intro m j t hj
  cases m <;> simp [guardChain, hj]

private theorem dif_guardChain (x : Nat -> Bool) :
    forall m d t, dif (guardChain x m d) t = guardChain x (m + 1) d t := by
  intro m
  induction m with
  | zero =>
      intro d t
      rcases d with _ | _ | _ | k
      · simp [dif, guardChain_zero_depth]
      · simp [dif, guardChain_one_depth]
      · unfold dif
        have hc2 : col gates210 x 2 (t + 1) = col gates210 x 2 t := by
          have hs := col210_step x 1 t
          have h0 : col gates210 x 0 t = false := rfl
          simpa [h0] using hs
        have hc1 : col gates210 x 1 (t + 1) = col gates210 x 1 t := by
          have hs := col210_step x 0 t
          have h0 : col gates210 x 0 t = false := rfl
          simpa [h0] using hs
        change xor (!col gates210 x 2 (t + 1) && col gates210 x 1 (t + 1))
          (!col gates210 x 2 t && col gates210 x 1 t) =
          (!col gates210 x 2 t && guardChain x 0 0 t)
        rw [hc2, hc1, guardChain_zero_depth x 0 t, Bool.and_false]
        cases col gates210 x 2 t <;> cases col gates210 x 1 t <;> rfl
      · unfold dif
        change xor (!col gates210 x (k + 3) (t + 1) && col gates210 x (k + 2) (t + 1))
          (!col gates210 x (k + 3) t && col gates210 x (k + 2) t) =
          (!col gates210 x (k + 3) t && (!col gates210 x (k + 1) t && col gates210 x k t))
        rw [col210_step x (k + 2) t, col210_step x (k + 1) t,
            show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
        cases col gates210 x (k + 3) t <;> cases col gates210 x (k + 2) t <;>
          cases col gates210 x (k + 1) t <;> cases col gates210 x k t <;> rfl
  | succ m ih =>
      intro d t
      rcases d with _ | _ | _ | k
      · simp [dif, guardChain_zero_depth]
      · simp [dif, guardChain_one_depth]
      · unfold dif
        change xor (!col gates210 x 2 (t + 1) && guardChain x m 0 (t + 1))
          (!col gates210 x 2 t && guardChain x m 0 t) =
          (!col gates210 x 2 t && guardChain x (m + 1) 0 t)
        rw [guardChain_zero_depth, guardChain_zero_depth, guardChain_zero_depth]
        simp only [Bool.and_false]
        rfl
      · unfold dif
        change xor (!col gates210 x (k + 3) (t + 1) && guardChain x m (k + 1) (t + 1))
          (!col gates210 x (k + 3) t && guardChain x m (k + 1) t) =
          (!col gates210 x (k + 3) t && guardChain x (m + 1) (k + 1) t)
        cases hk1 : col gates210 x (k + 1) t with
        | true =>
            rw [guardChain_next_false_of_true x m (k + 1) t hk1,
                guardChain_curr_false_of_true x m (k + 1) t hk1,
                guardChain_curr_false_of_true x (m + 1) (k + 1) t hk1]
            simp only [Bool.and_false]
            rfl
        | false =>
            have hc3 : col gates210 x (k + 3) (t + 1) = col gates210 x (k + 3) t := by
              rw [col210_step x (k + 2) t, show k + 2 - 1 = k + 1 by omega, hk1,
                  Bool.and_false, Bool.xor_false]
            rw [hc3, ← ih (k + 1) t]
            unfold dif
            cases col gates210 x (k + 3) t <;> cases guardChain x m (k + 1) (t + 1) <;>
              cases guardChain x m (k + 1) t <;> rfl

private theorem difs_col210_eq_guardChain (x : Nat -> Bool) (k : Nat) :
    forall m t, difs (m + 1) (col gates210 x (k + 1)) t = guardChain x m k t := by
  intro m
  induction m with
  | zero =>
      intro t
      change xor (col gates210 x (k + 1) (t + 1)) (col gates210 x (k + 1) t) = guardChain x 0 k t
      rw [col210_step x k t]
      unfold guardChain
      cases col gates210 x (k + 1) t <;> cases (!col gates210 x k t && col gates210 x (k - 1) t) <;> rfl
  | succ m ih =>
      intro t
      change dif (difs (m + 1) (col gates210 x (k + 1))) t = guardChain x (m + 1) k t
      have hfun : difs (m + 1) (col gates210 x (k + 1)) = guardChain x m k := funext (ih)
      rw [hfun, dif_guardChain]

private theorem guardChain_vanish_low (x : Nat -> Bool) :
    forall m d t, d ≤ 2 * m + 1 -> guardChain x m d t = false := by
  intro m
  induction m with
  | zero =>
      intro d t hd
      rcases d with _ | _ | d
      · exact guardChain_zero_depth x 0 t
      · exact guardChain_one_depth x 0 t
      · omega
  | succ m ih =>
      intro d t hd
      change (!col gates210 x d t && guardChain x m (d - 2) t) = false
      rw [ih (d - 2) t (by omega), Bool.and_false]

/-- **Half-Degree Finite-Difference Vanishing Inside `Quadratic` (`vanish_half_g210_clock`):**
although `g210_clock` is quadratic, column `k + 1` of `gates210` satisfies
`Vanish (k / 2 + 1) (col gates210 x (k + 1))` for every seed `x` (half the order `k + 1` of
`affine_vanish`). -/
theorem vanish_half_g210_clock (x : Nat -> Bool) (k : Nat) :
    Vanish (k / 2 + 1) (col gates210 x (k + 1)) := by
  intro t
  rw [difs_col210_eq_guardChain x k (k / 2) t]
  exact guardChain_vanish_low x (k / 2) k t (by omega)

/-- **Sub-Affine Logarithmic Prefix-Period Bound for Quadratic `gates210` (`prefixExp_log_g210_clock`):**
for every seed `x` and `n <= 2 ^ (r + 1)`, the first `n` bits have period dividing `2 ^ r` and
`prefixExp gates210 x n <= r` (one exponent below `affine_prefix_bound`, demonstrating an
exponential gap inside `Quadratic`). -/
theorem prefixExp_log_g210_clock (x : Nat -> Bool) {n r : Nat} (hr : n ≤ 2 ^ (r + 1)) :
    PrefixPer gates210 x n (2 ^ r) ∧ prefixExp gates210 x n ≤ r := by
  have hper : PrefixPer gates210 x n (2 ^ r) := by
    intro i hi t
    cases i with
    | zero => rfl
    | succ k =>
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hle : k / 2 + 1 ≤ 2 ^ r := by omega
        exact period_of_vanish ((vanish_half_g210_clock x k).mono hle) t
  refine ⟨hper, ?_⟩
  have hd := (prefix_period_iff gates210 x n (2 ^ r)).mp hper
  exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hd

end Ruliology.CellularAutomata.Rule30OddEdgePeriods
