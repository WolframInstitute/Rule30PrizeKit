module

public import Ruliology.CellularAutomata.Rule30LeftReset

/-!
Author: Jamie McGhee

# PeriodLemma: Eventual periodicity, least eventual period divisibility, and non-power-of-2 periods

Generalises the earlier odd-period divisibility lemma from odd periods `p > 1` to any
non-power-of-2 period `p` (via `stripTwo p > 1`), covering even non-powers-of-2 such as
20, 12, 10, 18, 14, 34, 6, 40, 198.
Core Lean 4 only. Zero `sorry`, zero `admit`, zero `native_decide`.
-/

@[expose] public section

set_option autoImplicit false


namespace Ruliology.CellularAutomata
namespace Rule30PeriodDivisibility

open Ruliology.CellularAutomata.Rule30LeftReset

/-- `f` is eventually `p`-periodic (same notion as kit `EvPer`). -/
def EvPeriodic (p : Nat) (f : Nat → Bool) : Prop :=
  ∃ T : Nat, ∀ t : Nat, T ≤ t → f (t + p) = f t

/-- `p` is the least positive eventual period of `f`. -/
def LeastEvPeriod (f : Nat → Bool) (p : Nat) : Prop :=
  0 < p ∧ EvPeriodic p f ∧ ∀ q : Nat, 0 < q → EvPeriodic q f → p ≤ q

theorem periodic_add_mul {f : Nat → Bool} {T p : Nat}
    (h : ∀ t, T ≤ t → f (t + p) = f t) :
    ∀ k t, T ≤ t → f (t + p * k) = f t
  | 0, t, _ => by simp
  | k + 1, t, ht => by
    have h1 : t + p * (k + 1) = (t + p * k) + p := by
      rw [Nat.mul_succ]; omega
    rw [h1, h (t + p * k) (by omega)]
    exact periodic_add_mul h k t ht

/-- **Standard lemma:** the least eventual period divides every positive eventual period. -/
theorem leastEvPeriod_dvd {f : Nat → Bool} {p q : Nat}
    (hp : LeastEvPeriod f p) (_hq : 0 < q) (heq : EvPeriodic q f) : p ∣ q := by
  rcases hp with ⟨hp0, ⟨T1, hT1⟩, hmin⟩
  rcases heq with ⟨T2, hT2⟩
  by_cases hrem : q % p = 0
  · exact Nat.dvd_of_mod_eq_zero hrem
  · exfalso
    have hr0 : 0 < q % p := by omega
    have hrlt : q % p < p := Nat.mod_lt q hp0
    have hev : EvPeriodic (q % p) f := by
      refine ⟨max T1 T2, fun t ht => ?_⟩
      have hmul := periodic_add_mul hT1 (q / p) (t + q % p) (by omega)
      have hdecomp : p * (q / p) + q % p = q := Nat.div_add_mod q p
      have hsum : t + q % p + p * (q / p) = t + q := by omega
      rw [hsum, hT2 t (by omega)] at hmul
      exact hmul.symm
    have hle : p ≤ q % p := hmin (q % p) hr0 hev
    omega

/-- No odd integer `p > 1` divides a power of 2. -/
theorem not_dvd_two_pow_of_odd {p : Nat} (hodd : p % 2 = 1) (hgt : 1 < p) :
    ∀ k : Nat, ¬ p ∣ 2 ^ k
  | 0, ⟨m, hm⟩ => by
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hm
    have : p ≤ p * m := Nat.le_mul_of_pos_right p (by omega)
    simp at hm
    omega
  | k + 1, ⟨m, hm⟩ => by
    have heven : (p * m) % 2 = 0 := by
      rw [← hm, Nat.pow_succ]
      omega
    have hm_even : m % 2 = 0 := by
      rw [Nat.mul_mod, hodd] at heven
      omega
    have hdiv : 2 ^ k = p * (m / 2) := by
      have hm2 : 2 * (m / 2) = m := by omega
      rw [Nat.pow_succ, ← hm2] at hm
      have : p * (2 * (m / 2)) = 2 * (p * (m / 2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
      omega
    exact not_dvd_two_pow_of_odd hodd hgt k ⟨m / 2, hdiv⟩

/-- Divide out all factors of 2 using structural fuel recursion (kernel-reducible). -/
def stripTwoGo : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwoGo fuel (n / 2) else n

/-- Odd part of `n`: `stripTwo n > 1` iff `n > 0` is not a power of 2. -/
def stripTwo (n : Nat) : Nat := stripTwoGo n n

theorem stripTwoGo_dvd : ∀ fuel n, stripTwoGo fuel n ∣ n
  | 0, n => Nat.dvd_refl n
  | fuel + 1, n => by
    simp only [stripTwoGo]
    split
    · rename_i heven
      have h1 : stripTwoGo fuel (n / 2) ∣ n / 2 := stripTwoGo_dvd fuel (n / 2)
      have h2 : n / 2 ∣ n := ⟨2, by omega⟩
      exact Nat.dvd_trans h1 h2
    · exact Nat.dvd_refl n

theorem stripTwoGo_odd : ∀ fuel n, 0 < n → n ≤ fuel → stripTwoGo fuel n % 2 = 1
  | 0, n, h0, hf => by omega
  | fuel + 1, n, h0, hf => by
    simp only [stripTwoGo]
    split
    · rename_i heven
      exact stripTwoGo_odd fuel (n / 2) (by omega) (by omega)
    · rename_i hodd
      omega

/-- No positive integer `p` with odd part `stripTwo p > 1` (i.e., non-power-of-2) divides `2 ^ k`. -/
theorem not_dvd_two_pow_of_stripTwo {p : Nat} (hgt : 1 < stripTwo p) (hp0 : 0 < p) (k : Nat) :
    ¬ p ∣ 2 ^ k := by
  intro hdvd
  have h1 : stripTwo p ∣ p := stripTwoGo_dvd p p
  have hodd : stripTwo p % 2 = 1 := stripTwoGo_odd p p hp0 (Nat.le_refl p)
  exact not_dvd_two_pow_of_odd hodd hgt k (Nat.dvd_trans h1 hdvd)

/-- If `f` has a non-power-of-2 least eventual period `p`, then no `2 ^ k` is an eventual period of `f`. -/
theorem not_evPeriodic_two_pow_of_nonPow2 {f : Nat → Bool} {p : Nat}
    (hp : LeastEvPeriod f p) (hgt : 1 < stripTwo p) (k : Nat) :
    ¬ EvPeriodic (2 ^ k) f := by
  intro hev
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  exact not_dvd_two_pow_of_stripTwo hgt hp.1 k (leastEvPeriod_dvd hp hpos hev)

/-- Any periodic sequence `w` with period `P` satisfies `w (n % P) = w n`. -/
theorem periodic_mod {w : Nat → Bool} {P : Nat}
    (hper : ∀ i, w (i + P) = w i) (n : Nat) : w (n % P) = w n := by
  have hmul : ∀ k i, w (i + P * k) = w i := fun k i =>
    periodic_add_mul (T := 0) (fun t _ => hper t) k i (Nat.zero_le _)
  have h := hmul (n / P) (n % P)
  have hdecomp : P * (n / P) + n % P = n := Nat.div_add_mod n P
  have hsum : n % P + P * (n / P) = n := by omega
  rw [hsum] at h
  exact h.symm

/-- **Phase-invariant periodic-tail lemma:** if `f` eventually agrees with a phase-shifted
    `P`-periodic sequence `w (φ + ·)` where `w` has no smaller period `0 < q < P`, then `P`
    is the least eventual period of `f`. -/
theorem leastEvPeriod_of_periodic_tail_shifted {f w : Nat → Bool} {P T' φ : Nat}
    (hP : 0 < P)
    (hper : ∀ i, w (i + P) = w i)
    (hagree : ∀ k, f (T' + k) = w (φ + k))
    (hmin : ∀ q, 0 < q → q < P → ∃ i, i < P ∧ w i ≠ w ((i + q) % P)) :
    LeastEvPeriod f P := by
  refine ⟨hP, ?_, ?_⟩
  · refine ⟨T', fun t ht => ?_⟩
    have h1 : t = T' + (t - T') := by omega
    have h2 : t + P = T' + ((t - T') + P) := by omega
    rw [h2, hagree ((t - T') + P)]
    have h3 : φ + ((t - T') + P) = (φ + (t - T')) + P := by omega
    rw [h3, hper (φ + (t - T')), ← hagree (t - T'), ← h1]
  · intro q hq ⟨T2, hT2⟩
    by_cases hle : P ≤ q
    · exact hle
    · exfalso
      have hqlt : q < P := by omega
      obtain ⟨i, _, hne⟩ := hmin q hq hqlt
      have hmodφ : φ % P < P := Nat.mod_lt φ hP
      let k := P * T2 + (P - φ % P) + i
      have hge : T2 ≤ T' + k := by
        have : T2 ≤ P * T2 := Nat.le_mul_of_pos_left T2 hP
        omega
      have hfq := hT2 (T' + k) hge
      have h1 : T' + k + q = T' + (k + q) := by omega
      rw [h1, hagree (k + q), hagree k] at hfq
      have hmul : ∀ m a, w (a + P * m) = w a := fun m a =>
        periodic_add_mul (T := 0) (fun t _ => hper t) m a (Nat.zero_le _)
      have hdecomp : P * (φ / P) + φ % P = φ := Nat.div_add_mod φ P
      have hk1 : w (φ + k) = w i := by
        have : φ + k = i + P * (φ / P + T2 + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        rw [this]; exact hmul (φ / P + T2 + 1) i
      have hk2 : w (φ + (k + q)) = w ((i + q) % P) := by
        have : φ + (k + q) = (i + q) + P * (φ / P + T2 + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        rw [this, hmul (φ / P + T2 + 1) (i + q), ← periodic_mod hper (i + q)]
      rw [hk1, hk2] at hfq
      exact hne hfq.symm

end Rule30PeriodDivisibility
end Ruliology.CellularAutomata
