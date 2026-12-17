module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Carry-Cluster Arithmetic of the Zero-Boundary Map `F` and Unified `(9x^2 - 1)` Dual-Tower Valuation Theorem for `Q01`

Develops exact carry-cluster arithmetic for the canonical zero-boundary left-half integer map
`stepG x = Rule30ZeroBoundary.IntegerForm.F x = (x >>> 1) ^^^ (x ||| (x <<< 1))` (with two-step
map `Rule30ZeroBoundary.IntegerForm.G = F ∘ F`), connecting directly to `Rule30ZeroBoundary.zrow`
and `Rule30ZeroBoundary.Q01_iff_integer`. All results are partial; `Q01`, period-2 exclusion,
and Problem 1 remain open.

Main results:
1. **Exact carry-cluster arithmetic:** for the 3-sparse carry-cluster mask
   `K x = x ^^^ (x &&& ((x >>> 1) ||| (x >>> 2)))` (`K_three_sparse`), every `x : Nat` satisfies
   `2 * stepG x + x + x % 2 = 8 * K x` (`G_carry_identity`) and
   `4 * stepG (stepG x) + 8 * K x + 2 * (stepG x % 2) = x + 16 * K (stepG x) + 1` for odd `x`
   (`G_two_step_carry_identity`), characterizing opposite-parity collisions by
   `stepG x = stepG y ↔ y + 8 * K x = x + 1 + 8 * K y` (`G_odd_even_collision_carry_iff`).
2. **Exact 2-adic valuation drop & unified `(9x^2 - 1)` dual-tower death theorem:**
   `G_exact_val_drop` (`v_2(stepG x - stepG y) = v_2(x - y) - 1`), exact countdowns around the two
   zero-carry periodic orbits `-1/3` and `+1/3 ↔ -2/3` (`dual_tower_minus_third_even_death`,
   `dual_tower_plus_third_even_death`), unified form `dual_tower_9x2_minus_1_odd_death` (for every
   odd `x`, odd `v_2(9*x^2 - 1) = 2*r + 1` with `r ≥ 1` forces `iterG (2*r) x % 2 = 0`), and the
   two post-switch rational preimages `41/3` and `343/3` (`dual_tower_switch_41_even_death` for
   `x ≥ 14`, `dual_tower_switch_343_even_death` for `x ≥ 115`).
3. **All-age mantissa trapping, unrestricted-width dual-stripe Period-4 death, & `B1` pulse-gap cylinders:**
   - `G_mantissa_trapping_all_ages`: for every width `w ≥ 1`, `x ∈ [2^(w-1), 2^w)`, and age `t ≥ 1`,
     `α_t ≥ 3/2` (`t ≥ 1`), `α_t < 7/4` (`t ≥ 2`), and `α_t ≥ 25/16` (`t ≥ 3`).
   - `dual_stripe_s2k_period4_death`: for every `k ≥ 1`, `s_{2k} = (2^(2k+1) + 1) / 3` obeys the
     exact Period-4 death law across arbitrary widths.
   - `pulseGap_iff_val_41`, `pulseGap_3_iff_mod256`, `pulseGap_5_iff_mod4096`: exact `B1` pulse-gap
     characterization `pulseGap g x ↔ v_2(3*x - 41) = 2*g + 1` (`x ≥ 14`), yielding
     `gap 3 ↔ x % 256 = 227` and `gap 5 ↔ x % 4096 = 3427`.
4. **Canonical bridge to `Rule30ZeroBoundary.IntegerForm`:** `stepG_eq_canon`, `iterG_eq_canon`,
   `iterG_two_mul_eq_canon_G`, `zrow_rowOfNat_false_of_iterG_even`, `dual_tower_9x2_minus_1_odd_death_canon`,
   and `dual_stripe_s2k_period4_death_canon`.

Contributed by bair82 with Gemini and ChatGPT.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CarryClustersAndDualTowerQ01

open Ruliology.CellularAutomata Rule30ZeroBoundary


/-! ### Core Definitions & Arithmetic Helpers -/

def phi (x : Nat) : Nat :=
  x ^^^ ((x <<< 1) ||| (x <<< 2))

def stepG (x : Nat) : Nat :=
  (x >>> 1) ^^^ (x ||| (x <<< 1))

def iterG : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => iterG t (stepG x)

def K (x : Nat) : Nat :=
  x ^^^ (x &&& ((x >>> 1) ||| (x >>> 2)))

theorem mod_two_pow_succ (a n : Nat) :
    a % 2 ^ (n + 1) = a % 2 ^ n + if a.testBit n then 2 ^ n else 0 := by
  have h1 := Nat.div_add_mod a (2 ^ n)
  have h2 := Nat.div_add_mod (a / 2 ^ n) 2
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hlt1 := Nat.mod_lt a (Nat.two_pow_pos n)
  have hlt2 := Nat.mod_lt (a / 2 ^ n) (by decide : 0 < 2)
  have hq : a = 2 ^ (n + 1) * (a / 2 ^ n / 2) + (a % 2 ^ n + 2 ^ n * (a / 2 ^ n % 2)) := by
    calc a = 2 ^ n * (a / 2 ^ n) + a % 2 ^ n := h1.symm
      _ = 2 ^ n * (2 * (a / 2 ^ n / 2) + a / 2 ^ n % 2) + a % 2 ^ n := by rw [h2]
      _ = (2 ^ n * 2) * (a / 2 ^ n / 2) + 2 ^ n * (a / 2 ^ n % 2) + a % 2 ^ n := by
        rw [Nat.mul_add, Nat.mul_assoc]
      _ = 2 ^ (n + 1) * (a / 2 ^ n / 2) + (a % 2 ^ n + 2 ^ n * (a / 2 ^ n % 2)) := by
        rw [hpow]; omega
  have hlt : a % 2 ^ n + 2 ^ n * (a / 2 ^ n % 2) < 2 ^ (n + 1) := by
    cases hm : (a / 2 ^ n) % 2 with
    | zero => rw [hpow]; omega
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; rw [Nat.mul_one, hpow]; omega
  have hmod : a % 2 ^ (n + 1) = a % 2 ^ n + 2 ^ n * (a / 2 ^ n % 2) := by
    conv => lhs; rw [hq]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
  cases hm : (a / 2 ^ n) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp [Nat.mul_one]

theorem two_pow_dvd_of_mul_odd :
    ∀ m q u, q % 2 = 1 → 2 ^ m ∣ q * u → 2 ^ m ∣ u
  | 0, _, _, _, _ => Nat.one_dvd _
  | m + 1, q, u, hq, hd => by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ∣ q * u := Nat.dvd_trans (by rw [hpow]; exact Nat.dvd_mul_right 2 _) hd
    have hu_even : u % 2 = 0 := by
      have hqm : (q * u) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mul_mod, hq, Nat.one_mul, Nat.mod_mod] at hqm
      exact hqm
    have hu2 : u = 2 * (u / 2) := by omega
    rw [hpow, hu2, show q * (2 * (u / 2)) = 2 * (q * (u / 2)) by ac_rfl] at hd
    have hd' : 2 ^ m ∣ q * (u / 2) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have ih := two_pow_dvd_of_mul_odd m q (u / 2) hq hd'
    rw [hpow, hu2]
    exact Nat.mul_dvd_mul_left 2 ih

/-! ### Part I: Exact Carry-Cluster Arithmetic of `G` -/

theorem testBit_K (x i : Nat) :
    (K x).testBit i = (x.testBit i && !(x.testBit (i + 1) || x.testBit (i + 2))) := by
  unfold K
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  rw [Nat.add_comm 1 i, Nat.add_comm 2 i]
  cases x.testBit i <;> cases x.testBit (i + 1) <;> cases x.testBit (i + 2) <;> rfl

/-- **Headline Theorem (3-Sparsity of Carry Clusters `K(x)`):** -/
theorem K_three_sparse (x : Nat) :
    (K x &&& (K x >>> 1)) = 0 ∧ (K x &&& (K x >>> 2)) = 0 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i, testBit_K, testBit_K, Nat.zero_testBit]
    cases x.testBit i <;> cases x.testBit (i + 1) <;> cases x.testBit (i + 2) <;> cases x.testBit (i + 3) <;> rfl
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 2 i, testBit_K, testBit_K, Nat.zero_testBit]
    cases x.testBit i <;> cases x.testBit (i + 1) <;> cases x.testBit (i + 2) <;>
      cases x.testBit (i + 3) <;> cases x.testBit (i + 4) <;> rfl

theorem testBit_phi (x i : Nat) :
    (phi x).testBit i =
      xor (x.testBit i)
        ((if i ≥ 1 then x.testBit (i - 1) else false) ||
         (if i ≥ 2 then x.testBit (i - 2) else false)) := by
  unfold phi
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h1 : 1 ≤ i
  · by_cases h2 : 2 ≤ i
    · simp [h1, h2]
    · simp [h1, h2]
  · have h2 : ¬ (2 ≤ i) := by omega
    simp [h1, h2]

theorem testBit_stepG (x i : Nat) :
    (stepG x).testBit i =
      xor (x.testBit (i + 1))
        (x.testBit i || if i ≥ 1 then x.testBit (i - 1) else false) := by
  unfold stepG
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.add_comm 1 i]
  by_cases h1 : 1 ≤ i
  · simp [h1]
  · simp [h1]

theorem phi_eq_two_stepG_add_mod2 (x : Nat) :
    phi x = 2 * stepG x + x % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [testBit_phi, Nat.testBit_zero, Nat.testBit_zero]
    have hmod : (2 * stepG x + x % 2) % 2 = x % 2 := by omega
    rw [hmod]; simp
  | succ j =>
    rw [testBit_phi, Nat.testBit_succ (2 * stepG x + x % 2) j]
    have hdiv : (2 * stepG x + x % 2) / 2 = stepG x := by omega
    rw [hdiv, testBit_stepG]
    cases j with
    | zero => simp
    | succ k =>
      have h1 : 1 ≤ k + 1 + 1 := by omega
      have h2 : 2 ≤ k + 1 + 1 := by omega
      have h3 : 1 ≤ k + 1 := by omega
      simp [h1, h2, h3]

private theorem step_carry_arith (P X C W : Nat) (b0 b1 b2 b3 : Bool)
    (hih : P + X = C + if (b1 || b2 || b3) = true then W else 0) :
    (P + if xor b0 (b1 || b2) = true then W else 0) +
    (X + if b0 = true then W else 0) =
    (C + if (b3 && !(b2 || b1)) = true then W else 0) +
    if (b0 || b1 || b2) = true then W + W else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hih ⊢ <;> omega

theorem phi_add_self_mod_pow (x : Nat) :
    ∀ n,
      (phi x % 2 ^ n) + (x % 2 ^ n) =
        (8 * K x) % 2 ^ n +
          if (if n ≥ 1 then x.testBit (n - 1) else false) ||
             (if n ≥ 2 then x.testBit (n - 2) else false) ||
             (if n ≥ 3 then x.testBit (n - 3) else false)
          then 2 ^ n else 0 := by
  intro n
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [mod_two_pow_succ (phi x) n, mod_two_pow_succ x n, mod_two_pow_succ (8 * K x) n]
    have h8K_bit : (8 * K x).testBit n =
        if n ≥ 3 then (K x).testBit (n - 3) else false := by
      have h8 : 8 * K x = K x <<< 3 := by rw [Nat.shiftLeft_eq]; omega
      rw [h8, Nat.testBit_shiftLeft]
      by_cases h3 : 3 ≤ n <;> simp [h3]
    let b0 : Bool := x.testBit n
    let b1 : Bool := if n ≥ 1 then x.testBit (n - 1) else false
    let b2 : Bool := if n ≥ 2 then x.testBit (n - 2) else false
    let b3 : Bool := if n ≥ 3 then x.testBit (n - 3) else false
    have hphi_b : (phi x).testBit n = xor b0 (b1 || b2) := testBit_phi x n
    have h8K_b : (8 * K x).testBit n = (b3 && !(b2 || b1)) := by
      rw [h8K_bit]
      by_cases h3 : 3 ≤ n
      · have h1 : 1 ≤ n := by omega
        have h2 : 2 ≤ n := by omega
        have e1 : n - 3 + 1 = n - 2 := by omega
        have e2 : n - 3 + 2 = n - 1 := by omega
        simp only [b1, b2, b3, h3, h2, h1, ↓reduceIte, testBit_K, e1, e2]
      · simp only [b3, h3, ↓reduceIte, Bool.false_and]
    have hcarry_next :
        ((if n + 1 ≥ 1 then x.testBit (n + 1 - 1) else false) ||
         (if n + 1 ≥ 2 then x.testBit (n + 1 - 2) else false) ||
         (if n + 1 ≥ 3 then x.testBit (n + 1 - 3) else false)) =
        (b0 || b1 || b2) := by
      have h1 : 1 ≤ n + 1 := by omega
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
      have c2 : (if n + 1 ≥ 2 then x.testBit (n + 1 - 2) else false) = b1 := by
        by_cases hn1 : 1 ≤ n
        · have hn2 : 2 ≤ n + 1 := by omega
          have he : n + 1 - 2 = n - 1 := by omega
          simp [b1, hn1, hn2, he]
        · have hn2 : ¬ (2 ≤ n + 1) := by omega
          simp [b1, hn1, hn2]
      have c3 : (if n + 1 ≥ 3 then x.testBit (n + 1 - 3) else false) = b2 := by
        by_cases hn2 : 2 ≤ n
        · have hn3 : 3 ≤ n + 1 := by omega
          have he : n + 1 - 3 = n - 2 := by omega
          simp [b2, hn2, hn3, he]
        · have hn3 : ¬ (3 ≤ n + 1) := by omega
          simp [b2, hn2, hn3]
      rw [c2, c3]
    rw [hcarry_next, hphi_b, h8K_b]
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [hpow2]
    exact step_carry_arith (phi x % 2 ^ n) (x % 2 ^ n) ((8 * K x) % 2 ^ n) (2 ^ n) b0 b1 b2 b3 ih

/-- **Headline Theorem (Exact Cluster Identity `Φ(x) + x = 8 * K(x)`):** -/
theorem phi_add_self_eq_eight_K (x : Nat) :
    phi x + x = 8 * K x := by
  let n := x + 6
  have hx_lt : x < 2 ^ (x + 2) := by
    have h := Nat.lt_two_pow_self (n := x)
    have hp : 2 ^ x ≤ 2 ^ (x + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hK_le : K x ≤ x := by
    have hle : ∀ (a b : Nat), (∀ i, a.testBit i = true → b.testBit i = true) → a ≤ b := by
      intro a b h
      suffices hm : ∀ k, a % 2 ^ k ≤ b % 2 ^ k by
        have ha := Nat.lt_two_pow_self (n := a)
        have hb := Nat.lt_two_pow_self (n := b)
        let k := max a b + 1
        have hka : a < 2 ^ k := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
        have hkb : b < 2 ^ k := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
        have := hm k
        rw [Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb] at this
        exact this
      intro k
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ihk =>
        rw [mod_two_pow_succ a k, mod_two_pow_succ b k]
        cases ha : a.testBit k
        · simp; omega
        · have hb := h k ha
          simp [hb]; omega
    exact hle (K x) x (fun i hi => by
      rw [testBit_K] at hi
      cases hx : x.testBit i <;> simp [hx] at hi
      rfl)
  have h8K_lt : 8 * K x < 2 ^ n := by
    have h1 : 8 * 2 ^ (x + 2) = 2 ^ (x + 5) := by
      have : 8 = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (x + 5) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hphi_lt : phi x < 2 ^ n := by
    have hzero : ∀ i, x + 4 ≤ i → (phi x).testBit i = false := by
      intro i hi
      rw [testBit_phi]
      have htb : ∀ j, x + 2 ≤ j → x.testBit j = false := by
        intro j hj
        have hlt : x < 2 ^ j := Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) hj)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
      rw [htb i (by omega)]
      have h1 : 1 ≤ i := by omega
      have h2 : 2 ≤ i := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [htb (i - 1) (by omega), htb (i - 2) (by omega)]; rfl
    have hlt_pow : ∀ u m, (∀ i, m ≤ i → u.testBit i = false) → u < 2 ^ m := by
      intro u m hz
      have heq : u % 2 ^ m = u := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < m
        · simp [hi]
        · simp [hi, hz i (by omega)]
      rw [← heq]
      exact Nat.mod_lt u (Nat.two_pow_pos m)
    exact hlt_pow (phi x) n (fun i hi => hzero i (by omega))
  have hx_lt_n : x < 2 ^ n := Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hbits_zero : ∀ j, n - 3 ≤ j → x.testBit j = false := by
    intro j hj
    have hlt : x < 2 ^ j := Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
  have hmain := phi_add_self_mod_pow x n
  rw [Nat.mod_eq_of_lt hphi_lt, Nat.mod_eq_of_lt hx_lt_n, Nat.mod_eq_of_lt h8K_lt] at hmain
  have hc1 : x.testBit (n - 1) = false := hbits_zero (n - 1) (by omega)
  have hc2 : x.testBit (n - 2) = false := hbits_zero (n - 2) (by omega)
  have hc3 : x.testBit (n - 3) = false := hbits_zero (n - 3) (by omega)
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  simp only [hn1, hn2, hn3, ↓reduceIte, hc1, hc2, hc3, Bool.or_false, Bool.false_eq_true, Nat.add_zero] at hmain
  exact hmain

/-- **Headline Theorem (Exact 1-Step Carry-Cluster Identity for `G`):**
    `2 * G(x) + x + (x % 2) = 8 * K(x)` (equivalently `G(x) = 4 * K(x) - ⌈x/2⌉`). -/
theorem G_carry_identity (x : Nat) :
    2 * stepG x + x + x % 2 = 8 * K x := by
  have h1 := phi_add_self_eq_eight_K x
  rw [phi_eq_two_stepG_add_mod2] at h1
  omega

/-- **Headline Theorem (Exact 2-Step Carry-Cluster Identity for Odd `x`):** -/
theorem G_two_step_carry_identity (x : Nat) (hx : x % 2 = 1) :
    4 * stepG (stepG x) + 8 * K x + 2 * (stepG x % 2) = x + 16 * K (stepG x) + 1 := by
  have h1 := G_carry_identity x
  have h2 := G_carry_identity (stepG x)
  omega

/-- **Headline Theorem (Exact All-Collision Carry Criterion for `G`):** -/
theorem G_odd_even_collision_carry_iff (x y : Nat) (hx : x % 2 = 1) (hy : y % 2 = 0) :
    stepG x = stepG y ↔ y + 8 * K x = x + 1 + 8 * K y := by
  have h1 := G_carry_identity x
  have h2 := G_carry_identity y
  omega

/-! ### Part II: Exact 2-Adic Prefix-Isometry & Dual-Tower `(9x^2 - 1)` Valuation Theorem for `Q01` -/

theorem G_mod_pow_congr (x y m : Nat) (h : x % 2 ^ (m + 1) = y % 2 ^ (m + 1)) :
    stepG x % 2 ^ m = stepG y % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < m
  · simp only [decide_eq_true hi, Bool.true_and, testBit_stepG]
    have hbit : ∀ j, j < m + 1 → x.testBit j = y.testBit j := by
      intro j hj
      have := congrArg (fun u => u.testBit j) h
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj] at this
      simpa using this
    rw [hbit (i + 1) (by omega), hbit i (by omega)]
    by_cases h1 : 1 ≤ i
    · simp only [h1, ↓reduceIte, hbit (i - 1) (by omega)]
    · simp [h1]
  · simp [hi]

/-- **Headline Theorem (Exact 2-Adic Valuation Drop of `G`):** -/
theorem G_exact_val_drop (x y m : Nat) (hm : 1 ≤ m)
    (heq : x % 2 ^ m = y % 2 ^ m) (hne : x.testBit m ≠ y.testBit m) :
    stepG x % 2 ^ (m - 1) = stepG y % 2 ^ (m - 1) ∧
    (stepG x).testBit (m - 1) ≠ (stepG y).testBit (m - 1) := by
  have hm1 : m - 1 + 1 = m := by omega
  constructor
  · apply G_mod_pow_congr
    rw [hm1]; exact heq
  · rw [testBit_stepG, testBit_stepG, hm1]
    have hbit : ∀ j, j < m → x.testBit j = y.testBit j := by
      intro j hj
      have := congrArg (fun u => u.testBit j) heq
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj] at this
      simpa using this
    rw [hbit (m - 1) (by omega)]
    have hprev : (if 1 ≤ m - 1 then x.testBit (m - 1 - 1) else false) =
        (if 1 ≤ m - 1 then y.testBit (m - 1 - 1) else false) := by
      by_cases h2 : 1 ≤ m - 1
      · simp only [h2, ↓reduceIte, hbit (m - 1 - 1) (by omega)]
      · simp [h2]
    rw [hprev]
    intro hcontra
    apply hne
    generalize (y.testBit (m - 1) || if 1 ≤ m - 1 then y.testBit (m - 1 - 1) else false) = c at hcontra
    cases hx : x.testBit m <;> cases hy : y.testBit m <;> rw [hx, hy] at hcontra <;>
      cases c <;> simp_all

theorem G2_exact_val_drop (x y m : Nat) (hm : 2 ≤ m)
    (heq : x % 2 ^ m = y % 2 ^ m) (hne : x.testBit m ≠ y.testBit m) :
    stepG (stepG x) % 2 ^ (m - 2) = stepG (stepG y) % 2 ^ (m - 2) ∧
    (stepG (stepG x)).testBit (m - 2) ≠ (stepG (stepG y)).testBit (m - 2) := by
  have ⟨h1, h2⟩ := G_exact_val_drop x y m (by omega) heq hne
  have ⟨h3, h4⟩ := G_exact_val_drop (stepG x) (stepG y) (m - 1) (by omega) h1 h2
  have he : m - 1 - 1 = m - 2 := by omega
  rw [he] at h3 h4
  exact ⟨h3, h4⟩

def repMinusThird (n : Nat) : Nat :=
  (2 ^ (2 * n) - 1) / 3

theorem three_mul_repMinusThird (n : Nat) :
    3 * repMinusThird n + 1 = 2 ^ (2 * n) := by
  unfold repMinusThird
  have hdiv : 3 ∣ (2 ^ (2 * n) - 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.pow_add]; omega
      obtain ⟨q, hq⟩ := ih
      have hpos : 1 ≤ 2 ^ (2 * n) := Nat.two_pow_pos _
      refine ⟨4 * q + 1, ?_⟩
      omega
  have hpos : 1 ≤ 2 ^ (2 * n) := Nat.two_pow_pos _
  have := Nat.mul_div_cancel' hdiv
  omega

theorem testBit_repMinusThird (n : Nat) :
    ∀ i, (repMinusThird n).testBit i = decide (i < 2 * n ∧ i % 2 = 0) := by
  have hrec : ∀ k, repMinusThird (k + 1) = 4 * repMinusThird k + 1 := by
    intro k
    have h1 := three_mul_repMinusThird k
    have h2 := three_mul_repMinusThird (k + 1)
    have hp : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]; omega
    omega
  induction n with
  | zero => intro i; simp [repMinusThird]
  | succ k ih =>
    intro i
    rw [hrec k]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (4 * repMinusThird k + 1) % 2 = 1 := by omega
      simp [this]
    | succ j =>
      cases j with
      | zero =>
        rw [Nat.testBit_succ, Nat.testBit_zero]
        have : (4 * repMinusThird k + 1) / 2 % 2 = 0 := by omega
        simp [this]
      | succ u =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (4 * repMinusThird k + 1) / 2 / 2 = repMinusThird k := by omega
        rw [hdiv, ih u]
        by_cases hu : u < 2 * k ∧ u % 2 = 0
        · have : u + 2 < 2 * (k + 1) ∧ (u + 2) % 2 = 0 := by omega
          simp [hu, this]
        · have : ¬ (u + 2 < 2 * (k + 1) ∧ (u + 2) % 2 = 0) := by omega
          simp [hu, this]

theorem stepG_repMinusThird_mod (n : Nat) (hn : 1 ≤ n) :
    stepG (repMinusThird n) % 2 ^ (2 * n - 1) = repMinusThird n % 2 ^ (2 * n - 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 2 * n - 1
  · simp only [decide_eq_true hi, Bool.true_and, testBit_stepG, testBit_repMinusThird]
    by_cases he : i % 2 = 0
    · have h1 : ¬ ((i + 1) % 2 = 0) := by omega
      have hi1 : i < 2 * n := by omega
      simp [he, h1, hi1]
    · have h1 : (i + 1) % 2 = 0 := by omega
      have h1lt : i + 1 < 2 * n := by omega
      have hge1 : 1 ≤ i := by omega
      have hm1 : (i - 1) % 2 = 0 := by omega
      have hm1lt : i - 1 < 2 * n := by omega
      simp [he, h1, h1lt, hge1, hm1, hm1lt]
  · simp [hi]

def repPlusThird (n : Nat) : Nat :=
  (2 ^ (2 * n + 1) + 1) / 3

theorem three_mul_repPlusThird (n : Nat) :
    3 * repPlusThird n = 2 ^ (2 * n + 1) + 1 := by
  unfold repPlusThird
  have hdiv : 3 ∣ (2 ^ (2 * n + 1) + 1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.pow_add]; omega
      obtain ⟨q, hq⟩ := ih
      have hq1 : 1 ≤ q := by have := Nat.two_pow_pos (2 * n + 1); omega
      refine ⟨4 * q - 1, ?_⟩
      omega
  exact Nat.mul_div_cancel' hdiv

theorem testBit_repPlusThird (n i : Nat) :
    (repPlusThird n).testBit i =
      if i = 0 then true else decide (i < 2 * n + 1 ∧ i % 2 = 1) := by
  have hlink : repPlusThird n = 2 * repMinusThird n + 1 := by
    have h1 := three_mul_repPlusThird n
    have h2 := three_mul_repMinusThird n
    have hp : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  rw [hlink]
  cases i with
  | zero =>
    rw [Nat.testBit_zero]
    have : (2 * repMinusThird n + 1) % 2 = 1 := by omega
    simp [this]
  | succ j =>
    rw [Nat.testBit_succ]
    have hdiv : (2 * repMinusThird n + 1) / 2 = repMinusThird n := by omega
    rw [hdiv, testBit_repMinusThird n j]
    by_cases hj : j < 2 * n ∧ j % 2 = 0
    · have h1 : j + 1 < 2 * n + 1 ∧ (j + 1) % 2 = 1 := by omega
      simp only [hj, h1, Nat.succ_ne_zero, ↓reduceIte]
    · have h1 : ¬ (j + 1 < 2 * n + 1 ∧ (j + 1) % 2 = 1) := by omega
      simp only [hj, h1, decide_false, Nat.succ_ne_zero, ↓reduceIte]

theorem stepG2_repPlusThird_mod (n : Nat) (hn : 1 ≤ n) :
    stepG (stepG (repPlusThird n)) % 2 ^ (2 * n - 1) = repPlusThird n % 2 ^ (2 * n - 1) := by
  have hg1 : ∀ i, i < 2 * n → (stepG (repPlusThird n)).testBit i = decide (i % 2 = 1) := by
    intro i hi
    rw [testBit_stepG, testBit_repPlusThird n (i + 1), testBit_repPlusThird n i]
    cases i with
    | zero =>
      have hlt : 1 < 2 * n + 1 := by omega
      simp [hlt]
    | succ j =>
      have hge1 : 1 ≤ j + 1 := by omega
      simp only [hge1, ↓reduceIte, Nat.add_sub_cancel, testBit_repPlusThird n j]
      by_cases hj0 : j = 0
      · subst hj0
        have h2 : ¬ ((2 : Nat) % 2 = 1) := by decide
        have h1 : (1 : Nat) < 2 * n + 1 := by omega
        simp [h2, h1]
      · by_cases he : j % 2 = 0
        · have h1 : (j + 1) % 2 = 1 := by omega
          have h2 : ¬ ((j + 2) % 2 = 1) := by omega
          have hlt1 : j + 1 < 2 * n + 1 := by omega
          simp [hj0, he, h1, h2, hlt1]
        · have h1 : ¬ ((j + 1) % 2 = 1) := by omega
          have h2 : (j + 2) % 2 = 1 := by omega
          have hlt2 : j + 2 < 2 * n + 1 := by omega
          have hj1 : j % 2 = 1 := by omega
          have hltj : j < 2 * n + 1 := by omega
          simp [hj0, h1, h2, hlt2, hj1, hltj]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 2 * n - 1
  · simp only [decide_eq_true hi, Bool.true_and]
    rw [testBit_stepG]
    simp only [hg1 (i + 1) (by omega), hg1 i (by omega), testBit_repPlusThird n i]
    cases i with
    | zero => simp
    | succ j =>
      have hge1 : 1 ≤ j + 1 := by omega
      simp only [hge1, ↓reduceIte, Nat.add_sub_cancel, hg1 j (by omega)]
      by_cases he : j % 2 = 0
      · have h1 : (j + 1) % 2 = 1 := by omega
        have h2 : ¬ ((j + 2) % 2 = 1) := by omega
        have hlt : j + 1 < 2 * n + 1 := by omega
        simp [he, h1, h2, hlt]
      · have h1 : ¬ ((j + 1) % 2 = 1) := by omega
        have h2 : (j + 2) % 2 = 1 := by omega
        have hj1 : j % 2 = 1 := by omega
        simp [h1, h2, hj1]
  · simp [hi]

theorem mod_eq_repMinusThird_iff (x m k : Nat) (hmk : m ≤ 2 * k) :
    2 ^ m ∣ (3 * x + 1) ↔ x % 2 ^ m = repMinusThird k % 2 ^ m := by
  have hr := three_mul_repMinusThird k
  have hpow : 2 ^ m ∣ 2 ^ (2 * k) := Nat.pow_dvd_pow 2 hmk
  have h3_coprime : ∀ a b, 2 ^ m ∣ (3 * a + 1) → 2 ^ m ∣ (3 * b + 1) → a % 2 ^ m = b % 2 ^ m := by
    intro a b ha hb
    have hmod : (3 * (a % 2 ^ m) + 1) % 2 ^ m = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd ha
    have hmodb : (3 * (b % 2 ^ m) + 1) % 2 ^ m = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hb
    have hlt_a := Nat.mod_lt a (Nat.two_pow_pos m)
    have hlt_b := Nat.mod_lt b (Nat.two_pow_pos m)
    by_cases hle : b % 2 ^ m ≤ a % 2 ^ m
    · have hd : 2 ^ m ∣ 3 * (a % 2 ^ m - b % 2 ^ m) := by
        have h1 : (3 * (a % 2 ^ m) + 1) - (3 * (b % 2 ^ m) + 1) = 3 * (a % 2 ^ m - b % 2 ^ m) := by omega
        rw [← h1]
        exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hmod) (Nat.dvd_of_mod_eq_zero hmodb)
      have h0 := Nat.eq_zero_of_dvd_of_lt (two_pow_dvd_of_mul_odd m 3 _ rfl hd) (by omega)
      omega
    · have hd : 2 ^ m ∣ 3 * (b % 2 ^ m - a % 2 ^ m) := by
        have h1 : (3 * (b % 2 ^ m) + 1) - (3 * (a % 2 ^ m) + 1) = 3 * (b % 2 ^ m - a % 2 ^ m) := by omega
        rw [← h1]
        exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hmodb) (Nat.dvd_of_mod_eq_zero hmod)
      have h0 := Nat.eq_zero_of_dvd_of_lt (two_pow_dvd_of_mul_odd m 3 _ rfl hd) (by omega)
      omega
  constructor
  · intro hx; exact h3_coprime x (repMinusThird k) hx (by rw [hr]; exact hpow)
  · intro hmod
    have hr_mod : (3 * (repMinusThird k % 2 ^ m) + 1) % 2 ^ m = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hr]
      exact Nat.mod_eq_zero_of_dvd hpow
    rw [← hmod] at hr_mod
    have : (3 * x + 1) % 2 ^ m = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, ← Nat.mod_mod x (2 ^ m), ← Nat.mul_mod, ← Nat.add_mod]
      exact hr_mod
    exact Nat.dvd_of_mod_eq_zero this

theorem mod_eq_repPlusThird_iff (x m k : Nat) (hx : 1 ≤ x) (hmk : m ≤ 2 * k + 1) :
    2 ^ m ∣ (3 * x - 1) ↔ x % 2 ^ m = repPlusThird k % 2 ^ m := by
  have hr := three_mul_repPlusThird k
  have hr_sub : 3 * repPlusThird k - 1 = 2 ^ (2 * k + 1) := by omega
  have hpow : 2 ^ m ∣ 2 ^ (2 * k + 1) := Nat.pow_dvd_pow 2 hmk
  constructor
  · intro hxdvd
    have hrx : 2 ^ m ∣ (3 * repPlusThird k - 1) := by rw [hr_sub]; exact hpow
    have hmod_x : (3 * (x % 2 ^ m)) % 2 ^ m = 1 % 2 ^ m := by
      have h1 : (3 * x - 1) % 2 ^ m = 0 := Nat.mod_eq_zero_of_dvd hxdvd
      have h2 : 3 * x = (3 * x - 1) + 1 := by omega
      have h3 : (3 * x) % 2 ^ m = 1 % 2 ^ m := by
        rw [h2, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
      rw [Nat.mul_mod] at h3
      rw [Nat.mul_mod, Nat.mod_mod]; exact h3
    have hmod_r : (3 * (repPlusThird k % 2 ^ m)) % 2 ^ m = 1 % 2 ^ m := by
      have h1 : (3 * repPlusThird k - 1) % 2 ^ m = 0 := Nat.mod_eq_zero_of_dvd hrx
      have h2 : 3 * repPlusThird k = (3 * repPlusThird k - 1) + 1 := by omega
      have h3 : (3 * repPlusThird k) % 2 ^ m = 1 % 2 ^ m := by
        rw [h2, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
      rw [Nat.mul_mod] at h3
      rw [Nat.mul_mod, Nat.mod_mod]; exact h3
    have hlt_a := Nat.mod_lt x (Nat.two_pow_pos m)
    have hlt_b := Nat.mod_lt (repPlusThird k) (Nat.two_pow_pos m)
    by_cases hle : repPlusThird k % 2 ^ m ≤ x % 2 ^ m
    · have hd : 2 ^ m ∣ 3 * (x % 2 ^ m - repPlusThird k % 2 ^ m) := by
        have hq1 := Nat.div_add_mod (3 * (x % 2 ^ m)) (2 ^ m)
        have hq2 := Nat.div_add_mod (3 * (repPlusThird k % 2 ^ m)) (2 ^ m)
        rw [hmod_x] at hq1
        rw [hmod_r] at hq2
        refine ⟨3 * (x % 2 ^ m) / 2 ^ m - 3 * (repPlusThird k % 2 ^ m) / 2 ^ m, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      have h0 := Nat.eq_zero_of_dvd_of_lt (two_pow_dvd_of_mul_odd m 3 _ rfl hd) (by omega)
      omega
    · have hd : 2 ^ m ∣ 3 * (repPlusThird k % 2 ^ m - x % 2 ^ m) := by
        have hq1 := Nat.div_add_mod (3 * (repPlusThird k % 2 ^ m)) (2 ^ m)
        have hq2 := Nat.div_add_mod (3 * (x % 2 ^ m)) (2 ^ m)
        rw [hmod_r] at hq1
        rw [hmod_x] at hq2
        refine ⟨3 * (repPlusThird k % 2 ^ m) / 2 ^ m - 3 * (x % 2 ^ m) / 2 ^ m, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
      have h0 := Nat.eq_zero_of_dvd_of_lt (two_pow_dvd_of_mul_odd m 3 _ rfl hd) (by omega)
      omega
  · intro hmod
    have hrx : (3 * repPlusThird k) % 2 ^ m = 1 % 2 ^ m := by
      rw [hr, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpow, Nat.zero_add, Nat.mod_mod]
    have hxm : (3 * x) % 2 ^ m = 1 % 2 ^ m := by
      rw [Nat.mul_mod, hmod, ← Nat.mul_mod]; exact hrx
    have hq := Nat.div_add_mod (3 * x) (2 ^ m)
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have h2le : 2 ≤ 2 ^ m := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ m by omega)
        simpa using this
      have h1mod : 1 % 2 ^ m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hxm
      refine ⟨3 * x / 2 ^ m, ?_⟩
      omega

theorem testBit_ne_of_mod_eq_and_not_mod_succ (a b m : Nat)
    (heq : a % 2 ^ m = b % 2 ^ m) (hne : a % 2 ^ (m + 1) ≠ b % 2 ^ (m + 1)) :
    a.testBit m ≠ b.testBit m := by
  intro htb
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < m
  · have hi1 : i < m + 1 := by omega
    simp only [decide_eq_true hi1, Bool.true_and]
    have := congrArg (fun u => u.testBit i) heq
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hi] at this
    simpa using this
  · by_cases him : i = m
    · subst him
      simp [show i < i + 1 by omega, htb]
    · simp [show ¬ (i < m + 1) by omega]

theorem mod_succ_ne_of_testBit_ne (a b m : Nat) (hne : a.testBit m ≠ b.testBit m) :
    a % 2 ^ (m + 1) ≠ b % 2 ^ (m + 1) := by
  intro heq
  apply hne
  have := congrArg (fun u => u.testBit m) heq
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true (by omega : m < m + 1)] at this
  simpa using this

/-- **Headline Theorem (Exact `-1/3` Tower Valuation Countdown):** -/
theorem dual_tower_minus_third_step (x m : Nat) (hm : 3 ≤ m)
    (hdvd : 2 ^ m ∣ (3 * x + 1)) (hndvd : ¬ 2 ^ (m + 1) ∣ (3 * x + 1)) :
    2 ^ (m - 2) ∣ (3 * stepG (stepG x) + 1) ∧ ¬ 2 ^ (m - 1) ∣ (3 * stepG (stepG x) + 1) := by
  let k := m + 2
  have heq := (mod_eq_repMinusThird_iff x m k (by omega)).mp hdvd
  have hne : x % 2 ^ (m + 1) ≠ repMinusThird k % 2 ^ (m + 1) := by
    intro h; exact hndvd ((mod_eq_repMinusThird_iff x (m + 1) k (by omega)).mpr h)
  have htb := testBit_ne_of_mod_eq_and_not_mod_succ x (repMinusThird k) m heq hne
  have ⟨h1, h2⟩ := G2_exact_val_drop x (repMinusThird k) m (by omega) heq htb
  have hfix1 := stepG_repMinusThird_mod k (by omega)
  have hfix_m1 : stepG (repMinusThird k) % 2 ^ m = repMinusThird k % 2 ^ m := by
    have hdiv : 2 ^ m ∣ 2 ^ (2 * k - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd (stepG (repMinusThird k)) hdiv, hfix1,
        Nat.mod_mod_of_dvd (repMinusThird k) hdiv]
  have hfix2 : stepG (stepG (repMinusThird k)) % 2 ^ (m - 1) = repMinusThird k % 2 ^ (m - 1) := by
    have h1' := G_mod_pow_congr (stepG (repMinusThird k)) (repMinusThird k) (m - 1) (by
      rw [show m - 1 + 1 = m by omega]; exact hfix_m1)
    have hdiv : 2 ^ (m - 1) ∣ 2 ^ (2 * k - 1) := Nat.pow_dvd_pow 2 (by omega)
    have h2' : stepG (repMinusThird k) % 2 ^ (m - 1) = repMinusThird k % 2 ^ (m - 1) := by
      rw [← Nat.mod_mod_of_dvd (stepG (repMinusThird k)) hdiv, hfix1,
          Nat.mod_mod_of_dvd (repMinusThird k) hdiv]
    rw [h1', h2']
  have hfix2_m2 : stepG (stepG (repMinusThird k)) % 2 ^ (m - 2) = repMinusThird k % 2 ^ (m - 2) := by
    have hdiv : 2 ^ (m - 2) ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hfix2, Nat.mod_mod_of_dvd _ hdiv]
  constructor
  · apply (mod_eq_repMinusThird_iff (stepG (stepG x)) (m - 2) k (by omega)).mpr
    rw [h1, hfix2_m2]
  · intro hcontra
    have hmod_m1 := (mod_eq_repMinusThird_iff (stepG (stepG x)) (m - 1) k (by omega)).mp hcontra
    have hne_m1 := mod_succ_ne_of_testBit_ne (stepG (stepG x)) (stepG (stepG (repMinusThird k))) (m - 2) h2
    rw [show m - 2 + 1 = m - 1 by omega, hfix2] at hne_m1
    exact hne_m1 hmod_m1

/-- **Headline Theorem (Exact `+1/3` Tower Valuation Countdown):** -/
theorem dual_tower_plus_third_step (x m : Nat) (hx : 1 ≤ x) (hm : 3 ≤ m)
    (hdvd : 2 ^ m ∣ (3 * x - 1)) (hndvd : ¬ 2 ^ (m + 1) ∣ (3 * x - 1)) :
    1 ≤ stepG (stepG x) ∧
    2 ^ (m - 2) ∣ (3 * stepG (stepG x) - 1) ∧ ¬ 2 ^ (m - 1) ∣ (3 * stepG (stepG x) - 1) := by
  let k := m + 2
  have heq := (mod_eq_repPlusThird_iff x m k hx (by omega)).mp hdvd
  have hne : x % 2 ^ (m + 1) ≠ repPlusThird k % 2 ^ (m + 1) := by
    intro h; exact hndvd ((mod_eq_repPlusThird_iff x (m + 1) k hx (by omega)).mpr h)
  have htb := testBit_ne_of_mod_eq_and_not_mod_succ x (repPlusThird k) m heq hne
  have ⟨h1, h2⟩ := G2_exact_val_drop x (repPlusThird k) m (by omega) heq htb
  have hfix := stepG2_repPlusThird_mod k (by omega)
  have hfix_m1 : stepG (stepG (repPlusThird k)) % 2 ^ (m - 1) = repPlusThird k % 2 ^ (m - 1) := by
    have hdiv : 2 ^ (m - 1) ∣ 2 ^ (2 * k - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hfix, Nat.mod_mod_of_dvd _ hdiv]
  have hfix_m2 : stepG (stepG (repPlusThird k)) % 2 ^ (m - 2) = repPlusThird k % 2 ^ (m - 2) := by
    have hdiv : 2 ^ (m - 2) ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hfix_m1, Nat.mod_mod_of_dvd _ hdiv]
  have hpos : 1 ≤ stepG (stepG x) := by
    have hdiv2 : 2 ^ 1 ∣ 2 ^ (m - 2) := Nat.pow_dvd_pow 2 (by omega)
    have hmod2 : stepG (stepG x) % 2 = repPlusThird k % 2 := by
      have := congrArg (fun u => u % 2) (h1.trans hfix_m2)
      rw [Nat.mod_mod_of_dvd _ hdiv2, Nat.mod_mod_of_dvd _ hdiv2] at this
      exact this
    have hr_odd : repPlusThird k % 2 = 1 := by
      have hr := three_mul_repPlusThird k
      have hp : 2 ^ (2 * k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      omega
    rw [hr_odd] at hmod2; omega
  refine ⟨hpos, ?_, ?_⟩
  · apply (mod_eq_repPlusThird_iff (stepG (stepG x)) (m - 2) k hpos (by omega)).mpr
    rw [h1, hfix_m2]
  · intro hcontra
    have hmod_m1 := (mod_eq_repPlusThird_iff (stepG (stepG x)) (m - 1) k hpos (by omega)).mp hcontra
    have hne_m1 := mod_succ_ne_of_testBit_ne (stepG (stepG x)) (stepG (stepG (repPlusThird k))) (m - 2) h2
    rw [show m - 2 + 1 = m - 1 by omega, hfix_m1] at hne_m1
    exact hne_m1 hmod_m1

theorem G2_even_of_mod8_1_or_7 (x : Nat) (h : x % 8 = 1 ∨ x % 8 = 7) :
    stepG (stepG x) % 2 = 0 := by
  have hmod1 : stepG (stepG x) % 2 = stepG (stepG (x % 8)) % 2 := by
    have h1 := G_mod_pow_congr x (x % 8) 2 (by simp)
    have h2 := G_mod_pow_congr (stepG x) (stepG (x % 8)) 1 h1
    simpa using h2
  rw [hmod1]
  rcases h with h1 | h7
  · rw [h1]; decide
  · rw [h7]; decide

theorem iterG_add (a b x : Nat) : iterG (a + b) x = iterG b (iterG a x) := by
  induction a generalizing x with
  | zero => simp [iterG]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, iterG, iterG, ih]

/-- **Headline Theorem (Exact `-1/3` Even-Valuation Death Law for `Q01`):** -/
theorem dual_tower_minus_third_even_death :
    ∀ r x, 1 ≤ r → 2 ^ (2 * r) ∣ (3 * x + 1) → ¬ 2 ^ (2 * r + 1) ∣ (3 * x + 1) →
      iterG (2 * r) x % 2 = 0
  | 0, _, hr, _, _ => by omega
  | 1, x, _, hdvd, hndvd => by
    have h4 : (3 * x + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h8 : (3 * x + 1) % 8 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    exact G2_even_of_mod8_1_or_7 x (Or.inl (by omega))
  | r + 2, x, _, hdvd, hndvd => by
    have ⟨hd', hnd'⟩ := dual_tower_minus_third_step x (2 * (r + 2)) (by omega) hdvd hndvd
    rw [show 2 * (r + 2) - 2 = 2 * (r + 1) by omega] at hd'
    rw [show 2 * (r + 2) - 1 = 2 * (r + 1) + 1 by omega] at hnd'
    rw [show 2 * (r + 2) = 2 + 2 * (r + 1) by omega, iterG_add]
    exact dual_tower_minus_third_even_death (r + 1) (stepG (stepG x)) (by omega) hd' hnd'

/-- **Headline Theorem (Exact `+1/3` Even-Valuation Death Law for `Q01`):** -/
theorem dual_tower_plus_third_even_death :
    ∀ r x, 1 ≤ r → 1 ≤ x → 2 ^ (2 * r) ∣ (3 * x - 1) → ¬ 2 ^ (2 * r + 1) ∣ (3 * x - 1) →
      iterG (2 * r) x % 2 = 0
  | 0, _, hr, _, _, _ => by omega
  | 1, x, _, hx, hdvd, hndvd => by
    have h4 : (3 * x - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h8 : (3 * x - 1) % 8 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    exact G2_even_of_mod8_1_or_7 x (Or.inr (by omega))
  | r + 2, x, _, hx, hdvd, hndvd => by
    have ⟨hpos', hd', hnd'⟩ := dual_tower_plus_third_step x (2 * (r + 2)) hx (by omega) hdvd hndvd
    rw [show 2 * (r + 2) - 2 = 2 * (r + 1) by omega] at hd'
    rw [show 2 * (r + 2) - 1 = 2 * (r + 1) + 1 by omega] at hnd'
    rw [show 2 * (r + 2) = 2 + 2 * (r + 1) by omega, iterG_add]
    exact dual_tower_plus_third_even_death (r + 1) (stepG (stepG x)) (by omega) hpos' hd' hnd'

/-- **Headline Theorem (Unified `(9x^2 - 1)` Odd-Valuation Death Theorem for `Q01`):**
    For EVERY odd `x : Nat`, if `v_2(9*x^2 - 1) = 2*r + 1` is ODD (`r ≥ 1`),
    then `G^[2*r](x)` is EVEN (unconditional `Q01` death in `r` double steps!). -/
theorem dual_tower_9x2_minus_1_odd_death (r x : Nat) (hr : 1 ≤ r) (hx_odd : x % 2 = 1)
    (hdvd : 2 ^ (2 * r + 1) ∣ (9 * x * x - 1))
    (hndvd : ¬ 2 ^ (2 * r + 2) ∣ (9 * x * x - 1)) :
    iterG (2 * r) x % 2 = 0 := by
  have hx1 : 1 ≤ x := by omega
  have hfact : 9 * x * x - 1 = (3 * x - 1) * (3 * x + 1) := by
    have h1 : (3 * x - 1) * (3 * x + 1) + 1 = 3 * x * (3 * x) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have : 3 * x ≤ 3 * x * (3 * x) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : 9 * x * x = 3 * x * (3 * x) := by
      have : 9 = 3 * 3 := rfl
      rw [this]; ac_rfl
    omega
  rw [hfact] at hdvd hndvd
  by_cases h1 : x % 4 = 1
  · have hodd : ((3 * x - 1) / 2) % 2 = 1 := by omega
    have h2q : 3 * x - 1 = 2 * ((3 * x - 1) / 2) := by omega
    have hd_plus : 2 ^ (2 * r) ∣ (3 * x + 1) := by
      rw [h2q] at hdvd
      have hmul : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul, Nat.mul_assoc] at hdvd
      have hd1 : 2 ^ (2 * r) ∣ ((3 * x - 1) / 2) * (3 * x + 1) :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      exact two_pow_dvd_of_mul_odd (2 * r) _ _ hodd hd1
    have hnd_plus : ¬ 2 ^ (2 * r + 1) ∣ (3 * x + 1) := by
      intro hc; apply hndvd; rw [h2q]
      have hmul : 2 ^ (2 * r + 2) = 2 * 2 ^ (2 * r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul, Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left 2 (Nat.dvd_mul_left_of_dvd hc _)
    exact dual_tower_minus_third_even_death r x hr hd_plus hnd_plus
  · have h3 : x % 4 = 3 := by omega
    have hodd : ((3 * x + 1) / 2) % 2 = 1 := by omega
    have h2q : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
    have hd_minus : 2 ^ (2 * r) ∣ (3 * x - 1) := by
      rw [h2q] at hdvd
      have hmul : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul, show (3 * x - 1) * (2 * ((3 * x + 1) / 2)) = 2 * (((3 * x + 1) / 2) * (3 * x - 1)) by ac_rfl] at hdvd
      have hd1 : 2 ^ (2 * r) ∣ ((3 * x + 1) / 2) * (3 * x - 1) :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      exact two_pow_dvd_of_mul_odd (2 * r) _ _ hodd hd1
    have hnd_minus : ¬ 2 ^ (2 * r + 1) ∣ (3 * x - 1) := by
      intro hc; apply hndvd; rw [h2q]
      have hmul : 2 ^ (2 * r + 2) = 2 * 2 ^ (2 * r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul, show (3 * x - 1) * (2 * ((3 * x + 1) / 2)) = 2 * ((3 * x - 1) * ((3 * x + 1) / 2)) by ac_rfl]
      exact Nat.mul_dvd_mul_left 2 (Nat.dvd_mul_right_of_dvd hc _)
    exact dual_tower_plus_third_even_death r x hr hx1 hd_minus hnd_minus

/-- **Headline Theorem (Exact `41/3` Preimage Switch Congruence):**
    `G^2(repMinusThird k + 14) ≡ repMinusThird k (mod 2^(2k - 2))` for all `k ≥ 3`. -/
theorem switch_41_mod_step (k : Nat) (hk : 3 ≤ k) :
    stepG (stepG (repMinusThird k + 14)) % 2 ^ (2 * k - 2) = repMinusThird k % 2 ^ (2 * k - 2) := by
  have h64 : repMinusThird k + 14 = 64 * repMinusThird (k - 3) + 35 := by
    have a1 := three_mul_repMinusThird (k - 3)
    have a2 := three_mul_repMinusThird k
    have hp : 2 ^ (2 * k) = 64 * 2 ^ (2 * (k - 3)) := by
      rw [show 2 * k = 2 * (k - 3) + 6 by omega, Nat.pow_add]; omega
    omega
  have hbits14 : ∀ j, (repMinusThird k + 14).testBit j =
      if j < 6 then (35 : Nat).testBit j else decide (j < 2 * k ∧ j % 2 = 0) := by
    intro j
    rw [h64]
    by_cases hj : j < 6
    · simp only [hj, ↓reduceIte]
      have hmod : (64 * repMinusThird (k - 3) + 35) % 2 ^ 6 = 35 % 2 ^ 6 := by omega
      have h1 := congrArg (fun u => u.testBit j) hmod
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj] at h1
      simpa using h1
    · simp only [hj, ↓reduceIte]
      have hdiv : (64 * repMinusThird (k - 3) + 35) / 2 ^ j = repMinusThird (k - 3) / 2 ^ (j - 6) := by
        have hp : 2 ^ j = 2 ^ 6 * 2 ^ (j - 6) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp, show (64 : Nat) = 2 ^ 6 by rfl, ← Nat.div_div_eq_div_mul]
        have hd1 : (2 ^ 6 * repMinusThird (k - 3) + 35) / 2 ^ 6 = repMinusThird (k - 3) := by omega
        rw [hd1]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq,
          testBit_repMinusThird (k - 3) (j - 6)]
      by_cases hcond : j - 6 < 2 * (k - 3) ∧ (j - 6) % 2 = 0
      · have : j < 2 * k ∧ j % 2 = 0 := by omega
        simp [hcond, this]
      · have : ¬ (j < 2 * k ∧ j % 2 = 0) := by omega
        simp [hcond, this]
  have hg1 : ∀ j, j < 2 * k - 1 → (stepG (repMinusThird k + 14)).testBit j =
      if j = 0 then false else if j = 1 then true else decide (j % 2 = 0) := by
    intro j hj
    rw [testBit_stepG]
    match j with
    | 0 => simp [hbits14]; decide
    | 1 => simp [hbits14]; decide
    | 2 => simp [hbits14]; decide
    | 3 => simp [hbits14]; decide
    | 4 => simp [hbits14]; decide
    | 5 =>
      have hlt6 : 6 < 2 * k := by omega
      simp [hbits14, hlt6]; decide
    | j' + 6 =>
      have hge1 : 1 ≤ j' + 6 := by omega
      simp only [hge1, ↓reduceIte, show j' + 6 - 1 = j' + 5 by omega,
                 hbits14 (j' + 7), hbits14 (j' + 6), hbits14 (j' + 5)]
      cases j' with
      | zero =>
        have h6 : 6 < 2 * k := by omega
        have h7 : 7 < 2 * k := by omega
        simp [h6, h7]
      | succ u =>
        have hn5 : ¬ (u + 6 < 6) := by omega
        have hn6 : ¬ (u + 7 < 6) := by omega
        have hn7 : ¬ (u + 8 < 6) := by omega
        have h6 : u + 6 < 2 * k := by omega
        have h7 : u + 7 < 2 * k := by omega
        have h8 : u + 8 < 2 * k := by omega
        simp only [show u + 1 + 5 = u + 6 by omega, show u + 1 + 6 = u + 7 by omega,
                   show u + 1 + 7 = u + 8 by omega, hn5, hn6, hn7, ↓reduceIte]
        by_cases he : (u + 7) % 2 = 0
        · have h1 : ¬ ((u + 8) % 2 = 0) := by omega
          have h2 : ¬ ((u + 6) % 2 = 0) := by omega
          simp [he, h1, h2, h7]
        · have h1 : (u + 8) % 2 = 0 := by omega
          have h2 : (u + 6) % 2 = 0 := by omega
          simp [he, h1, h2, h8, h6]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 2 * k - 2
  · simp only [decide_eq_true hj, Bool.true_and]
    rw [testBit_stepG]
    simp only [hg1 (j + 1) (by omega), hg1 j (by omega), testBit_repMinusThird k j]
    match j with
    | 0 => simp [show 0 < 2 * k by omega]
    | 1 => simp
    | 2 => simp [show 2 < 2 * k by omega]
    | j' + 3 =>
      have hge1 : 1 ≤ j' + 3 := by omega
      simp only [hge1, ↓reduceIte, show j' + 3 - 1 = j' + 2 by omega, hg1 (j' + 2) (by omega)]
      have hlt : j' + 3 < 2 * k := by omega
      by_cases he : (j' + 3) % 2 = 0
      · have h1 : ¬ ((j' + 4) % 2 = 0) := by omega
        simp [he, h1, hlt]
      · have h1 : (j' + 4) % 2 = 0 := by omega
        have h2 : (j' + 2) % 2 = 0 := by omega
        simp [he, h1, h2]
  · simp [hj]

/-- **Headline Theorem (Exact `41/3` Switch Even-Valuation Death Law for `Q01`):**
    For any `x ≥ 14`, if `2^(2*r + 2) ∣ (3*x - 41)` and `¬ 2^(2*r + 3) ∣ (3*x - 41)` (`r ≥ 1`),
    then `G^[2*r + 2](x)` is EVEN (unconditional `Q01` death right through the `+1/3 → -1/3` switch!). -/
theorem dual_tower_switch_41_even_death (r x : Nat) (hr : 1 ≤ r) (hx : 14 ≤ x)
    (hdvd : 2 ^ (2 * r + 2) ∣ (3 * x - 41))
    (hndvd : ¬ 2 ^ (2 * r + 3) ∣ (3 * x - 41)) :
    iterG (2 * r + 2) x % 2 = 0 := by
  let m := 2 * r + 2
  let k := m + 3
  -- Notice `3 * x - 41 = 3 * (x - 14) + 1`!
  have hsub : 3 * x - 41 = 3 * (x - 14) + 1 := by omega
  rw [hsub] at hdvd hndvd
  have heq0 := (mod_eq_repMinusThird_iff (x - 14) m k (by omega)).mp hdvd
  have hne0 : (x - 14) % 2 ^ (m + 1) ≠ repMinusThird k % 2 ^ (m + 1) := by
    intro h; exact hndvd ((mod_eq_repMinusThird_iff (x - 14) (m + 1) k (by omega)).mpr h)
  -- Shift both sides by `+ 14`!
  have heq : x % 2 ^ m = (repMinusThird k + 14) % 2 ^ m := by
    have h1 : x = (x - 14) + 14 := by omega
    rw [h1, Nat.add_mod, heq0, ← Nat.add_mod]
  have hne : x % 2 ^ (m + 1) ≠ (repMinusThird k + 14) % 2 ^ (m + 1) := by
    intro hc; apply hne0
    have h1 : x = (x - 14) + 14 := by omega
    rw [h1] at hc
    -- `((x - 14) + 14) % P = (r + 14) % P → (x - 14) % P = r % P`
    have hmod_cancel : ∀ a b c P, 0 < P → (a + c) % P = (b + c) % P → a % P = b % P := by
      intro a b c P hP hab
      have h1' : (a % P + c % P) % P = (b % P + c % P) % P := by
        rw [← Nat.add_mod, ← Nat.add_mod]; exact hab
      have hmod_sub : ∀ u, P ≤ u → u < 2 * P → u % P = u - P := by
        intro u hge hlt
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have ha := Nat.mod_lt a hP; have hb := Nat.mod_lt b hP; have hc' := Nat.mod_lt c hP
      by_cases hA : a % P + c % P < P <;> by_cases hB : b % P + c % P < P
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1'; omega
      · rw [Nat.mod_eq_of_lt hA, hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
      · rw [hmod_sub (a % P + c % P) (by omega) (by omega), Nat.mod_eq_of_lt hB] at h1'; omega
      · rw [hmod_sub (a % P + c % P) (by omega) (by omega),
            hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
    exact hmod_cancel (x - 14) (repMinusThird k) 14 (2 ^ (m + 1)) (Nat.two_pow_pos _) hc
  have htb := testBit_ne_of_mod_eq_and_not_mod_succ x (repMinusThird k + 14) m heq hne
  have ⟨h1, h2⟩ := G2_exact_val_drop x (repMinusThird k + 14) m (by omega) heq htb
  have hsw := switch_41_mod_step k (by omega)
  have hsw_m1 : stepG (stepG (repMinusThird k + 14)) % 2 ^ (m - 1) = repMinusThird k % 2 ^ (m - 1) := by
    have hdiv : 2 ^ (m - 1) ∣ 2 ^ (2 * k - 2) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hsw, Nat.mod_mod_of_dvd _ hdiv]
  have hsw_m2 : stepG (stepG (repMinusThird k + 14)) % 2 ^ (m - 2) = repMinusThird k % 2 ^ (m - 2) := by
    have hdiv : 2 ^ (m - 2) ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hsw_m1, Nat.mod_mod_of_dvd _ hdiv]
  have hd_next : 2 ^ (2 * r) ∣ (3 * stepG (stepG x) + 1) := by
    apply (mod_eq_repMinusThird_iff (stepG (stepG x)) (2 * r) k (by omega)).mpr
    rw [show 2 * r = m - 2 by omega, h1, hsw_m2]
  have hnd_next : ¬ 2 ^ (2 * r + 1) ∣ (3 * stepG (stepG x) + 1) := by
    intro hcontra
    have hmod_m1 := (mod_eq_repMinusThird_iff (stepG (stepG x)) (2 * r + 1) k (by omega)).mp hcontra
    have hne_m1 := mod_succ_ne_of_testBit_ne (stepG (stepG x)) (stepG (stepG (repMinusThird k + 14))) (m - 2) h2
    rw [show m - 2 + 1 = m - 1 by omega, hsw_m1, show m - 1 = 2 * r + 1 by omega] at hne_m1
    exact hne_m1 hmod_m1
  rw [show 2 * r + 2 = 2 + 2 * r by omega, iterG_add]
  exact dual_tower_minus_third_even_death r (stepG (stepG x)) hr hd_next hnd_next

theorem iterG_zero : ∀ t, iterG t 0 = 0
  | 0 => rfl
  | t + 1 => by
    have h0 : stepG 0 = 0 := rfl
    change iterG t (stepG 0) = 0
    rw [h0]; exact iterG_zero t

/-- Exact `343/3` switch step on the canonical 2-adic representative `repPlusThird k + 114`
    (which satisfies `3 * (repPlusThird k + 114) = 2^(2k+1) + 343`):
    `G^2(repPlusThird k + 114) ≡ repPlusThird k (mod 2^(2k-1))` for all `k ≥ 5`. -/
theorem switch_343_mod_step (k : Nat) (hk : 5 ≤ k) :
    stepG (stepG (repPlusThird k + 114)) % 2 ^ (2 * k - 1) =
      repPlusThird k % 2 ^ (2 * k - 1) := by
  have h512 : repPlusThird k + 114 = 512 * repMinusThird (k - 4) + 285 := by
    have h1 := three_mul_repPlusThird k
    have h2 := three_mul_repMinusThird (k - 4)
    have hp : 2 ^ (2 * k + 1) = 512 * 2 ^ (2 * (k - 4)) := by
      have : (512 : Nat) = 2 ^ 9 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    omega
  have hbits114 : ∀ j, (repPlusThird k + 114).testBit j =
      if j < 9 then (285 : Nat).testBit j else decide (j < 2 * k + 1 ∧ j % 2 = 1) := by
    intro j
    rw [h512]
    by_cases hj : j < 9
    · simp only [hj, ↓reduceIte]
      have hmod : (512 * repMinusThird (k - 4) + 285) % 2 ^ 9 = 285 % 2 ^ 9 := by
        rw [show (512 : Nat) = 2 ^ 9 by rfl, Nat.mul_add_mod_self_left]
      have := congrArg (fun u => u.testBit j) hmod
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj] at this
      simpa using this
    · simp only [hj, ↓reduceIte]
      have hdiv : (512 * repMinusThird (k - 4) + 285) / 2 ^ j = repMinusThird (k - 4) / 2 ^ (j - 9) := by
        have hp : 2 ^ j = 2 ^ 9 * 2 ^ (j - 9) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp, show (512 : Nat) = 2 ^ 9 by rfl, ← Nat.div_div_eq_div_mul]
        have hd1 : (2 ^ 9 * repMinusThird (k - 4) + 285) / 2 ^ 9 = repMinusThird (k - 4) := by omega
        rw [hd1]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq,
          testBit_repMinusThird (k - 4) (j - 9)]
      by_cases hcond : j - 9 < 2 * (k - 4) ∧ (j - 9) % 2 = 0
      · have h1 : j < 2 * k + 1 ∧ j % 2 = 1 := by omega
        simp only [hcond, h1]
      · have h1 : ¬ (j < 2 * k + 1 ∧ j % 2 = 1) := by omega
        simp only [hcond, h1, decide_false]
  have hg1 : ∀ j, j < 2 * k → (stepG (repPlusThird k + 114)).testBit j =
      if j < 6 then (49 : Nat).testBit j else decide (j % 2 = 1) := by
    intro j hj
    rw [testBit_stepG]
    match j with
    | 0 => simp [hbits114]; decide
    | 1 => simp [hbits114]; decide
    | 2 => simp [hbits114]; decide
    | 3 => simp [hbits114]; decide
    | 4 => simp [hbits114]; decide
    | 5 => simp [hbits114]; decide
    | 6 => simp [hbits114]; decide
    | 7 => simp [hbits114]; decide
    | 8 =>
      have hlt9 : 9 < 2 * k + 1 := by omega
      simp [hbits114, hlt9]; decide
    | j' + 9 =>
      have hge1 : 1 ≤ j' + 9 := by omega
      simp only [hge1, ↓reduceIte, show j' + 9 - 1 = j' + 8 by omega,
                 hbits114 (j' + 10), hbits114 (j' + 9), hbits114 (j' + 8)]
      cases j' with
      | zero =>
        have h9 : 9 < 2 * k + 1 := by omega
        have h10 : 10 < 2 * k + 1 := by omega
        simp [h9, h10]
      | succ u =>
        have hn8 : ¬ (u + 9 < 9) := by omega
        have hn9 : ¬ (u + 10 < 9) := by omega
        have hn10 : ¬ (u + 11 < 9) := by omega
        have h9 : u + 9 < 2 * k + 1 := by omega
        have h10 : u + 10 < 2 * k + 1 := by omega
        have h11 : u + 11 < 2 * k + 1 := by omega
        have hn6 : ¬ (u + 10 < 6) := by omega
        simp only [show u + 1 + 8 = u + 9 by omega, show u + 1 + 9 = u + 10 by omega,
                   show u + 1 + 10 = u + 11 by omega, hn8, hn9, hn10, hn6, ↓reduceIte]
        by_cases he : (u + 10) % 2 = 1
        · have h1 : ¬ ((u + 11) % 2 = 1) := by omega
          have h2 : ¬ ((u + 9) % 2 = 1) := by omega
          simp [he, h1, h2, h10]
        · have h1 : (u + 11) % 2 = 1 := by omega
          have h2 : (u + 9) % 2 = 1 := by omega
          simp [he, h1, h2, h11, h9]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 2 * k - 1
  · simp only [decide_eq_true hj, Bool.true_and]
    rw [testBit_stepG]
    simp only [hg1 (j + 1) (by omega), hg1 j (by omega), testBit_repPlusThird k j]
    match j with
    | 0 => simp; decide
    | 1 => simp [hg1 0 (by omega), show 1 < 2 * k + 1 by omega]; decide
    | 2 => simp [hg1 1 (by omega)]; decide
    | 3 => simp [hg1 2 (by omega), show 3 < 2 * k + 1 by omega]; decide
    | 4 => simp [hg1 3 (by omega)]; decide
    | 5 => simp [hg1 4 (by omega), show 5 < 2 * k + 1 by omega]; decide
    | 6 => simp [hg1 5 (by omega)]; decide
    | j' + 7 =>
      have hge1 : 1 ≤ j' + 7 := by omega
      simp only [hge1, ↓reduceIte, show j' + 7 - 1 = j' + 6 by omega, hg1 (j' + 6) (by omega)]
      have hn6 : ¬ (j' + 6 < 6) := by omega
      have hn7 : ¬ (j' + 7 < 6) := by omega
      have hn8 : ¬ (j' + 8 < 6) := by omega
      have hlt : j' + 7 < 2 * k + 1 := by omega
      simp only [hn6, hn7, hn8, ↓reduceIte]
      by_cases he : (j' + 7) % 2 = 1
      · have h1 : ¬ ((j' + 8) % 2 = 1) := by omega
        simp [he, h1, hlt]
      · have h1 : (j' + 8) % 2 = 1 := by omega
        have h2 : (j' + 6) % 2 = 1 := by omega
        simp [he, h1, h2]
  · simp [hj]

/-- **Headline Theorem (Exact `343/3` Switch Even-Valuation Death Law for `Q01`):**
    For any `x ≥ 115`, if `2^(2*r + 2) ∣ (3*x - 343)` and `¬ 2^(2*r + 3) ∣ (3*x - 343)` (`r ≥ 1`),
    then `G^[2*r + 2](x)` is EVEN (unconditional `Q01` death right through the `-1/3 → +1/3` switch!). -/
theorem dual_tower_switch_343_even_death (r x : Nat) (hr : 1 ≤ r) (hx : 115 ≤ x)
    (hdvd : 2 ^ (2 * r + 2) ∣ (3 * x - 343))
    (hndvd : ¬ 2 ^ (2 * r + 3) ∣ (3 * x - 343)) :
    iterG (2 * r + 2) x % 2 = 0 := by
  let m := 2 * r + 2
  let k := m + 5
  have hsub : 3 * x - 343 = 3 * (x - 114) - 1 := by omega
  rw [hsub] at hdvd hndvd
  have heq0 := (mod_eq_repPlusThird_iff (x - 114) m k (by omega) (by omega)).mp hdvd
  have hne0 : (x - 114) % 2 ^ (m + 1) ≠ repPlusThird k % 2 ^ (m + 1) := by
    intro h; exact hndvd ((mod_eq_repPlusThird_iff (x - 114) (m + 1) k (by omega) (by omega)).mpr h)
  have heq : x % 2 ^ m = (repPlusThird k + 114) % 2 ^ m := by
    have h1 : x = (x - 114) + 114 := by omega
    rw [h1, Nat.add_mod, heq0, ← Nat.add_mod]
  have hne : x % 2 ^ (m + 1) ≠ (repPlusThird k + 114) % 2 ^ (m + 1) := by
    intro hc; apply hne0
    have h1 : x = (x - 114) + 114 := by omega
    rw [h1] at hc
    have hmod_cancel : ∀ a b c P, 0 < P → (a + c) % P = (b + c) % P → a % P = b % P := by
      intro a b c P hP hab
      have h1' : (a % P + c % P) % P = (b % P + c % P) % P := by
        rw [← Nat.add_mod, ← Nat.add_mod]; exact hab
      have hmod_sub : ∀ u, P ≤ u → u < 2 * P → u % P = u - P := by
        intro u hge hlt
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have ha := Nat.mod_lt a hP; have hb := Nat.mod_lt b hP; have hc' := Nat.mod_lt c hP
      by_cases hA : a % P + c % P < P <;> by_cases hB : b % P + c % P < P
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1'; omega
      · rw [Nat.mod_eq_of_lt hA, hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
      · rw [hmod_sub (a % P + c % P) (by omega) (by omega), Nat.mod_eq_of_lt hB] at h1'; omega
      · rw [hmod_sub (a % P + c % P) (by omega) (by omega),
            hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
    exact hmod_cancel (x - 114) (repPlusThird k) 114 (2 ^ (m + 1)) (Nat.two_pow_pos _) hc
  have htb := testBit_ne_of_mod_eq_and_not_mod_succ x (repPlusThird k + 114) m heq hne
  have ⟨h1, h2⟩ := G2_exact_val_drop x (repPlusThird k + 114) m (by omega) heq htb
  have hsw := switch_343_mod_step k (by omega)
  have hsw_m1 : stepG (stepG (repPlusThird k + 114)) % 2 ^ (m - 1) = repPlusThird k % 2 ^ (m - 1) := by
    have hdiv : 2 ^ (m - 1) ∣ 2 ^ (2 * k - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hsw, Nat.mod_mod_of_dvd _ hdiv]
  have hsw_m2 : stepG (stepG (repPlusThird k + 114)) % 2 ^ (m - 2) = repPlusThird k % 2 ^ (m - 2) := by
    have hdiv : 2 ^ (m - 2) ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdiv, hsw_m1, Nat.mod_mod_of_dvd _ hdiv]
  rw [show 2 * r + 2 = 2 + 2 * r by omega, iterG_add]
  by_cases hg2 : stepG (stepG x) = 0
  · change iterG (2 * r) (stepG (stepG x)) % 2 = 0
    rw [hg2, iterG_zero]
  · have hpos : 1 ≤ stepG (stepG x) := by omega
    have hd_next : 2 ^ (2 * r) ∣ (3 * stepG (stepG x) - 1) := by
      apply (mod_eq_repPlusThird_iff (stepG (stepG x)) (2 * r) k hpos (by omega)).mpr
      rw [show 2 * r = m - 2 by omega, h1, hsw_m2]
    have hnd_next : ¬ 2 ^ (2 * r + 1) ∣ (3 * stepG (stepG x) - 1) := by
      intro hcontra
      have hmod_m1 := (mod_eq_repPlusThird_iff (stepG (stepG x)) (2 * r + 1) k hpos (by omega)).mp hcontra
      have hne_m1 := mod_succ_ne_of_testBit_ne (stepG (stepG x)) (stepG (stepG (repPlusThird k + 114))) (m - 2) h2
      rw [show m - 2 + 1 = m - 1 by omega, hsw_m1, show m - 1 = 2 * r + 1 by omega] at hne_m1
      exact hne_m1 hmod_m1
    exact dual_tower_plus_third_even_death r (stepG (stepG x)) hr hpos hd_next hnd_next

/-! ### Part III: All-Age Mantissa Trapping, All-`k` Dual-Stripe Period-4 Law, & Exact Pulse-Gap Cylinders -/

theorem testBit_false_of_lt_pow (x m i : Nat) (hx : x < 2 ^ m) (hi : m ≤ i) :
    x.testBit i = false := by
  have hlt : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl

theorem testBit_top_of_band (x w : Nat) (hw : 1 ≤ w) (hlo : 2 ^ (w - 1) ≤ x) (hhi : x < 2 ^ w) :
    x.testBit (w - 1) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : x / 2 ^ (w - 1) = 1 := by
    have hge : 1 ≤ x / 2 ^ (w - 1) := Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by omega)
    have hlt : x / 2 ^ (w - 1) < 2 := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _) |>.mpr (by omega)
    omega
  rw [hdiv]; rfl

theorem lt_pow_of_testBit_false (u m : Nat) (hz : ∀ i, m ≤ i → u.testBit i = false) :
    u < 2 ^ m := by
  have heq : u % 2 ^ m = u := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < m
    · simp [hi]
    · simp [hi, hz i (by omega)]
  rw [← heq]
  exact Nat.mod_lt u (Nat.two_pow_pos m)

theorem pow_le_of_testBit_true (u m : Nat) (ht : u.testBit m = true) :
    2 ^ m ≤ u := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at ht
  by_cases hle : 2 ^ m ≤ u
  · exact hle
  · have hlt' : u < 2 ^ m := by omega
    rw [Nat.div_eq_of_lt hlt'] at ht
    exact Bool.noConfusion ht

theorem G_bitlen_step (x w : Nat) (hw : 1 ≤ w) (hlo : 2 ^ (w - 1) ≤ x) (hhi : x < 2 ^ w) :
    2 ^ w ≤ stepG x ∧ stepG x < 2 ^ (w + 1) := by
  constructor
  · apply pow_le_of_testBit_true
    rw [testBit_stepG]
    have h1 : 1 ≤ w := hw
    have hb1 : x.testBit (w + 1) = false := testBit_false_of_lt_pow x w (w + 1) hhi (by omega)
    have hb0 : x.testBit w = false := testBit_false_of_lt_pow x w w hhi (by omega)
    have hbm : x.testBit (w - 1) = true := testBit_top_of_band x w hw hlo hhi
    simp [h1, hb1, hb0, hbm]
  · apply lt_pow_of_testBit_false
    intro i hi
    rw [testBit_stepG]
    have h1 : 1 ≤ i := by omega
    have hb1 : x.testBit (i + 1) = false := testBit_false_of_lt_pow x w (i + 1) hhi (by omega)
    have hb0 : x.testBit i = false := testBit_false_of_lt_pow x w i hhi (by omega)
    have hbm : x.testBit (i - 1) = false := testBit_false_of_lt_pow x w (i - 1) hhi (by omega)
    simp [h1, hb1, hb0, hbm]

theorem iterG_bitlen : ∀ t x w, 1 ≤ w → 2 ^ (w - 1) ≤ x → x < 2 ^ w →
    2 ^ (w + t - 1) ≤ iterG t x ∧ iterG t x < 2 ^ (w + t)
  | 0, x, w, _, hlo, hhi => ⟨by simpa [iterG] using hlo, by simpa [iterG] using hhi⟩
  | t + 1, x, w, hw, hlo, hhi => by
    have ⟨hlo1, hhi1⟩ := G_bitlen_step x w hw hlo hhi
    have ih := iterG_bitlen t (stepG x) (w + 1) (by omega) (by simpa using hlo1) hhi1
    change 2 ^ (w + (t + 1) - 1) ≤ iterG t (stepG x) ∧ iterG t (stepG x) < 2 ^ (w + (t + 1))
    rw [show w + (t + 1) - 1 = w + 1 + t - 1 by omega, show w + (t + 1) = w + 1 + t by omega]
    exact ih

/-- Exact top-bit commutation: `G(x) / 2^(s+1) = G(x / 2^s) / 2` for ALL `x, s : Nat`. -/
theorem stepG_div_pow_succ (x s : Nat) :
    stepG x / 2 ^ (s + 1) = stepG (x / 2 ^ s) / 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, ← Nat.testBit_succ (stepG (x / 2 ^ s)) j]
  rw [testBit_stepG, testBit_stepG]
  have h1 : 1 ≤ j + (s + 1) := by omega
  have h2 : 1 ≤ j.succ := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have e1 : j + (s + 1) + 1 = j.succ + 1 + s := by omega
  have e2 : j + (s + 1) = j.succ + s := by omega
  have e3 : j.succ + s - 1 = j.succ - 1 + s := by omega
  rw [e1, e2, e3]

def T5 (u : Nat) : Nat := stepG u / 2

def iterT5 : Nat → Nat → Nat
  | 0, u => u
  | t + 1, u => iterT5 t (T5 u)

theorem iterG_div_pow_eq_iterT5 : ∀ t x s,
    iterG t x / 2 ^ (s + t) = iterT5 t (x / 2 ^ s)
  | 0, x, s => by simp [iterG, iterT5]
  | t + 1, x, s => by
    change iterG t (stepG x) / 2 ^ (s + (t + 1)) = iterT5 t (T5 (x / 2 ^ s))
    rw [show s + (t + 1) = (s + 1) + t by omega, iterG_div_pow_eq_iterT5 t (stepG x) (s + 1),
        stepG_div_pow_succ x s]
    rfl

theorem T5_closed_25_27 (u : Nat) (h : 25 ≤ u ∧ u ≤ 27) :
    25 ≤ T5 u ∧ T5 u ≤ 27 := by
  have : u = 25 ∨ u = 26 ∨ u = 27 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem iterT5_closed_25_27 : ∀ t u, 25 ≤ u ∧ u ≤ 27 → 25 ≤ iterT5 t u ∧ iterT5 t u ≤ 27
  | 0, _, h => h
  | t + 1, u, h => iterT5_closed_25_27 t (T5 u) (T5_closed_25_27 u h)

theorem T5_steps_from_16_31 (u : Nat) (hlo : 16 ≤ u) (hhi : u < 32) :
    (24 ≤ T5 u ∧ T5 u < 32) ∧
    (24 ≤ iterT5 2 u ∧ iterT5 2 u ≤ 27) ∧
    (25 ≤ iterT5 3 u ∧ iterT5 3 u ≤ 27) := by
  have : u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 ∨ u = 20 ∨ u = 21 ∨ u = 22 ∨ u = 23 ∨
         u = 24 ∨ u = 25 ∨ u = 26 ∨ u = 27 ∨ u = 28 ∨ u = 29 ∨ u = 30 ∨ u = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mantissa_of_top5 (y M : Nat) (hM : 5 ≤ M) :
    (24 ≤ y / 2 ^ (M - 5) → 3 * 2 ^ (M - 1) ≤ 2 * y) ∧
    (y / 2 ^ (M - 5) ≤ 27 → 4 * y < 7 * 2 ^ (M - 1)) ∧
    (25 ≤ y / 2 ^ (M - 5) → 25 * 2 ^ (M - 1) ≤ 16 * y) := by
  have hq := Nat.div_add_mod y (2 ^ (M - 5))
  have hrm := Nat.mod_lt y (Nat.two_pow_pos (M - 5))
  have hp4 : 2 ^ (M - 1) = 16 * 2 ^ (M - 5) := by
    have : (16 : Nat) = 2 ^ 4 := rfl
    rw [this, ← Nat.pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm := Nat.mul_le_mul_left (2 ^ (M - 5)) h
    rw [hp4]; omega
  · intro h
    have hm := Nat.mul_le_mul_left (2 ^ (M - 5)) h
    rw [hp4]; omega
  · intro h
    have hm := Nat.mul_le_mul_left (2 ^ (M - 5)) h
    rw [hp4]; omega

/-- **Headline Theorem (All-Seed, All-Age Global Mantissa Trapping for `G`):**
    For EVERY width `w ≥ 1`, EVERY seed `x ∈ [2^(w-1), 2^w)`, and EVERY age `t ≥ 1`:
      - `t ≥ 1`: `α_t ≥ 3/2` (`3 * 2^(w+t-1) ≤ 2 * G^t(x)`),
      - `t ≥ 2`: `α_t < 7/4` (`4 * G^t(x) < 7 * 2^(w+t-1)`),
      - `t ≥ 3`: `α_t ≥ 25/16` (`25 * 2^(w+t-1) ≤ 16 * G^t(x)`). -/
theorem G_mantissa_trapping_all_ages (x w t : Nat) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (hlo : 2 ^ (w - 1) ≤ x) (hhi : x < 2 ^ w) :
    3 * 2 ^ (w + t - 1) ≤ 2 * iterG t x ∧
    (2 ≤ t → 4 * iterG t x < 7 * 2 ^ (w + t - 1)) ∧
    (3 ≤ t → 25 * 2 ^ (w + t - 1) ≤ 16 * iterG t x) := by
  by_cases hw5 : 5 ≤ w
  · have hu_lo : 16 ≤ x / 2 ^ (w - 5) := by
      have hp : 2 ^ (w - 1) = 16 * 2 ^ (w - 5) := by
        have : (16 : Nat) = 2 ^ 4 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      exact Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by omega)
    have hu_hi : x / 2 ^ (w - 5) < 32 := by
      have hp : 2 ^ w = 32 * 2 ^ (w - 5) := by
        have : (32 : Nat) = 2 ^ 5 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      exact Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _) |>.mpr (by omega)
    have ⟨h1, h2, h3⟩ := T5_steps_from_16_31 (x / 2 ^ (w - 5)) hu_lo hu_hi
    have hdiv : iterG t x / 2 ^ (w + t - 5) = iterT5 t (x / 2 ^ (w - 5)) := by
      rw [show w + t - 5 = (w - 5) + t by omega]
      exact iterG_div_pow_eq_iterT5 t x (w - 5)
    have ⟨m1, m2, m3⟩ := mantissa_of_top5 (iterG t x) (w + t) (by omega)
    rw [hdiv] at m1 m2 m3
    match t with
    | 1 =>
      refine ⟨m1 h1.1, fun h => by omega, fun h => by omega⟩
    | 2 =>
      refine ⟨m1 h2.1, fun _ => m2 h2.2, fun h => by omega⟩
    | t' + 3 =>
      have hiter : iterT5 (t' + 3) (x / 2 ^ (w - 5)) = iterT5 t' (iterT5 3 (x / 2 ^ (w - 5))) := by
        have hadd : ∀ a b u, iterT5 (a + b) u = iterT5 b (iterT5 a u) := by
          intro a; induction a with
          | zero => intro b u; simp [iterT5]
          | succ a ih =>
            intro b u
            rw [Nat.succ_add]
            exact ih b (T5 u)
        rw [show t' + 3 = 3 + t' by omega, hadd]
      have hcl := iterT5_closed_25_27 t' (iterT5 3 (x / 2 ^ (w - 5))) h3
      rw [← hiter] at hcl
      exact ⟨m1 (by omega), fun _ => m2 hcl.2, fun _ => m3 hcl.1⟩
  · have hw_cases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    have hsmall : ∀ (w0 x0 : Nat), (w0 = 1 ∨ w0 = 2 ∨ w0 = 3 ∨ w0 = 4) →
        2 ^ (w0 - 1) ≤ x0 → x0 < 2 ^ w0 →
        (3 * 2 ^ w0 ≤ 2 * iterG 1 x0) ∧
        (3 * 2 ^ (w0 + 1) ≤ 2 * iterG 2 x0 ∧ 4 * iterG 2 x0 < 7 * 2 ^ (w0 + 1)) ∧
        (25 * 2 ^ (w0 + 2) ≤ 16 * iterG 3 x0 ∧ 4 * iterG 3 x0 < 7 * 2 ^ (w0 + 2)) ∧
        (25 ≤ iterG 4 x0 / 2 ^ (w0 - 1) ∧ iterG 4 x0 / 2 ^ (w0 - 1) ≤ 27) := by
      intro w0 x0 hwc h1 h2
      rcases hwc with rfl | rfl | rfl | rfl
      · have : x0 = 1 := by omega
        subst this; decide
      · have : x0 = 2 ∨ x0 = 3 := by omega
        rcases this with rfl | rfl <;> decide
      · have : x0 = 4 ∨ x0 = 5 ∨ x0 = 6 ∨ x0 = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · have : x0 = 8 ∨ x0 = 9 ∨ x0 = 10 ∨ x0 = 11 ∨ x0 = 12 ∨ x0 = 13 ∨ x0 = 14 ∨ x0 = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have ⟨hs1, hs2, hs3, hs4⟩ := hsmall w x hw_cases hlo hhi
    match t with
    | 1 => refine ⟨by simpa using hs1, fun h => by omega, fun h => by omega⟩
    | 2 => refine ⟨by simpa using hs2.1, fun _ => by simpa using hs2.2, fun h => by omega⟩
    | 3 =>
      have h3ge : 3 * 2 ^ (w + 3 - 1) ≤ 2 * iterG 3 x := by
        rw [show w + 3 - 1 = w + 2 by omega]; omega
      refine ⟨h3ge, fun _ => by simpa using hs3.2, fun _ => by simpa using hs3.1⟩
    | t' + 4 =>
      have hdiv : iterG (t' + 4) x / 2 ^ (w + (t' + 4) - 5) = iterT5 t' (iterG 4 x / 2 ^ (w - 1)) := by
        rw [show t' + 4 = 4 + t' by omega, iterG_add,
            show w + (4 + t') - 5 = (w - 1) + t' by omega]
        exact iterG_div_pow_eq_iterT5 t' (iterG 4 x) (w - 1)
      have hcl := iterT5_closed_25_27 t' (iterG 4 x / 2 ^ (w - 1)) hs4
      have ⟨m1, m2, m3⟩ := mantissa_of_top5 (iterG (t' + 4) x) (w + (t' + 4)) (by omega)
      rw [hdiv] at m1 m2 m3
      exact ⟨m1 (by omega), fun _ => m2 hcl.2, fun _ => m3 hcl.1⟩

/-! #### All-`k` (`k ≥ 1`) Exact Period-4 Death Law for the Dual Truncated Stripe `s_{2k} = (2^(2k+1)+1)/3` -/

def waveStep (t a : Nat) : Nat :=
  (a ^^^ ((a <<< 1) ||| (a <<< 2) ||| 1 ||| ((t % 2) <<< 1))) % 16

def waveSeq : Nat → Nat
  | 0 => 0
  | t + 1 => waveStep t (waveSeq t)

theorem waveSeq_period8 (t : Nat) :
    waveSeq t = match t % 8 with
      | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 11
      | 4 => 4 | 5 => 13 | 6 => 2 | _ => 15 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change waveStep t (waveSeq t) = _
    rw [ih]
    have ht2 : t % 2 = (t % 8) % 2 := by omega
    have hcases : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
                  t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;>
      simp [waveStep, ht2, h, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]

theorem testBit_waveStep (t a j : Nat) (hj : j < 4) :
    (waveStep t a).testBit j =
      xor (a.testBit j)
        ((if j ≥ 1 then a.testBit (j - 1) else true) ||
         (if j ≥ 2 then a.testBit (j - 2) else if j = 1 then decide (t % 2 = 1) else true)) := by
  unfold waveStep
  rw [show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have h11 : Nat.testBit 1 1 = false := rfl
  have h12 : Nat.testBit 1 2 = false := rfl
  have h13 : Nat.testBit 1 3 = false := rfl
  have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjc with rfl | rfl | rfl | rfl <;> rcases ht with h | h <;> simp [h, h11, h12, h13]

theorem dual_stripe_wave_inv (k : Nat) (_hk : 1 ≤ k) :
    ∀ t, t ≤ 2 * k →
      (∀ i, i < 2 * k + 1 - t →
        (iterG t (repPlusThird k)).testBit i =
          if i = 0 then decide (t % 2 = 0) else decide (i % 2 = 1)) ∧
      (∀ j, j < 4 →
        (iterG t (repPlusThird k)).testBit (2 * k + 1 - t + j) = (waveSeq t).testBit j) := by
  intro t
  induction t with
  | zero =>
    intro _
    constructor
    · intro i hi
      simp only [iterG, testBit_repPlusThird k i]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hi' : i < 2 * k + 1 := by omega
        simp [hi0, hi']
    · intro j _
      simp only [iterG, Nat.sub_zero, testBit_repPlusThird k (2 * k + 1 + j), waveSeq, Nat.zero_testBit]
      have hge : ¬ (2 * k + 1 + j < 2 * k + 1) := by omega
      simp [hge]
  | succ t ih =>
    intro ht
    have ⟨hlow, hwave⟩ := ih (by omega)
    have hstep : iterG (t + 1) (repPlusThird k) = stepG (iterG t (repPlusThird k)) := by
      rw [iterG_add]; rfl
    rw [hstep]
    constructor
    · intro i hi
      rw [testBit_stepG]
      have h1 : i + 1 < 2 * k + 1 - t := by omega
      have h0 : i < 2 * k + 1 - t := by omega
      rw [hlow (i + 1) h1, hlow i h0]
      cases i with
      | zero =>
        simp only [Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte,
                   Nat.not_le_of_lt (by decide : 0 < 1), Bool.or_false]
        have : (t + 1) % 2 = 0 ↔ ¬ (t % 2 = 0) := by omega
        by_cases hte : t % 2 = 0 <;> simp [hte, this]
      | succ u =>
        have hge1 : 1 ≤ u + 1 := by omega
        have hm1 : u < 2 * k + 1 - t := by omega
        simp only [hge1, ↓reduceIte, Nat.add_sub_cancel, hlow u hm1]
        cases u with
        | zero =>
          by_cases hte : t % 2 = 0 <;> simp [hte]
        | succ v =>
          by_cases hv : (v + 1) % 2 = 1
          · have h2 : ¬ ((v + 2) % 2 = 1) := by omega
            have h3 : (v + 3) % 2 = 1 := by omega
            simp [hv, h2, h3]
          · have h2 : (v + 2) % 2 = 1 := by omega
            have h3 : ¬ ((v + 3) % 2 = 1) := by omega
            simp [hv, h2, h3]
    · intro j hj
      rw [testBit_stepG]
      have hidx : 2 * k + 1 - (t + 1) + j + 1 = 2 * k + 1 - t + j := by omega
      have hge1 : 1 ≤ 2 * k + 1 - (t + 1) + j := by omega
      simp only [hidx, hge1, ↓reduceIte]
      rw [hwave j hj]
      change _ = (waveStep t (waveSeq t)).testBit j
      rw [testBit_waveStep t (waveSeq t) j hj]
      have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjc with rfl | rfl | rfl | rfl
      · -- j = 0
        have he0 : 2 * k + 1 - (t + 1) + 0 = 2 * k - t := by omega
        rw [he0, hlow (2 * k - t) (by omega), hlow (2 * k - t - 1) (by omega)]
        have hne0 : 2 * k - t ≠ 0 := by omega
        by_cases hm0 : 2 * k - t - 1 = 0
        · have hto : (2 * k - t) % 2 = 1 := by omega
          simp [hne0, hm0, hto]
        · by_cases hte : t % 2 = 0
          · have hmt : (2 * k - t - 1) % 2 = 1 := by omega
            simp [hne0, hm0, hmt]
          · have h0t : (2 * k - t) % 2 = 1 := by omega
            simp [hne0, hm0, h0t]
      · -- j = 1
        have hm1 : 2 * k + 1 - (t + 1) + 1 - 1 = 2 * k - t := by omega
        have he0 : 2 * k + 1 - (t + 1) + 1 = 2 * k + 1 - t + 0 := by omega
        rw [hm1, he0, hwave 0 (by decide), hlow (2 * k - t) (by omega)]
        have hne0 : 2 * k - t ≠ 0 := by omega
        by_cases hto : t % 2 = 1
        · have hmt : (2 * k - t) % 2 = 1 := by omega
          simp [hne0, hto, hmt]
        · have hmf : ¬ ((2 * k - t) % 2 = 1) := by omega
          simp [hne0, hto, hmf]
      · -- j = 2
        have hm1 : 2 * k + 1 - (t + 1) + 2 - 1 = 2 * k + 1 - t + 0 := by omega
        have he1 : 2 * k + 1 - (t + 1) + 2 = 2 * k + 1 - t + 1 := by omega
        rw [hm1, he1, hwave 1 (by decide), hwave 0 (by decide)]
        simp
      · -- j = 3
        have hm1 : 2 * k + 1 - (t + 1) + 3 - 1 = 2 * k + 1 - t + 1 := by omega
        have he2 : 2 * k + 1 - (t + 1) + 3 = 2 * k + 1 - t + 2 := by omega
        rw [hm1, he2, hwave 2 (by decide), hwave 1 (by decide)]
        simp

theorem dual_stripe_mod32_at_2k (k : Nat) (hk : 1 ≤ k) :
    iterG (2 * k) (repPlusThird k) % 32 =
      match k % 4 with
      | 0 => 1 | 1 => 13 | 2 => 9 | _ => 5 := by
  have ⟨hlow, hwave⟩ := dual_stripe_wave_inv k hk (2 * k) (Nat.le_refl _)
  have hw := waveSeq_period8 (2 * k)
  have hmod8 : (2 * k) % 8 = 2 * (k % 4) := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.testBit_mod_two_pow]
  by_cases hi : i < 5
  · simp only [decide_eq_true hi, Bool.true_and]
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hic with rfl | rfl | rfl | rfl | rfl
    · have hb0 := hlow 0 (by omega)
      have h2e : (2 * k) % 2 = 0 := by omega
      rw [hb0]; simp only [↓reduceIte, h2e, decide_true]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h <;> simp [h]
    · have hb1 := hwave 0 (by decide)
      rw [show 2 * k + 1 - 2 * k + 0 = 1 by omega] at hb1
      rw [hb1, hw, hmod8]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h <;> simp [h] <;> decide
    · have hb2 := hwave 1 (by decide)
      rw [show 2 * k + 1 - 2 * k + 1 = 2 by omega] at hb2
      rw [hb2, hw, hmod8]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h <;> simp [h] <;> decide
    · have hb3 := hwave 2 (by decide)
      rw [show 2 * k + 1 - 2 * k + 2 = 3 by omega] at hb3
      rw [hb3, hw, hmod8]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h <;> simp [h] <;> decide
    · have hb4 := hwave 3 (by decide)
      rw [show 2 * k + 1 - 2 * k + 3 = 4 by omega] at hb4
      rw [hb4, hw, hmod8]
      have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hk4 with h | h | h | h <;> simp [h] <;> decide
  · simp only [decide_eq_false hi, Bool.false_and]
    have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk4 with h | h | h | h <;> simp only [h] <;>
      exact (testBit_false_of_lt_pow _ 5 i (by decide) (by omega)).symm

theorem iterG_mod_pow_congr : ∀ t x y m,
    x % 2 ^ (m + t) = y % 2 ^ (m + t) → iterG t x % 2 ^ m = iterG t y % 2 ^ m
  | 0, x, y, m, h => h
  | t + 1, x, y, m, h => by
    change iterG t (stepG x) % 2 ^ m = iterG t (stepG y) % 2 ^ m
    apply iterG_mod_pow_congr t (stepG x) (stepG y) m
    apply G_mod_pow_congr
    rw [show m + t + 1 = m + (t + 1) by omega]; exact h

/-- **Headline Theorem (All-`k` Exact Period-4 Death Law for the Dual Truncated Stripe `s_{2k}`):**
    For EVERY `k ≥ 1`, `s_{2k} = repPlusThird k = (2^(2k+1) + 1) / 3` survives all even ticks `2*j ≤ 2*k`
    (with all-`0` odd-tick free bits `0^k`), and then obeys the exact Period-4 death law:
      - `k % 2 = 0`: dies at `2*k + 2` with post-switch free bit `1`;
      - `k % 4 = 1`: survives `2*k + 2`, dies at `2*k + 4` with post-switch free bits `1, 0`;
      - `k % 4 = 3`: survives `2*k + 2`, dies at `2*k + 4` with post-switch free bits `1, 1`. -/
theorem dual_stripe_s2k_period4_death (k : Nat) (hk : 1 ≤ k) :
    (∀ j, j ≤ k → iterG (2 * j) (repPlusThird k) % 2 = 1) ∧
    (k % 2 = 0 → iterG (2 * k + 1) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 2) (repPlusThird k) % 2 = 0) ∧
    (k % 4 = 1 → iterG (2 * k + 1) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 2) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 3) (repPlusThird k) % 2 = 0 ∧
                 iterG (2 * k + 4) (repPlusThird k) % 2 = 0) ∧
    (k % 4 = 3 → iterG (2 * k + 1) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 2) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 3) (repPlusThird k) % 2 = 1 ∧
                 iterG (2 * k + 4) (repPlusThird k) % 2 = 0) := by
  have hm32 := dual_stripe_mod32_at_2k k hk
  have hpar : ∀ r u, u % 32 = r →
      (iterG 1 u % 2 = iterG 1 r % 2) ∧
      (iterG 2 u % 2 = iterG 2 r % 2) ∧
      (iterG 3 u % 2 = iterG 3 r % 2) ∧
      (iterG 4 u % 2 = iterG 4 r % 2) := by
    intro r u hu
    have hpow : ∀ d, d ≤ 4 → u % 2 ^ (1 + d) = r % 2 ^ (1 + d) := by
      intro d hd
      have hdvd : 2 ^ (1 + d) ∣ 32 := show 2 ^ (1 + d) ∣ 2 ^ 5 from Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd u hdvd, hu]
    exact ⟨iterG_mod_pow_congr 1 u r 1 (hpow 1 (by decide)),
           iterG_mod_pow_congr 2 u r 1 (hpow 2 (by decide)),
           iterG_mod_pow_congr 3 u r 1 (hpow 3 (by decide)),
           iterG_mod_pow_congr 4 u r 1 (hpow 4 (by decide))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have ⟨hlow, _⟩ := dual_stripe_wave_inv k hk (2 * j) (by omega)
    have hb0 := hlow 0 (by omega)
    rw [Nat.testBit_zero] at hb0
    have he : (2 * j) % 2 = 0 := by omega
    simp only [↓reduceIte, he, decide_true] at hb0
    exact of_decide_eq_true hb0
  · intro hev
    have hmod : k % 4 = 0 ∨ k % 4 = 2 := by omega
    rcases hmod with h | h
    · rw [h] at hm32
      have ⟨p1, p2, _, _⟩ := hpar 1 (iterG (2 * k) (repPlusThird k)) hm32
      rw [iterG_add, iterG_add]
      exact ⟨by rw [p1]; rfl, by rw [p2]; rfl⟩
    · rw [h] at hm32
      have ⟨p1, p2, _, _⟩ := hpar 9 (iterG (2 * k) (repPlusThird k)) hm32
      rw [iterG_add, iterG_add]
      exact ⟨by rw [p1]; rfl, by rw [p2]; rfl⟩
  · intro h1
    rw [h1] at hm32
    have ⟨p1, p2, p3, p4⟩ := hpar 13 (iterG (2 * k) (repPlusThird k)) hm32
    rw [iterG_add, iterG_add, iterG_add, iterG_add]
    exact ⟨by rw [p1]; rfl, by rw [p2]; rfl, by rw [p3]; rfl, by rw [p4]; rfl⟩
  · intro h3
    rw [h3] at hm32
    have ⟨p1, p2, p3, p4⟩ := hpar 5 (iterG (2 * k) (repPlusThird k)) hm32
    rw [iterG_add, iterG_add, iterG_add, iterG_add]
    exact ⟨by rw [p1]; rfl, by rw [p2]; rfl, by rw [p3]; rfl, by rw [p4]; rfl⟩

/-! #### Exact All-`g` `B1` Pulse-Gap Valuation Theorem & `gap 3` (`227 mod 256`) / `gap 5` (`3427 mod 4096`) Cylinders -/

/-- Exact western pulse-to-pulse trace of sample gap `g ≥ 1`:
    starts at pulse `(1, 0)`, stays `(1, 1)` for `g - 1` double steps, and hits next pulse `(1, 0)` at `2*g`. -/
def pulseGap (g x : Nat) : Prop :=
  x % 2 = 1 ∧ stepG x % 2 = 0 ∧
  (∀ j, 1 ≤ j → j < g → iterG (2 * j) x % 2 = 1 ∧ iterG (2 * j + 1) x % 2 = 1) ∧
  iterG (2 * g) x % 2 = 1 ∧ iterG (2 * g + 1) x % 2 = 0

theorem mod2_eq_one_of_testBit_zero_true (u : Nat) (h : u.testBit 0 = true) : u % 2 = 1 := by
  rw [Nat.testBit_zero] at h
  exact of_decide_eq_true h

theorem mod2_eq_zero_of_testBit_zero_false (u : Nat) (h : u.testBit 0 = false) : u % 2 = 0 := by
  rw [Nat.testBit_zero] at h
  have := of_decide_eq_false h
  omega

/-- Exact parity trace of the canonical `41/3` representative `repMinusThird k + 14` through `2*k - 2`:
    `t = 0`: `1`, `t = 1`: `0`, and `t ∈ [2, 2*k - 2]`: all `1`! -/
theorem switch_41_trace_all_ones (k : Nat) (hk : 3 ≤ k) :
    (repMinusThird k + 14) % 2 = 1 ∧
    stepG (repMinusThird k + 14) % 2 = 0 ∧
    ∀ t, 2 ≤ t → t < 2 * k - 2 → iterG t (repMinusThird k + 14) % 2 = 1 := by
  have h0 : (repMinusThird k + 14) % 2 = 1 := by
    have h3 := three_mul_repMinusThird k
    have h2 : 2 ∣ 2 ^ (2 * k) := show 2 ^ 1 ∣ 2 ^ (2 * k) from Nat.pow_dvd_pow 2 (by omega)
    omega
  have hsw := switch_41_mod_step k hk
  have h1 : stepG (repMinusThird k + 14) % 2 = 0 := by
    have h64 : repMinusThird k + 14 = 64 * repMinusThird (k - 3) + 35 := by
      have h1 := three_mul_repMinusThird k
      have h2 := three_mul_repMinusThird (k - 3)
      have hp : 2 ^ (2 * k) = 64 * 2 ^ (2 * (k - 3)) := by
        have : (64 : Nat) = 2 ^ 6 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      omega
    have hm4 : (repMinusThird k + 14) % 4 = 35 % 4 := by rw [h64]; omega
    have hg := G_mod_pow_congr (repMinusThird k + 14) 35 1 hm4
    rw [show (2 ^ 1 : Nat) = 2 by rfl] at hg
    exact hg
  refine ⟨h0, h1, ?_⟩
  intro t ht1 ht2
  have hiter : iterG t (repMinusThird k + 14) = iterG (t - 2) (stepG (stepG (repMinusThird k + 14))) := by
    conv => lhs; rw [show t = 2 + (t - 2) by omega]
    rw [iterG_add]; rfl
  rw [hiter]
  have hdvd : 2 ^ (1 + (t - 2)) ∣ 2 ^ (2 * k - 2) := Nat.pow_dvd_pow 2 (by omega)
  have hmod : stepG (stepG (repMinusThird k + 14)) % 2 ^ (1 + (t - 2)) =
      repMinusThird k % 2 ^ (1 + (t - 2)) := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hsw, Nat.mod_mod_of_dvd _ hdvd]
  have hcongr := iterG_mod_pow_congr (t - 2) _ _ 1 hmod
  rw [show (2 ^ 1 : Nat) = 2 by rfl] at hcongr
  rw [hcongr]
  have hrep : ∀ d, d < 2 * k - 1 → iterG d (repMinusThird k) % 2 ^ (2 * k - 1 - d) =
      repMinusThird k % 2 ^ (2 * k - 1 - d) := by
    intro d
    induction d with
    | zero => intro _; simp [iterG]
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      have hst : iterG (d + 1) (repMinusThird k) = stepG (iterG d (repMinusThird k)) := by
        rw [iterG_add]; rfl
      rw [hst]
      have h1' : stepG (iterG d (repMinusThird k)) % 2 ^ (2 * k - 1 - (d + 1)) =
          stepG (repMinusThird k) % 2 ^ (2 * k - 1 - (d + 1)) := by
        apply G_mod_pow_congr
        rw [show 2 * k - 1 - (d + 1) + 1 = 2 * k - 1 - d by omega]; exact hih
      rw [h1']
      have hstep_rep := stepG_repMinusThird_mod k (by omega)
      have hdvd2 : 2 ^ (2 * k - 1 - (d + 1)) ∣ 2 ^ (2 * k - 1) := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdvd2, hstep_rep, Nat.mod_mod_of_dvd _ hdvd2]
  have hr := hrep (t - 2) (by omega)
  have hdvd3 : 2 ∣ 2 ^ (2 * k - 1 - (t - 2)) :=
    show 2 ^ 1 ∣ 2 ^ (2 * k - 1 - (t - 2)) from Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mod_of_dvd _ hdvd3, hr, Nat.mod_mod_of_dvd _ hdvd3]
  have h3 := three_mul_repMinusThird k
  have h2 : 2 ∣ 2 ^ (2 * k) := show 2 ^ 1 ∣ 2 ^ (2 * k) from Nat.pow_dvd_pow 2 (by omega)
  omega

/-- Exact parity-trace flip at time `m` from `x % 2^m = y % 2^m` and `x.testBit m ≠ y.testBit m`. -/
theorem iterG_exact_parity_flip : ∀ m x y,
    x % 2 ^ m = y % 2 ^ m → x.testBit m ≠ y.testBit m →
    (∀ t, t < m → iterG t x % 2 = iterG t y % 2) ∧ iterG m x % 2 ≠ iterG m y % 2
  | 0, x, y, _, hne => by
    constructor
    · intro t ht; omega
    · intro hmod
      change x % 2 = y % 2 at hmod
      apply hne
      rw [Nat.testBit_zero, Nat.testBit_zero, hmod]
  | m + 1, x, y, heq, hne => by
    have ⟨hstep_eq, hstep_ne⟩ := G_exact_val_drop x y (m + 1) (by omega) heq hne
    have ⟨hprev, hflip⟩ := iterG_exact_parity_flip m (stepG x) (stepG y) hstep_eq hstep_ne
    constructor
    · intro t ht
      cases t with
      | zero =>
        have hdvd : 2 ∣ 2 ^ (m + 1) := show 2 ^ 1 ∣ 2 ^ (m + 1) from Nat.pow_dvd_pow 2 (by omega)
        change x % 2 = y % 2
        rw [← Nat.mod_mod_of_dvd x hdvd, heq, Nat.mod_mod_of_dvd y hdvd]
      | succ u => exact hprev u (by omega)
    · exact hflip

/-- Exact prefix isometry converse: matching parities `0..m-1` force `x % 2^m = y % 2^m`. -/
theorem mod_pow_eq_of_iterG_parities : ∀ m x y,
    (∀ t, t < m → iterG t x % 2 = iterG t y % 2) → x % 2 ^ m = y % 2 ^ m
  | 0, _, _, _ => by simp [Nat.mod_one]
  | m + 1, x, y, h => by
    have heq := mod_pow_eq_of_iterG_parities m x y (fun t ht => h t (by omega))
    by_cases hmod : x % 2 ^ (m + 1) = y % 2 ^ (m + 1)
    · exact hmod
    · exfalso
      have htb := testBit_ne_of_mod_eq_and_not_mod_succ x y m heq hmod
      have ⟨_, hflip⟩ := iterG_exact_parity_flip m x y heq htb
      exact hflip (h m (by omega))

/-- **Headline Theorem (Exact All-`g` `B1` Pulse-Gap Valuation Equivalence):**
    For EVERY gap `g ≥ 1` and EVERY `x ≥ 14`, the western pulse-to-pulse trace of gap `g`
    (`1, 0, (1, 1)^(g-1), 1, 0`) holds IF AND ONLY IF `v_2(3 * x - 41) = 2 * g + 1`. -/
theorem pulseGap_iff_val_41 (g x : Nat) (hg : 1 ≤ g) (hx : 14 ≤ x) :
    pulseGap g x ↔ (2 ^ (2 * g + 1) ∣ (3 * x - 41) ∧ ¬ 2 ^ (2 * g + 2) ∣ (3 * x - 41)) := by
  let m := 2 * g + 1
  let k := m + 4
  let r := repMinusThird k + 14
  have hsub : 3 * x - 41 = 3 * (x - 14) + 1 := by omega
  have hmod_cancel : ∀ a b c P, 0 < P → (a + c) % P = (b + c) % P → a % P = b % P := by
    intro a b c P hP hab
    have h1' : (a % P + c % P) % P = (b % P + c % P) % P := by
      rw [← Nat.add_mod, ← Nat.add_mod]; exact hab
    have hmod_sub : ∀ u, P ≤ u → u < 2 * P → u % P = u - P := by
      intro u hge hlt
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have ha := Nat.mod_lt a hP; have hb := Nat.mod_lt b hP; have hc' := Nat.mod_lt c hP
    by_cases hA : a % P + c % P < P <;> by_cases hB : b % P + c % P < P
    · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1'; omega
    · rw [Nat.mod_eq_of_lt hA, hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
    · rw [hmod_sub (a % P + c % P) (by omega) (by omega), Nat.mod_eq_of_lt hB] at h1'; omega
    · rw [hmod_sub (a % P + c % P) (by omega) (by omega),
          hmod_sub (b % P + c % P) (by omega) (by omega)] at h1'; omega
  have hdvd_iff : ∀ d, d ≤ m + 1 → (2 ^ d ∣ (3 * x - 41) ↔ x % 2 ^ d = r % 2 ^ d) := by
    intro d hd
    rw [hsub, mod_eq_repMinusThird_iff (x - 14) d k (by omega)]
    constructor
    · intro h0
      have h1 : x = (x - 14) + 14 := by omega
      rw [h1, Nat.add_mod, h0, ← Nat.add_mod]
    · intro h1
      have hx1 : x = (x - 14) + 14 := by omega
      rw [hx1] at h1
      exact hmod_cancel (x - 14) (repMinusThird k) 14 (2 ^ d) (Nat.two_pow_pos d) h1
  have ⟨hr0, hr1, hr2⟩ := switch_41_trace_all_ones k (by omega)
  constructor
  · intro ⟨h0, h1, hmid, h2g, h2g1⟩
    have hpar_m : ∀ t, t < m → iterG t x % 2 = iterG t r % 2 := by
      intro t ht
      match t with
      | 0 => change x % 2 = r % 2; rw [h0, hr0]
      | 1 => change stepG x % 2 = stepG r % 2; rw [h1, hr1]
      | t' + 2 =>
        rw [hr2 (t' + 2) (by omega) (by omega)]
        by_cases hlast : t' + 2 = 2 * g
        · rw [hlast]; exact h2g
        · have hj1 : 1 ≤ (t' + 2) / 2 := by omega
          have hj2 : (t' + 2) / 2 < g := by omega
          have hm := hmid ((t' + 2) / 2) hj1 hj2
          by_cases hev : (t' + 2) % 2 = 0
          · rw [show t' + 2 = 2 * ((t' + 2) / 2) by omega]; exact hm.1
          · rw [show t' + 2 = 2 * ((t' + 2) / 2) + 1 by omega]; exact hm.2
    have heq := mod_pow_eq_of_iterG_parities m x r hpar_m
    refine ⟨(hdvd_iff m (by omega)).mpr heq, ?_⟩
    intro hcontra
    have heq1 := (hdvd_iff (m + 1) (by omega)).mp hcontra
    have hsame := iterG_mod_pow_congr m x r 1 (by rw [show 1 + m = m + 1 by omega]; exact heq1)
    have hrm : iterG (2 * g + 1) r % 2 = 1 := hr2 (2 * g + 1) (by omega) (by omega)
    rw [show (2 ^ 1 : Nat) = 2 by rfl] at hsame
    change iterG (2 * g + 1) x % 2 = iterG (2 * g + 1) r % 2 at hsame
    rw [h2g1, hrm] at hsame; exact Nat.noConfusion hsame
  · intro ⟨hdvd, hndvd⟩
    have heq := (hdvd_iff m (by omega)).mp hdvd
    have hne : x % 2 ^ (m + 1) ≠ r % 2 ^ (m + 1) := fun h => hndvd ((hdvd_iff (m + 1) (by omega)).mpr h)
    have htb := testBit_ne_of_mod_eq_and_not_mod_succ x r m heq hne
    have ⟨hagree, hflip⟩ := iterG_exact_parity_flip m x r heq htb
    have h0 : x % 2 = 1 := by
      have := hagree 0 (by omega); change x % 2 = r % 2 at this; rw [this, hr0]
    have h1 : stepG x % 2 = 0 := by
      have := hagree 1 (by omega); change stepG x % 2 = stepG r % 2 at this; rw [this, hr1]
    have h2g : iterG (2 * g) x % 2 = 1 := by
      rw [hagree (2 * g) (by omega), hr2 (2 * g) (by omega) (by omega)]
    have h2g1 : iterG (2 * g + 1) x % 2 = 0 := by
      have hrm : iterG (2 * g + 1) r % 2 = 1 := hr2 (2 * g + 1) (by omega) (by omega)
      change iterG (2 * g + 1) x % 2 ≠ iterG (2 * g + 1) r % 2 at hflip
      rw [hrm] at hflip
      omega
    refine ⟨h0, h1, ?_, h2g, h2g1⟩
    intro j hj1 hj2
    exact ⟨by rw [hagree (2 * j) (by omega), hr2 (2 * j) (by omega) (by omega)],
           by rw [hagree (2 * j + 1) (by omega), hr2 (2 * j + 1) (by omega) (by omega)]⟩

/-- **Headline Theorem (Exact Western `gap 3` Cylinder `x % 256 = 227`):** -/
theorem pulseGap_3_iff_mod256 (x : Nat) :
    pulseGap 3 x ↔ x % 256 = 227 := by
  have hcongr : pulseGap 3 x ↔ pulseGap 3 (x % 256) := by
    have hmod : ∀ t, t ≤ 7 → iterG t x % 2 = iterG t (x % 256) % 2 := by
      intro t ht
      have hdvd : 2 ^ (1 + t) ∣ 256 := show 2 ^ (1 + t) ∣ 2 ^ 8 from Nat.pow_dvd_pow 2 (by omega)
      have heq : x % 2 ^ (1 + t) = (x % 256) % 2 ^ (1 + t) := by
        rw [Nat.mod_mod_of_dvd x hdvd]
      exact iterG_mod_pow_congr t x (x % 256) 1 heq
    unfold pulseGap
    have h0 := hmod 0 (by decide)
    have h1 := hmod 1 (by decide)
    have h2 := hmod 2 (by decide)
    have h3 := hmod 3 (by decide)
    have h4 := hmod 4 (by decide)
    have h5 := hmod 5 (by decide)
    have h6 := hmod 6 (by decide)
    have h7 := hmod 7 (by decide)
    constructor <;> intro ⟨a0, a1, amid, a6, a7⟩
    · refine ⟨by simpa [iterG] using h0.symm.trans a0, by simpa [iterG] using h1.symm.trans a1, ?_,
              h6.symm.trans a6, h7.symm.trans a7⟩
      intro j hj1 hj2
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact ⟨h2.symm.trans (amid 1 (by decide) (by decide)).1,
               h3.symm.trans (amid 1 (by decide) (by decide)).2⟩
      · exact ⟨h4.symm.trans (amid 2 (by decide) (by decide)).1,
               h5.symm.trans (amid 2 (by decide) (by decide)).2⟩
    · refine ⟨by simpa [iterG] using h0.trans a0, by simpa [iterG] using h1.trans a1, ?_,
              h6.trans a6, h7.trans a7⟩
      intro j hj1 hj2
      have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact ⟨h2.trans (amid 1 (by decide) (by decide)).1,
               h3.trans (amid 1 (by decide) (by decide)).2⟩
      · exact ⟨h4.trans (amid 2 (by decide) (by decide)).1,
               h5.trans (amid 2 (by decide) (by decide)).2⟩
  rw [hcongr]
  have hr_lt : x % 256 < 256 := Nat.mod_lt x (by decide)
  by_cases h14 : 14 ≤ x % 256
  · rw [pulseGap_iff_val_41 3 (x % 256) (by decide) h14]
    constructor
    · intro ⟨hd, hnd⟩
      obtain ⟨q, hq⟩ := hd
      change 3 * (x % 256) - 41 = 128 * q at hq
      have hq_odd : q % 2 = 1 := by
        by_cases ho : q % 2 = 1
        · exact ho
        · exfalso; apply hnd; refine ⟨q / 2, ?_⟩
          change 3 * (x % 256) - 41 = 256 * (q / 2); omega
      omega
    · intro h227; rw [h227]; decide
  · constructor
    · intro hp
      have hbad : ∀ u, u < 14 → ¬ (u % 2 = 1 ∧ stepG u % 2 = 0 ∧ iterG 2 u % 2 = 1 ∧ iterG 3 u % 2 = 1 ∧ iterG 6 u % 2 = 1 ∧ iterG 7 u % 2 = 0) := by
        intro u hu
        have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨
                  u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hm1 := hp.2.2.1 1 (by decide) (by decide)
      exact False.elim (hbad (x % 256) (by omega) ⟨hp.1, hp.2.1, hm1.1, hm1.2, hp.2.2.2.1, hp.2.2.2.2⟩)
    · intro h227; omega

/-- **Headline Theorem (Exact Western `gap 5` Cylinder `x % 4096 = 3427`):** -/
theorem pulseGap_5_iff_mod4096 (x : Nat) :
    pulseGap 5 x ↔ x % 4096 = 3427 := by
  have hcongr : pulseGap 5 x ↔ pulseGap 5 (x % 4096) := by
    have hmod : ∀ t, t ≤ 11 → iterG t x % 2 = iterG t (x % 4096) % 2 := by
      intro t ht
      have hdvd : 2 ^ (1 + t) ∣ 4096 := show 2 ^ (1 + t) ∣ 2 ^ 12 from Nat.pow_dvd_pow 2 (by omega)
      have heq : x % 2 ^ (1 + t) = (x % 4096) % 2 ^ (1 + t) := by
        rw [Nat.mod_mod_of_dvd x hdvd]
      exact iterG_mod_pow_congr t x (x % 4096) 1 heq
    unfold pulseGap
    constructor <;> intro ⟨a0, a1, amid, a10, a11⟩
    · refine ⟨by simpa [iterG] using (hmod 0 (by decide)).symm.trans a0,
              by simpa [iterG] using (hmod 1 (by decide)).symm.trans a1, ?_,
              (hmod 10 (by decide)).symm.trans a10, (hmod 11 (by decide)).symm.trans a11⟩
      intro j hj1 hj2
      exact ⟨(hmod (2 * j) (by omega)).symm.trans (amid j hj1 hj2).1,
             (hmod (2 * j + 1) (by omega)).symm.trans (amid j hj1 hj2).2⟩
    · refine ⟨by simpa [iterG] using (hmod 0 (by decide)).trans a0,
              by simpa [iterG] using (hmod 1 (by decide)).trans a1, ?_,
              (hmod 10 (by decide)).trans a10, (hmod 11 (by decide)).trans a11⟩
      intro j hj1 hj2
      exact ⟨(hmod (2 * j) (by omega)).trans (amid j hj1 hj2).1,
             (hmod (2 * j + 1) (by omega)).trans (amid j hj1 hj2).2⟩
  rw [hcongr]
  have hr_lt : x % 4096 < 4096 := Nat.mod_lt x (by decide)
  by_cases h14 : 14 ≤ x % 4096
  · rw [pulseGap_iff_val_41 5 (x % 4096) (by decide) h14]
    constructor
    · intro ⟨hd, hnd⟩
      obtain ⟨q, hq⟩ := hd
      change 3 * (x % 4096) - 41 = 2048 * q at hq
      have hq_odd : q % 2 = 1 := by
        by_cases ho : q % 2 = 1
        · exact ho
        · exfalso; apply hnd; refine ⟨q / 2, ?_⟩
          change 3 * (x % 4096) - 41 = 4096 * (q / 2); omega
      omega
    · intro h3427; rw [h3427]; decide
  · constructor
    · intro hp
      have hbad : ∀ u, u < 14 → ¬ (u % 2 = 1 ∧ stepG u % 2 = 0 ∧ iterG 2 u % 2 = 1 ∧ iterG 3 u % 2 = 1 ∧ iterG 4 u % 2 = 1 ∧ iterG 5 u % 2 = 1 ∧ iterG 10 u % 2 = 1 ∧ iterG 11 u % 2 = 0) := by
        intro u hu
        have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨
                  u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hm1 := hp.2.2.1 1 (by decide) (by decide)
      have hm2 := hp.2.2.1 2 (by decide) (by decide)
      exact False.elim (hbad (x % 4096) (by omega) ⟨hp.1, hp.2.1, hm1.1, hm1.2, hm2.1, hm2.2, hp.2.2.2.1, hp.2.2.2.2⟩)
    · intro h3427; omega


/-! ### Part IV: Canonical Bridge to `Rule30ZeroBoundary.IntegerForm` and `zrow` -/

theorem stepG_eq_canon (x : Nat) : stepG x = Rule30ZeroBoundary.IntegerForm.F x := rfl

private theorem iterG_succ_right (t x : Nat) : iterG (t + 1) x = stepG (iterG t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (stepG x)

theorem iterG_eq_canon (t x : Nat) :
    iterG t x = Rule30ZeroBoundary.IntegerForm.iter Rule30ZeroBoundary.IntegerForm.F t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterG_succ_right, ih]
    rfl

theorem iterG_two_mul_eq_canon_G (r x : Nat) :
    iterG (2 * r) x = Rule30ZeroBoundary.IntegerForm.iter Rule30ZeroBoundary.IntegerForm.G r x := by
  rw [iterG_eq_canon, Rule30ZeroBoundary.IntegerForm.iter_G_eq_iter_F_two_mul]

theorem zrow_rowOfNat_false_of_iterG_even {x t : Nat} (he : iterG t x % 2 = 0) :
    Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.IntegerForm.rowOfNat x) t 1 = false := by
  rw [Rule30ZeroBoundary.IntegerForm.zrow_rowOfNat_col1, ← iterG_eq_canon, Nat.testBit_zero]
  simp [he]

/-- Canonical `IntegerForm.G` statement of the unified `(9x^2 - 1)` dual-tower death theorem. -/
theorem dual_tower_9x2_minus_1_odd_death_canon {x r : Nat}
    (hx_odd : x % 2 = 1) (hr : 1 ≤ r)
    (hdvd : 2 ^ (2 * r + 1) ∣ 9 * x * x - 1)
    (hndvd : ¬ (2 ^ (2 * r + 2) ∣ 9 * x * x - 1)) :
    Rule30ZeroBoundary.IntegerForm.iter Rule30ZeroBoundary.IntegerForm.G r x % 2 = 0 ∧
    Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.IntegerForm.rowOfNat x) (2 * r) 1 = false := by
  have h := dual_tower_9x2_minus_1_odd_death r x hr hx_odd hdvd hndvd
  exact ⟨by rwa [← iterG_two_mul_eq_canon_G], zrow_rowOfNat_false_of_iterG_even h⟩

/-- Canonical `IntegerForm.G` statement of the unrestricted-width dual-stripe Period-4 death theorem. -/
theorem dual_stripe_s2k_period4_death_canon (k : Nat) (hk : 1 ≤ k) :
    let s := repPlusThird k
    let r := if k % 2 = 0 then k + 1 else k + 2
    Rule30ZeroBoundary.IntegerForm.iter Rule30ZeroBoundary.IntegerForm.G r s % 2 = 0 ∧
    Rule30ZeroBoundary.zrow (Rule30ZeroBoundary.IntegerForm.rowOfNat s) (2 * r) 1 = false := by
  obtain ⟨_, heven, h1, h3⟩ := dual_stripe_s2k_period4_death k hk
  dsimp only
  by_cases h2 : k % 2 = 0
  · simp only [h2, ite_true]
    have h := (heven h2).2
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    exact ⟨by rwa [← iterG_two_mul_eq_canon_G], zrow_rowOfNat_false_of_iterG_even h⟩
  · simp only [h2, ite_false]
    have hcases : k % 4 = 1 ∨ k % 4 = 3 := by omega
    have h : iterG (2 * (k + 2)) (repPlusThird k) % 2 = 0 := by
      rcases hcases with hm1 | hm3
      · simpa [show 2 * (k + 2) = 2 * k + 4 by omega] using (h1 hm1).2.2.2
      · simpa [show 2 * (k + 2) = 2 * k + 4 by omega] using (h3 hm3).2.2.2
    exact ⟨by rwa [← iterG_two_mul_eq_canon_G], zrow_rowOfNat_false_of_iterG_even h⟩

end Ruliology.CellularAutomata.Rule30CarryClustersAndDualTowerQ01
