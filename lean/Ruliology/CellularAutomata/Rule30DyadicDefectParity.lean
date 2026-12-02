module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Dyadic Rule 150 steps and Rule 30 defect parity

At a power-of-two time step, Rule 150 reduces to a three-site XOR
at the corresponding spacing. For Rule 30 the discrepancy from
this XOR is a finite Rule-150-weighted sum of horizontal `11`
pairs in the intervening backward cone.

The module also evaluates the fundamental Rule 150 solution and
a linear field driven by two explicit edge sources. At time
`2^j + 1`, for `j ≥ 1`, this field is black on `0 ≤ p ≤ 2^j + 1`.
For the single black Rule 30 seed it proves dyadic center identities
and conditional constraints on defect parity under eventual periodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DyadicDefectParity

open Rule30Jen Rule30Prize Rule30Realization

/-- Whole-line Rule 30 evolution predicate. -/
def IsR30 (f : Nat → Int → Bool) : Prop :=
  ∀ t p, f (t + 1) p = rule (f t (p - 1)) (f t p) (f t (p + 1))

/-! ## Section 1: Rule-150 Linear Operator and Universal Frobenius Law -/

def r150Step (f : Int → Bool) (x : Int) : Bool :=
  xor (xor (f (x - 1)) (f x)) (f (x + 1))

def r150 : Nat → Int → Bool
  | 0, x => x == 0
  | n + 1, x => r150Step (r150 n) x

theorem rule_eq_r150_xor_and (l c r : Bool) :
    rule l c r = xor (xor (xor l c) r) (c && r) := by
  cases l <;> cases c <;> cases r <;> rfl

theorem r150Step_xor (f g : Int → Bool) (x : Int) :
    r150Step (fun y => xor (f y) (g y)) x = xor (r150Step f x) (r150Step g x) := by
  unfold r150Step; dsimp only
  cases f (x - 1) <;> cases f x <;> cases f (x + 1) <;>
    cases g (x - 1) <;> cases g x <;> cases g (x + 1) <;> rfl

theorem r150Step_shift (f : Int → Bool) (d x : Int) :
    r150Step (fun y => f (y + d)) x = r150Step f (x + d) := by
  unfold r150Step; dsimp only
  rw [show x - 1 + d = x + d - 1 by omega, show x + 1 + d = x + d + 1 by omega]

theorem r150_support : ∀ (n : Nat) (x : Int), (n : Int) < x ∨ x < -(n : Int) → r150 n x = false
  | 0, x, h => by unfold r150; exact beq_eq_false_iff_ne.mpr (by omega)
  | n + 1, x, h => by
    unfold r150 r150Step
    rcases h with h | h
    · rw [r150_support n (x - 1) (Or.inl (by omega)), r150_support n x (Or.inl (by omega)),
        r150_support n (x + 1) (Or.inl (by omega))]; rfl
    · rw [r150_support n (x - 1) (Or.inr (by omega)), r150_support n x (Or.inr (by omega)),
        r150_support n (x + 1) (Or.inr (by omega))]; rfl

private theorem two_pow_mod3_ne_zero : ∀ k, 2 ^ k % 3 ≠ 0
  | 0 => by omega
  | k + 1 => by have := two_pow_mod3_ne_zero k; rw [Nat.pow_succ]; omega

/-- **Headline 1 (Universal Frobenius Dyadic Jump Law for Rule 150):**
Every linear Rule-150 evolution `g` satisfies
`g (t + 2^j) p = g t (p - 2^j) ⊕ g t p ⊕ g t (p + 2^j)`. -/
theorem r150_frobenius_step (g : Nat → Int → Bool)
    (hg : ∀ t p, g (t + 1) p = r150Step (g t) p) :
    ∀ (j t : Nat) (p : Int),
      g (t + 2 ^ j) p = xor (xor (g t (p - (2 ^ j : Nat))) (g t p)) (g t (p + (2 ^ j : Nat)))
  | 0, t, p => by simpa [r150Step] using hg t p
  | j + 1, t, p => by
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have h1 := r150_frobenius_step g hg j (t + 2 ^ j) p
    have hL := r150_frobenius_step g hg j t (p - (2 ^ j : Nat))
    have hC := r150_frobenius_step g hg j t p
    have hR := r150_frobenius_step g hg j t (p + (2 ^ j : Nat))
    rw [hpow, ← Nat.add_assoc, h1, hL, hC, hR]
    have eLL : p - ((2 ^ j : Nat) : Int) - ((2 ^ j : Nat) : Int) = p - (((2 ^ j + 2 ^ j : Nat) : Int)) := by omega
    have eLC : p - ((2 ^ j : Nat) : Int) + ((2 ^ j : Nat) : Int) = p := by omega
    have eRC : p + ((2 ^ j : Nat) : Int) - ((2 ^ j : Nat) : Int) = p := by omega
    have eRR : p + ((2 ^ j : Nat) : Int) + ((2 ^ j : Nat) : Int) = p + (((2 ^ j + 2 ^ j : Nat) : Int)) := by omega
    rw [eLL, eLC, eRC, eRR]
    cases g t (p - ((2 ^ j + 2 ^ j : Nat) : Int)) <;>
      cases g t (p - ((2 ^ j : Nat) : Int)) <;>
      cases g t p <;>
      cases g t (p + ((2 ^ j : Nat) : Int)) <;>
      cases g t (p + ((2 ^ j + 2 ^ j : Nat) : Int)) <;> rfl

/-- **Headline 2 (Exact 3-Point Support of `r150 (2^j)`):**
For every `j : Nat` and `p : Int`, `r150 (2^j) p = decide (p = -2^j ∨ p = 0 ∨ p = 2^j)`. -/
theorem r150_pow2_exact (j : Nat) (p : Int) :
    r150 (2 ^ j) p = decide (p = -((2 ^ j : Nat) : Int) ∨ p = 0 ∨ p = ((2 ^ j : Nat) : Int)) := by
  have hf := r150_frobenius_step r150 (fun _ _ => rfl) j 0 p
  rw [Nat.zero_add] at hf
  rw [hf]
  unfold r150
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  generalize 2 ^ j = N at hpos ⊢
  by_cases h1 : p = -(N : Int)
  · subst h1
    have a1 : (-(N : Int) - (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have a2 : (-(N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have a3 : (-(N : Int) + (N : Int) == 0) = true := beq_iff_eq.mpr (by omega)
    rw [a1, a2, a3, decide_eq_true (Or.inl rfl)]; rfl
  · by_cases h2 : p = 0
    · subst h2
      have a1 : ((0 : Int) - (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have a2 : ((0 : Int) == 0) = true := rfl
      have a3 : ((0 : Int) + (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [a1, a2, a3, decide_eq_true (Or.inr (Or.inl rfl))]; rfl
    · by_cases h3 : p = (N : Int)
      · subst h3
        have a1 : ((N : Int) - (N : Int) == 0) = true := beq_iff_eq.mpr (by omega)
        have a2 : ((N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have a3 : ((N : Int) + (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [a1, a2, a3, decide_eq_true (Or.inr (Or.inr rfl))]; rfl
      · have a1 : (p - (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have a2 : (p == 0) = false := beq_eq_false_iff_ne.mpr h2
        have a3 : (p + (N : Int) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        rw [a1, a2, a3, decide_eq_false (by omega)]; rfl

private theorem mod3_xor_step (n a : Nat) (hn3 : n % 3 ≠ 0) (ha : a < n) :
    xor (decide (a % 3 ≠ 0)) (decide ((n - a) % 3 ≠ 0)) = decide ((n + n - a) % 3 ≠ 0) := by
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hn : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases ha3 with h1 | h1 | h1 <;> rcases hn with h2 | h2
  · simp [h1, show (n - a) % 3 = 1 by omega, show (n + n - a) % 3 = 2 by omega]
  · simp [h1, show (n - a) % 3 = 2 by omega, show (n + n - a) % 3 = 1 by omega]
  · simp [h1, show (n - a) % 3 = 0 by omega, show (n + n - a) % 3 = 1 by omega]
  · simp [h1, show (n - a) % 3 = 1 by omega, show (n + n - a) % 3 = 0 by omega]
  · simp [h1, show (n - a) % 3 = 2 by omega, show (n + n - a) % 3 = 0 by omega]
  · simp [h1, show (n - a) % 3 = 0 by omega, show (n + n - a) % 3 = 2 by omega]

private theorem r150_sub1_arith (n : Nat) (hpos : 1 ≤ n) (hn3 : n % 3 ≠ 0) (p : Int) :
    xor (xor (decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0))
             (decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0)))
        (decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0)) =
      decide (-((n + n : Nat) : Int) < p ∧ p < ((n + n : Nat) : Int) ∧ (n + n - p.natAbs) % 3 ≠ 0) := by
  by_cases hge : ((n + n : Nat) : Int) ≤ p
  · have d1 : decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
    have d2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
    have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
    have d4 : decide (-((n + n : Nat) : Int) < p ∧ p < ((n + n : Nat) : Int) ∧ (n + n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
    rw [d1, d2, d3, d4]; rfl
  · by_cases hle : p ≤ -((n + n : Nat) : Int)
    · have d1 : decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
      have d2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
      have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
      have d4 : decide (-((n + n : Nat) : Int) < p ∧ p < ((n + n : Nat) : Int) ∧ (n + n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
      rw [d1, d2, d3, d4]; rfl
    · by_cases hhi : (n : Int) ≤ p
      · have d2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
        have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
        rw [d2, d3, Bool.xor_false, Bool.xor_false]
        have habs : n - (p - n).natAbs = n + n - p.natAbs := by omega
        by_cases hm : (n + n - p.natAbs) % 3 ≠ 0
        · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      · by_cases hlo : p ≤ -(n : Int)
        · have d1 : decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
          have d2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
          rw [d1, d2, Bool.false_xor, Bool.false_xor]
          have habs : n - (p + n).natAbs = n + n - p.natAbs := by omega
          by_cases hm : (n + n - p.natAbs) % 3 ≠ 0
          · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
          · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        · by_cases hp0 : p = 0
          · subst hp0
            have d1 : decide (-(n : Int) < (0 : Int) - n ∧ (0 : Int) - n < n ∧ (n - ((0 : Int) - n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
            have d3 : decide (-(n : Int) < (0 : Int) + n ∧ (0 : Int) + n < n ∧ (n - ((0 : Int) + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
            rw [d1, d3, Bool.false_xor, Bool.xor_false]
            have h2 : decide (-(n : Int) < 0 ∧ (0 : Int) < n ∧ (n - (0 : Int).natAbs) % 3 ≠ 0) = true := decide_eq_true (by omega)
            have h4 : decide (-((n + n : Nat) : Int) < 0 ∧ (0 : Int) < ((n + n : Nat) : Int) ∧ (n + n - (0 : Int).natAbs) % 3 ≠ 0) = true := decide_eq_true (by omega)
            rw [h2, h4]
          · by_cases hppos : 0 < p
            · have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
              rw [d3, Bool.xor_false]
              have habs1 : n - (p - n).natAbs = p.natAbs := by omega
              have h1 : decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0) = decide (p.natAbs % 3 ≠ 0) := by
                by_cases h : p.natAbs % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              have h2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = decide ((n - p.natAbs) % 3 ≠ 0) := by
                by_cases h : (n - p.natAbs) % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              have h4 : decide (-((n + n : Nat) : Int) < p ∧ p < ((n + n : Nat) : Int) ∧ (n + n - p.natAbs) % 3 ≠ 0) = decide ((n + n - p.natAbs) % 3 ≠ 0) := by
                by_cases h : (n + n - p.natAbs) % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              rw [h1, h2, h4]
              exact mod3_xor_step n p.natAbs hn3 (by omega)
            · have d1 : decide (-(n : Int) < p - n ∧ p - n < n ∧ (n - (p - n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
              rw [d1, Bool.false_xor]
              have habs2 : n - (p + n).natAbs = p.natAbs := by omega
              have h2 : decide (-(n : Int) < p ∧ p < n ∧ (n - p.natAbs) % 3 ≠ 0) = decide ((n - p.natAbs) % 3 ≠ 0) := by
                by_cases h : (n - p.natAbs) % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              have h3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = decide (p.natAbs % 3 ≠ 0) := by
                by_cases h : p.natAbs % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              have h4 : decide (-((n + n : Nat) : Int) < p ∧ p < ((n + n : Nat) : Int) ∧ (n + n - p.natAbs) % 3 ≠ 0) = decide ((n + n - p.natAbs) % 3 ≠ 0) := by
                by_cases h : (n + n - p.natAbs) % 3 ≠ 0
                · rw [decide_eq_true (by omega), decide_eq_true h]
                · rw [decide_eq_false (by omega), decide_eq_false h]
              rw [h2, h3, h4, Bool.xor_comm]
              exact mod3_xor_step n p.natAbs hn3 (by omega)

/-- **Headline 3 (Exact Mod-3 Support of `r150 (2^j - 1)`):**
For every `j : Nat` and `p : Int`,
`r150 (2^j - 1) p = decide (-(2^j) < p ∧ p < 2^j ∧ (2^j - p.natAbs) % 3 ≠ 0)`. -/
theorem r150_pow2_sub_one_exact : ∀ (j : Nat) (p : Int),
    r150 (2 ^ j - 1) p = decide (-((2 ^ j : Nat) : Int) < p ∧ p < ((2 ^ j : Nat) : Int) ∧ (2 ^ j - p.natAbs) % 3 ≠ 0)
  | 0, p => by
    show (p == 0) = decide (-1 < p ∧ p < 1 ∧ (1 - p.natAbs) % 3 ≠ 0)
    by_cases hp : p = 0
    · subst hp; rfl
    · rw [beq_eq_false_iff_ne.mpr hp]; symm; exact decide_eq_false (by omega)
  | j + 1, p => by
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ j := Nat.two_pow_pos j
    have hadd : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by omega
    rw [hadd, r150_frobenius_step r150 (fun _ _ => rfl) j (2 ^ j - 1) p,
      r150_pow2_sub_one_exact j (p - (2 ^ j : Nat)),
      r150_pow2_sub_one_exact j p,
      r150_pow2_sub_one_exact j (p + (2 ^ j : Nat)), hpow]
    exact r150_sub1_arith (2 ^ j) hpos (two_pow_mod3_ne_zero j) p

/-! ## Section 2: Universal Inhomogeneous Rule-150 Duhamel + Frobenius Identity -/

def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

theorem xorRange_congr (N : Nat) (f g : Nat → Bool) (h : ∀ i < N, f i = g i) :
    xorRange N f = xorRange N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold xorRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem xorRange_zero (N : Nat) (f : Nat → Bool) (h : ∀ i < N, f i = false) :
    xorRange N f = false := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold xorRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]; rfl

theorem xorRange_true_exists (N : Nat) (f : Nat → Bool) (h : xorRange N f = true) :
    ∃ i < N, f i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i < N, f i = false := fun i hi => by
    cases hf : f i
    · rfl
    · exfalso; exact hno ⟨i, hi, hf⟩
  rw [xorRange_zero N f hall] at h; cases h

theorem xorRange_xor (N : Nat) (f g : Nat → Bool) :
    xor (xorRange N f) (xorRange N g) = xorRange N (fun i => xor (f i) (g i)) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    show xor (xor (xorRange k f) (f k)) (xor (xorRange k g) (g k)) =
      xor (xorRange k (fun i => xor (f i) (g i))) (xor (f k) (g k))
    rw [← ih]
    cases xorRange k f <;> cases f k <;> cases xorRange k g <;> cases g k <;> rfl

theorem xorRange_r150Step (N : Nat) (F : Nat → Int → Bool) (x : Int) :
    r150Step (fun y => xorRange N (fun i => F i y)) x =
      xorRange N (fun i => r150Step (F i) x) := by
  induction N with
  | zero => rfl
  | succ k ih => unfold xorRange; rw [r150Step_xor, ih]

private theorem xorRange_cons_false (N : Nat) (f : Nat → Bool) (h0 : f 0 = false) :
    xorRange (N + 1) f = xorRange N (fun i => f (i + 1)) := by
  induction N with
  | zero =>
    show xor false (f 0) = false
    rw [h0]; rfl
  | succ k ih =>
    show xor (xorRange (k + 1) f) (f (k + 1)) = xor (xorRange k (fun i => f (i + 1))) (f (k + 1))
    rw [ih]

private theorem xorRange_snoc_false (N : Nat) (f : Nat → Bool) (hN : f N = false) :
    xorRange (N + 1) f = xorRange N f := by
  show xor (xorRange N f) (f N) = xorRange N f
  rw [hN, Bool.xor_false]

def r150Conv (src : Nat → Int → Bool) (t0 L : Nat) (p : Int) : Bool :=
  xorRange L fun s =>
    xorRange (2 * (L - 1 - s) + 1) fun idx =>
      let d : Int := (idx : Int) - ((L - 1 - s : Nat) : Int)
      src (t0 + s) (p + d) && r150 (L - 1 - s) d

def r150Hom (u : Int → Bool) : Nat → Int → Bool
  | 0, x => u x
  | n + 1, x => r150Step (r150Hom u n) x

def r150Inhom (u : Int → Bool) (src : Nat → Int → Bool) : Nat → Int → Bool
  | 0, x => u x
  | n + 1, x => xor (r150Step (r150Inhom u src n) x) (src n x)

theorem r150Inhom_split (u : Int → Bool) (src : Nat → Int → Bool) :
    ∀ n x, r150Inhom u src n x = xor (r150Hom u n x) (r150Inhom (fun _ => false) src n x)
  | 0, x => by simp [r150Inhom, r150Hom]
  | n + 1, x => by
    unfold r150Inhom r150Hom
    rw [show r150Inhom u src n = fun y => xor (r150Hom u n y) (r150Inhom (fun _ => false) src n y) from
      funext (r150Inhom_split u src n), r150Step_xor]
    cases r150Step (r150Hom u n) x <;> cases r150Step (r150Inhom (fun _ => false) src n) x <;>
      cases src n x <;> rfl

private theorem r150Step_conv_row (a : Int → Bool) (K : Nat) (p : Int) :
    r150Step (fun y => xorRange (2 * K + 1) fun idx =>
        a (y + ((idx : Int) - (K : Int))) && r150 K ((idx : Int) - (K : Int))) p =
      xorRange (2 * (K + 1) + 1) fun idx =>
        a (p + ((idx : Int) - ((K + 1 : Nat) : Int))) && r150 (K + 1) ((idx : Int) - ((K + 1 : Nat) : Int)) := by
  unfold r150Step; dsimp only
  let N := 2 * (K + 1) + 1
  have hN : N = (2 * K + 1) + 2 := by omega
  let fL (idx : Nat) : Bool :=
    a (p + ((idx : Int) - ((K + 1 : Nat) : Int))) && r150 K (((idx : Int) - ((K + 1 : Nat) : Int)) + 1)
  let fC (idx : Nat) : Bool :=
    a (p + ((idx : Int) - ((K + 1 : Nat) : Int))) && r150 K ((idx : Int) - ((K + 1 : Nat) : Int))
  let fR (idx : Nat) : Bool :=
    a (p + ((idx : Int) - ((K + 1 : Nat) : Int))) && r150 K (((idx : Int) - ((K + 1 : Nat) : Int)) - 1)
  have hL : (xorRange (2 * K + 1) fun idx => a (p - 1 + ((idx : Int) - (K : Int))) && r150 K ((idx : Int) - (K : Int))) =
      xorRange N fL := by
    rw [hN, xorRange_snoc_false ((2 * K + 1) + 1) fL (by
      dsimp only [fL]; rw [r150_support K _ (Or.inl (by omega))]; simp),
      xorRange_snoc_false (2 * K + 1) fL (by
      dsimp only [fL]; rw [r150_support K _ (Or.inl (by omega))]; simp)]
    apply xorRange_congr; intro i _
    dsimp only [fL]
    rw [show p - 1 + ((i : Int) - (K : Int)) = p + ((i : Int) - ((K + 1 : Nat) : Int)) by omega,
      show ((i : Int) - ((K + 1 : Nat) : Int)) + 1 = (i : Int) - (K : Int) by omega]
  have hC : (xorRange (2 * K + 1) fun idx => a (p + ((idx : Int) - (K : Int))) && r150 K ((idx : Int) - (K : Int))) =
      xorRange N fC := by
    rw [hN, xorRange_snoc_false ((2 * K + 1) + 1) fC (by
      dsimp only [fC]; rw [r150_support K _ (Or.inl (by omega))]; simp),
      xorRange_cons_false (2 * K + 1) fC (by
      dsimp only [fC]; rw [r150_support K _ (Or.inr (by omega))]; simp)]
    apply xorRange_congr; intro i _
    dsimp only [fC]
    rw [show ((i + 1 : Nat) : Int) - ((K + 1 : Nat) : Int) = (i : Int) - (K : Int) by omega]
  have hR : (xorRange (2 * K + 1) fun idx => a (p + 1 + ((idx : Int) - (K : Int))) && r150 K ((idx : Int) - (K : Int))) =
      xorRange N fR := by
    rw [hN, xorRange_cons_false ((2 * K + 1) + 1) fR (by
      dsimp only [fR]; rw [r150_support K _ (Or.inr (by omega))]; simp),
      xorRange_cons_false (2 * K + 1) (fun i => fR (i + 1)) (by
      dsimp only [fR]; rw [r150_support K _ (Or.inr (by omega))]; simp)]
    apply xorRange_congr; intro i _
    dsimp only [fR]
    rw [show ((i + 1 + 1 : Nat) : Int) - ((K + 1 : Nat) : Int) - 1 = (i : Int) - (K : Int) by omega,
      show p + 1 + ((i : Int) - (K : Int)) = p + (((i + 1 + 1 : Nat) : Int) - ((K + 1 : Nat) : Int)) by omega]
  rw [hL, hC, hR, xorRange_xor, xorRange_xor]
  apply xorRange_congr; intro i _
  dsimp only [fL, fC, fR]
  show xor (xor (a (p + ((i : Int) - ((K + 1 : Nat) : Int))) && r150 K (((i : Int) - ((K + 1 : Nat) : Int)) + 1))
                (a (p + ((i : Int) - ((K + 1 : Nat) : Int))) && r150 K ((i : Int) - ((K + 1 : Nat) : Int))))
           (a (p + ((i : Int) - ((K + 1 : Nat) : Int))) && r150 K (((i : Int) - ((K + 1 : Nat) : Int)) - 1)) =
       (a (p + ((i : Int) - ((K + 1 : Nat) : Int))) &&
         xor (xor (r150 K (((i : Int) - ((K + 1 : Nat) : Int)) - 1))
                  (r150 K ((i : Int) - ((K + 1 : Nat) : Int))))
             (r150 K (((i : Int) - ((K + 1 : Nat) : Int)) + 1)))
  cases a (p + ((i : Int) - ((K + 1 : Nat) : Int))) <;>
    cases r150 K (((i : Int) - ((K + 1 : Nat) : Int)) - 1) <;>
    cases r150 K ((i : Int) - ((K + 1 : Nat) : Int)) <;>
    cases r150 K (((i : Int) - ((K + 1 : Nat) : Int)) + 1) <;> rfl

theorem r150Inhom_zero_eq_conv (src : Nat → Int → Bool) (t0 : Nat) :
    ∀ L p, r150Inhom (fun _ => false) (fun s x => src (t0 + s) x) L p = r150Conv src t0 L p := by
  intro L
  induction L with
  | zero => intro p; rfl
  | succ L ih =>
    intro p
    unfold r150Inhom
    rw [show r150Inhom (fun _ => false) (fun s x => src (t0 + s) x) L = r150Conv src t0 L from funext ih]
    unfold r150Conv
    rw [xorRange_r150Step]
    have hsum : xorRange L (fun s => r150Step (fun y => xorRange (2 * (L - 1 - s) + 1) fun idx =>
        src (t0 + s) (y + ((idx : Int) - ((L - 1 - s : Nat) : Int))) &&
        r150 (L - 1 - s) ((idx : Int) - ((L - 1 - s : Nat) : Int))) p) =
      xorRange L (fun s => xorRange (2 * (L + 1 - 1 - s) + 1) fun idx =>
        src (t0 + s) (p + ((idx : Int) - ((L + 1 - 1 - s : Nat) : Int))) &&
        r150 (L + 1 - 1 - s) ((idx : Int) - ((L + 1 - 1 - s : Nat) : Int))) := by
      apply xorRange_congr; intro s hs
      have hsub : L + 1 - 1 - s = (L - 1 - s) + 1 := by omega
      rw [hsub]
      exact r150Step_conv_row (src (t0 + s)) (L - 1 - s) p
    rw [hsum]
    show xor (xorRange L _) (src (t0 + L) p) =
      xor (xorRange L (fun s => xorRange (2 * (L + 1 - 1 - s) + 1) fun idx =>
            src (t0 + s) (p + ((idx : Int) - ((L + 1 - 1 - s : Nat) : Int))) &&
            r150 (L + 1 - 1 - s) ((idx : Int) - ((L + 1 - 1 - s : Nat) : Int))))
          (xorRange (2 * (L + 1 - 1 - L) + 1) fun idx =>
            src (t0 + L) (p + ((idx : Int) - ((L + 1 - 1 - L : Nat) : Int))) &&
            r150 (L + 1 - 1 - L) ((idx : Int) - ((L + 1 - 1 - L : Nat) : Int)))
    have hlast : (xorRange (2 * (L + 1 - 1 - L) + 1) fun idx =>
        src (t0 + L) (p + ((idx : Int) - ((L + 1 - 1 - L : Nat) : Int))) &&
        r150 (L + 1 - 1 - L) ((idx : Int) - ((L + 1 - 1 - L : Nat) : Int))) = src (t0 + L) p := by
      simp [Nat.sub_self, xorRange, r150]
    rw [hlast]

/-! ## Section 3: Exact Dyadic Self-Similarity and Closed Form of the Genuine-Singleton Base Field -/

def leftEdgeSrc (t : Nat) (k : Int) : Bool := decide (1 ≤ t) && (k == -(t : Int))
def rightEdgeSrc (t : Nat) (k : Int) : Bool := decide (1 ≤ t ∧ t % 2 = 1) && (k == (t : Int) - 1)
def leftEdgeField : Nat → Int → Bool := r150Inhom (fun _ => false) leftEdgeSrc
def rightEdgeField : Nat → Int → Bool := r150Inhom (fun _ => false) rightEdgeSrc

def baseField (n : Nat) (p : Int) : Bool :=
  xor (r150 n p) (xor (leftEdgeField n p) (rightEdgeField n p))

theorem r150Inhom_add (u : Int → Bool) (src : Nat → Int → Bool) (n m : Nat) (p : Int) :
    r150Inhom u src (n + m) p =
      r150Inhom (r150Inhom u src n) (fun s x => src (n + s) x) m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]
    show xor (r150Step (r150Inhom u src (n + m)) p) (src (n + m) p) =
      xor (r150Step (r150Inhom (r150Inhom u src n) (fun s x => src (n + s) x) m) p) (src (n + m) p)
    rw [show r150Inhom u src (n + m) = r150Inhom (r150Inhom u src n) (fun s x => src (n + s) x) m from funext ih]

theorem r150Inhom_zero_xor (s1 s2 : Nat → Int → Bool) :
    ∀ n p, r150Inhom (fun _ => false) (fun t x => xor (s1 t x) (s2 t x)) n p =
      xor (r150Inhom (fun _ => false) s1 n p) (r150Inhom (fun _ => false) s2 n p)
  | 0, _ => rfl
  | n + 1, p => by
    unfold r150Inhom
    rw [show r150Inhom (fun _ => false) (fun t x => xor (s1 t x) (s2 t x)) n =
      fun y => xor (r150Inhom (fun _ => false) s1 n y) (r150Inhom (fun _ => false) s2 n y) from
        funext (r150Inhom_zero_xor s1 s2 n), r150Step_xor]
    cases r150Step (r150Inhom (fun _ => false) s1 n) p <;>
      cases r150Step (r150Inhom (fun _ => false) s2 n) p <;>
      cases s1 n p <;> cases s2 n p <;> rfl

theorem r150Inhom_zero_shift (src : Nat → Int → Bool) (d : Int) :
    ∀ n p, r150Inhom (fun _ => false) (fun t x => src t (x + d)) n p =
      r150Inhom (fun _ => false) src n (p + d)
  | 0, _ => rfl
  | n + 1, p => by
    unfold r150Inhom
    rw [show r150Inhom (fun _ => false) (fun t x => src t (x + d)) n =
      fun y => r150Inhom (fun _ => false) src n (y + d) from funext (r150Inhom_zero_shift src d n),
      r150Step_shift]

theorem r150Inhom_impulse (d : Int) :
    ∀ m p, r150Inhom (fun _ => false) (fun t x => decide (t = 0) && (x == d)) (m + 1) p =
      r150 m (p - d)
  | 0, p => by
    show xor (r150Step (fun _ => false) p) (decide (0 = 0) && (p == d)) = (p - d == 0)
    by_cases h : p = d
    · subst h; simp [r150Step]
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (by omega)]; rfl
  | m + 1, p => by
    show xor (r150Step (r150Inhom (fun _ => false) (fun t x => decide (t = 0) && (x == d)) (m + 1)) p)
      (decide (m + 1 = 0) && (p == d)) = r150Step (r150 m) (p - d)
    rw [show r150Inhom (fun _ => false) (fun t x => decide (t = 0) && (x == d)) (m + 1) =
        fun y => r150 m (y - d) from funext (r150Inhom_impulse d m)]
    have hsrc : (decide (m + 1 = 0) && (p == d)) = false := by simp
    rw [hsrc, Bool.xor_false]
    unfold r150Step; dsimp only
    rw [show p - 1 - d = p - d - 1 by omega, show p + 1 - d = p - d + 1 by omega]

theorem r150Inhom_zero_congr (s1 s2 : Nat → Int → Bool) (n : Nat)
    (h : ∀ t < n, ∀ x, s1 t x = s2 t x) :
    ∀ p, r150Inhom (fun _ => false) s1 n p = r150Inhom (fun _ => false) s2 n p := by
  induction n with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    unfold r150Inhom
    rw [show r150Inhom (fun _ => false) s1 k = r150Inhom (fun _ => false) s2 k from
      funext (ih (fun t ht => h t (Nat.lt_succ_of_lt ht))), h k (Nat.lt_succ_self k) p]

theorem rightEdgeField_doubling (j : Nat) (hj : 1 ≤ j) (p : Int) :
    rightEdgeField (2 ^ (j + 1)) p = xor (rightEdgeField (2 ^ j) p) (rightEdgeField (2 ^ j) (p + (2 ^ j : Nat))) := by
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  have heven : 2 ^ j % 2 = 0 := by cases j with | zero => omega | succ k => rw [Nat.pow_succ]; omega
  unfold rightEdgeField
  rw [hpow, r150Inhom_add, r150Inhom_split]
  have hf := r150_frobenius_step (r150Hom (r150Inhom (fun _ => false) rightEdgeSrc (2 ^ j))) (fun _ _ => rfl) j 0 p
  rw [Nat.zero_add] at hf; rw [hf]
  unfold r150Hom
  have hsrc : ∀ t < 2 ^ j, ∀ x, rightEdgeSrc (2 ^ j + t) x = rightEdgeSrc t (x + -((2 ^ j : Nat) : Int)) := by
    intro t _ x
    unfold rightEdgeSrc
    by_cases ht : t = 0
    · subst ht; simp [heven]
    · have hcond : decide (1 ≤ 2 ^ j + t ∧ (2 ^ j + t) % 2 = 1) = decide (1 ≤ t ∧ t % 2 = 1) := by
        by_cases h : t % 2 = 1
        · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      have hx : (x == ((2 ^ j + t : Nat) : Int) - 1) = (x + -((2 ^ j : Nat) : Int) == (t : Int) - 1) := by
        by_cases he : x = ((2 ^ j + t : Nat) : Int) - 1
        · rw [beq_iff_eq.mpr he, beq_iff_eq.mpr (by omega)]
        · rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (by omega)]
      rw [hcond, hx]
  rw [r150Inhom_zero_congr _ _ (2 ^ j) hsrc, r150Inhom_zero_shift rightEdgeSrc (-((2 ^ j : Nat) : Int)) (2 ^ j) p]
  rw [show p + -((2 ^ j : Nat) : Int) = p - ((2 ^ j : Nat) : Int) by omega]
  cases r150Inhom (fun _ => false) rightEdgeSrc (2 ^ j) (p - (2 ^ j : Nat)) <;>
    cases r150Inhom (fun _ => false) rightEdgeSrc (2 ^ j) p <;>
    cases r150Inhom (fun _ => false) rightEdgeSrc (2 ^ j) (p + (2 ^ j : Nat)) <;> rfl

/-- **Headline 4 (Exact Closed Form of `rightEdgeField (2^j)`):**
For every `j ≥ 1` and `p : Int`, `rightEdgeField (2^j) p = decide (-(2^j) < p ∧ p ≤ 0 ∧ p % 2 = 0)`. -/
theorem rightEdgeField_pow2_exact : ∀ (j : Nat), 1 ≤ j → ∀ (p : Int),
    rightEdgeField (2 ^ j) p = decide (-((2 ^ j : Nat) : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0)
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, p => by
    show xor (r150Step (fun y => xor (r150Step (fun _ => false) y) (rightEdgeSrc 0 y)) p) (rightEdgeSrc 1 p) =
      decide (-2 < p ∧ p ≤ 0 ∧ p % 2 = 0)
    have h0 : ∀ y, rightEdgeSrc 0 y = false := fun y => by simp [rightEdgeSrc]
    have hstep : r150Step (fun y => xor (r150Step (fun _ => false) y) (rightEdgeSrc 0 y)) p = false := by
      simp [r150Step, h0]
    rw [hstep, Bool.false_xor]
    unfold rightEdgeSrc
    by_cases hp : p = 0
    · subst hp; rfl
    · rw [beq_eq_false_iff_ne.mpr (by omega), Bool.and_false]
      symm; exact decide_eq_false (by omega)
  | j + 2, _, p => by
    rw [rightEdgeField_doubling (j + 1) (by omega) p,
      rightEdgeField_pow2_exact (j + 1) (by omega) p,
      rightEdgeField_pow2_exact (j + 1) (by omega) (p + (2 ^ (j + 1) : Nat))]
    have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have heven : 2 ^ (j + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rw [hpow]
    generalize 2 ^ (j + 1) = n at heven ⊢
    have hpar : (p + (n : Int)) % 2 = p % 2 := by omega
    rw [hpar]
    by_cases h1 : -(n : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0
    · have d1 : decide (-(n : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = true := decide_eq_true h1
      have d2 : decide (-(n : Int) < p + n ∧ p + n ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false (by omega)
      have d3 : decide (-((n + n : Nat) : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = true := decide_eq_true (by omega)
      rw [d1, d2, d3]; rfl
    · by_cases h2 : -(n : Int) < p + n ∧ p + n ≤ 0 ∧ p % 2 = 0
      · have d1 : decide (-(n : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false h1
        have d2 : decide (-(n : Int) < p + n ∧ p + n ≤ 0 ∧ p % 2 = 0) = true := decide_eq_true h2
        have d3 : decide (-((n + n : Nat) : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = true := decide_eq_true (by omega)
        rw [d1, d2, d3]; rfl
      · have d1 : decide (-(n : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false h1
        have d2 : decide (-(n : Int) < p + n ∧ p + n ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false h2
        have d3 : decide (-((n + n : Nat) : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false (by omega)
        rw [d1, d2, d3]; rfl

theorem leftEdgeField_doubling (j : Nat) (_hj : 1 ≤ j) (p : Int) :
    leftEdgeField (2 ^ (j + 1)) p =
      xor (xor (leftEdgeField (2 ^ j) (p - (2 ^ j : Nat))) (leftEdgeField (2 ^ j) p))
          (r150 (2 ^ j - 1) (p + (2 ^ j : Nat))) := by
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ j := Nat.two_pow_pos j
  unfold leftEdgeField
  rw [hpow, r150Inhom_add, r150Inhom_split]
  have hf := r150_frobenius_step (r150Hom (r150Inhom (fun _ => false) leftEdgeSrc (2 ^ j))) (fun _ _ => rfl) j 0 p
  rw [Nat.zero_add] at hf; rw [hf]
  unfold r150Hom
  have hsrc : ∀ t < 2 ^ j, ∀ x,
      leftEdgeSrc (2 ^ j + t) x =
        xor (leftEdgeSrc t (x + (2 ^ j : Nat))) (decide (t = 0) && (x == -((2 ^ j : Nat) : Int))) := by
    intro t _ x
    unfold leftEdgeSrc
    by_cases ht : t = 0
    · subst ht
      have h1 : decide (1 ≤ 2 ^ j + 0) = true := decide_eq_true (by omega)
      have h2 : decide (1 ≤ 0) = false := rfl
      have h3 : decide (0 = 0) = true := rfl
      have h4 : (x == -((2 ^ j + 0 : Nat) : Int)) = (x == -((2 ^ j : Nat) : Int)) := by simp
      rw [h1, h2, h3, h4]; simp
    · have h1 : decide (1 ≤ 2 ^ j + t) = true := decide_eq_true (by omega)
      have h2 : decide (1 ≤ t) = true := decide_eq_true (by omega)
      have h3 : decide (t = 0) = false := decide_eq_false ht
      have hx : (x == -((2 ^ j + t : Nat) : Int)) = (x + ((2 ^ j : Nat) : Int) == -(t : Int)) := by
        by_cases he : x = -((2 ^ j + t : Nat) : Int)
        · rw [beq_iff_eq.mpr he, beq_iff_eq.mpr (by omega)]
        · rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr (by omega)]
      rw [h1, h2, h3, hx]; simp
  rw [r150Inhom_zero_congr _ _ (2 ^ j) hsrc, r150Inhom_zero_xor, r150Inhom_zero_shift]
  have himp : r150Inhom (fun _ => false) (fun t x => decide (t = 0) && (x == -((2 ^ j : Nat) : Int))) (2 ^ j) p =
      r150 (2 ^ j - 1) (p + (2 ^ j : Nat)) := by
    have h1 := r150Inhom_impulse (-((2 ^ j : Nat) : Int)) (2 ^ j - 1) p
    rw [show 2 ^ j - 1 + 1 = 2 ^ j by omega,
      show p - -((2 ^ j : Nat) : Int) = p + ((2 ^ j : Nat) : Int) by omega] at h1
    exact h1
  rw [himp]
  cases r150Inhom (fun _ => false) leftEdgeSrc (2 ^ j) (p - (2 ^ j : Nat)) <;>
    cases r150Inhom (fun _ => false) leftEdgeSrc (2 ^ j) p <;>
    cases r150Inhom (fun _ => false) leftEdgeSrc (2 ^ j) (p + (2 ^ j : Nat)) <;>
    cases r150 (2 ^ j - 1) (p + (2 ^ j : Nat)) <;> rfl

def leftEdgeFormula (n : Nat) (p : Int) : Bool :=
  if 0 < p ∧ p < (n : Int) then decide ((n - p.natAbs) % 3 = 0)
  else if -(n : Int) < p ∧ p < 0 then decide ((n - p.natAbs) % 3 ≠ 0)
  else false

private theorem mod3_xor_eq_zero (n a : Nat) (hn3 : n % 3 ≠ 0) (ha : a < n) :
    xor (decide (a % 3 ≠ 0)) (decide ((n - a) % 3 = 0)) = decide ((n + n - a) % 3 = 0) := by
  have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hn : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases ha3 with h1 | h1 | h1 <;> rcases hn with h2 | h2
  · simp [h1, show (n - a) % 3 = 1 by omega, show (n + n - a) % 3 = 2 by omega]
  · simp [h1, show (n - a) % 3 = 2 by omega, show (n + n - a) % 3 = 1 by omega]
  · simp [h1, show (n - a) % 3 = 0 by omega, show (n + n - a) % 3 = 1 by omega]
  · simp [h1, show (n - a) % 3 = 1 by omega, show (n + n - a) % 3 = 0 by omega]
  · simp [h1, show (n - a) % 3 = 2 by omega, show (n + n - a) % 3 = 0 by omega]
  · simp [h1, show (n - a) % 3 = 0 by omega, show (n + n - a) % 3 = 2 by omega]

private theorem leftEdge_arith (n : Nat) (hpos : 2 ≤ n) (hn3 : n % 3 ≠ 0) (p : Int) :
    xor (xor (leftEdgeFormula n (p - n)) (leftEdgeFormula n p))
        (decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0)) =
      leftEdgeFormula (n + n) p := by
  unfold leftEdgeFormula
  by_cases hge2n : ((n + n : Nat) : Int) ≤ p
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      decide_eq_false (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · by_cases hle2n : p ≤ -((n + n : Nat) : Int)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        decide_eq_false (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · by_cases hhi : (n : Int) < p
      · have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          d3, ite_eq_left (by omega), Bool.xor_false, Bool.xor_false]
        have habs : n - (p - n).natAbs = n + n - p.natAbs := by omega
        rw [habs]
      · by_cases hlo : p < -(n : Int)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), Bool.false_xor, Bool.false_xor]
          have habs : n - (p + n).natAbs = n + n - p.natAbs := by omega
          by_cases hm : (n + n - p.natAbs) % 3 ≠ 0
          · rw [decide_eq_true (by omega), decide_eq_true hm]
          · rw [decide_eq_false (by omega), decide_eq_false hm]
        · by_cases heqn : p = (n : Int)
          · subst heqn
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              decide_eq_false (by omega), ite_eq_left (by omega)]
            have hne0 : ¬((n + n - (n : Int).natAbs) % 3 = 0) := by omega
            rw [decide_eq_false hne0]; rfl
          · by_cases heqnn : p = -(n : Int)
            · subst heqnn
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left (by omega), Bool.false_xor, Bool.false_xor]
              have h1 : decide (-(n : Int) < -(n : Int) + n ∧ -(n : Int) + n < n ∧ (n - (-(n : Int) + n).natAbs) % 3 ≠ 0) = true :=
                decide_eq_true (by omega)
              have h2 : decide ((n + n - (-(n : Int)).natAbs) % 3 ≠ 0) = true := decide_eq_true (by omega)
              rw [h1, h2]
            · by_cases hp0 : p = 0
              · subst hp0
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  decide_eq_false (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
              · by_cases hpos_p : 0 < p
                · have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = false := decide_eq_false (by omega)
                  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
                    d3, ite_eq_left (by omega), Bool.xor_false]
                  have habs1 : n - (p - n).natAbs = p.natAbs := by omega
                  rw [habs1]
                  exact mod3_xor_eq_zero n p.natAbs hn3 (by omega)
                · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
                    ite_eq_right (by omega), ite_eq_left (by omega), Bool.false_xor]
                  have habs2 : n - (p + n).natAbs = p.natAbs := by omega
                  have d3 : decide (-(n : Int) < p + n ∧ p + n < n ∧ (n - (p + n).natAbs) % 3 ≠ 0) = decide (p.natAbs % 3 ≠ 0) := by
                    by_cases h : p.natAbs % 3 ≠ 0
                    · rw [decide_eq_true (by omega), decide_eq_true h]
                    · rw [decide_eq_false (by omega), decide_eq_false h]
                  rw [d3, Bool.xor_comm]
                  exact mod3_xor_step n p.natAbs hn3 (by omega)

/-- **Headline 5 (Exact Closed Form of `leftEdgeField (2^j)`):**
For every `j ≥ 1` and `p : Int`, `leftEdgeField (2^j) p = leftEdgeFormula (2^j) p`. -/
theorem leftEdgeField_pow2_exact : ∀ (j : Nat), 1 ≤ j → ∀ (p : Int),
    leftEdgeField (2 ^ j) p = leftEdgeFormula (2 ^ j) p
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, p => by
    show xor (r150Step (fun y => xor (r150Step (fun _ => false) y) (leftEdgeSrc 0 y)) p) (leftEdgeSrc 1 p) =
      leftEdgeFormula 2 p
    have h0 : ∀ y, leftEdgeSrc 0 y = false := fun y => by simp [leftEdgeSrc]
    have hstep : r150Step (fun y => xor (r150Step (fun _ => false) y) (leftEdgeSrc 0 y)) p = false := by
      simp [r150Step, h0]
    rw [hstep, Bool.false_xor]
    unfold leftEdgeSrc leftEdgeFormula
    by_cases hp : p = -1
    · subst hp; rfl
    · have hne : (p == -((1 : Nat) : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hne, Bool.and_false]
      by_cases h1 : 0 < p ∧ p < ((2 : Nat) : Int)
      · have : p = 1 := by omega
        subst this; rfl
      · by_cases h2 : -((2 : Nat) : Int) < p ∧ p < 0
        · omega
        · rw [ite_eq_right h1, ite_eq_right h2]
  | j + 2, _, p => by
    rw [leftEdgeField_doubling (j + 1) (by omega) p,
      leftEdgeField_pow2_exact (j + 1) (by omega) (p - (2 ^ (j + 1) : Nat)),
      leftEdgeField_pow2_exact (j + 1) (by omega) p,
      r150_pow2_sub_one_exact (j + 1) (p + (2 ^ (j + 1) : Nat))]
    have hpow : 2 ^ (j + 2) = 2 ^ (j + 1) + 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have hpos : 2 ≤ 2 ^ (j + 1) := by have := Nat.two_pow_pos j; rw [Nat.pow_succ]; omega
    rw [hpow]
    exact leftEdge_arith (2 ^ (j + 1)) hpos (two_pow_mod3_ne_zero (j + 1)) p

/-- **Headline 6 (Exact Period-3 Eastern Closed Form of `baseField (2^j)`):**
For every `j ≥ 1` and every `m : Nat` with `m ≤ 2^j`,
`baseField (2^j) m = decide ((2^j - m) % 3 = 0)`. -/
theorem baseField_pow2_east_exact (j : Nat) (hj : 1 ≤ j) (m : Nat) (hm : m ≤ 2 ^ j) :
    baseField (2 ^ j) (m : Int) = decide ((2 ^ j - m) % 3 = 0) := by
  unfold baseField
  rw [r150_pow2_exact j (m : Int), leftEdgeField_pow2_exact j hj (m : Int),
    rightEdgeField_pow2_exact j hj (m : Int)]
  have hpos : 2 ≤ 2 ^ j := by
    cases j with | zero => omega | succ k => rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hn3 : 2 ^ j % 3 ≠ 0 := two_pow_mod3_ne_zero j
  generalize 2 ^ j = N at hpos hn3 hm ⊢
  unfold leftEdgeFormula
  by_cases hm0 : m = 0
  · subst hm0
    have d1 : decide (((0 : Nat) : Int) = -(N : Int) ∨ ((0 : Nat) : Int) = 0 ∨ ((0 : Nat) : Int) = (N : Int)) = true :=
      decide_eq_true (Or.inr (Or.inl rfl))
    have d2 : decide (-(N : Int) < ((0 : Nat) : Int) ∧ ((0 : Nat) : Int) ≤ 0 ∧ ((0 : Nat) : Int) % 2 = 0) = true :=
      decide_eq_true (by omega)
    have d3 : decide ((N - 0) % 3 = 0) = false := decide_eq_false (by omega)
    rw [d1, ite_eq_right (by omega), ite_eq_right (by omega), d2, d3]; rfl
  · by_cases hmn : m = N
    · rw [hmn]
      have d1 : decide ((N : Int) = -(N : Int) ∨ (N : Int) = 0 ∨ (N : Int) = (N : Int)) = true :=
        decide_eq_true (Or.inr (Or.inr rfl))
      have d2 : decide (-(N : Int) < (N : Int) ∧ (N : Int) ≤ 0 ∧ (N : Int) % 2 = 0) = false :=
        decide_eq_false (by omega)
      have d3 : decide ((N - N) % 3 = 0) = true := decide_eq_true (by omega)
      rw [d1, ite_eq_right (by omega), ite_eq_right (by omega), d2, d3]; rfl
    · have d1 : decide ((m : Int) = -(N : Int) ∨ (m : Int) = 0 ∨ (m : Int) = (N : Int)) = false :=
        decide_eq_false (by omega)
      have d2 : decide (-(N : Int) < (m : Int) ∧ (m : Int) ≤ 0 ∧ (m : Int) % 2 = 0) = false :=
        decide_eq_false (by omega)
      rw [d1, ite_eq_left (by omega), d2]; simp

theorem baseField_step (n : Nat) (p : Int) :
    baseField (n + 1) p = xor (r150Step (baseField n) p) (xor (leftEdgeSrc n p) (rightEdgeSrc n p)) := by
  show xor (r150Step (r150 n) p) (xor (xor (r150Step (leftEdgeField n) p) (leftEdgeSrc n p))
      (xor (r150Step (rightEdgeField n) p) (rightEdgeSrc n p))) =
    xor (r150Step (fun y => xor (r150 n y) (xor (leftEdgeField n y) (rightEdgeField n y))) p)
      (xor (leftEdgeSrc n p) (rightEdgeSrc n p))
  rw [r150Step_xor, r150Step_xor]
  cases r150Step (r150 n) p <;> cases r150Step (leftEdgeField n) p <;> cases r150Step (rightEdgeField n) p <;>
    cases leftEdgeSrc n p <;> cases rightEdgeSrc n p <;> rfl

/-- **Headline 7 (Solid-Black Eastern Half of `baseField (2^j + 1)`):**
For every `j ≥ 1` and every `m : Nat` with `m ≤ 2^j + 1`, `baseField (2^j + 1) m = true`! -/
theorem baseField_pow2_succ_east_all_true (j : Nat) (hj : 1 ≤ j) (m : Nat) (hm : m ≤ 2 ^ j + 1) :
    baseField (2 ^ j + 1) (m : Int) = true := by
  rw [baseField_step]
  have hpos : 2 ≤ 2 ^ j := by
    cases j with | zero => omega | succ k => rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have heven : 2 ^ j % 2 = 0 := by
    cases j with | zero => omega | succ k => rw [Nat.pow_succ]; omega
  have hls : leftEdgeSrc (2 ^ j) (m : Int) = false := by
    unfold leftEdgeSrc; rw [beq_eq_false_iff_ne.mpr (by omega)]; simp
  have hrs : rightEdgeSrc (2 ^ j) (m : Int) = false := by
    unfold rightEdgeSrc; simp [heven]
  rw [hls, hrs]; simp only [Bool.xor_false]
  unfold r150Step
  have hbase_gt : ∀ p : Int, ((2 ^ j : Nat) : Int) < p → baseField (2 ^ j) p = false := by
    intro p hp
    unfold baseField
    rw [r150_pow2_exact j p, leftEdgeField_pow2_exact j hj p, rightEdgeField_pow2_exact j hj p]
    generalize 2 ^ j = N at hp hpos ⊢
    unfold leftEdgeFormula
    have d1 : decide (p = -(N : Int) ∨ p = 0 ∨ p = (N : Int)) = false := decide_eq_false (by omega)
    have d2 : decide (-(N : Int) < p ∧ p ≤ 0 ∧ p % 2 = 0) = false := decide_eq_false (by omega)
    rw [d1, ite_eq_right (by omega), ite_eq_right (by omega), d2]; rfl
  by_cases hm0 : m = 0
  · subst hm0
    have bM1 : baseField (2 ^ j) (-1) = decide ((2 ^ j - 1) % 3 ≠ 0) := by
      unfold baseField
      rw [r150_pow2_exact j (-1), leftEdgeField_pow2_exact j hj (-1), rightEdgeField_pow2_exact j hj (-1)]
      generalize 2 ^ j = N at hpos ⊢
      unfold leftEdgeFormula
      have d1 : decide ((-1 : Int) = -(N : Int) ∨ (-1 : Int) = 0 ∨ (-1 : Int) = (N : Int)) = false := decide_eq_false (by omega)
      have d2 : decide (-(N : Int) < (-1 : Int) ∧ (-1 : Int) ≤ 0 ∧ (-1 : Int) % 2 = 0) = false := decide_eq_false (by omega)
      rw [d1, ite_eq_right (by omega), ite_eq_left (by omega), d2]; simp
    have b0 : baseField (2 ^ j) 0 = decide ((2 ^ j - 0) % 3 = 0) := by
      simpa using baseField_pow2_east_exact j hj 0 (by omega)
    have b1 : baseField (2 ^ j) 1 = decide ((2 ^ j - 1) % 3 = 0) := by
      simpa using baseField_pow2_east_exact j hj 1 (by omega)
    have hn3 : 2 ^ j % 3 ≠ 0 := two_pow_mod3_ne_zero j
    show xor (xor (baseField (2 ^ j) (-1)) (baseField (2 ^ j) 0)) (baseField (2 ^ j) 1) = true
    rw [bM1, b0, b1]
    by_cases h1 : (2 ^ j - 1) % 3 = 0 <;> simp [h1, hn3]
  · by_cases hm_top : m = 2 ^ j + 1
    · subst hm_top
      have bL : baseField (2 ^ j) (((2 ^ j + 1 : Nat) : Int) - 1) = true := by
        rw [show ((2 ^ j + 1 : Nat) : Int) - 1 = ((2 ^ j : Nat) : Int) by omega,
          baseField_pow2_east_exact j hj (2 ^ j) (Nat.le_refl _)]; simp
      rw [bL, hbase_gt _ (by omega), hbase_gt _ (by omega)]; rfl
    · by_cases hm_eq : m = 2 ^ j
      · subst hm_eq
        have bL := baseField_pow2_east_exact j hj (2 ^ j - 1) (by omega)
        have bC := baseField_pow2_east_exact j hj (2 ^ j) (Nat.le_refl _)
        rw [show ((2 ^ j : Nat) : Int) - 1 = ((2 ^ j - 1 : Nat) : Int) by omega, bL, bC, hbase_gt _ (by omega)]
        have : 2 ^ j - (2 ^ j - 1) = 1 := by omega
        simp [this]
      · have bL := baseField_pow2_east_exact j hj (m - 1) (by omega)
        have bC := baseField_pow2_east_exact j hj m (by omega)
        have bR := baseField_pow2_east_exact j hj (m + 1) (by omega)
        rw [show (m : Int) - 1 = ((m - 1 : Nat) : Int) by omega,
          show (m : Int) + 1 = ((m + 1 : Nat) : Int) by omega, bL, bC, bR]
        have h1 : 2 ^ j - (m - 1) = (2 ^ j - (m + 1)) + 2 := by omega
        have h2 : 2 ^ j - m = (2 ^ j - (m + 1)) + 1 := by omega
        rw [h1, h2]
        generalize 2 ^ j - (m + 1) = q
        by_cases hq0 : q % 3 = 0
        · simp [hq0, show (q + 1) % 3 ≠ 0 by omega, show (q + 2) % 3 ≠ 0 by omega]
        · by_cases hq1 : (q + 1) % 3 = 0
          · simp [hq0, hq1, show (q + 2) % 3 ≠ 0 by omega]
          · simp [hq0, hq1, show (q + 2) % 3 = 0 by omega]

/-! ## Section 4: Universal All-`IsR30` Frobenius Dyadic Jump = Defect Parity Law -/

def pairDefect (f : Nat → Int → Bool) (t : Nat) (p : Int) : Bool :=
  f t p && f t (p + 1)

def r150DefectSum (f : Nat → Int → Bool) (t0 L : Nat) (p : Int) : Bool :=
  r150Conv (pairDefect f) t0 L p

theorem isR30_eq_r150Inhom {f : Nat → Int → Bool} (hf : IsR30 f) (t0 : Nat) :
    ∀ L p, f (t0 + L) p = r150Inhom (f t0) (fun s x => pairDefect f (t0 + s) x) L p := by
  intro L
  induction L with
  | zero => intro p; rfl
  | succ L ih =>
    intro p
    rw [show t0 + (L + 1) = (t0 + L) + 1 by omega, hf (t0 + L) p, rule_eq_r150_xor_and]
    show xor (xor (xor (f (t0 + L) (p - 1)) (f (t0 + L) p)) (f (t0 + L) (p + 1))) (pairDefect f (t0 + L) p) =
      xor (r150Step (r150Inhom (f t0) (fun s x => pairDefect f (t0 + s) x) L) p) (pairDefect f (t0 + L) p)
    unfold r150Step
    rw [ih (p - 1), ih p, ih (p + 1)]

/-- **Headline 8 (Universal All-`IsR30` Dyadic Jump = Finite Defect Parity Law):**
For EVERY Rule-30 evolution `f` (`IsR30 f`), EVERY base time `t`, EVERY `j : Nat`, and EVERY
column `p : Int`:
`f (t + 2^j) p ⊕ f t (p - 2^j) ⊕ f t p ⊕ f t (p + 2^j) = r150DefectSum f t (2^j) p`. -/
theorem isR30_dyadic_jump_eq_defect_sum {f : Nat → Int → Bool} (hf : IsR30 f)
    (t j : Nat) (p : Int) :
    xor (f (t + 2 ^ j) p) (xor (xor (f t (p - (2 ^ j : Nat))) (f t p)) (f t (p + (2 ^ j : Nat)))) =
      r150DefectSum f t (2 ^ j) p := by
  rw [isR30_eq_r150Inhom hf t (2 ^ j) p, r150Inhom_split]
  have hfr := r150_frobenius_step (r150Hom (f t)) (fun _ _ => rfl) j 0 p
  rw [Nat.zero_add] at hfr; rw [hfr]
  unfold r150Hom r150DefectSum
  rw [r150Inhom_zero_eq_conv (pairDefect f) t (2 ^ j) p]
  cases xor (xor (f t (p - (2 ^ j : Nat))) (f t p)) (f t (p + (2 ^ j : Nat))) <;>
    cases r150Conv (pairDefect f) t (2 ^ j) p <;> rfl

private theorem cell_isR30 : IsR30 cell := fun _ _ => rfl

private theorem cell_false_of_gt : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => decide_eq_false (by omega)
  | t + 1, p, h => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_false_of_gt t (p - 1) (by omega), cell_false_of_gt t p (by omega),
      cell_false_of_gt t (p + 1) (by omega)]; rfl

private theorem cell_false_of_lt : ∀ (t : Nat) (p : Int), p < -(t : Int) → cell t p = false
  | 0, p, h => decide_eq_false (by omega)
  | t + 1, p, h => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_false_of_lt t (p - 1) (by omega), cell_false_of_lt t p (by omega),
      cell_false_of_lt t (p + 1) (by omega)]; rfl

/-- **Headline 9 (Genuine-Singleton Large-Dyadic-Jump Defect Parity Law):**
For the genuine singleton `cell`, ANY `t, j : Nat`, and ANY `p : Int` with `t + |p| < 2^j`,
`cell (t + 2^j) p ⊕ cell t p = r150DefectSum cell t (2^j) p`. -/
theorem singleton_dyadic_diff_eq_defect_sum (t j : Nat) (p : Int)
    (hcone : (t : Int) + (p.natAbs : Int) < ((2 ^ j : Nat) : Int)) :
    xor (cell (t + 2 ^ j) p) (cell t p) = r150DefectSum cell t (2 ^ j) p := by
  have h := isR30_dyadic_jump_eq_defect_sum cell_isR30 t j p
  rw [cell_false_of_lt t (p - (2 ^ j : Nat)) (by omega),
    cell_false_of_gt t (p + (2 ^ j : Nat)) (by omega)] at h
  simpa using h

/-- **Headline 10 (Genuine-Singleton Power-of-Two Center Law):**
For every `j ≥ 1`, `center (2^j) = !r150DefectSum cell 0 (2^j) 0`. -/
theorem singleton_pow2_center_eq_not_defect_sum (j : Nat) (_hj : 1 ≤ j) :
    center (2 ^ j) = !(r150DefectSum cell 0 (2 ^ j) 0) := by
  have hpos : (0 : Int) < ((2 ^ j : Nat) : Int) := by have := Nat.two_pow_pos j; omega
  have h := singleton_dyadic_diff_eq_defect_sum 0 j 0 (by simpa using hpos)
  rw [Nat.zero_add] at h
  have hc0 : cell 0 0 = true := rfl
  rw [hc0] at h
  show cell (2 ^ j) 0 = !(r150DefectSum cell 0 (2 ^ j) 0)
  cases hc : cell (2 ^ j) 0 <;> cases hd : r150DefectSum cell 0 (2 ^ j) 0 <;>
    rw [hc, hd] at h <;> first | rfl | cases h

/-- **Headline 11 (Unconditional Dyadic Flip Forces Rule-150-Weighted Horizontal `11` Defect):**
Whenever `t + |p| < 2^j` and `cell (t + 2^j) p ≠ cell t p`, there exist `s < 2^j` and `d : Int`
with `|d| ≤ 2^j - 1 - s` such that `cell (t + s) (p + d) = true`, `cell (t + s) (p + d + 1) = true`,
and `r150 (2^j - 1 - s) d = true`. -/
theorem singleton_dyadic_change_forces_11 (t j : Nat) (p : Int)
    (hcone : (t : Int) + (p.natAbs : Int) < ((2 ^ j : Nat) : Int))
    (hchg : cell (t + 2 ^ j) p ≠ cell t p) :
    ∃ s < 2 ^ j, ∃ d : Int, -((2 ^ j - 1 - s : Nat) : Int) ≤ d ∧ d ≤ ((2 ^ j - 1 - s : Nat) : Int) ∧
      cell (t + s) (p + d) = true ∧ cell (t + s) (p + d + 1) = true ∧ r150 (2 ^ j - 1 - s) d = true := by
  have hsum : r150DefectSum cell t (2 ^ j) p = true := by
    rw [← singleton_dyadic_diff_eq_defect_sum t j p hcone]
    cases h1 : cell (t + 2 ^ j) p <;> cases h2 : cell t p <;> simp_all
  unfold r150DefectSum r150Conv at hsum
  obtain ⟨s, hs, hrow⟩ := xorRange_true_exists _ _ hsum
  obtain ⟨idx, hidx, hcell⟩ := xorRange_true_exists _ _ hrow
  simp only [pairDefect, Bool.and_eq_true] at hcell
  refine ⟨s, hs, (idx : Int) - ((2 ^ j - 1 - s : Nat) : Int), by omega, by omega,
    hcell.1.1, hcell.1.2, hcell.2⟩

/-- **Headline 12 (Power-of-Two Periodicity Vanishing Law):**
If `center` is eventually periodic with any power-of-two period `2^k` from time `T`, then
`r150DefectSum cell t (2^j) 0 = false` for ALL `t ≥ T` and ALL `j ≥ k` with `t < 2^j`. -/
theorem periodic_pow2_forces_zero_dyadic_defect_sum (T k : Nat)
    (hper : ∀ t ≥ T, center (t + 2 ^ k) = center t) :
    ∀ t ≥ T, ∀ j ≥ k, t < 2 ^ j → r150DefectSum cell t (2 ^ j) 0 = false := by
  intro t ht j hj hlt
  have hmul : ∀ m t', T ≤ t' → center (t' + m * 2 ^ k) = center t' := periodic_mul hper
  have hdiv : 2 ^ j = 2 ^ (j - k) * 2 ^ k := by
    rw [← Nat.pow_add, show j - k + k = j by omega]
  have heq : cell (t + 2 ^ j) 0 = cell t 0 := by
    rw [hdiv]; exact hmul (2 ^ (j - k)) t ht
  rw [← singleton_dyadic_diff_eq_defect_sum t j 0 (by omega), heq]
  cases cell t 0 <;> rfl

/-- **Headline 13 (All-Period Dyadic Defect Parity Locking Law):**
If `center` is eventually periodic with ANY positive period `P` from time `T`, then for ALL
`t ≥ T` and ALL `j1, j2` with `t < 2^j1`, `j1 ≤ j2`, and `P ∣ (2^j2 - 2^j1)`,
`r150DefectSum cell t (2^j1) 0 = r150DefectSum cell t (2^j2) 0`. -/
theorem periodic_any_P_forces_dyadic_defect_parity_eq (T P : Nat) (_hP : 0 < P)
    (hper : ∀ t ≥ T, center (t + P) = center t) :
    ∀ t ≥ T, ∀ j1 j2, j1 ≤ j2 → t < 2 ^ j1 → P ∣ (2 ^ j2 - 2 ^ j1) →
      r150DefectSum cell t (2 ^ j1) 0 = r150DefectSum cell t (2 ^ j2) 0 := by
  intro t ht j1 j2 hle hlt1 ⟨q, hq⟩
  have hle_pow : 2 ^ j1 ≤ 2 ^ j2 := Nat.pow_le_pow_right (by omega) hle
  have hmul : ∀ m t', T ≤ t' → center (t' + m * P) = center t' := periodic_mul hper
  have heq : cell (t + 2 ^ j2) 0 = cell (t + 2 ^ j1) 0 := by
    have hstep : t + 2 ^ j2 = (t + 2 ^ j1) + q * P := by
      have : 2 ^ j2 - 2 ^ j1 = q * P := by rw [Nat.mul_comm]; exact hq
      omega
    rw [hstep]; exact hmul q (t + 2 ^ j1) (by omega)
  rw [← singleton_dyadic_diff_eq_defect_sum t j1 0 (by omega),
    ← singleton_dyadic_diff_eq_defect_sum t j2 0 (by omega), heq]

end Ruliology.CellularAutomata.Rule30DyadicDefectParity
