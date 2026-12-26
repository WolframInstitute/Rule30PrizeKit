module

public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy
public import Ruliology.CellularAutomata.Rule30LagDiscrepancy

/-!
# First-hit recurrence and width-2 collapse engine for Rule30ApexNonlinearityLadder

Proves the prefix bijection for `apexStep`, the exact one-step recurrence `goodExact_step`
for the first-hit count `goodExact`, the closed-form binomial lower bound (`binom_lb_goodW2`,
`binom_5r_lb`), and the width-2 six-function soundness, four-variable collapse, and
`25804 / 10000` sub-eigenvector induction (`w2_soundness`, `w2_subeig_25804`) supporting
`Ruliology.CellularAutomata.Rule30ApexNonlinearityLadder`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW2

set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30LightSpeedEntropy (bv)

theorem bv_lt_two (b : Bool) : bv b < 2 := by
  cases b <;> decide

/-- Single step of the right-shifted Rule 30 bit update `T(x)_i = x_i ⊕ (x_{i+1} ∨ x_{i+2})`. -/
def apexStep (x : Nat) : Nat := x ^^^ ((x >>> 1) ||| (x >>> 2))

theorem testBit_apexStep (x i : Nat) :
    (apexStep x).testBit i = (x.testBit i ^^ (x.testBit (i + 1) || x.testBit (i + 2))) := by
  simp [apexStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm]

theorem testBit_add_mul_two_pow (a b p i : Nat) (ha : a < 2 ^ p) :
    (a + b * 2 ^ p).testBit i = if i < p then a.testBit i else b.testBit (i - p) := by
  rw [Nat.mul_comm b (2 ^ p)]
  exact Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 a b p i ha

/-! ### Prefix Bijection of `apexStep` -/

/-- Inverse of `w ↦ (apexStep (w + r * 2^p)) % 2^p` on `[0, 2^p)`, built top-down from `p-1` to `0`. -/
def invStepTPrefix : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | p + 1, r, y =>
    let yHi := y / 2 ^ p
    let yLo := y % 2 ^ p
    let wHi := yHi ^^^ (bv (r.testBit 0 || r.testBit 1))
    let r' := wHi + 2 * r
    invStepTPrefix p r' yLo + wHi * 2 ^ p

theorem invStepTPrefix_lt (p : Nat) :
    ∀ r y, y < 2 ^ p → invStepTPrefix p r y < 2 ^ p := by
  induction p with
  | zero => intro _ _ _; simp [invStepTPrefix]
  | succ p ih =>
    intro r y hy
    simp only [invStepTPrefix]
    have hyLo : y % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    let wHi := (y / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1)
    have hrec := ih (wHi + 2 * r) (y % 2 ^ p) hyLo
    have hyHi : y / 2 ^ p < 2 := by
      have h2 : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr (by omega)
    have hwHi : wHi < 2 := by
      have hb := bv_lt_two (r.testBit 0 || r.testBit 1)
      change (y / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1) < 2
      generalize y / 2 ^ p = a at hyHi ⊢
      generalize bv (r.testBit 0 || r.testBit 1) = c at hb ⊢
      have h1 : a = 0 ∨ a = 1 := by omega
      have h2 : c = 0 ∨ c = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
    have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [Nat.pow_succ]; omega
    have hmul : wHi * 2 ^ p ≤ 2 ^ p := by
      have h01 : wHi = 0 ∨ wHi = 1 := by omega
      rcases h01 with h | h <;> rw [h] <;> simp
    change invStepTPrefix p (wHi + 2 * r) (y % 2 ^ p) + wHi * 2 ^ p < 2 ^ (p + 1)
    omega

theorem apexStep_prefix_left_inv (p : Nat) :
    ∀ r w, w < 2 ^ p → invStepTPrefix p r ((apexStep (w + r * 2 ^ p)) % 2 ^ p) = w := by
  induction p with
  | zero =>
    intro r w hw
    simp [invStepTPrefix]; omega
  | succ p ih =>
    intro r w hw
    simp only [invStepTPrefix]
    have hwLo : w % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    have hwHi : w / 2 ^ p < 2 := by
      have h2 : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr (by omega)
    have hwEq : w = w % 2 ^ p + (w / 2 ^ p) * 2 ^ p := by
      rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod w (2 ^ p)).symm
    have hfull : w + r * 2 ^ (p + 1) = w % 2 ^ p + ((w / 2 ^ p) + 2 * r) * 2 ^ p := by
      rw [Nat.pow_succ]
      have h1 : (w / 2 ^ p + 2 * r) * 2 ^ p = (w / 2 ^ p) * 2 ^ p + r * (2 ^ p * 2) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (r * 2 ^ p), Nat.mul_assoc]
      rw [h1]; omega
    -- Bit `p` of `apexStep (w + r * 2^(p+1))`:
    have hbitp : (apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) / 2 ^ p =
        (w / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1) := by
      have htb : ((apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) / 2 ^ p).testBit 0 =
          ((w / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1)).testBit 0 := by
        rw [Nat.testBit_div_two_pow, Nat.zero_add, Nat.testBit_mod_two_pow]
        simp only [Nat.lt_succ_self, decide_true, Bool.true_and, testBit_apexStep]
        rw [testBit_add_mul_two_pow w r (p + 1) p hw,
            testBit_add_mul_two_pow w r (p + 1) (p + 1) hw,
            testBit_add_mul_two_pow w r (p + 1) (p + 2) hw]
        simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, Nat.sub_self]
        have hlt2 : ¬ (p + 2 < p + 1) := by omega
        have hsub2 : p + 2 - (p + 1) = 1 := by omega
        simp only [hlt2, ↓reduceIte, hsub2, Nat.testBit_xor]
        have hwp : w.testBit p = (w / 2 ^ p).testBit 0 := by
          rw [Nat.testBit_div_two_pow, Nat.zero_add]
        have hbn : (bv (r.testBit 0 || r.testBit 1)).testBit 0 = (r.testBit 0 || r.testBit 1) := by
          cases r.testBit 0 <;> cases r.testBit 1 <;> decide
        rw [hwp, hbn]
      have hL : (apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) / 2 ^ p < 2 := by
        have hmod := Nat.mod_lt (apexStep (w + r * 2 ^ (p + 1))) (Nat.two_pow_pos (p + 1))
        have h2 : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr (by omega)
      have hR : (w / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1) < 2 := by
        have hb := bv_lt_two (r.testBit 0 || r.testBit 1)
        generalize w / 2 ^ p = a at hwHi ⊢
        generalize bv (r.testBit 0 || r.testBit 1) = c at hb ⊢
        have h1 : a = 0 ∨ a = 1 := by omega
        have h2 : c = 0 ∨ c = 1 := by omega
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
      generalize (apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) / 2 ^ p = L at htb hL ⊢
      generalize (w / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1) = R at htb hR ⊢
      have hL01 : L = 0 ∨ L = 1 := by omega
      have hR01 : R = 0 ∨ R = 1 := by omega
      rcases hL01 with rfl | rfl <;> rcases hR01 with rfl | rfl <;> simp at htb ⊢
    have hrec_wHi : ((apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) / 2 ^ p) ^^^
        bv (r.testBit 0 || r.testBit 1) = w / 2 ^ p := by
      rw [hbitp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hrec_wHi]
    have hmodp : (apexStep (w + r * 2 ^ (p + 1)) % 2 ^ (p + 1)) % 2 ^ p =
        apexStep (w % 2 ^ p + (w / 2 ^ p + 2 * r) * 2 ^ p) % 2 ^ p := by
      rw [← hfull]
      have hdiv : 2 ^ p ∣ 2 ^ (p + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
      exact Nat.mod_mod_of_dvd _ hdiv
    rw [hmodp, ih (w / 2 ^ p + 2 * r) (w % 2 ^ p) hwLo]
    exact hwEq.symm

theorem apexStep_prefix_right_inv (p : Nat) :
    ∀ r y, y < 2 ^ p → (apexStep (invStepTPrefix p r y + r * 2 ^ p)) % 2 ^ p = y := by
  induction p with
  | zero =>
    intro r y hy
    simp; omega
  | succ p ih =>
    intro r y hy
    have hyLo : y % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    have hyHi : y / 2 ^ p < 2 := by
      have h2 : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p)).mpr (by omega)
    let wHi := (y / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1)
    let r' := wHi + 2 * r
    let wLo := invStepTPrefix p r' (y % 2 ^ p)
    have hwLo : wLo < 2 ^ p := invStepTPrefix_lt p r' (y % 2 ^ p) hyLo
    have hwHi : wHi < 2 := by
      have hb := bv_lt_two (r.testBit 0 || r.testBit 1)
      change (y / 2 ^ p) ^^^ bv (r.testBit 0 || r.testBit 1) < 2
      generalize y / 2 ^ p = a at hyHi ⊢
      generalize bv (r.testBit 0 || r.testBit 1) = c at hb ⊢
      have h1 : a = 0 ∨ a = 1 := by omega
      have h2 : c = 0 ∨ c = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
    have hfull : (wLo + wHi * 2 ^ p) + r * 2 ^ (p + 1) = wLo + r' * 2 ^ p := by
      have h1 : r' * 2 ^ p = wHi * 2 ^ p + r * (2 ^ p * 2) := by
        simp only [r', Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (r * 2 ^ p)]
      rw [Nat.pow_succ, h1]; omega
    change (apexStep (wLo + wHi * 2 ^ p + r * 2 ^ (p + 1))) % 2 ^ (p + 1) = y
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < p + 1
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hip : i < p
      · rw [hfull]
        have hih := ih r' (y % 2 ^ p) hyLo
        have htb := congrArg (fun z => z.testBit i) hih
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at htb
        simpa [hip] using htb
      · have hieq : i = p := by omega
        rw [hieq]
        have hwlt : wLo + wHi * 2 ^ p < 2 ^ (p + 1) := by
          have hmul : wHi * 2 ^ p ≤ 2 ^ p := by
            have h01 : wHi = 0 ∨ wHi = 1 := by omega
            rcases h01 with h | h <;> rw [h] <;> simp
          rw [Nat.pow_succ]; omega
        rw [testBit_apexStep,
            testBit_add_mul_two_pow _ r (p + 1) p hwlt,
            testBit_add_mul_two_pow _ r (p + 1) (p + 1) hwlt,
            testBit_add_mul_two_pow _ r (p + 1) (p + 2) hwlt]
        simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, Nat.sub_self]
        have hlt2 : ¬ (p + 2 < p + 1) := by omega
        have hsub2 : p + 2 - (p + 1) = 1 := by omega
        simp only [hlt2, ↓reduceIte, hsub2]
        rw [testBit_add_mul_two_pow wLo wHi p p hwLo]
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
        have hbn : (bv (r.testBit 0 || r.testBit 1)).testBit 0 = (r.testBit 0 || r.testBit 1) := by
          cases r.testBit 0 <;> cases r.testBit 1 <;> decide
        have hwHi_tb : wHi.testBit 0 = (y.testBit p ^^ (r.testBit 0 || r.testBit 1)) := by
          simp only [wHi, Nat.testBit_xor, Nat.testBit_div_two_pow, Nat.zero_add, hbn]
        rw [hwHi_tb]
        cases y.testBit p <;> cases r.testBit 0 <;> cases r.testBit 1 <;> decide
    · simp only [hi, decide_false, Bool.false_and]
      symm
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))


/-! ### Counting and Range Sums -/

def countRange : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => countRange n P + bv (P n)

def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

theorem countRange_congr (n : Nat) (P Q : Nat → Bool) (h : ∀ x < n, P x = Q x) :
    countRange n P = countRange n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countRange, h n (Nat.lt_succ_self n)]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx))]

theorem countRange_mono (n : Nat) (P Q : Nat → Bool) (h : ∀ x < n, P x = true → Q x = true) :
    countRange n P ≤ countRange n Q := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countRange]
    have h1 := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 : bv (P n) ≤ bv (Q n) := by
      cases hPn : P n
      · simp [bv]
      · simp [h n (Nat.lt_succ_self n) hPn, bv]
    omega

theorem countRange_le (n : Nat) (P : Nat → Bool) : countRange n P ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countRange]
    have := bv_lt_two (P n)
    omega

theorem countRange_add (a b : Nat) (P : Nat → Bool) :
    countRange (a + b) P = countRange a P + countRange b (fun i => P (a + i)) := by
  induction b with
  | zero => simp [countRange]
  | succ b ih =>
    rw [← Nat.add_assoc, countRange, ih, countRange]
    omega

theorem countRange_mul (a b : Nat) (P : Nat → Bool) :
    countRange (a * b) P = sumRangeNat b (fun j => countRange a (fun i => P (j * a + i))) := by
  induction b with
  | zero => simp [countRange, sumRangeNat]
  | succ b ih =>
    rw [Nat.mul_succ, countRange_add, ih, sumRangeNat]
    congr 1
    apply countRange_congr
    intro i _
    rw [Nat.mul_comm b a]

theorem sumRangeNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ x < n, f x = g x) :
    sumRangeNat n f = sumRangeNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeNat, h n (Nat.lt_succ_self n)]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx))]

theorem sumRangeNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ x < n, f x ≤ g x) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRangeNat_le_mul_max (n B : Nat) (f : Nat → Nat) (h : ∀ x < n, f x ≤ B) :
    sumRangeNat n f ≤ n * B := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ n ih =>
    simp only [sumRangeNat, Nat.succ_mul]
    have h1 := ih (fun x hx => h x (Nat.lt_succ_of_lt hx))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRangeNat_add_fn (n : Nat) (f g : Nat → Nat) :
    sumRangeNat n (fun x => f x + g x) = sumRangeNat n f + sumRangeNat n g := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ n ih => simp [sumRangeNat, ih]; omega

theorem sumRangeNat_add_range (a b : Nat) (f : Nat → Nat) :
    sumRangeNat (a + b) f = sumRangeNat a f + sumRangeNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRangeNat]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeNat, ih, sumRangeNat]
    omega

/-- Bijection invariance for `countRange` on `[0, n)`. -/
theorem countRange_bijection (n : Nat) (f g : Nat → Nat) (P Q : Nat → Bool)
    (hf : ∀ x < n, f x < n) (hg : ∀ y < n, g y < n)
    (hfg : ∀ x < n, g (f x) = x) (hgf : ∀ y < n, f (g y) = y)
    (hPQ : ∀ x < n, P x = Q (f x)) :
    countRange n P = countRange n Q := by
  -- Prove via general list-length/indicator sum? Even simpler: prove by induction on a subset
  -- mask, OR prove `countRange_eq_filter_length` on `List.range n` using `List.Perm`?
  -- Elementary proof by induction on `k ≤ n` for the count of `x < k`
  -- matching `f x ∈ S`, using a helper `countSub`!
  -- Actually, even shorter: for any `k`, define `countImg k y := countRange k (fun x => (f x == y) && P x)`.
  -- Then `sumRangeNat n (countImg k) = countRange k P`, and at `k = n`, `countImg n y = bv (Q y)`!
  have hsum : ∀ k, k ≤ n →
      sumRangeNat n (fun y => countRange k (fun x => (f x == y) && P x)) = countRange k P := by
    intro k hk
    induction k with
    | zero =>
      have hz : ∀ y < n, countRange 0 (fun x => (f x == y) && P x) = 0 := fun _ _ => rfl
      rw [sumRangeNat_congr n _ (fun _ => 0) hz]
      suffices ∀ m, sumRangeNat m (fun _ => 0) = 0 from this n
      intro m; induction m with | zero => rfl | succ m ihm => simp [sumRangeNat, ihm]
    | succ k ihk =>
      have hklt : k < n := by omega
      have hsplit : sumRangeNat n (fun y => countRange (k + 1) (fun x => (f x == y) && P x)) =
          sumRangeNat n (fun y => countRange k (fun x => (f x == y) && P x)) +
          sumRangeNat n (fun y => bv ((f k == y) && P k)) := by
        rw [← sumRangeNat_add_fn]
        apply sumRangeNat_congr
        intro y _; rfl
      rw [hsplit, ihk (by omega), countRange]
      congr 1
      -- `sumRangeNat n (fun y => bv ((f k == y) && P k)) = bv (P k)` since `f k < n`:
      have hfk : f k < n := hf k hklt
      have hdelta : ∀ m, f k < m → sumRangeNat m (fun y => bv ((f k == y) && P k)) = bv (P k) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          simp only [sumRangeNat]
          by_cases heq : f k = m
          · subst heq
            have hz : ∀ y < f k, bv ((f k == y) && P k) = 0 := by
              intro y hy
              have hne : (f k == y) = false := beq_false_of_ne (by omega)
              simp [hne, bv]
            rw [sumRangeNat_congr (f k) _ (fun _ => 0) hz]
            have h0 : sumRangeNat (f k) (fun _ => 0) = 0 := by
              induction (f k) with
              | zero => rfl
              | succ t iht => simp [sumRangeNat, iht]
            rw [h0, Nat.zero_add]
            simp
          · have hlt : f k < m := by omega
            have hne : (f k == m) = false := beq_false_of_ne heq
            rw [ihm hlt]
            simp [hne, bv]
      exact hdelta n hfk
  rw [← hsum n (Nat.le_refl n)]
  -- Now show `countRange n (fun x => (f x == y) && P x) = bv (Q y)` for each `y < n`:
  have hpt : ∀ y < n, countRange n (fun x => (f x == y) && P x) = bv (Q y) := by
    intro y hy
    have hgy : g y < n := hg y hy
    have hcongr : ∀ x < n, ((f x == y) && P x) = ((g y == x) && Q y) := by
      intro x hx
      by_cases hfx : f x = y
      · have hgx : g y = x := by rw [← hfx, hfg x hx]
        rw [hfx, hgx, hPQ x hx, hfx]
        simp
      · have hgx : g y ≠ x := by
          intro h; apply hfx; rw [← h, hgf y hy]
        have h1 : (f x == y) = false := beq_false_of_ne hfx
        have h2 : (g y == x) = false := beq_false_of_ne hgx
        simp [h1, h2]
    rw [countRange_congr n _ _ hcongr]
    have hdelta2 : ∀ m, g y < m → countRange m (fun x => (g y == x) && Q y) = bv (Q y) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        simp only [countRange]
        by_cases heq : g y = m
        · subst heq
          have hz : ∀ x < g y, ((g y == x) && Q y) = false := by
            intro x hx
            have hne : (g y == x) = false := beq_false_of_ne (by omega)
            simp [hne]
          rw [countRange_congr (g y) _ (fun _ => false) hz]
          have h0 : countRange (g y) (fun _ => false) = 0 := by
            induction (g y) with
            | zero => rfl
            | succ t iht => simp [countRange, bv, iht]
          rw [h0, Nat.zero_add]; simp
        · have hlt : g y < m := by omega
          have hne : (g y == m) = false := beq_false_of_ne heq
          rw [ihm hlt]; simp [hne, bv]
    exact hdelta2 n hgy
  rw [sumRangeNat_congr n _ (fun y => bv (Q y)) hpt]
  suffices ∀ m, sumRangeNat m (fun y => bv (Q y)) = countRange m Q from this n
  intro m; induction m with | zero => rfl | succ m ihm => simp [sumRangeNat, countRange, ihm]

theorem countRange_apexStep_prefix (p r : Nat) (Q : Nat → Bool) :
    countRange (2 ^ p) (fun w => Q ((apexStep (w + r * 2 ^ p)) % 2 ^ p)) = countRange (2 ^ p) Q := by
  apply countRange_bijection (2 ^ p)
    (fun w => (apexStep (w + r * 2 ^ p)) % 2 ^ p)
    (invStepTPrefix p r)
    (fun w => Q ((apexStep (w + r * 2 ^ p)) % 2 ^ p)) Q
  · intro w _; exact Nat.mod_lt _ (Nat.two_pow_pos p)
  · intro y hy; exact invStepTPrefix_lt p r y hy
  · intro w hw; exact apexStep_prefix_left_inv p r w hw
  · intro y hy; exact apexStep_prefix_right_inv p r y hy
  · intro _ _; rfl


/-! ## Section 4: First-Hit Count `goodExact` and One-Step Recurrence -/

/-- Exact predicate: `X1` and `X2` agree on `(bit0 || bit1)` for all steps `0 ≤ j < nt`,
and DIFFER on `(bit0 || bit1)` at step `j = nt`. -/
def isFirstHit : Nat → Nat → Nat → Bool
  | 0, x1, x2 => (x1.testBit 0 || x1.testBit 1) != (x2.testBit 0 || x2.testBit 1)
  | nt + 1, x1, x2 =>
    ((x1.testBit 0 || x1.testBit 1) == (x2.testBit 0 || x2.testBit 1)) &&
    isFirstHit nt (apexStep x1) (apexStep x2)


theorem isFirstHit_symm (nt : Nat) :
    ∀ x1 x2, isFirstHit nt x1 x2 = isFirstHit nt x2 x1 := by
  induction nt with
  | zero =>
    intro x1 x2; simp only [isFirstHit]
    cases (x1.testBit 0 || x1.testBit 1) <;> cases (x2.testBit 0 || x2.testBit 1) <;> rfl
  | succ nt ih =>
    intro x1 x2; simp only [isFirstHit, ih]
    cases (x1.testBit 0 || x1.testBit 1) <;> cases (x2.testBit 0 || x2.testBit 1) <;> rfl

theorem isFirstHit_congr (nt : Nat) :
    ∀ x1 y1 x2 y2,
      (∀ i < 2 * (nt + 1), x1.testBit i = y1.testBit i) →
      (∀ i < 2 * (nt + 1), x2.testBit i = y2.testBit i) →
      isFirstHit nt x1 x2 = isFirstHit nt y1 y2 := by
  induction nt with
  | zero =>
    intro x1 y1 x2 y2 h1 h2
    simp only [isFirstHit, h1 0 (by omega), h1 1 (by omega), h2 0 (by omega), h2 1 (by omega)]
  | succ nt ih =>
    intro x1 y1 x2 y2 h1 h2
    simp only [isFirstHit, h1 0 (by omega), h1 1 (by omega), h2 0 (by omega), h2 1 (by omega)]
    congr 1
    apply ih
    · intro i hi; rw [testBit_apexStep, testBit_apexStep, h1 i (by omega), h1 (i + 1) (by omega), h1 (i + 2) (by omega)]
    · intro i hi; rw [testBit_apexStep, testBit_apexStep, h2 i (by omega), h2 (i + 1) (by omega), h2 (i + 2) (by omega)]

/-- Exact first-hit count `goodExact x1 x2 b p nt` for arbitrary full suffixes `x1, x2 : Nat`,
fixed bit `b` at position `p - 1`, and `v < 2^(p - 1)`. -/
def goodExact (x1 x2 : Nat) (b : Bool) (p nt : Nat) : Nat :=
  if p = 0 then
    if b = false then bv (isFirstHit nt x1 x2) else 0
  else
    countRange (2 ^ (p - 1)) (fun v =>
      let u := v + bv b * 2 ^ (p - 1)
      isFirstHit nt (u + x1 * 2 ^ p) (u + x2 * 2 ^ p))

theorem goodExact_symm (x1 x2 : Nat) (b : Bool) (p nt : Nat) :
    goodExact x1 x2 b p nt = goodExact x2 x1 b p nt := by
  simp only [goodExact]
  split
  · split
    · rw [isFirstHit_symm]
    · rfl
  · apply countRange_congr; intro v _; exact isFirstHit_symm nt _ _

theorem goodExact_mod (x1 x2 : Nat) (b : Bool) (p nt : Nat) :
    goodExact (x1 % 2 ^ (2 * (nt + 1) - p)) (x2 % 2 ^ (2 * (nt + 1) - p)) b p nt =
    goodExact x1 x2 b p nt := by
  simp only [goodExact]
  split
  · next hp0 =>
    subst hp0
    split
    · congr 1
      apply isFirstHit_congr
      · intro i hi; simp only [Nat.testBit_mod_two_pow, show i < 2 * (nt + 1) - 0 by omega, decide_true, Bool.true_and]
      · intro i hi; simp only [Nat.testBit_mod_two_pow, show i < 2 * (nt + 1) - 0 by omega, decide_true, Bool.true_and]
    · rfl
  · next hp0 =>
    apply countRange_congr
    intro v hv
    let u := v + bv b * 2 ^ (p - 1)
    have hu : u < 2 ^ p := by
      have hb := bv_lt_two b
      have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have hmul : bv b * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by
        cases b <;> simp [bv]
      omega
    apply isFirstHit_congr
    · intro i hi
      rw [testBit_add_mul_two_pow u _ p i hu, testBit_add_mul_two_pow u _ p i hu]
      by_cases hip : i < p
      · simp [hip]
      · simp only [hip, ↓reduceIte, Nat.testBit_mod_two_pow, show i - p < 2 * (nt + 1) - p by omega, decide_true, Bool.true_and]
    · intro i hi
      rw [testBit_add_mul_two_pow u _ p i hu, testBit_add_mul_two_pow u _ p i hu]
      by_cases hip : i < p
      · simp [hip]
      · simp only [hip, ↓reduceIte, Nat.testBit_mod_two_pow, show i - p < 2 * (nt + 1) - p by omega, decide_true, Bool.true_and]

/-- Sum over `b ∈ {false, true}` equals `countRange (2^p)` over all `u < 2^p`. -/
theorem goodExact_sum_b (x1 x2 p nt : Nat) (hp : 1 ≤ p) :
    goodExact x1 x2 false p nt + goodExact x1 x2 true p nt =
      countRange (2 ^ p) (fun u => isFirstHit nt (u + x1 * 2 ^ p) (u + x2 * 2 ^ p)) := by
  have hp0 : p ≠ 0 := by omega
  simp only [goodExact, hp0, ↓reduceIte, bv, Bool.false_eq_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  have hpow : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    have h2 : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : 2 ^ ((p - 1) + 1) = 2 ^ (p - 1) * 2 := Nat.pow_succ 2 (p - 1)
      rwa [← this] at hp1
    omega
  rw [hpow, countRange_add]
  congr 1
  apply countRange_congr
  intro v _
  have : 2 ^ (p - 1) + v = v + 2 ^ (p - 1) := by omega
  rw [this]

/-- Core one-step `apexStep` decomposition for `goodExact x1 x2 b p (nt + 1)` when `p ≥ 2`!
Let `t1 = apexStep (x1 * 4 + bv b * 2)`, `t2 = apexStep (x2 * 4 + bv b * 2)`, `d = t1 ^^^ t2`.
- If `d.testBit 0 = true` (`dp = 2`): `goodExact x1 x2 b p (nt+1) = ∑_{c ∈ {0,1}, b' ∈ {0,1}} goodExact (t1^^^c) (t2^^^c) b' (p-2) nt`.
- If `d.testBit 0 = false ∧ d.testBit 1 = true` (`dp = 1`): `= ∑_{b' ∈ {0,1}} goodExact (t1>>>1) (t2>>>1) b' (p-1) nt`.
- If `d.testBit 0 = false ∧ d.testBit 1 = false ∧ d.testBit 2 = true` (`dp = 0`): `= goodExact (t1>>>2) (t2>>>2) (t1.testBit 1) p nt`. -/
theorem goodExact_step (x1 x2 : Nat) (b : Bool) (p nt : Nat) (hp : 2 ≤ p) :
    let t1 := apexStep (x1 * 4 + bv b * 2)
    let t2 := apexStep (x2 * 4 + bv b * 2)
    let d := t1 ^^^ t2
    (d.testBit 0 = true →
      goodExact x1 x2 b p (nt + 1) =
        goodExact t1 t2 false (p - 2) nt + goodExact t1 t2 true (p - 2) nt +
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) false (p - 2) nt + goodExact (t1 ^^^ 1) (t2 ^^^ 1) true (p - 2) nt) ∧
    (d.testBit 0 = false → d.testBit 1 = true →
      goodExact x1 x2 b p (nt + 1) =
        goodExact (t1 >>> 1) (t2 >>> 1) false (p - 1) nt +
        goodExact (t1 >>> 1) (t2 >>> 1) true (p - 1) nt) ∧
    (d.testBit 0 = false → d.testBit 1 = false →
      goodExact x1 x2 b p (nt + 1) =
        goodExact (t1 >>> 2) (t2 >>> 2) (t1.testBit 1) p nt) := by
  intro t1 t2 d
  have hp0 : p ≠ 0 := by omega
  -- Helper: compute `apexStep (v + bv b * 2^(p-1) + x * 2^p)` for any `v < 2^(p-1)` and `x`:
  have hT_bits : ∀ (v x : Nat), v < 2 ^ (p - 1) →
      ∀ i, (apexStep (v + bv b * 2 ^ (p - 1) + x * 2 ^ p)).testBit i =
        if i < p - 2 then (apexStep (v + bv b * 2 ^ (p - 1) + x * 2 ^ p)).testBit i
        else if i = p - 2 then v.testBit (p - 2) ^^ (apexStep (x * 4 + bv b * 2)).testBit 0
        else (apexStep (x * 4 + bv b * 2)).testBit (i - (p - 2)) := by
    intro v x hv i
    by_cases hlt : i < p - 2
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have hpow_pm1 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
        have : p - 1 = (p - 2) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have hu : v + bv b * 2 ^ (p - 1) < 2 ^ p := by
        have hmul : bv b * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by cases b <;> simp [bv]
        omega
      have hfull : v + bv b * 2 ^ (p - 1) + x * 2 ^ p =
          v % 2 ^ (p - 2) + (v / 2 ^ (p - 2) + bv b * 2 + x * 4) * 2 ^ (p - 2) := by
        have hvsplit : v = v % 2 ^ (p - 2) + (v / 2 ^ (p - 2)) * 2 ^ (p - 2) := by
          rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod v (2 ^ (p - 2))).symm
        have h4 : 2 ^ p = 4 * 2 ^ (p - 2) := by omega
        have h1 : (v / 2 ^ (p - 2) + bv b * 2 + x * 4) * 2 ^ (p - 2) =
            (v / 2 ^ (p - 2)) * 2 ^ (p - 2) + bv b * (2 * 2 ^ (p - 2)) + x * (4 * 2 ^ (p - 2)) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        rw [h1, ← hpow_pm1, ← h4]; omega
      have hvlo : v % 2 ^ (p - 2) < 2 ^ (p - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hvhi : v / 2 ^ (p - 2) = bv (v.testBit (p - 2)) := by
        have hv2 : v / 2 ^ (p - 2) < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm]; omega)
        have htb : (v / 2 ^ (p - 2)).testBit 0 = v.testBit (p - 2) := by
          rw [Nat.testBit_div_two_pow, Nat.zero_add]
        have h01 : v / 2 ^ (p - 2) = 0 ∨ v / 2 ^ (p - 2) = 1 := by
          generalize v / 2 ^ (p - 2) = q at hv2 ⊢; omega
        rcases h01 with h | h <;> rw [h] at htb ⊢ <;> simp [← htb, bv]
      have hbit_full : ∀ k, p - 2 ≤ k →
          (v + bv b * 2 ^ (p - 1) + x * 2 ^ p).testBit k =
          (bv (v.testBit (p - 2)) + (x * 4 + bv b * 2)).testBit (k - (p - 2)) := by
        intro k hk
        rw [hfull, testBit_add_mul_two_pow _ _ (p - 2) k hvlo, ite_eq_right (by omega), hvhi]
        congr 1; omega
      have hbit_b0 : ∀ q, 1 ≤ q →
          (bv (v.testBit (p - 2)) + (x * 4 + bv b * 2)).testBit q =
          (x * 4 + bv b * 2).testBit q := by
        intro q hq
        have h1 : bv (v.testBit (p - 2)) + (x * 4 + bv b * 2) =
            bv (v.testBit (p - 2)) + (x * 2 + bv b) * 2 ^ 1 := by omega
        have h2 : x * 4 + bv b * 2 = 0 + (x * 2 + bv b) * 2 ^ 1 := by omega
        rw [h1, testBit_add_mul_two_pow _ _ 1 q (bv_lt_two _), ite_eq_right (by omega),
            h2, testBit_add_mul_two_pow _ _ 1 q (by decide), ite_eq_right (by omega)]
      by_cases heq : i = p - 2
      · subst heq
        rw [ite_eq_left rfl, testBit_apexStep, testBit_apexStep]
        rw [hbit_full (p - 2) (Nat.le_refl _), hbit_full (p - 2 + 1) (by omega), hbit_full (p - 2 + 2) (by omega)]
        have s0 : p - 2 - (p - 2) = 0 := by omega
        have s1 : p - 2 + 1 - (p - 2) = 1 := by omega
        have s2 : p - 2 + 2 - (p - 2) = 2 := by omega
        rw [s0, s1, s2, hbit_b0 1 (by omega), hbit_b0 2 (by omega)]
        have hb0_rhs : (x * 4 + bv b * 2).testBit 0 = false := by
          rw [Nat.testBit_zero]; simp; omega
        have hb0_lhs : (bv (v.testBit (p - 2)) + (x * 4 + bv b * 2)).testBit 0 = v.testBit (p - 2) := by
          rw [Nat.testBit_zero]
          cases v.testBit (p - 2) <;> simp [bv] <;> omega
        rw [hb0_rhs, hb0_lhs, Bool.false_xor]
      · rw [ite_eq_right heq, testBit_apexStep, testBit_apexStep]
        rw [hbit_full i (by omega), hbit_full (i + 1) (by omega), hbit_full (i + 2) (by omega)]
        have s1 : i + 1 - (p - 2) = (i - (p - 2)) + 1 := by omega
        have s2 : i + 2 - (p - 2) = (i - (p - 2)) + 2 := by omega
        rw [s1, s2, hbit_b0 (i - (p - 2)) (by omega), hbit_b0 _ (by omega), hbit_b0 _ (by omega)]
  -- Also note: for `p ≥ 2`, `X1` and `X2` ALWAYS agree on bits `0` and `1`!
  have hagree01 : ∀ v < 2 ^ (p - 1),
      let u := v + bv b * 2 ^ (p - 1)
      ((u + x1 * 2 ^ p).testBit 0 || (u + x1 * 2 ^ p).testBit 1) =
      ((u + x2 * 2 ^ p).testBit 0 || (u + x2 * 2 ^ p).testBit 1) := by
    intro v hv
    have hu : v + bv b * 2 ^ (p - 1) < 2 ^ p := by
      have hmul : bv b * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by cases b <;> simp [bv]
      have : 2 ^ p = 2 * 2 ^ (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    simp only []
    rw [testBit_add_mul_two_pow _ x1 p 0 hu, ite_eq_left (by omega),
        testBit_add_mul_two_pow _ x1 p 1 hu, ite_eq_left (by omega),
        testBit_add_mul_two_pow _ x2 p 0 hu, ite_eq_left (by omega),
        testBit_add_mul_two_pow _ x2 p 1 hu, ite_eq_left (by omega)]
  -- Rewrite `goodExact x1 x2 b p (nt + 1)` to drop the always-true step-0 agreement:
  have hge_step0 : goodExact x1 x2 b p (nt + 1) =
      countRange (2 ^ (p - 1)) (fun v =>
        let u := v + bv b * 2 ^ (p - 1)
        isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) := by
    simp only [goodExact, hp0, ↓reduceIte]
    apply countRange_congr
    intro v hv
    simp only [isFirstHit, hagree01 v hv, beq_self_eq_true, Bool.true_and]
  -- Helper: low `p - 2` bits of `apexStep (u + x1 * 2^p)` and `apexStep (u + x2 * 2^p)` are identical,
  -- and equal `(apexStep (vLo + r_c * 2^(p-2))) % 2^(p-2)`!
  have hlow_eq : ∀ (vLo : Nat) (c : Bool), vLo < 2 ^ (p - 2) →
      let v := vLo + bv c * 2 ^ (p - 2)
      let u := v + bv b * 2 ^ (p - 1)
      let w' := (apexStep (vLo + (bv c + 2 * bv b) * 2 ^ (p - 2))) % 2 ^ (p - 2)
      apexStep (u + x1 * 2 ^ p) = w' + (t1 ^^^ bv c) * 2 ^ (p - 2) ∧
      apexStep (u + x2 * 2 ^ p) = w' + (t2 ^^^ bv c) * 2 ^ (p - 2) := by
    intro vLo c hvLo
    have hpow_pm1 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
      have : p - 1 = (p - 2) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hv : vLo + bv c * 2 ^ (p - 2) < 2 ^ (p - 1) := by
      have hmul : bv c * 2 ^ (p - 2) ≤ 2 ^ (p - 2) := by cases c <;> simp [bv]
      omega
    have hw' : (apexStep (vLo + (bv c + 2 * bv b) * 2 ^ (p - 2))) % 2 ^ (p - 2) < 2 ^ (p - 2) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hone : ∀ x, apexStep ((vLo + bv c * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1) + x * 2 ^ p) =
        (apexStep (vLo + (bv c + 2 * bv b) * 2 ^ (p - 2))) % 2 ^ (p - 2) +
        ((apexStep (x * 4 + bv b * 2)) ^^^ bv c) * 2 ^ (p - 2) := by
      intro x
      apply Nat.eq_of_testBit_eq
      intro i
      rw [hT_bits (vLo + bv c * 2 ^ (p - 2)) x hv i,
          testBit_add_mul_two_pow _ _ (p - 2) i hw']
      by_cases hlt : i < p - 2
      · simp only [hlt, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep]
        have hfull : (vLo + bv c * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1) + x * 2 ^ p =
            vLo + (bv c + 2 * bv b + 4 * x) * 2 ^ (p - 2) := by
          have h4p : 2 ^ p = 4 * 2 ^ (p - 2) := by
            have hpeq : p = (p - 2) + 2 := by omega
            have h2 : 2 ^ ((p - 2) + 2) = 2 ^ (p - 2) * 4 := Nat.pow_add 2 (p - 2) 2
            rw [← hpeq] at h2; omega
          have h1 : (bv c + 2 * bv b + 4 * x) * 2 ^ (p - 2) =
              bv c * 2 ^ (p - 2) + bv b * (2 * 2 ^ (p - 2)) + x * (4 * 2 ^ (p - 2)) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
            rw [Nat.mul_comm 2 (bv b * 2 ^ (p - 2)), Nat.mul_comm 4 (x * 2 ^ (p - 2))]
            rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ (p - 2)) 2, Nat.mul_comm (2 ^ (p - 2)) 4]
          rw [h1, ← hpow_pm1, ← h4p]; omega
        rw [hfull]
        have hmatch : ∀ k < p,
            (vLo + (bv c + 2 * bv b + 4 * x) * 2 ^ (p - 2)).testBit k =
            (vLo + (bv c + 2 * bv b) * 2 ^ (p - 2)).testBit k := by
          intro k hk
          rw [testBit_add_mul_two_pow vLo _ (p - 2) k hvLo,
              testBit_add_mul_two_pow vLo _ (p - 2) k hvLo]
          by_cases hk2 : k < p - 2
          · simp [hk2]
          · rw [ite_eq_right hk2, ite_eq_right hk2]
            have h01 : k - (p - 2) = 0 ∨ k - (p - 2) = 1 := by omega
            have hbc : bv c + 2 * bv b < 4 := by
              have := bv_lt_two c; have := bv_lt_two b; omega
            have h4eq : bv c + 2 * bv b + 4 * x = (bv c + 2 * bv b) + x * 2 ^ 2 := by omega
            rw [h4eq, testBit_add_mul_two_pow _ x 2 _ hbc]
            simp only [show k - (p - 2) < 2 by omega, ↓reduceIte]
        rw [hmatch i (by omega), hmatch (i + 1) (by omega), hmatch (i + 2) (by omega)]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = p - 2
        · subst heq
          simp only [↓reduceIte, Nat.sub_self, Nat.testBit_xor]
          have hvc : (vLo + bv c * 2 ^ (p - 2)).testBit (p - 2) = c := by
            rw [testBit_add_mul_two_pow vLo (bv c) (p - 2) (p - 2) hvLo]
            simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
            cases c <;> decide
          have hbc : (bv c).testBit 0 = c := by cases c <;> decide
          rw [hvc, hbc, Bool.xor_comm]
        · simp only [heq, ↓reduceIte, Nat.testBit_xor]
          have hgt : 1 ≤ i - (p - 2) := by omega
          have hbc0 : (bv c).testBit (i - (p - 2)) = false := by
            have hlt2 : bv c < 2 ^ (i - (p - 2)) := by
              have := bv_lt_two c
              have : 2 ^ 1 ≤ 2 ^ (i - (p - 2)) := Nat.pow_le_pow_right (by omega) hgt
              omega
            exact Nat.testBit_lt_two_pow hlt2
          rw [hbc0, Bool.xor_false]
    exact ⟨hone x1, hone x2⟩
  -- Now prove the 3 branches!
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1 (`dp = 2`): split `v < 2^(p-1)` into `c ∈ {false, true}` and `vLo < 2^(p-2)`, apply `countRange_apexStep_prefix`!
    intro _
    rw [hge_step0]
    have hpow : 2 ^ (p - 1) = 2 ^ (p - 2) + 2 ^ (p - 2) := by
      have : p - 1 = (p - 2) + 1 := by omega
      have h2 : 2 ^ (p - 1) = 2 ^ (p - 2) * 2 := by
        have hp1 : 2 ^ ((p - 2) + 1) = 2 ^ (p - 2) * 2 := Nat.pow_succ 2 (p - 2)
        rwa [← this] at hp1
      omega
    have hcr_add := countRange_add (2 ^ (p - 2)) (2 ^ (p - 2)) (fun v =>
      let u := v + bv b * 2 ^ (p - 1)
      isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p)))
    rw [← hpow] at hcr_add
    rw [hcr_add]
    have hbranch : ∀ c : Bool,
        countRange (2 ^ (p - 2)) (fun vLo =>
          let u := (vLo + bv c * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1)
          isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
        goodExact (t1 ^^^ bv c) (t2 ^^^ bv c) false (p - 2) nt +
        goodExact (t1 ^^^ bv c) (t2 ^^^ bv c) true (p - 2) nt := by
      intro c
      have hcongr : countRange (2 ^ (p - 2)) (fun vLo =>
          let u := (vLo + bv c * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1)
          isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
          countRange (2 ^ (p - 2)) (fun vLo =>
            let w' := (apexStep (vLo + (bv c + 2 * bv b) * 2 ^ (p - 2))) % 2 ^ (p - 2)
            isFirstHit nt (w' + (t1 ^^^ bv c) * 2 ^ (p - 2)) (w' + (t2 ^^^ bv c) * 2 ^ (p - 2))) := by
        apply countRange_congr
        intro vLo hvLo
        have h := hlow_eq vLo c hvLo
        simp only [] at h ⊢
        rw [h.1, h.2]
      rw [hcongr, countRange_apexStep_prefix (p - 2) (bv c + 2 * bv b)
            (fun w' => isFirstHit nt (w' + (t1 ^^^ bv c) * 2 ^ (p - 2)) (w' + (t2 ^^^ bv c) * 2 ^ (p - 2)))]
      by_cases hp2 : p = 2
      · subst hp2
        simp only [goodExact, countRange, bv, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.zero_add, ↓reduceIte]
        rfl
      · exact (goodExact_sum_b (t1 ^^^ bv c) (t2 ^^^ bv c) (p - 2) nt (by omega)).symm
    have h0 : countRange (2 ^ (p - 2)) (fun vLo =>
        let u := vLo + bv b * 2 ^ (p - 1)
        isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
        goodExact t1 t2 false (p - 2) nt + goodExact t1 t2 true (p - 2) nt := by
      have h := hbranch false
      simp only [bv, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.xor_zero] at h
      exact h
    have h1 : countRange (2 ^ (p - 2)) (fun i =>
        let u := (2 ^ (p - 2) + i) + bv b * 2 ^ (p - 1)
        isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) false (p - 2) nt +
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) true (p - 2) nt := by
      have h := hbranch true
      change countRange (2 ^ (p - 2)) (fun vLo =>
          let u := vLo + bv true * 2 ^ (p - 2) + bv b * 2 ^ (p - 1)
          isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) false (p - 2) nt +
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) true (p - 2) nt at h
      rw [← h]; apply countRange_congr; intro i _
      dsimp only
      have heq : 2 ^ (p - 2) + i = i + 1 * 2 ^ (p - 2) := by omega
      change isFirstHit nt (apexStep ((2 ^ (p - 2) + i) + bv b * 2 ^ (p - 1) + x1 * 2 ^ p))
                           (apexStep ((2 ^ (p - 2) + i) + bv b * 2 ^ (p - 1) + x2 * 2 ^ p)) =
             isFirstHit nt (apexStep ((i + 1 * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1) + x1 * 2 ^ p))
                           (apexStep ((i + 1 * 2 ^ (p - 2)) + bv b * 2 ^ (p - 1) + x2 * 2 ^ p))
      rw [heq]
    have hsplit : countRange (2 ^ (p - 2)) (fun v =>
        let u := v + bv b * 2 ^ (p - 1)
        isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) +
      countRange (2 ^ (p - 2)) (fun i =>
        let u := (2 ^ (p - 2) + i) + bv b * 2 ^ (p - 1)
        isFirstHit nt (apexStep (u + x1 * 2 ^ p)) (apexStep (u + x2 * 2 ^ p))) =
        goodExact t1 t2 false (p - 2) nt + goodExact t1 t2 true (p - 2) nt +
        goodExact (t1 ^^^ 1) (t2 ^^^ 1) false (p - 2) nt + goodExact (t1 ^^^ 1) (t2 ^^^ 1) true (p - 2) nt := by
      rw [h0, h1]; omega
    exact hsplit
  · -- Branch 2 (`dp = 1`): `d.testBit 0 = false`, so `t1.testBit 0 = t2.testBit 0`!
    intro hd0 _
    have ht0 : t1.testBit 0 = t2.testBit 0 := by
      simp only [d, Nat.testBit_xor] at hd0
      generalize t1.testBit 0 = a1 at hd0 ⊢; generalize t2.testBit 0 = a2 at hd0 ⊢
      revert hd0; cases a1 <;> cases a2 <;> decide
    rw [hge_step0, goodExact_sum_b (t1 >>> 1) (t2 >>> 1) (p - 1) nt (by omega)]
    rw [← countRange_apexStep_prefix (p - 1) (bv b + 2 * x1)
          (fun w' => isFirstHit nt (w' + (t1 >>> 1) * 2 ^ (p - 1)) (w' + (t2 >>> 1) * 2 ^ (p - 1)))]
    apply countRange_congr
    intro v hv
    have hpow_pm1 : 2 ^ (p - 1) = 2 * 2 ^ (p - 2) := by
      have : p - 1 = (p - 2) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      have : p = (p - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hsplit : ∀ x, (apexStep (x * 4 + bv b * 2)).testBit 0 = t1.testBit 0 →
        apexStep (v + bv b * 2 ^ (p - 1) + x * 2 ^ p) =
        (apexStep (v + (bv b + 2 * x1) * 2 ^ (p - 1))) % 2 ^ (p - 1) +
        ((apexStep (x * 4 + bv b * 2)) >>> 1) * 2 ^ (p - 1) := by
      intro x hx0
      apply Nat.eq_of_testBit_eq
      intro i
      have hmodlt : (apexStep (v + (bv b + 2 * x1) * 2 ^ (p - 1))) % 2 ^ (p - 1) < 2 ^ (p - 1) :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have heq1 : v + (bv b + 2 * x1) * 2 ^ (p - 1) = v + bv b * 2 ^ (p - 1) + x1 * 2 ^ p := by
        have h1 : (bv b + 2 * x1) * 2 ^ (p - 1) = bv b * 2 ^ (p - 1) + x1 * (2 * 2 ^ (p - 1)) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 x1]
        rw [h1, ← hpow_p]; omega
      rw [hT_bits v x hv i, testBit_add_mul_two_pow _ _ (p - 1) i hmodlt]
      by_cases hlt : i < p - 2
      · simp only [hlt, show i < p - 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
        rw [heq1, testBit_apexStep, testBit_apexStep]
        have hu : v + bv b * 2 ^ (p - 1) < 2 ^ p := by
          have hmul : bv b * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by cases b <;> simp [bv]
          omega
        rw [testBit_add_mul_two_pow _ x p i hu, testBit_add_mul_two_pow _ x1 p i hu,
            testBit_add_mul_two_pow _ x p (i + 1) hu, testBit_add_mul_two_pow _ x1 p (i + 1) hu,
            testBit_add_mul_two_pow _ x p (i + 2) hu, testBit_add_mul_two_pow _ x1 p (i + 2) hu]
        simp only [show i < p by omega, show i + 1 < p by omega, show i + 2 < p by omega, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = p - 2
        · subst heq
          simp only [↓reduceIte, show p - 2 < p - 1 by omega, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
          rw [heq1, hT_bits v x1 hv (p - 2)]
          simp only [Nat.lt_irrefl, ↓reduceIte, hx0]
          rfl
        · simp only [heq, show ¬ (i < p - 1) by omega, ↓reduceIte, Nat.testBit_shiftRight]
          congr 1; omega
    have h1' := hsplit x1 rfl
    have h2' := hsplit x2 ht0.symm
    dsimp only
    rw [h1', h2']
  · -- Branch 3 (`dp = 0`): `d.testBit 0 = false` AND `d.testBit 1 = false`, so `t1` and `t2` agree on bits `0` and `1`!
    intro hd0 hd1
    have ht0 : t1.testBit 0 = t2.testBit 0 := by
      simp only [d, Nat.testBit_xor] at hd0
      generalize t1.testBit 0 = a1 at hd0 ⊢; generalize t2.testBit 0 = a2 at hd0 ⊢
      revert hd0; cases a1 <;> cases a2 <;> decide
    have ht1 : t1.testBit 1 = t2.testBit 1 := by
      simp only [d, Nat.testBit_xor] at hd1
      generalize t1.testBit 1 = a1 at hd1 ⊢; generalize t2.testBit 1 = a2 at hd1 ⊢
      revert hd1; cases a1 <;> cases a2 <;> decide
    rw [hge_step0]
    simp only [goodExact, hp0, ↓reduceIte]
    rw [← countRange_apexStep_prefix (p - 1) (bv b + 2 * x1)
          (fun w' =>
            let u' := w' + bv (t1.testBit 1) * 2 ^ (p - 1)
            isFirstHit nt (u' + (t1 >>> 2) * 2 ^ p) (u' + (t2 >>> 2) * 2 ^ p))]
    apply countRange_congr
    intro v hv
    have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
      have : p = (p - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hsplit : ∀ x,
        (apexStep (x * 4 + bv b * 2)).testBit 0 = t1.testBit 0 →
        (apexStep (x * 4 + bv b * 2)).testBit 1 = t1.testBit 1 →
        apexStep (v + bv b * 2 ^ (p - 1) + x * 2 ^ p) =
        ((apexStep (v + (bv b + 2 * x1) * 2 ^ (p - 1))) % 2 ^ (p - 1) +
         bv (t1.testBit 1) * 2 ^ (p - 1)) + ((apexStep (x * 4 + bv b * 2)) >>> 2) * 2 ^ p := by
      intro x hx0 hx1
      apply Nat.eq_of_testBit_eq
      intro i
      have hmodlt : (apexStep (v + (bv b + 2 * x1) * 2 ^ (p - 1))) % 2 ^ (p - 1) < 2 ^ (p - 1) :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have hult : (apexStep (v + (bv b + 2 * x1) * 2 ^ (p - 1))) % 2 ^ (p - 1) +
          bv (t1.testBit 1) * 2 ^ (p - 1) < 2 ^ p := by
        have hmul : bv (t1.testBit 1) * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by cases t1.testBit 1 <;> simp [bv]
        omega
      have heq1 : v + (bv b + 2 * x1) * 2 ^ (p - 1) = v + bv b * 2 ^ (p - 1) + x1 * 2 ^ p := by
        have h1 : (bv b + 2 * x1) * 2 ^ (p - 1) = bv b * 2 ^ (p - 1) + x1 * (2 * 2 ^ (p - 1)) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 x1]
        rw [h1, ← hpow_p]; omega
      rw [hT_bits v x hv i, testBit_add_mul_two_pow _ _ p i hult]
      by_cases hlt : i < p - 2
      · simp only [hlt, show i < p by omega, ↓reduceIte]
        rw [testBit_add_mul_two_pow _ _ (p - 1) i hmodlt]
        simp only [show i < p - 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
        rw [heq1, testBit_apexStep, testBit_apexStep]
        have hu : v + bv b * 2 ^ (p - 1) < 2 ^ p := by
          have hmul : bv b * 2 ^ (p - 1) ≤ 2 ^ (p - 1) := by cases b <;> simp [bv]
          omega
        rw [testBit_add_mul_two_pow _ x p i hu, testBit_add_mul_two_pow _ x1 p i hu,
            testBit_add_mul_two_pow _ x p (i + 1) hu, testBit_add_mul_two_pow _ x1 p (i + 1) hu,
            testBit_add_mul_two_pow _ x p (i + 2) hu, testBit_add_mul_two_pow _ x1 p (i + 2) hu]
        simp only [show i < p by omega, show i + 1 < p by omega, show i + 2 < p by omega, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        by_cases heq0 : i = p - 2
        · subst heq0
          simp only [↓reduceIte, show p - 2 < p by omega]
          rw [testBit_add_mul_two_pow _ _ (p - 1) (p - 2) hmodlt]
          simp only [show p - 2 < p - 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and]
          rw [heq1, hT_bits v x1 hv (p - 2)]
          simp only [Nat.lt_irrefl, ↓reduceIte, hx0]
          rfl
        · simp only [heq0, ↓reduceIte]
          by_cases heq1' : i = p - 1
          · subst heq1'
            simp only [show p - 1 < p by omega, ↓reduceIte]
            rw [testBit_add_mul_two_pow _ _ (p - 1) (p - 1) hmodlt]
            simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
            have s1 : p - 1 - (p - 2) = 1 := by omega
            rw [s1, hx1]
            cases t1.testBit 1 <;> decide
          · simp only [show ¬ (i < p) by omega, ↓reduceIte, Nat.testBit_shiftRight]
            congr 1; omega
    have h1' := hsplit x1 rfl rfl
    have h2' := hsplit x2 ht0.symm ht1.symm
    rw [h1', h2']


/-! ## Section 5: Binomial First-Hit Lower Bound -/

/-- Exact `W = 2` universal lower bound helper: `goodW2 x1 x2 b p nt` is bounded below by `B`
if `∀ h1 h2, B ≤ goodExact (x1 + 4 * h1) (x2 + 4 * h2) b p nt`. -/
def LBW2 (x1 x2 : Nat) (b : Bool) (p nt B : Nat) : Prop :=
  ∀ h1 h2 : Nat, B ≤ goodExact (x1 + 4 * h1) (x2 + 4 * h2) b p nt

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

theorem binom_succ_right_eq : ∀ n k, binom n (k + 1) * (k + 1) = binom n k * (n - k)
  | 0, _ => by simp [binom]
  | n + 1, 0 => by
    have ih := binom_succ_right_eq n 0
    simp only [binom_zero_right, Nat.one_mul, Nat.sub_zero] at ih ⊢
    simp only [binom, binom_zero_right]; omega
  | n + 1, k + 1 => by
    by_cases hkn : n < k + 1
    · have h1 : binom (n + 1) (k + 2) = 0 := binom_eq_zero_of_lt _ _ (by omega)
      have h2 : n + 1 - (k + 1) = 0 := by omega
      rw [h1, h2, Nat.zero_mul, Nat.mul_zero]
    · have ih1 := binom_succ_right_eq n k
      have ih2 := binom_succ_right_eq n (k + 1)
      simp only [binom]
      rw [Nat.add_mul, ih2]
      have h1 : binom n (k + 1) * (k + 2) = binom n (k + 1) * (k + 1) + binom n (k + 1) := by
        rw [Nat.mul_succ]
      have h2 : (binom n k + binom n (k + 1)) * (n + 1 - (k + 1)) =
          binom n k * (n - k) + binom n (k + 1) * (n - k) := by
        have : n + 1 - (k + 1) = n - k := by omega
        rw [this, Nat.add_mul]
      have h3 : binom n (k + 1) * (n - k) = binom n (k + 1) * (n - (k + 1)) + binom n (k + 1) := by
        have : n - k = (n - (k + 1)) + 1 := by omega
        rw [this, Nat.mul_succ]
      rw [h1, ih1, h2, h3]; omega

/-- Binomial recurrence lower-bound functions `aBin`, `bBin`, `cBin`. -/
def aBin (j r : Nat) : Nat :=
  if j < 2 * r then 0 else 2 ^ j * binom (j - 2 * r) r

def bBin (j r : Nat) : Nat :=
  if j + 2 < 2 * r then 0 else 2 ^ j * binom (j + 2 - 2 * r) r

def cBin (j r : Nat) : Nat :=
  if r = 0 then 0 else if j + 2 < 2 * r then 0 else 2 ^ j * binom (j + 2 - 2 * r) (r - 1)

theorem choose_convex (m r : Nat) (hm : 1 ≤ m) :
    binom (m - 1) r + binom (m + 1) r ≥ 2 * binom m r := by
  -- Proof: `C(m+1, r) - C(m, r) = C(m, r-1) ≥ C(m-1, r-1) = C(m, r) - C(m-1, r)`!
  cases r with
  | zero => simp [binom_zero_right]
  | succ r =>
    have h1 : binom (m + 1) (r + 1) = binom m r + binom m (r + 1) := by
      rw [binom_succ_succ, Nat.add_comm]
    have h2 : binom m (r + 1) = binom (m - 1) r + binom (m - 1) (r + 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h2' := binom_succ_succ (m - 1) r
      rw [← hm1] at h2'
      exact h2'
    have hmono : binom (m - 1) r ≤ binom m r := by
      have hm1 : m = (m - 1) + 1 := by omega
      cases r with
      | zero => simp [binom_zero_right]
      | succ r' =>
        have h' := binom_succ_succ (m - 1) r'
        rw [← hm1] at h'
        omega
    omega

theorem aBin_step (j r : Nat) (hj : 1 ≤ j) :
    aBin j r ≤ aBin (j - 1) r + bBin (j - 1) r := by
  simp only [aBin, bBin]
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  by_cases h1 : j < 2 * r
  · rw [ite_eq_left h1]; exact Nat.zero_le _
  · rw [ite_eq_right h1]
    have h2 : ¬ (j - 1 + 2 < 2 * r) := by omega
    rw [ite_eq_right h2]
    by_cases h3 : j - 1 < 2 * r
    · -- `j = 2 * r`, so `j - 2 * r = 0`, `j - 1 + 2 - 2 * r = 1`:
      have hjr : j = 2 * r := by omega
      have e0 : j - 2 * r = 0 := by omega
      have e1 : j - 1 + 2 - 2 * r = 1 := by omega
      rw [ite_eq_left h3, Nat.zero_add, e0, e1, hpow]
      cases r with
      | zero => omega
      | succ r' => simp [binom]
    · rw [ite_eq_right h3, hpow]
      have hconv := choose_convex (j - 2 * r) r (by omega)
      have e1 : j - 1 - 2 * r = (j - 2 * r) - 1 := by omega
      have e2 : j - 1 + 2 - 2 * r = (j - 2 * r) + 1 := by omega
      rw [e1, e2]
      have : 2 ^ (j - 1) * binom (j - 2 * r - 1) r + 2 ^ (j - 1) * binom (j - 2 * r + 1) r =
          2 ^ (j - 1) * (binom (j - 2 * r - 1) r + binom (j - 2 * r + 1) r) := by
        rw [Nat.mul_add]
      rw [this]
      calc 2 * 2 ^ (j - 1) * binom (j - 2 * r) r
          = 2 ^ (j - 1) * (2 * binom (j - 2 * r) r) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
        _ ≤ 2 ^ (j - 1) * (binom (j - 2 * r - 1) r + binom (j - 2 * r + 1) r) :=
            Nat.mul_le_mul_left _ hconv

theorem bBin_step (j r : Nat) (hj : 1 ≤ j) (hr : 1 ≤ r) :
    bBin j r ≤ 2 * bBin (j - 1) r + 2 * cBin (j - 1) r := by
  simp only [bBin, cBin]
  have hr0 : r ≠ 0 := by omega
  rw [ite_eq_right hr0]
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  by_cases h1 : j + 2 < 2 * r
  · rw [ite_eq_left h1]; exact Nat.zero_le _
  · rw [ite_eq_right h1]
    by_cases h2 : j - 1 + 2 < 2 * r
    · -- `j + 2 = 2 * r`, so `j + 2 - 2 * r = 0`, `C(0, r) = 0` since `r ≥ 1`!
      have e0 : j + 2 - 2 * r = 0 := by omega
      rw [e0]
      cases r with
      | zero => omega
      | succ r' => simp [binom]
    · simp only [h2, ↓reduceIte, hpow]
      have hpas : binom (j + 2 - 2 * r) r =
          binom (j - 1 + 2 - 2 * r) (r - 1) + binom (j - 1 + 2 - 2 * r) r := by
        have h1' : j + 2 - 2 * r = (j - 1 + 2 - 2 * r) + 1 := by omega
        have h2' : r = (r - 1) + 1 := by omega
        have hp' := binom_succ_succ (j - 1 + 2 - 2 * r) (r - 1)
        rw [← h1', ← h2'] at hp'
        exact hp'
      rw [hpas]
      have h_eq : 2 * 2 ^ (j - 1) * (binom (j - 1 + 2 - 2 * r) (r - 1) + binom (j - 1 + 2 - 2 * r) r) =
          2 * (2 ^ (j - 1) * binom (j - 1 + 2 - 2 * r) r) +
          2 * (2 ^ (j - 1) * binom (j - 1 + 2 - 2 * r) (r - 1)) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.add_comm]
      rw [h_eq]; exact Nat.le_refl _

theorem aBin_le_bBin (j r : Nat) : aBin j r ≤ bBin j r := by
  simp only [aBin, bBin]
  by_cases h1 : j < 2 * r
  · rw [ite_eq_left h1]; exact Nat.zero_le _
  · rw [ite_eq_right h1, ite_eq_right (by omega)]
    apply Nat.mul_le_mul_left
    have hstep : ∀ n, binom n r ≤ binom (n + 1) r := by
      intro n; cases r with | zero => simp [binom_zero_right] | succ r' => rw [binom_succ_succ]; omega
    have h2 : j + 2 - 2 * r = (j - 2 * r) + 1 + 1 := by omega
    rw [h2]
    exact Nat.le_trans (hstep (j - 2 * r)) (hstep ((j - 2 * r) + 1))

theorem cBin_eq_aBin (j r : Nat) (hr : 1 ≤ r) : cBin j r = aBin j (r - 1) := by
  simp only [cBin, aBin]
  have hr0 : r ≠ 0 := by omega
  rw [ite_eq_right hr0]
  have hiff : (j + 2 < 2 * r) ↔ (j < 2 * (r - 1)) := by omega
  by_cases h : j + 2 < 2 * r
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    congr 2; omega

theorem testBit_mod_pow (x k i : Nat) :
    (x % 2 ^ k).testBit i = if i < k then x.testBit i else false := by
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

theorem testBit_mod_4 (x i : Nat) : (x % 4).testBit i = if i < 2 then x.testBit i else false :=
  testBit_mod_pow x 2 i

theorem testBit_mod_8 (x i : Nat) : (x % 8).testBit i = if i < 3 then x.testBit i else false :=
  testBit_mod_pow x 3 i

theorem testBit_mod_16 (x i : Nat) : (x % 16).testBit i = if i < 4 then x.testBit i else false :=
  testBit_mod_pow x 4 i

theorem testBit_mod_32 (x i : Nat) : (x % 32).testBit i = if i < 5 then x.testBit i else false :=
  testBit_mod_pow x 5 i

theorem testBit_mod_64 (x i : Nat) : (x % 64).testBit i = if i < 6 then x.testBit i else false :=
  testBit_mod_pow x 6 i

theorem testBit_mod_128 (x i : Nat) : (x % 128).testBit i = if i < 7 then x.testBit i else false :=
  testBit_mod_pow x 7 i

private theorem xor_one_mod4 (t q r : Nat) (hr : r < 4) (h : t = r + 4 * q) :
    t ^^^ 1 = (r ^^^ 1) + 4 * q := by
  have hr1 : r ^^^ 1 < 4 := by
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  apply Nat.eq_of_testBit_eq; intro i
  have e1 : t = r + q * 2 ^ 2 := by omega
  have e2 : (r ^^^ 1) + 4 * q = (r ^^^ 1) + q * 2 ^ 2 := by omega
  rw [Nat.testBit_xor, e1, e2,
      testBit_add_mul_two_pow r q 2 i hr,
      testBit_add_mul_two_pow (r ^^^ 1) q 2 i hr1]
  by_cases hi : i < 2
  · simp only [hi, ↓reduceIte, Nat.testBit_xor]
  · simp only [hi, ↓reduceIte]
    have h1lt : (1 : Nat).testBit i = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    rw [h1lt, Bool.xor_false]

/-- Helper: `W = 2` one-step transition verifier for `goodExact_step`! -/
theorem goodW2_step_S00_S10_0 (p nt : Nat) (hp : 2 ≤ p) (x1 : Nat) (hx1 : x1 = 1 ∨ x1 = 3)
    (B_a B_b : Nat)
    (h10 : LBW2 3 0 false (p - 2) nt B_a)
    (h01 : LBW2 1 2 false (p - 2) nt B_b) :
    LBW2 x1 0 false p (nt + 1) (B_a + B_b) := by
  intro h1 h2
  have hstep := goodExact_step (x1 + 4 * h1) (0 + 4 * h2) false p nt hp
  let t1 := apexStep ((x1 + 4 * h1) * 4 + bv false * 2)
  let t2 := apexStep ((0 + 4 * h2) * 4 + bv false * 2)
  have hmod : ∀ u1 u2 : Nat,
      (apexStep ((x1 + 4 * u1) * 4 + bv false * 2)) % 4 = (apexStep (x1 * 4)) % 4 ∧
      (apexStep ((0 + 4 * u2) * 4 + bv false * 2)) % 4 = 0 := by
    intro u1 u2
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_4, testBit_mod_4]
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, testBit_apexStep]
        have heq : (x1 + 4 * u1) * 4 + bv false * 2 = x1 * 4 + u1 * 2 ^ 4 := by simp [bv]; omega
        have hxlt : x1 * 4 < 2 ^ 4 := by rcases hx1 with rfl | rfl <;> decide
        rw [heq,
            testBit_add_mul_two_pow _ u1 4 i hxlt,
            testBit_add_mul_two_pow _ u1 4 (i + 1) hxlt,
            testBit_add_mul_two_pow _ u1 4 (i + 2) hxlt]
        simp only [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_4, Nat.zero_testBit]
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, testBit_apexStep]
        have heq : (0 + 4 * u2) * 4 + bv false * 2 = 0 + u2 * 2 ^ 4 := by simp [bv]; omega
        rw [heq,
            testBit_add_mul_two_pow 0 u2 4 i (by decide),
            testBit_add_mul_two_pow 0 u2 4 (i + 1) (by decide),
            testBit_add_mul_two_pow 0 u2 4 (i + 2) (by decide)]
        simp [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega]
      · simp only [hi, ↓reduceIte]
  have hm := hmod h1 h2
  have ht1mod : t1 % 4 = 3 := by
    rw [hm.1]; rcases hx1 with rfl | rfl <;> decide
  have ht2mod : t2 % 4 = 0 := hm.2
  have hd0 : (t1 ^^^ t2).testBit 0 = true := by
    have h1' : t1.testBit 0 = (t1 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    have h2' : t2.testBit 0 = (t2 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    rw [Nat.testBit_xor, h1', h2', ht1mod, ht2mod]; decide
  have hge := hstep.1 hd0
  -- Term `c = 0`: `(t1 % 4, t2 % 4) = (3, 0)` ⇒ `B_a`; Term `c = 1`: `((t1^^^1) % 4, (t2^^^1) % 4) = (2, 1)` ⇒ swaps to `(1, 2)` ⇒ `B_b`!
  have ht1_eq : t1 = 3 + 4 * (t1 / 4) := by omega
  have ht2_eq : t2 = 0 + 4 * (t2 / 4) := by omega
  have ht1x_eq : t1 ^^^ 1 = 2 + 4 * (t1 / 4) := xor_one_mod4 t1 (t1 / 4) 3 (by decide) ht1_eq
  have ht2x_eq : t2 ^^^ 1 = 1 + 4 * (t2 / 4) := xor_one_mod4 t2 (t2 / 4) 0 (by decide) ht2_eq
  have hA := h10 (t1 / 4) (t2 / 4)
  have hB := h01 (t2 / 4) (t1 / 4)
  rw [← ht1_eq, ← ht2_eq] at hA
  rw [← ht2x_eq, ← ht1x_eq, goodExact_symm] at hB
  dsimp only [t1, t2] at hge hA hB
  omega

theorem goodW2_step_S01_S11_0 (p nt : Nat) (hp : 2 ≤ p) (x1 : Nat) (hx1 : x1 = 1 ∨ x1 = 3)
    (B_b B_c : Nat)
    (h11_0 : LBW2 3 2 false (p - 2) nt B_b)
    (h11_1 : LBW2 3 2 true (p - 2) nt B_c) :
    LBW2 x1 2 false p (nt + 1) (2 * B_b + 2 * B_c) := by
  intro h1 h2
  have hstep := goodExact_step (x1 + 4 * h1) (2 + 4 * h2) false p nt hp
  let t1 := apexStep ((x1 + 4 * h1) * 4 + bv false * 2)
  let t2 := apexStep ((2 + 4 * h2) * 4 + bv false * 2)
  have ht1mod : t1 % 4 = 3 := by
    have h1' : (apexStep ((x1 + 4 * h1) * 4 + bv false * 2)) % 4 = (apexStep (x1 * 4)) % 4 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_4, testBit_mod_4]
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, testBit_apexStep]
        have heq : (x1 + 4 * h1) * 4 + bv false * 2 = x1 * 4 + h1 * 2 ^ 4 := by simp [bv]; omega
        have hxlt : x1 * 4 < 2 ^ 4 := by rcases hx1 with rfl | rfl <;> decide
        rw [heq,
            testBit_add_mul_two_pow _ h1 4 i hxlt,
            testBit_add_mul_two_pow _ h1 4 (i + 1) hxlt,
            testBit_add_mul_two_pow _ h1 4 (i + 2) hxlt]
        simp only [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    rw [h1']; rcases hx1 with rfl | rfl <;> decide
  have ht2mod : t2 % 4 = 2 := by
    have h2' : (apexStep ((2 + 4 * h2) * 4 + bv false * 2)) % 4 = (apexStep (2 * 4)) % 4 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_4, testBit_mod_4]
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, testBit_apexStep]
        have heq : (2 + 4 * h2) * 4 + bv false * 2 = 8 + h2 * 2 ^ 4 := by simp [bv]; omega
        rw [heq,
            testBit_add_mul_two_pow 8 h2 4 i (by decide),
            testBit_add_mul_two_pow 8 h2 4 (i + 1) (by decide),
            testBit_add_mul_two_pow 8 h2 4 (i + 2) (by decide)]
        simp only [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    rw [h2']; decide
  have hd0 : (t1 ^^^ t2).testBit 0 = true := by
    have h1' : t1.testBit 0 = (t1 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    have h2' : t2.testBit 0 = (t2 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    rw [Nat.testBit_xor, h1', h2', ht1mod, ht2mod]; decide
  have hge := hstep.1 hd0
  have ht1_eq : t1 = 3 + 4 * (t1 / 4) := by omega
  have ht2_eq : t2 = 2 + 4 * (t2 / 4) := by omega
  have ht1x_eq : t1 ^^^ 1 = 2 + 4 * (t1 / 4) := xor_one_mod4 t1 (t1 / 4) 3 (by decide) ht1_eq
  have ht2x_eq : t2 ^^^ 1 = 3 + 4 * (t2 / 4) := xor_one_mod4 t2 (t2 / 4) 2 (by decide) ht2_eq
  have b1 := h11_0 (t1 / 4) (t2 / 4); rw [← ht1_eq, ← ht2_eq] at b1
  have c1 := h11_1 (t1 / 4) (t2 / 4); rw [← ht1_eq, ← ht2_eq] at c1
  have b2 := h11_0 (t2 / 4) (t1 / 4); rw [← ht2x_eq, ← ht1x_eq, goodExact_symm] at b2
  have c2 := h11_1 (t2 / 4) (t1 / 4); rw [← ht2x_eq, ← ht1x_eq, goodExact_symm] at c2
  dsimp only [t1, t2] at hge b1 c1 b2 c2
  omega

theorem goodW2_step_S11_1 (p nt : Nat) (hp : 2 ≤ p) (B : Nat)
    (h00 : LBW2 1 0 false p nt B) (h10 : LBW2 3 0 false p nt B)
    (h01 : LBW2 1 2 false p nt B) (h11 : LBW2 3 2 false p nt B) :
    LBW2 3 2 true p (nt + 1) B := by
  intro h1 h2
  have hstep := goodExact_step (3 + 4 * h1) (2 + 4 * h2) true p nt hp
  let t1 := apexStep ((3 + 4 * h1) * 4 + bv true * 2)
  let t2 := apexStep ((2 + 4 * h2) * 4 + bv true * 2)
  -- Compute low 4 bits of `t1` and `t2` as a function of `u1 = h1 % 4`, `u2 = h2 % 4`:
  have hmod16 : ∀ x h, (apexStep ((x + 4 * h) * 4 + 2)) % 16 = (apexStep ((x + 4 * (h % 4)) * 4 + 2)) % 16 := by
    intro x h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_mod_16, testBit_mod_16]
    by_cases hi : i < 4
    · simp only [hi, ↓reduceIte, testBit_apexStep]
      have heq : ∀ k < 6, ((x + 4 * h) * 4 + 2).testBit k = ((x + 4 * (h % 4)) * 4 + 2).testBit k := by
        intro k hk
        have h64 : ((x + 4 * h) * 4 + 2) % 64 = ((x + 4 * (h % 4)) * 4 + 2) % 64 := by omega
        have tb1 : ((x + 4 * h) * 4 + 2).testBit k = (((x + 4 * h) * 4 + 2) % 64).testBit k := by
          rw [testBit_mod_64]; simp [hk]
        have tb2 : ((x + 4 * (h % 4)) * 4 + 2).testBit k = (((x + 4 * (h % 4)) * 4 + 2) % 64).testBit k := by
          rw [testBit_mod_64]; simp [hk]
        rw [tb1, tb2, h64]
      rw [heq i (by omega), heq (i + 1) (by omega), heq (i + 2) (by omega)]
    · simp only [hi, ↓reduceIte]
  have ht1_16 : t1 % 16 = (apexStep ((3 + 4 * (h1 % 4)) * 4 + 2)) % 16 := hmod16 3 h1
  have ht2_16 : t2 % 16 = (apexStep ((2 + 4 * (h2 % 4)) * 4 + 2)) % 16 := hmod16 2 h2
  have hu1 : h1 % 4 = 0 ∨ h1 % 4 = 1 ∨ h1 % 4 = 2 ∨ h1 % 4 = 3 := by omega
  have hu2 : h2 % 4 = 0 ∨ h2 % 4 = 1 ∨ h2 % 4 = 2 ∨ h2 % 4 = 3 := by omega
  have hbits : t1.testBit 0 = true ∧ t2.testBit 0 = true ∧
      t1.testBit 1 = false ∧ t2.testBit 1 = false ∧
      ((t1 >>> 2) % 4 = 0 ∨ (t1 >>> 2) % 4 = 2) ∧
      ((t2 >>> 2) % 4 = 1 ∨ (t2 >>> 2) % 4 = 3) := by
    have htb : ∀ z k, k < 4 → z.testBit k = (z % 16).testBit k := fun z k hk => by
      rw [testBit_mod_16]; simp [hk]
    have hsh : ∀ z, (z >>> 2) % 4 = (z % 16) / 4 := fun z => by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [htb t1 0 (by omega), htb t2 0 (by omega), htb t1 1 (by omega), htb t2 1 (by omega),
        hsh t1, hsh t2, ht1_16, ht2_16]
    rcases hu1 with h1v | h1v | h1v | h1v <;> rcases hu2 with h2v | h2v | h2v | h2v <;>
      rw [h1v, h2v] <;> decide
  have hd0 : (t1 ^^^ t2).testBit 0 = false := by rw [Nat.testBit_xor, hbits.1, hbits.2.1]; rfl
  have hd1 : (t1 ^^^ t2).testBit 1 = false := by rw [Nat.testBit_xor, hbits.2.2.1, hbits.2.2.2.1]; rfl
  have hge := hstep.2.2 hd0 hd1
  rw [hbits.2.2.1] at hge
  rw [hge, goodExact_symm]
  rcases hbits.2.2.2.2.1 with hm1 | hm1 <;> rcases hbits.2.2.2.2.2 with hm2 | hm2
  · have e1 : t2 >>> 2 = 1 + 4 * ((t2 >>> 2) / 4) := by omega
    have e2 : t1 >>> 2 = 0 + 4 * ((t1 >>> 2) / 4) := by omega
    rw [e1, e2]; exact h00 _ _
  · have e1 : t2 >>> 2 = 3 + 4 * ((t2 >>> 2) / 4) := by omega
    have e2 : t1 >>> 2 = 0 + 4 * ((t1 >>> 2) / 4) := by omega
    rw [e1, e2]; exact h10 _ _
  · have e1 : t2 >>> 2 = 1 + 4 * ((t2 >>> 2) / 4) := by omega
    have e2 : t1 >>> 2 = 2 + 4 * ((t1 >>> 2) / 4) := by omega
    rw [e1, e2]; exact h01 _ _
  · have e1 : t2 >>> 2 = 3 + 4 * ((t2 >>> 2) / 4) := by omega
    have e2 : t1 >>> 2 = 2 + 4 * ((t1 >>> 2) / 4) := by omega
    rw [e1, e2]; exact h11 _ _

/-- Base cases of `goodExact` at `nt = 0` and `nt = 1` for `W = 2`. -/
theorem goodW2_base_nt0_p1 (x1 : Nat) (hx1 : x1 = 1 ∨ x1 = 3) :
    LBW2 x1 0 false 1 0 1 := by
  intro h1 h2
  simp only [goodExact, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.pow_zero, bv,
    Bool.false_eq_true, Nat.zero_mul, Nat.add_zero, countRange, Nat.zero_add, isFirstHit, Nat.pow_one]
  have hb0 : ∀ z, (2 * z).testBit 0 = false := fun z => by
    have hm : (2 * z) % 2 = 0 := by omega
    rw [Nat.testBit_zero, hm]; rfl
  have hb1 : ∀ z, (2 * z).testBit 1 = z.testBit 0 := fun z => by
    have : 2 * z = z <<< 1 := by rw [Nat.shiftLeft_eq]; omega
    rw [this, Nat.testBit_shiftLeft]; simp
  have hm2 : (4 * h2) % 2 = 0 := by omega
  have e2 : 4 * h2 * 2 = 2 * (4 * h2) := by omega
  rcases hx1 with rfl | rfl
  · have e1 : (1 + 4 * h1) * 2 = 2 * (1 + 4 * h1) := by omega
    have hm1 : (1 + 4 * h1) % 2 = 1 := by omega
    rw [e1, e2, hb0, hb0, hb1, hb1, Nat.testBit_zero, Nat.testBit_zero, hm1, hm2]; decide
  · have e3 : (3 + 4 * h1) * 2 = 2 * (3 + 4 * h1) := by omega
    have hm3 : (3 + 4 * h1) % 2 = 1 := by omega
    rw [e3, e2, hb0, hb0, hb1, hb1, Nat.testBit_zero, Nat.testBit_zero, hm3, hm2]; decide

theorem goodW2_base_nt1_p1_S11_1 : LBW2 3 2 true 1 1 1 := by
  intro h1 h2
  simp only [goodExact, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.pow_zero, bv,
    Nat.one_mul, Nat.zero_add, countRange, Nat.pow_one]
  have h1' : 1 + (3 + 4 * h1) * 2 = 7 + h1 * 8 := by omega
  have h2' : 1 + (2 + 4 * h2) * 2 = 5 + h2 * 8 := by omega
  have hmod : isFirstHit 1 (7 + h1 * 8) (5 + h2 * 8) =
      isFirstHit 1 (7 + (h1 % 2) * 8) (5 + (h2 % 2) * 8) := by
    apply isFirstHit_congr
    · intro i hi
      have h16 : (7 + h1 * 8) % 16 = (7 + (h1 % 2) * 8) % 16 := by omega
      have t1 : (7 + h1 * 8).testBit i = ((7 + h1 * 8) % 16).testBit i := by
        rw [testBit_mod_16]; simp [show i < 4 by omega]
      have t2 : (7 + (h1 % 2) * 8).testBit i = ((7 + (h1 % 2) * 8) % 16).testBit i := by
        rw [testBit_mod_16]; simp [show i < 4 by omega]
      rw [t1, t2, h16]
    · intro i hi
      have h16 : (5 + h2 * 8) % 16 = (5 + (h2 % 2) * 8) % 16 := by omega
      have t1 : (5 + h2 * 8).testBit i = ((5 + h2 * 8) % 16).testBit i := by
        rw [testBit_mod_16]; simp [show i < 4 by omega]
      have t2 : (5 + (h2 % 2) * 8).testBit i = ((5 + (h2 % 2) * 8) % 16).testBit i := by
        rw [testBit_mod_16]; simp [show i < 4 by omega]
      rw [t1, t2, h16]
  rw [h1', h2', hmod]
  have hm1 : h1 % 2 = 0 ∨ h1 % 2 = 1 := by omega
  have hm2 : h2 % 2 = 0 ∨ h2 % 2 = 1 := by omega
  rcases hm1 with h1v | h1v <;> rcases hm2 with h2v | h2v <;> rw [h1v, h2v] <;> decide

/-- Soundness of `(aBin, bBin, cBin)` against real `goodExact` for ALL `j, r : Nat`! -/
theorem binom_lb_goodW2 (nt : Nat) :
    ∀ j r, j + r = nt →
      LBW2 1 0 false (2 * j + 1) nt (aBin j r) ∧
      LBW2 3 0 false (2 * j + 1) nt (aBin j r) ∧
      LBW2 1 2 false (2 * j + 1) nt (bBin j r) ∧
      LBW2 3 2 false (2 * j + 1) nt (bBin j r) ∧
      LBW2 3 2 true  (2 * j + 1) nt (cBin j r) := by
  induction nt with
  | zero =>
    intro j r hjr
    have hj : j = 0 := by omega
    have hr : r = 0 := by omega
    subst hj; subst hr
    have ha : aBin 0 0 = 1 := rfl
    have hb : bBin 0 0 = 1 := rfl
    have hc : cBin 0 0 = 0 := rfl
    rw [ha, hb, hc]
    refine ⟨goodW2_base_nt0_p1 1 (Or.inl rfl), goodW2_base_nt0_p1 3 (Or.inr rfl), ?_, ?_, fun _ _ => Nat.zero_le _⟩
    · intro h1 h2
      simp only [goodExact, Nat.mul_zero, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
        Nat.pow_zero, bv, Bool.false_eq_true, Nat.zero_mul, Nat.add_zero, countRange, isFirstHit, Nat.pow_one]
      have e1 : (1 + 4 * h1) * 2 = 2 * (1 + 4 * h1) := by omega
      have e2 : (2 + 4 * h2) * 2 = 2 * (2 + 4 * h2) := by omega
      have hb0 : ∀ z, (2 * z).testBit 0 = false := fun z => by
        have hm : (2 * z) % 2 = 0 := by omega
        rw [Nat.testBit_zero, hm]; rfl
      have hb1 : ∀ z, (2 * z).testBit 1 = z.testBit 0 := fun z => by
        have : 2 * z = z <<< 1 := by rw [Nat.shiftLeft_eq]; omega
        rw [this, Nat.testBit_shiftLeft]; simp
      have hm1 : (1 + 4 * h1) % 2 = 1 := by omega
      have hm2 : (2 + 4 * h2) % 2 = 0 := by omega
      rw [e1, e2, hb0, hb0, hb1, hb1, Nat.testBit_zero, Nat.testBit_zero, hm1, hm2]; decide
    · intro h1 h2
      simp only [goodExact, Nat.mul_zero, Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
        Nat.pow_zero, bv, Bool.false_eq_true, Nat.zero_mul, Nat.add_zero, countRange, isFirstHit, Nat.pow_one]
      have e1 : (3 + 4 * h1) * 2 = 2 * (3 + 4 * h1) := by omega
      have e2 : (2 + 4 * h2) * 2 = 2 * (2 + 4 * h2) := by omega
      have hb0 : ∀ z, (2 * z).testBit 0 = false := fun z => by
        have hm : (2 * z) % 2 = 0 := by omega
        rw [Nat.testBit_zero, hm]; rfl
      have hb1 : ∀ z, (2 * z).testBit 1 = z.testBit 0 := fun z => by
        have : 2 * z = z <<< 1 := by rw [Nat.shiftLeft_eq]; omega
        rw [this, Nat.testBit_shiftLeft]; simp
      have hm1 : (3 + 4 * h1) % 2 = 1 := by omega
      have hm2 : (2 + 4 * h2) % 2 = 0 := by omega
      rw [e1, e2, hb0, hb0, hb1, hb1, Nat.testBit_zero, Nat.testBit_zero, hm1, hm2]; decide
  | succ nt ih =>
    intro j r hjr
    by_cases hj0 : j = 0
    · subst hj0
      have hr1 : r = nt + 1 := by omega
      by_cases hnt0 : nt = 0
      · subst hnt0
        have hr : r = 1 := by omega
        subst hr
        have ha : aBin 0 1 = 0 := rfl
        have hb : bBin 0 1 = 0 := by decide
        have hc : cBin 0 1 = 1 := by decide
        rw [ha, hb, hc]
        exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
               fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, goodW2_base_nt1_p1_S11_1⟩
      · have hr2 : 2 ≤ r := by omega
        have ha : aBin 0 r = 0 := by simp [aBin, show 0 < 2 * r by omega]
        have hb : bBin 0 r = 0 := by simp [bBin, show 0 + 2 < 2 * r by omega]
        have hc : cBin 0 r = 0 := by simp [cBin, show r ≠ 0 by omega, show 0 + 2 < 2 * r by omega]
        rw [ha, hb, hc]
        exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
               fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
    · have hj1 : 1 ≤ j := by omega
      have hp2 : 2 ≤ 2 * j + 1 := by omega
      have hsub : 2 * j + 1 - 2 = 2 * (j - 1) + 1 := by omega
      have hprev := ih (j - 1) r (by omega)
      have ha1 := goodW2_step_S00_S10_0 (2 * j + 1) nt hp2 1 (Or.inl rfl) (aBin (j - 1) r) (bBin (j - 1) r)
        (by rw [hsub]; exact hprev.2.1) (by rw [hsub]; exact hprev.2.2.1)
      have ha3 := goodW2_step_S00_S10_0 (2 * j + 1) nt hp2 3 (Or.inr rfl) (aBin (j - 1) r) (bBin (j - 1) r)
        (by rw [hsub]; exact hprev.2.1) (by rw [hsub]; exact hprev.2.2.1)
      have hb1 := goodW2_step_S01_S11_0 (2 * j + 1) nt hp2 1 (Or.inl rfl) (bBin (j - 1) r) (cBin (j - 1) r)
        (by rw [hsub]; exact hprev.2.2.2.1) (by rw [hsub]; exact hprev.2.2.2.2)
      have hb3 := goodW2_step_S01_S11_0 (2 * j + 1) nt hp2 3 (Or.inr rfl) (bBin (j - 1) r) (cBin (j - 1) r)
        (by rw [hsub]; exact hprev.2.2.2.1) (by rw [hsub]; exact hprev.2.2.2.2)
      have hstepA := aBin_step j r hj1
      refine ⟨fun h1 h2 => Nat.le_trans hstepA (ha1 h1 h2),
              fun h1 h2 => Nat.le_trans hstepA (ha3 h1 h2), ?_, ?_, ?_⟩
      · by_cases hr0 : r = 0
        · subst hr0
          have hb_eq : bBin j 0 = 2 * bBin (j - 1) 0 + 2 * cBin (j - 1) 0 := by
            simp only [bBin, cBin, Nat.mul_zero, Nat.sub_zero, binom_zero_right, Nat.mul_one,
              ↓reduceIte, Nat.not_lt_zero]
            have : 2 ^ j = 2 * 2 ^ (j - 1) := by
              have : j = (j - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
            omega
          exact fun h1 h2 => Nat.le_trans (Nat.le_of_eq hb_eq) (hb1 h1 h2)
        · exact fun h1 h2 => Nat.le_trans (bBin_step j r hj1 (by omega)) (hb1 h1 h2)
      · by_cases hr0 : r = 0
        · subst hr0
          have hb_eq : bBin j 0 = 2 * bBin (j - 1) 0 + 2 * cBin (j - 1) 0 := by
            simp only [bBin, cBin, Nat.mul_zero, Nat.sub_zero, binom_zero_right, Nat.mul_one,
              ↓reduceIte, Nat.not_lt_zero]
            have : 2 ^ j = 2 * 2 ^ (j - 1) := by
              have : j = (j - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
            omega
          exact fun h1 h2 => Nat.le_trans (Nat.le_of_eq hb_eq) (hb3 h1 h2)
        · exact fun h1 h2 => Nat.le_trans (bBin_step j r hj1 (by omega)) (hb3 h1 h2)
      · by_cases hr0 : r = 0
        · subst hr0; simp [cBin]; exact fun _ _ => Nat.zero_le _
        · have hprev_r := ih j (r - 1) (by omega)
          rw [cBin_eq_aBin j r (by omega)]
          exact goodW2_step_S11_1 (2 * j + 1) nt hp2 (aBin j (r - 1))
            hprev_r.1 hprev_r.2.1
            (fun h1 h2 => Nat.le_trans (aBin_le_bBin j (r - 1)) (hprev_r.2.2.1 h1 h2))
            (fun h1 h2 => Nat.le_trans (aBin_le_bBin j (r - 1)) (hprev_r.2.2.2.1 h1 h2))

/-- Elementary binomial lower bound `(5*r + 1) * C(5*r, r) * 4^(4*r) ≥ 5^(5*r)` (from max term of `(1 + 4)^{5r}`!). -/
theorem binom_5r_lb (r : Nat) :
    (5 * r + 1) * binom (5 * r) r * 4 ^ (4 * r) ≥ 5 ^ (5 * r) := by
  -- Prove `5^(5r) = ∑_{i=0}^{5r} C(5r, i) * 4^(5r - i)` and every term `≤ C(5r, r) * 4^(4r)`!
  have hterm_le : ∀ i ≤ 5 * r, binom (5 * r) i * 4 ^ (5 * r - i) ≤ binom (5 * r) r * 4 ^ (4 * r) := by
    intro i hi
    -- Prove monotonicity up to `r` and anti-monotonicity from `r` to `5*r`!
    have hup : ∀ k, k < r → binom (5 * r) k * 4 ^ (5 * r - k) ≤ binom (5 * r) (k + 1) * 4 ^ (5 * r - (k + 1)) := by
      intro k hk
      have hpow : 4 ^ (5 * r - k) = 4 * 4 ^ (5 * r - (k + 1)) := by
        have : 5 * r - k = (5 * r - (k + 1)) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      -- Need `4 * C(5r, k) ≤ C(5r, k+1)` i.e. `4 * (k + 1) * C(5r, k) ≤ (5r - k) * C(5r, k)` since `4*(k+1) ≤ 5r - k`!
      have hchoose : (k + 1) * binom (5 * r) (k + 1) = (5 * r - k) * binom (5 * r) k := by
        rw [Nat.mul_comm (k + 1), binom_succ_right_eq, Nat.mul_comm]
      have hineq : 4 * (k + 1) ≤ 5 * r - k := by omega
      have hmul : (k + 1) * (4 * binom (5 * r) k) ≤ (k + 1) * binom (5 * r) (k + 1) := by
        rw [hchoose]
        have : (k + 1) * (4 * binom (5 * r) k) = (4 * (k + 1)) * binom (5 * r) k := by
          rw [Nat.mul_left_comm (k + 1) 4, Nat.mul_assoc]
        rw [this]
        exact Nat.mul_le_mul_right _ hineq
      have h4le : 4 * binom (5 * r) k ≤ binom (5 * r) (k + 1) :=
        Nat.le_of_mul_le_mul_left hmul (by omega)
      calc binom (5 * r) k * (4 * 4 ^ (5 * r - (k + 1)))
          = (4 * binom (5 * r) k) * 4 ^ (5 * r - (k + 1)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (binom (5 * r) k) 4]
        _ ≤ binom (5 * r) (k + 1) * 4 ^ (5 * r - (k + 1)) := Nat.mul_le_mul_right _ h4le
    have hdown : ∀ k, r ≤ k → k < 5 * r →
        binom (5 * r) (k + 1) * 4 ^ (5 * r - (k + 1)) ≤ binom (5 * r) k * 4 ^ (5 * r - k) := by
      intro k hkr hklt
      have hpow : 4 ^ (5 * r - k) = 4 * 4 ^ (5 * r - (k + 1)) := by
        have : 5 * r - k = (5 * r - (k + 1)) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hchoose : (k + 1) * binom (5 * r) (k + 1) = (5 * r - k) * binom (5 * r) k := by
        rw [Nat.mul_comm (k + 1), binom_succ_right_eq, Nat.mul_comm]
      have hineq : 5 * r - k ≤ 4 * (k + 1) := by omega
      have hmul : (k + 1) * binom (5 * r) (k + 1) ≤ (k + 1) * (4 * binom (5 * r) k) := by
        rw [hchoose]
        have : (k + 1) * (4 * binom (5 * r) k) = (4 * (k + 1)) * binom (5 * r) k := by
          rw [Nat.mul_left_comm (k + 1) 4, Nat.mul_assoc]
        rw [this]
        exact Nat.mul_le_mul_right _ hineq
      have hle4 : binom (5 * r) (k + 1) ≤ 4 * binom (5 * r) k :=
        Nat.le_of_mul_le_mul_left hmul (by omega)
      calc binom (5 * r) (k + 1) * 4 ^ (5 * r - (k + 1))
          ≤ (4 * binom (5 * r) k) * 4 ^ (5 * r - (k + 1)) := Nat.mul_le_mul_right _ hle4
        _ = binom (5 * r) k * (4 * 4 ^ (5 * r - (k + 1))) := by rw [Nat.mul_comm 4, Nat.mul_assoc]
    by_cases hir : i ≤ r
    · -- Induction from `i` up to `r`:
      have hwalk : ∀ d, i + d ≤ r →
          binom (5 * r) i * 4 ^ (5 * r - i) ≤ binom (5 * r) (i + d) * 4 ^ (5 * r - (i + d)) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          exact Nat.le_trans (ihd (by omega)) (hup (i + d) (by omega))
      have hres := hwalk (r - i) (by omega)
      have e1 : i + (r - i) = r := by omega
      have e2 : 5 * r - r = 4 * r := by omega
      rw [e1, e2] at hres; exact hres
    · -- Induction from `r` up to `i`:
      have hwalk : ∀ d, r + d ≤ 5 * r →
          binom (5 * r) (r + d) * 4 ^ (5 * r - (r + d)) ≤ binom (5 * r) r * 4 ^ (4 * r) := by
        intro d hd
        induction d with
        | zero =>
          have e : 5 * r - (r + 0) = 4 * r := by omega
          rw [e]; exact Nat.le_refl _
        | succ d ihd =>
          exact Nat.le_trans (hdown (r + d) (by omega) (by omega)) (ihd (by omega))
      have hres := hwalk (i - r) (by omega)
      have e1 : r + (i - r) = i := by omega
      rw [e1] at hres; exact hres
  -- Binomial theorem `(1 + 4)^n = ∑_{i=0}^n C(n, i) * 4^(n - i)`:
  have hbinom : ∀ n, sumRangeNat (n + 1) (fun i => binom n i * 4 ^ (n - i)) = 5 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      -- `5^(n+1) = (1 + 4) * ∑_{i=0}^n C(n, i) * 4^(n - i)`:
      rw [Nat.pow_succ, ← ih]
      have hsplit : sumRangeNat (n + 2) (fun i => binom (n + 1) i * 4 ^ (n + 1 - i)) =
          binom (n + 1) 0 * 4 ^ (n + 1) +
          sumRangeNat (n + 1) (fun j => binom (n + 1) (j + 1) * 4 ^ (n - j)) := by
        clear ih
        suffices ∀ m (f : Nat → Nat), sumRangeNat (m + 1) f = f 0 + sumRangeNat m (fun j => f (j + 1)) by
          have := this (n + 1) (fun i => binom (n + 1) i * 4 ^ (n + 1 - i))
          simpa using this
        intro m f
        induction m with
        | zero => simp [sumRangeNat]
        | succ m ihm =>
          change sumRangeNat (m + 1) f + f (m + 1) = f 0 + (sumRangeNat m (fun j => f (j + 1)) + f (m + 1))
          rw [ihm]; omega
      rw [hsplit]
      have hpas : sumRangeNat (n + 1) (fun j => binom (n + 1) (j + 1) * 4 ^ (n - j)) =
          sumRangeNat (n + 1) (fun j => binom n j * 4 ^ (n - j)) +
          sumRangeNat (n + 1) (fun j => binom n (j + 1) * 4 ^ (n - j)) := by
        rw [← sumRangeNat_add_fn]
        apply sumRangeNat_congr
        intro j _
        rw [binom_succ_succ, Nat.add_mul]
      rw [hpas]
      have h4 : 4 * sumRangeNat (n + 1) (fun i => binom n i * 4 ^ (n - i)) =
          binom (n + 1) 0 * 4 ^ (n + 1) +
          sumRangeNat (n + 1) (fun j => binom n (j + 1) * 4 ^ (n - j)) := by
        have h0 : sumRangeNat (n + 1) (fun i => binom n i * 4 ^ (n - i)) =
            binom n 0 * 4 ^ n + sumRangeNat n (fun j => binom n (j + 1) * 4 ^ (n - (j + 1))) := by
          clear ih hsplit hpas
          suffices ∀ m (f : Nat → Nat), sumRangeNat (m + 1) f = f 0 + sumRangeNat m (fun j => f (j + 1)) by
            have := this n (fun i => binom n i * 4 ^ (n - i))
            simpa using this
          intro m f
          induction m with
          | zero => simp [sumRangeNat]
          | succ m ihm =>
          change sumRangeNat (m + 1) f + f (m + 1) = f 0 + (sumRangeNat m (fun j => f (j + 1)) + f (m + 1))
          rw [ihm]; omega
        rw [h0, Nat.mul_add]
        have hlast : sumRangeNat (n + 1) (fun j => binom n (j + 1) * 4 ^ (n - j)) =
            sumRangeNat n (fun j => binom n (j + 1) * 4 ^ (n - j)) := by
          simp [sumRangeNat, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
        rw [hlast]
        have hmul4 : 4 * sumRangeNat n (fun j => binom n (j + 1) * 4 ^ (n - (j + 1))) =
            sumRangeNat n (fun j => binom n (j + 1) * 4 ^ (n - j)) := by
          have hdist : ∀ m (g : Nat → Nat), 4 * sumRangeNat m g = sumRangeNat m (fun j => 4 * g j) := by
            intro m g; induction m with | zero => rfl | succ m ihm => simp [sumRangeNat, Nat.mul_add, ihm]
          rw [hdist]
          apply sumRangeNat_congr
          intro j hj
          have hpow : 4 ^ (n - j) = 4 * 4 ^ (n - (j + 1)) := by
            have : n - j = (n - (j + 1)) + 1 := by omega
            conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_left_comm 4]
        rw [hmul4]
        simp only [binom_zero_right, Nat.one_mul, Nat.pow_succ]
        omega
      omega
  have hsum_le := sumRangeNat_le_mul_max (5 * r + 1) (binom (5 * r) r * 4 ^ (4 * r))
    (fun i => binom (5 * r) i * 4 ^ (5 * r - i)) (fun i hi => hterm_le i (by omega))
  rw [hbinom (5 * r)] at hsum_le
  rw [Nat.mul_assoc]
  exact hsum_le


/-! ## Section 6: Width-2 Four-Variable Collapse Engine -/

/-- Exact 6-function `W = 2` pure-`ℕ` recurrence `(A, B, C, D, E, F)` indexed by `nt = j + r` and `r`. -/
def w2Vec : Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat
  | 0, 0 => (1, 0, 0, 0, 1, 0)
  | 0, 1 => (0, 0, 1, 0, 0, 0)
  | 0, _ + 2 => (0, 0, 0, 0, 0, 0)
  | nt + 1, 0 =>
    -- `j = nt + 1 ≥ 1, r = 0`: `A = 2^j, E = 2^(j-1), F = 2^(j-1), B = C = D = 0`
    (2 ^ (nt + 1), 0, 0, 0, 2 ^ nt, 2 ^ nt)
  | nt + 1, 1 =>
    -- `j = nt, r = 1`: when `nt = 0`, `j = 0` yields `(0, 0, 1, 0, 0, 0)`
    if nt = 0 then (0, 0, 1, 0, 0, 0)
    else
      let (Ap, Bp, Cp, _, Ep, Fp) := w2Vec nt 1
      (Ap + Bp, 2 * Bp + 2 * Cp, 2 ^ nt, 0, Ep + Fp, Ap)
  | nt + 1, r + 2 =>
    if nt + 1 = r + 2 then (0, 0, 0, 0, 0, 0) -- `j = 0, r ≥ 2`
    else if nt + 1 < r + 2 then (0, 0, 0, 0, 0, 0)
    else
      let (Ap, Bp, Cp, Dp, Ep, Fp) := w2Vec nt (r + 2) -- `(j - 1, r + 2)` has `nt' = nt`
      let (Ar, _, _, _, Er, Fr) := w2Vec nt (r + 1)     -- `(j, r + 1)` has `nt' = nt`
      (Ap + Bp + Dp, 2 * Bp + 2 * Cp, Ar, Er + Fr, Ep + Fp, Ap)

def w2A (nt r : Nat) : Nat := (w2Vec nt r).1
def w2B (nt r : Nat) : Nat := (w2Vec nt r).2.1
def w2C (nt r : Nat) : Nat := (w2Vec nt r).2.2.1
def w2D (nt r : Nat) : Nat := (w2Vec nt r).2.2.2.1
def w2E (nt r : Nat) : Nat := (w2Vec nt r).2.2.2.2.1
def w2F (nt r : Nat) : Nat := (w2Vec nt r).2.2.2.2.2

/-- Combined 4-part Dominance Lemma (`∀ nt, ∀ r ≥ 1`): `E ≤ A ∧ F ≤ A ∧ A ≤ B ∧ D ≤ 2 * C`. -/
theorem w2_dominance4 (nt : Nat) :
    ∀ r, 1 ≤ r →
      w2E nt r ≤ w2A nt r ∧ w2F nt r ≤ w2A nt r ∧ w2A nt r ≤ w2B nt r ∧ w2D nt r ≤ 2 * w2C nt r := by
  induction nt with
  | zero =>
    intro r hr
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => decide
      | succ _ => simp [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec]
  | succ nt ih =>
    intro r hr
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        by_cases hnt0 : nt = 0
        · subst hnt0; decide
        · have hprev := ih 1 (by omega)
          simp only [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, hnt0, ↓reduceIte] at hprev ⊢
          rcases h : w2Vec nt 1 with ⟨Ap, Bp, Cp, Dp, Ep, Fp⟩
          simp only [h] at hprev ⊢
          omega
      | succ r =>
        by_cases heq : nt + 1 = r + 2
        · simp [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, heq]
        · by_cases hlt : nt + 1 < r + 2
          · simp [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, hlt]
          · have h1 := ih (r + 2) (by omega)
            have h2 := ih (r + 1) (by omega)
            simp only [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, heq, hlt, ↓reduceIte] at h1 h2 ⊢
            rcases h1v : w2Vec nt (r + 2) with ⟨Ap, Bp, Cp, Dp, Ep, Fp⟩
            rcases h2v : w2Vec nt (r + 1) with ⟨Ar, Br, Cr, Dr, Er, Fr⟩
            simp only [h1v, h2v] at h1 h2 ⊢
            omega

/-- Additional `W = 2` one-step helpers for `S10_1` (odd `p`), `S00/S10_0` (even `p`), `S00/S10_1` (even `p`),
and `S00/S10_0` (odd `p`) with the extra `D` term (`S10_1` at `p - 2`)! -/
theorem goodW2_step_S00_S10_0_full (p nt : Nat) (hp : 2 ≤ p) (x1 : Nat) (hx1 : x1 = 1 ∨ x1 = 3)
    (B_a B_b B_d : Nat)
    (h10_0 : LBW2 3 0 false (p - 2) nt B_a)
    (h10_1 : LBW2 3 0 true  (p - 2) nt B_d)
    (h01_0 : LBW2 1 2 false (p - 2) nt B_b) :
    LBW2 x1 0 false p (nt + 1) (B_a + B_b + B_d) := by
  intro h1 h2
  have hstep := goodExact_step (x1 + 4 * h1) (0 + 4 * h2) false p nt hp
  let t1 := apexStep ((x1 + 4 * h1) * 4 + bv false * 2)
  let t2 := apexStep ((0 + 4 * h2) * 4 + bv false * 2)
  have ht1mod : t1 % 4 = 3 := by
    have h1' : t1 % 4 = (apexStep (x1 * 4)) % 4 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_4, testBit_mod_4]
      by_cases hi : i < 2
      · simp only [hi, ↓reduceIte, t1, testBit_apexStep]
        have heq : (x1 + 4 * h1) * 4 + bv false * 2 = x1 * 4 + h1 * 2 ^ 4 := by simp [bv]; omega
        have hxlt : x1 * 4 < 2 ^ 4 := by rcases hx1 with rfl | rfl <;> decide
        rw [heq,
            testBit_add_mul_two_pow _ h1 4 i hxlt,
            testBit_add_mul_two_pow _ h1 4 (i + 1) hxlt,
            testBit_add_mul_two_pow _ h1 4 (i + 2) hxlt]
        simp only [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    rw [h1']; rcases hx1 with rfl | rfl <;> decide
  have ht2mod : t2 % 4 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_mod_4, Nat.zero_testBit]
    by_cases hi : i < 2
    · simp only [hi, ↓reduceIte, t2, testBit_apexStep]
      have heq : (0 + 4 * h2) * 4 + bv false * 2 = 0 + h2 * 2 ^ 4 := by simp [bv]; omega
      rw [heq,
          testBit_add_mul_two_pow 0 h2 4 i (by decide),
          testBit_add_mul_two_pow 0 h2 4 (i + 1) (by decide),
          testBit_add_mul_two_pow 0 h2 4 (i + 2) (by decide)]
      simp [show i < 4 by omega, show i + 1 < 4 by omega, show i + 2 < 4 by omega]
    · simp only [hi, ↓reduceIte]
  have hd0 : (t1 ^^^ t2).testBit 0 = true := by
    have h1' : t1.testBit 0 = (t1 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    have h2' : t2.testBit 0 = (t2 % 4).testBit 0 := by rw [testBit_mod_4]; simp
    rw [Nat.testBit_xor, h1', h2', ht1mod, ht2mod]; decide
  have hge := hstep.1 hd0
  have ht1_eq : t1 = 3 + 4 * (t1 / 4) := by omega
  have ht2_eq : t2 = 0 + 4 * (t2 / 4) := by omega
  have ht1x_eq : t1 ^^^ 1 = 2 + 4 * (t1 / 4) := xor_one_mod4 t1 (t1 / 4) 3 (by decide) ht1_eq
  have ht2x_eq : t2 ^^^ 1 = 1 + 4 * (t2 / 4) := xor_one_mod4 t2 (t2 / 4) 0 (by decide) ht2_eq
  have hA := h10_0 (t1 / 4) (t2 / 4); rw [← ht1_eq, ← ht2_eq] at hA
  have hD := h10_1 (t1 / 4) (t2 / 4); rw [← ht1_eq, ← ht2_eq] at hD
  have hB := h01_0 (t2 / 4) (t1 / 4); rw [← ht2x_eq, ← ht1x_eq, goodExact_symm] at hB
  dsimp only [t1, t2] at hge hA hD hB
  omega

/-- `S10_1` (`x1 = 3, x2 = 0, b = true`) at `p ≥ 2` steps with `dp = 1` to `S00` or `S10` at `p - 1` (`b' ∈ {0, 1}`)! -/
theorem goodW2_step_S10_1 (p nt : Nat) (hp : 2 ≤ p) (B0 B1 : Nat)
    (h00_0 : LBW2 1 0 false (p - 1) nt B0) (h00_1 : LBW2 1 0 true (p - 1) nt B1)
    (h10_0 : LBW2 3 0 false (p - 1) nt B0) (h10_1 : LBW2 3 0 true (p - 1) nt B1) :
    LBW2 3 0 true p (nt + 1) (B0 + B1) := by
  intro h1 h2
  have hstep := goodExact_step (3 + 4 * h1) (0 + 4 * h2) true p nt hp
  let t1 := apexStep ((3 + 4 * h1) * 4 + bv true * 2)
  let t2 := apexStep ((0 + 4 * h2) * 4 + bv true * 2)
  have hmod8 : ∀ x h, (apexStep ((x + 4 * h) * 4 + 2)) % 8 = (apexStep ((x + 4 * (h % 2)) * 4 + 2)) % 8 := by
    intro x h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_mod_8, testBit_mod_8]
    by_cases hi : i < 3
    · simp only [hi, ↓reduceIte, testBit_apexStep]
      have h32 : ∀ k < 5, ((x + 4 * h) * 4 + 2).testBit k = ((x + 4 * (h % 2)) * 4 + 2).testBit k := by
        intro k hk
        have hm : ((x + 4 * h) * 4 + 2) % 32 = ((x + 4 * (h % 2)) * 4 + 2) % 32 := by omega
        have tb1 : ((x + 4 * h) * 4 + 2).testBit k = (((x + 4 * h) * 4 + 2) % 32).testBit k := by
          rw [testBit_mod_32]; simp [hk]
        have tb2 : ((x + 4 * (h % 2)) * 4 + 2).testBit k = (((x + 4 * (h % 2)) * 4 + 2) % 32).testBit k := by
          rw [testBit_mod_32]; simp [hk]
        rw [tb1, tb2, hm]
      rw [h32 i (by omega), h32 (i + 1) (by omega), h32 (i + 2) (by omega)]
    · simp only [hi, ↓reduceIte]
  have ht1_8 : t1 % 8 = (apexStep ((3 + 4 * (h1 % 2)) * 4 + 2)) % 8 := hmod8 3 h1
  have ht2_8 : t2 % 8 = (apexStep ((0 + 4 * (h2 % 2)) * 4 + 2)) % 8 := hmod8 0 h2
  have hu1 : h1 % 2 = 0 ∨ h1 % 2 = 1 := by omega
  have hu2 : h2 % 2 = 0 ∨ h2 % 2 = 1 := by omega
  have hbits : t1.testBit 0 = true ∧ t2.testBit 0 = true ∧
      t1.testBit 1 = false ∧ t2.testBit 1 = true ∧
      ((t2 >>> 1) % 4 = 1 ∨ (t2 >>> 1) % 4 = 3) ∧ (t1 >>> 1) % 4 = 0 := by
    have htb : ∀ z k, k < 3 → z.testBit k = (z % 8).testBit k := fun z k hk => by
      rw [testBit_mod_8]; simp [hk]
    have hsh : ∀ z, (z >>> 1) % 4 = (z % 8) / 2 := fun z => by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [htb t1 0 (by omega), htb t2 0 (by omega), htb t1 1 (by omega), htb t2 1 (by omega),
        hsh t1, hsh t2, ht1_8, ht2_8]
    rcases hu1 with h1v | h1v <;> rcases hu2 with h2v | h2v <;> rw [h1v, h2v] <;> decide
  have hd0 : (t1 ^^^ t2).testBit 0 = false := by rw [Nat.testBit_xor, hbits.1, hbits.2.1]; rfl
  have hd1 : (t1 ^^^ t2).testBit 1 = true := by rw [Nat.testBit_xor, hbits.2.2.1, hbits.2.2.2.1]; rfl
  have hge := hstep.2.1 hd0 hd1
  rw [hge, goodExact_symm (t1 >>> 1) (t2 >>> 1) false, goodExact_symm (t1 >>> 1) (t2 >>> 1) true]
  have e2 : t1 >>> 1 = 0 + 4 * ((t1 >>> 1) / 4) := by omega
  rcases hbits.2.2.2.2.1 with hm1 | hm3
  · have e1 : t2 >>> 1 = 1 + 4 * ((t2 >>> 1) / 4) := by omega
    rw [e1, e2]
    have := h00_0 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4)
    have := h00_1 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4)
    omega
  · have e1 : t2 >>> 1 = 3 + 4 * ((t2 >>> 1) / 4) := by omega
    rw [e1, e2]
    have := h10_0 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4)
    have := h10_1 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4)
    omega

/-- `S00_1` (`x1 = 1, x2 = 0, b = true`) at `p ≥ 2` steps with `dp = 1` to `S00/S10` (or `S01/S11`) at `p - 1` (`b' = 0` alone gives `B_a`)! -/
theorem goodW2_step_S00_1_even (p nt : Nat) (hp : 2 ≤ p) (B : Nat)
    (h00 : LBW2 1 0 false (p - 1) nt B) (h10 : LBW2 3 0 false (p - 1) nt B)
    (h01 : LBW2 1 2 false (p - 1) nt B) (h11 : LBW2 3 2 false (p - 1) nt B) :
    LBW2 1 0 true p (nt + 1) B := by
  intro h1 h2
  have hstep := goodExact_step (1 + 4 * h1) (0 + 4 * h2) true p nt hp
  let t1 := apexStep ((1 + 4 * h1) * 4 + bv true * 2)
  let t2 := apexStep ((0 + 4 * h2) * 4 + bv true * 2)
  have hmod8 : ∀ x h, (apexStep ((x + 4 * h) * 4 + 2)) % 8 = (apexStep ((x + 4 * (h % 2)) * 4 + 2)) % 8 := by
    intro x h
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_mod_8, testBit_mod_8]
    by_cases hi : i < 3
    · simp only [hi, ↓reduceIte, testBit_apexStep]
      have h32 : ∀ k < 5, ((x + 4 * h) * 4 + 2).testBit k = ((x + 4 * (h % 2)) * 4 + 2).testBit k := by
        intro k hk
        have hm : ((x + 4 * h) * 4 + 2) % 32 = ((x + 4 * (h % 2)) * 4 + 2) % 32 := by omega
        have tb1 : ((x + 4 * h) * 4 + 2).testBit k = (((x + 4 * h) * 4 + 2) % 32).testBit k := by
          rw [testBit_mod_32]; simp [hk]
        have tb2 : ((x + 4 * (h % 2)) * 4 + 2).testBit k = (((x + 4 * (h % 2)) * 4 + 2) % 32).testBit k := by
          rw [testBit_mod_32]; simp [hk]
        rw [tb1, tb2, hm]
      rw [h32 i (by omega), h32 (i + 1) (by omega), h32 (i + 2) (by omega)]
    · simp only [hi, ↓reduceIte]
  have ht1_8 : t1 % 8 = (apexStep ((1 + 4 * (h1 % 2)) * 4 + 2)) % 8 := hmod8 1 h1
  have ht2_8 : t2 % 8 = (apexStep ((0 + 4 * (h2 % 2)) * 4 + 2)) % 8 := hmod8 0 h2
  have hu1 : h1 % 2 = 0 ∨ h1 % 2 = 1 := by omega
  have hu2 : h2 % 2 = 0 ∨ h2 % 2 = 1 := by omega
  have hbits : t1.testBit 0 = true ∧ t2.testBit 0 = true ∧
      t1.testBit 1 = false ∧ t2.testBit 1 = true ∧
      ((t2 >>> 1) % 4 = 1 ∨ (t2 >>> 1) % 4 = 3) ∧ ((t1 >>> 1) % 4 = 0 ∨ (t1 >>> 1) % 4 = 2) := by
    have htb : ∀ z k, k < 3 → z.testBit k = (z % 8).testBit k := fun z k hk => by
      rw [testBit_mod_8]; simp [hk]
    have hsh : ∀ z, (z >>> 1) % 4 = (z % 8) / 2 := fun z => by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [htb t1 0 (by omega), htb t2 0 (by omega), htb t1 1 (by omega), htb t2 1 (by omega),
        hsh t1, hsh t2, ht1_8, ht2_8]
    rcases hu1 with h1v | h1v <;> rcases hu2 with h2v | h2v <;> rw [h1v, h2v] <;> decide
  have hd0 : (t1 ^^^ t2).testBit 0 = false := by rw [Nat.testBit_xor, hbits.1, hbits.2.1]; rfl
  have hd1 : (t1 ^^^ t2).testBit 1 = true := by rw [Nat.testBit_xor, hbits.2.2.1, hbits.2.2.2.1]; rfl
  have hge := hstep.2.1 hd0 hd1
  rw [hge, goodExact_symm (t1 >>> 1) (t2 >>> 1) false]
  rcases hbits.2.2.2.2.1 with hm1 | hm3 <;> rcases hbits.2.2.2.2.2 with hn0 | hn2
  · have e1 : t2 >>> 1 = 1 + 4 * ((t2 >>> 1) / 4) := by omega
    have e2 : t1 >>> 1 = 0 + 4 * ((t1 >>> 1) / 4) := by omega
    rw [e1, e2]; have := h00 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4); omega
  · have e1 : t2 >>> 1 = 1 + 4 * ((t2 >>> 1) / 4) := by omega
    have e2 : t1 >>> 1 = 2 + 4 * ((t1 >>> 1) / 4) := by omega
    rw [e1, e2]; have := h01 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4); omega
  · have e1 : t2 >>> 1 = 3 + 4 * ((t2 >>> 1) / 4) := by omega
    have e2 : t1 >>> 1 = 0 + 4 * ((t1 >>> 1) / 4) := by omega
    rw [e1, e2]; have := h10 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4); omega
  · have e1 : t2 >>> 1 = 3 + 4 * ((t2 >>> 1) / 4) := by omega
    have e2 : t1 >>> 1 = 2 + 4 * ((t1 >>> 1) / 4) := by omega
    rw [e1, e2]; have := h11 ((t2 >>> 1) / 4) ((t1 >>> 1) / 4); omega

/-- Soundness of all 6 functions `(w2A, w2B, w2C, w2D, w2E, w2F)` against real `goodExact` for ALL `nt, r`! -/
theorem w2_soundness (nt : Nat) :
    ∀ r, r ≤ nt →
      let j := nt - r
      LBW2 1 0 false (2 * j + 1) nt (w2A nt r) ∧
      LBW2 3 0 false (2 * j + 1) nt (w2A nt r) ∧
      LBW2 1 2 false (2 * j + 1) nt (w2B nt r) ∧
      LBW2 3 2 false (2 * j + 1) nt (w2B nt r) ∧
      LBW2 3 2 true  (2 * j + 1) nt (w2C nt r) ∧
      LBW2 3 0 true  (2 * j + 1) nt (w2D nt r) ∧
      LBW2 1 0 false (2 * j)     nt (w2E nt r) ∧
      LBW2 3 0 false (2 * j)     nt (w2E nt r) ∧
      LBW2 1 0 true  (2 * j)     nt (w2F nt r) ∧
      LBW2 3 0 true  (2 * j)     nt (w2F nt r) := by
  induction nt with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add, w2A, w2B, w2C, w2D, w2E, w2F, w2Vec]
    refine ⟨goodW2_base_nt0_p1 1 (Or.inl rfl), goodW2_base_nt0_p1 3 (Or.inr rfl),
            fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
            fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, ?_, ?_,
            fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
    · intro h1 h2
      simp only [goodExact, ↓reduceIte, isFirstHit]
      have hm1 : (1 + 4 * h1) % 2 = 1 := by omega
      have hm2 : (0 + 4 * h2) % 2 = 0 := by omega
      have htb1 : (1 + 4 * h1).testBit 0 = true := by rw [Nat.testBit_zero, hm1]; rfl
      have htb20 : (0 + 4 * h2).testBit 0 = false := by rw [Nat.testBit_zero, hm2]; rfl
      have htb21 : (0 + 4 * h2).testBit 1 = false := by
        have h4 : (0 + 4 * h2) % 4 = 0 := by omega
        have h := testBit_mod_4 (0 + 4 * h2) 1
        rw [h4] at h; simp only [show 1 < 2 by omega, ↓reduceIte] at h; exact h.symm
      rw [htb1, htb20, htb21]; simp [bv]
    · intro h1 h2
      simp only [goodExact, ↓reduceIte, isFirstHit]
      have hm1 : (3 + 4 * h1) % 2 = 1 := by omega
      have hm2 : (0 + 4 * h2) % 2 = 0 := by omega
      have htb1 : (3 + 4 * h1).testBit 0 = true := by rw [Nat.testBit_zero, hm1]; rfl
      have htb20 : (0 + 4 * h2).testBit 0 = false := by rw [Nat.testBit_zero, hm2]; rfl
      have htb21 : (0 + 4 * h2).testBit 1 = false := by
        have h4 : (0 + 4 * h2) % 4 = 0 := by omega
        have h := testBit_mod_4 (0 + 4 * h2) 1
        rw [h4] at h; simp only [show 1 < 2 by omega, ↓reduceIte] at h; exact h.symm
      rw [htb1, htb20, htb21]; simp [bv]
  | succ nt ih =>
    intro r hr
    cases r with
    | zero =>
      -- `r = 0, j = nt + 1 ≥ 1`:
      have hprev := ih 0 (by omega)
      have hdom_e : LBW2 1 0 false (2 * (nt + 1)) (nt + 1) (2 ^ nt) := by
        have hsub2 : 2 * (nt + 1) - 2 = 2 * nt := by omega
        have hstep := goodW2_step_S00_S10_0_full (2 * (nt + 1)) nt (by omega) 1 (Or.inl rfl)
          (w2E nt 0) 0 (w2F nt 0)
          (by rw [hsub2]; exact hprev.2.2.2.2.2.2.2.1)
          (by rw [hsub2]; exact hprev.2.2.2.2.2.2.2.2.2)
          (fun _ _ => Nat.zero_le _)
        have hval : w2E nt 0 + 0 + w2F nt 0 = 2 ^ nt := by
          cases nt with | zero => decide | succ nt' => simp [w2E, w2F, w2Vec, Nat.pow_succ]; omega
        rw [hval] at hstep; exact hstep
      have hdom_e3 : LBW2 3 0 false (2 * (nt + 1)) (nt + 1) (2 ^ nt) := by
        have hsub2 : 2 * (nt + 1) - 2 = 2 * nt := by omega
        have hstep := goodW2_step_S00_S10_0_full (2 * (nt + 1)) nt (by omega) 3 (Or.inr rfl)
          (w2E nt 0) 0 (w2F nt 0)
          (by rw [hsub2]; exact hprev.2.2.2.2.2.2.2.1)
          (by rw [hsub2]; exact hprev.2.2.2.2.2.2.2.2.2)
          (fun _ _ => Nat.zero_le _)
        have hval : w2E nt 0 + 0 + w2F nt 0 = 2 ^ nt := by
          cases nt with | zero => decide | succ nt' => simp [w2E, w2F, w2Vec, Nat.pow_succ]; omega
        rw [hval] at hstep; exact hstep
      have hdom_f1 : LBW2 1 0 true (2 * (nt + 1)) (nt + 1) (2 ^ nt) := by
        have hb0 := binom_lb_goodW2 nt nt 0 (by omega)
        have ha : aBin nt 0 = 2 ^ nt := by simp [aBin, binom_zero_right]
        have hb : bBin nt 0 = 2 ^ nt := by simp [bBin, binom_zero_right]
        rw [ha, hb] at hb0
        have hsub : 2 * (nt + 1) - 1 = 2 * nt + 1 := by omega
        exact goodW2_step_S00_1_even (2 * (nt + 1)) nt (by omega) (2 ^ nt)
          (by rw [hsub]; exact hb0.1) (by rw [hsub]; exact hb0.2.1)
          (by rw [hsub]; exact hb0.2.2.1) (by rw [hsub]; exact hb0.2.2.2.1)
      have hdom_f3 : LBW2 3 0 true (2 * (nt + 1)) (nt + 1) (2 ^ nt) := by
        have hsub : 2 * (nt + 1) - 1 = 2 * nt + 1 := by omega
        have hw2A0 : w2A nt 0 = 2 ^ nt := by cases nt <;> simp [w2A, w2Vec]
        have hstep := goodW2_step_S10_1 (2 * (nt + 1)) nt (by omega) (2 ^ nt) 0
          (by rw [hsub, ← hw2A0]; exact hprev.1)
          (fun _ _ => Nat.zero_le _)
          (by rw [hsub, ← hw2A0]; exact hprev.2.1)
          (fun _ _ => Nat.zero_le _)
        simpa using hstep
      have hbin0 := binom_lb_goodW2 (nt + 1) (nt + 1) 0 (by omega)
      have ha : aBin (nt + 1) 0 = 2 ^ (nt + 1) := by simp [aBin, binom_zero_right]
      rw [ha] at hbin0
      simp only [Nat.sub_zero, w2A, w2B, w2C, w2D, w2E, w2F, w2Vec]
      exact ⟨hbin0.1, hbin0.2.1, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
             fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
             hdom_e, hdom_e3, hdom_f1, hdom_f3⟩
    | succ r =>
      cases r with
      | zero =>
        -- `r = 1`:
        by_cases hnt0 : nt = 0
        · subst hnt0
          simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add, w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, ↓reduceIte]
          exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 goodW2_base_nt1_p1_S11_1, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
        · have hprev1 := ih 1 (by omega)
          have hbin0 := binom_lb_goodW2 nt nt 0 (by omega)
          have ha0 : aBin nt 0 = 2 ^ nt := by simp [aBin, binom_zero_right]
          have hb0 : bBin nt 0 = 2 ^ nt := by simp [bBin, binom_zero_right]
          rw [ha0, hb0] at hbin0
          have hdom1 := w2_dominance4 nt 1 (by omega)
          have hj_eq : nt + 1 - 1 = nt := by omega
          have hsub_odd : 2 * nt + 1 - 2 = 2 * (nt - 1) + 1 := by omega
          have hsub_ev : 2 * nt - 2 = 2 * (nt - 1) := by omega
          have hsub_ev1 : 2 * nt - 1 = 2 * (nt - 1) + 1 := by omega
          simp only [hj_eq, w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, hnt0, ↓reduceIte] at hprev1 hdom1 ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ => Nat.zero_le _, ?_, ?_, ?_, ?_⟩
          · exact goodW2_step_S00_S10_0 (2 * nt + 1) nt (by omega) 1 (Or.inl rfl) _ _
              (by rw [hsub_odd]; exact hprev1.2.1) (by rw [hsub_odd]; exact hprev1.2.2.1)
          · exact goodW2_step_S00_S10_0 (2 * nt + 1) nt (by omega) 3 (Or.inr rfl) _ _
              (by rw [hsub_odd]; exact hprev1.2.1) (by rw [hsub_odd]; exact hprev1.2.2.1)
          · exact goodW2_step_S01_S11_0 (2 * nt + 1) nt (by omega) 1 (Or.inl rfl) _ _
              (by rw [hsub_odd]; exact hprev1.2.2.2.1) (by rw [hsub_odd]; exact hprev1.2.2.2.2.1)
          · exact goodW2_step_S01_S11_0 (2 * nt + 1) nt (by omega) 3 (Or.inr rfl) _ _
              (by rw [hsub_odd]; exact hprev1.2.2.2.1) (by rw [hsub_odd]; exact hprev1.2.2.2.2.1)
          · exact goodW2_step_S11_1 (2 * nt + 1) nt (by omega) (2 ^ nt)
              hbin0.1 hbin0.2.1 hbin0.2.2.1 hbin0.2.2.2.1
          · have hstep := goodW2_step_S00_S10_0_full (2 * nt) nt (by omega) 1 (Or.inl rfl)
              (w2E nt 1) 0 (w2F nt 1)
              (by rw [hsub_ev]; exact hprev1.2.2.2.2.2.2.2.1)
              (by rw [hsub_ev]; exact hprev1.2.2.2.2.2.2.2.2.2)
              (fun _ _ => Nat.zero_le _)
            simpa [w2E, w2F] using hstep
          · have hstep := goodW2_step_S00_S10_0_full (2 * nt) nt (by omega) 3 (Or.inr rfl)
              (w2E nt 1) 0 (w2F nt 1)
              (by rw [hsub_ev]; exact hprev1.2.2.2.2.2.2.2.1)
              (by rw [hsub_ev]; exact hprev1.2.2.2.2.2.2.2.2.2)
              (fun _ _ => Nat.zero_le _)
            simpa [w2E, w2F] using hstep
          · exact goodW2_step_S00_1_even (2 * nt) nt (by omega) (w2A nt 1)
              (by rw [hsub_ev1]; exact hprev1.1)
              (by rw [hsub_ev1]; exact hprev1.2.1)
              (by rw [hsub_ev1]; exact fun h1 h2 => Nat.le_trans hdom1.2.2.1 (hprev1.2.2.1 h1 h2))
              (by rw [hsub_ev1]; exact fun h1 h2 => Nat.le_trans hdom1.2.2.1 (hprev1.2.2.2.1 h1 h2))
          · have hstep := goodW2_step_S10_1 (2 * nt) nt (by omega) (w2A nt 1) 0
              (by rw [hsub_ev1]; exact hprev1.1) (fun _ _ => Nat.zero_le _)
              (by rw [hsub_ev1]; exact hprev1.2.1) (fun _ _ => Nat.zero_le _)
            simpa [w2A] using hstep
      | succ r =>
        -- `r + 2`:
        by_cases heq : nt + 1 = r + 2
        · simp [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, heq]
          exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
                 fun _ _ => Nat.zero_le _⟩
        · have hnl : ¬ (nt + 1 < r + 2) := by omega
          have hprev_j := ih (r + 2) (by omega)
          have hprev_r := ih (r + 1) (by omega)
          have hdom_j := w2_dominance4 nt (r + 2) (by omega)
          have hdom_r := w2_dominance4 nt (r + 1) (by omega)
          let j := nt + 1 - (r + 2)
          have hj1 : 1 ≤ j := by omega
          have hj_prev : nt - (r + 2) = j - 1 := by omega
          have hj_same : nt - (r + 1) = j := by omega
          have hsub_odd : 2 * j + 1 - 2 = 2 * (j - 1) + 1 := by omega
          have hsub_ev : 2 * j - 2 = 2 * (j - 1) := by omega
          have hsub_ev1 : 2 * j - 1 = 2 * (j - 1) + 1 := by omega
          have hsub_d : 2 * j + 1 - 1 = 2 * j := by omega
          rw [hj_prev] at hprev_j
          rw [hj_same] at hprev_r
          simp only [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, heq, hnl, ↓reduceIte] at hprev_j hprev_r hdom_j hdom_r ⊢
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact goodW2_step_S00_S10_0_full (2 * j + 1) nt (by omega) 1 (Or.inl rfl) _ _ _
              (by rw [hsub_odd]; exact hprev_j.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.2.2.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.1)
          · exact goodW2_step_S00_S10_0_full (2 * j + 1) nt (by omega) 3 (Or.inr rfl) _ _ _
              (by rw [hsub_odd]; exact hprev_j.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.2.2.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.1)
          · exact goodW2_step_S01_S11_0 (2 * j + 1) nt (by omega) 1 (Or.inl rfl) _ _
              (by rw [hsub_odd]; exact hprev_j.2.2.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.2.2.1)
          · exact goodW2_step_S01_S11_0 (2 * j + 1) nt (by omega) 3 (Or.inr rfl) _ _
              (by rw [hsub_odd]; exact hprev_j.2.2.2.1)
              (by rw [hsub_odd]; exact hprev_j.2.2.2.2.1)
          · exact goodW2_step_S11_1 (2 * j + 1) nt (by omega) _
              hprev_r.1 hprev_r.2.1
              (fun h1 h2 => Nat.le_trans hdom_r.2.2.1 (hprev_r.2.2.1 h1 h2))
              (fun h1 h2 => Nat.le_trans hdom_r.2.2.1 (hprev_r.2.2.2.1 h1 h2))
          · exact goodW2_step_S10_1 (2 * j + 1) nt (by omega) _ _
              (by rw [hsub_d]; exact hprev_r.2.2.2.2.2.2.1)
              (by rw [hsub_d]; exact hprev_r.2.2.2.2.2.2.2.2.1)
              (by rw [hsub_d]; exact hprev_r.2.2.2.2.2.2.2.1)
              (by rw [hsub_d]; exact hprev_r.2.2.2.2.2.2.2.2.2)
          · have hstep := goodW2_step_S00_S10_0_full (2 * j) nt (by omega) 1 (Or.inl rfl)
              (w2E nt (r + 2)) 0 (w2F nt (r + 2))
              (by rw [hsub_ev]; exact hprev_j.2.2.2.2.2.2.2.1)
              (by rw [hsub_ev]; exact hprev_j.2.2.2.2.2.2.2.2.2)
              (fun _ _ => Nat.zero_le _)
            have hjeq : j = nt - (r + 1) := by omega
            rw [hjeq] at hstep
            simpa [w2E, w2F] using hstep
          · have hstep := goodW2_step_S00_S10_0_full (2 * j) nt (by omega) 3 (Or.inr rfl)
              (w2E nt (r + 2)) 0 (w2F nt (r + 2))
              (by rw [hsub_ev]; exact hprev_j.2.2.2.2.2.2.2.1)
              (by rw [hsub_ev]; exact hprev_j.2.2.2.2.2.2.2.2.2)
              (fun _ _ => Nat.zero_le _)
            have hjeq : j = nt - (r + 1) := by omega
            rw [hjeq] at hstep
            simpa [w2E, w2F] using hstep
          · exact goodW2_step_S00_1_even (2 * j) nt (by omega) (w2A nt (r + 2))
              (by rw [hsub_ev1]; exact hprev_j.1)
              (by rw [hsub_ev1]; exact hprev_j.2.1)
              (by rw [hsub_ev1]; exact fun h1 h2 => Nat.le_trans hdom_j.2.2.1 (hprev_j.2.2.1 h1 h2))
              (by rw [hsub_ev1]; exact fun h1 h2 => Nat.le_trans hdom_j.2.2.1 (hprev_j.2.2.2.1 h1 h2))
          · have hstep := goodW2_step_S10_1 (2 * j) nt (by omega) (w2A nt (r + 2)) 0
              (by rw [hsub_ev1]; exact hprev_j.1) (fun _ _ => Nat.zero_le _)
              (by rw [hsub_ev1]; exact hprev_j.2.1) (fun _ _ => Nat.zero_le _)
            have hjeq : j = nt - (r + 1) := by omega
            rw [hjeq] at hstep
            simpa [w2A] using hstep

/-- Diagonal sums for the 4-variable zero-`min` collapse:
`sA(nt) = ∑_{r=1}^{nt} A[nt-r][r]`, `sB(nt) = ∑_{r=1}^{nt} B[nt-r][r]`,
`sC(nt) = ∑_{r=2}^{nt} C[nt-r][r]`, `sD(nt) = ∑_{r=2}^{nt} D[nt-r][r]`,
`sE(nt) = ∑_{r=1}^{nt} E[nt-r][r]`, `sF(nt) = ∑_{r=1}^{nt} F[nt-r][r]`. -/
def sA (nt : Nat) : Nat := sumRangeNat nt (fun i => w2A nt (i + 1))
def sB (nt : Nat) : Nat := sumRangeNat nt (fun i => w2B nt (i + 1))
def sC (nt : Nat) : Nat := sumRangeNat (nt - 1) (fun i => w2C nt (i + 2))
def sD (nt : Nat) : Nat := sumRangeNat (nt - 1) (fun i => w2D nt (i + 2))
def sE (nt : Nat) : Nat := sumRangeNat nt (fun i => w2E nt (i + 1))
def sF (nt : Nat) : Nat := sumRangeNat nt (fun i => w2F nt (i + 1))

theorem w2_top_zero (nt : Nat) (hnt : 1 ≤ nt) :
    w2A nt nt = 0 ∧ w2B nt nt = 0 ∧ w2D nt nt = 0 ∧ w2E nt nt = 0 ∧ w2F nt nt = 0 := by
  cases nt with
  | zero => omega
  | succ nt =>
    cases nt with
    | zero => decide
    | succ nt => simp [w2A, w2B, w2D, w2E, w2F, w2Vec]

theorem s_collapse_step (nt : Nat) (hnt : 2 ≤ nt) :
    sA (nt + 1) = sA nt + sB nt + sD nt ∧
    sB (nt + 1) = 2 * sB nt + 2 * sC nt + 2 ^ nt ∧
    sC (nt + 1) = sA nt ∧
    sD (nt + 1) = sE nt + sF nt ∧
    sE (nt + 1) = sE nt + sF nt ∧
    sF (nt + 1) = sA nt := by
  -- Helper: peel `i = 0` from `sumRangeNat (k + 1) f`:
  have hpeel : ∀ k (f : Nat → Nat), sumRangeNat (k + 1) f = f 0 + sumRangeNat k (fun i => f (i + 1)) := by
    intro k f
    induction k with
    | zero => simp [sumRangeNat]
    | succ k ih =>
      change sumRangeNat (k + 1) f + f (k + 1) = f 0 + (sumRangeNat k (fun i => f (i + 1)) + f (k + 1))
      rw [ih]; omega
  have hstep_sum : ∀ k (f : Nat → Nat), sumRangeNat (k + 1) f = sumRangeNat k f + f k := fun _ _ => rfl
  -- Helper: `w2Vec (nt + 1) (i + 2)` for `i < nt - 1` (so `i + 2 < nt + 1`):
  have hlt_eq : ∀ i < nt - 1,
      w2A (nt + 1) (i + 2) = w2A nt (i + 2) + w2B nt (i + 2) + w2D nt (i + 2) ∧
      w2B (nt + 1) (i + 2) = 2 * w2B nt (i + 2) + 2 * w2C nt (i + 2) ∧
      w2C (nt + 1) (i + 2) = w2A nt (i + 1) ∧
      w2D (nt + 1) (i + 2) = w2E nt (i + 1) + w2F nt (i + 1) ∧
      w2E (nt + 1) (i + 2) = w2E nt (i + 2) + w2F nt (i + 2) ∧
      w2F (nt + 1) (i + 2) = w2A nt (i + 2) := by
    intro i hi
    have hne : nt ≠ i + 1 := by omega
    have hnl : ¬ (nt + 1 < i + 2) := by omega
    simp [w2A, w2B, w2C, w2D, w2E, w2F, w2Vec, hne, hnl]
  have h1_eq :
      w2A (nt + 1) 1 = w2A nt 1 + w2B nt 1 ∧
      w2B (nt + 1) 1 = 2 * w2B nt 1 + 2 * w2C nt 1 ∧
      w2E (nt + 1) 1 = w2E nt 1 + w2F nt 1 ∧
      w2F (nt + 1) 1 = w2A nt 1 := by
    have hnt0 : nt ≠ 0 := by omega
    simp [w2A, w2B, w2C, w2E, w2F, w2Vec, hnt0]
  have hC1 : 2 * w2C nt 1 = 2 ^ nt := by
    cases nt with
    | zero => omega
    | succ nt' =>
      have hnt'0 : nt' ≠ 0 := by omega
      simp [w2C, w2Vec, hnt'0, Nat.pow_succ, Nat.mul_comm]
  have htop := w2_top_zero (nt + 1) (by omega)
  have htop_nt := w2_top_zero nt (by omega)
  have hnt_s : nt = (nt - 1) + 1 := by omega
  -- `sA (nt + 1)`:
  have hsA : sA (nt + 1) = sA nt + sB nt + sD nt := by
    simp only [sA, sB, sD]
    rw [sumRangeNat, htop.1, Nat.add_zero]
    have hpL := hpeel (nt - 1) (fun i => w2A (nt + 1) (i + 1)); rw [← hnt_s] at hpL
    have hpA := hpeel (nt - 1) (fun i => w2A nt (i + 1)); rw [← hnt_s] at hpA
    have hpB := hpeel (nt - 1) (fun i => w2B nt (i + 1)); rw [← hnt_s] at hpB
    rw [hpL, hpA, hpB, h1_eq.1]
    have hsum : sumRangeNat (nt - 1) (fun i => w2A (nt + 1) (i + 1 + 1)) =
        sumRangeNat (nt - 1) (fun i => w2A nt (i + 1 + 1)) +
        sumRangeNat (nt - 1) (fun i => w2B nt (i + 1 + 1)) +
        sumRangeNat (nt - 1) (fun i => w2D nt (i + 2)) := by
      rw [← sumRangeNat_add_fn, ← sumRangeNat_add_fn]
      exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).1)
    rw [hsum]; simp only [Nat.zero_add]; omega
  -- `sB (nt + 1)`:
  have hsB : sB (nt + 1) = 2 * sB nt + 2 * sC nt + 2 ^ nt := by
    simp only [sB, sC]
    rw [sumRangeNat, htop.2.1, Nat.add_zero]
    have hpL := hpeel (nt - 1) (fun i => w2B (nt + 1) (i + 1)); rw [← hnt_s] at hpL
    have hpB := hpeel (nt - 1) (fun i => w2B nt (i + 1)); rw [← hnt_s] at hpB
    rw [hpL, hpB, h1_eq.2.1, hC1]
    have hsum : sumRangeNat (nt - 1) (fun i => w2B (nt + 1) (i + 1 + 1)) =
        sumRangeNat (nt - 1) (fun i => 2 * w2B nt (i + 1 + 1)) +
        sumRangeNat (nt - 1) (fun i => 2 * w2C nt (i + 2)) := by
      rw [← sumRangeNat_add_fn]
      exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).2.1)
    have h2dist : ∀ k (f : Nat → Nat), sumRangeNat k (fun i => 2 * f i) = 2 * sumRangeNat k f := by
      intro k f; induction k with | zero => rfl | succ k ih => simp [sumRangeNat, ih]; omega
    rw [hsum, h2dist, h2dist]; simp only [Nat.zero_add]; omega
  -- `sC (nt + 1)`:
  have hsC : sC (nt + 1) = sA nt := by
    simp only [sC, sA]
    have hsub : nt + 1 - 1 = nt := by omega
    rw [hsub]
    have hsL := hstep_sum (nt - 1) (fun i => w2C (nt + 1) (i + 2)); rw [← hnt_s] at hsL
    have hsR := hstep_sum (nt - 1) (fun i => w2A nt (i + 1)); rw [← hnt_s] at hsR
    rw [hsL, hsR]
    have hlastL : w2C (nt + 1) (nt - 1 + 2) = 0 := by
      have : nt - 1 + 2 = nt + 1 := by omega
      rw [this]
      cases nt with | zero => omega | succ nt' => simp [w2C, w2Vec]
    rw [hlastL, htop_nt.1, Nat.add_zero, Nat.add_zero]
    exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).2.2.1)
  -- `sD (nt + 1)`:
  have hsD : sD (nt + 1) = sE nt + sF nt := by
    simp only [sD, sE, sF]
    have hsub : nt + 1 - 1 = nt := by omega
    rw [hsub]
    have hsL := hstep_sum (nt - 1) (fun i => w2D (nt + 1) (i + 2)); rw [← hnt_s] at hsL
    have hsE' := hstep_sum (nt - 1) (fun i => w2E nt (i + 1)); rw [← hnt_s] at hsE'
    have hsF' := hstep_sum (nt - 1) (fun i => w2F nt (i + 1)); rw [← hnt_s] at hsF'
    rw [hsL, hsE', hsF']
    have hlastL : w2D (nt + 1) (nt - 1 + 2) = 0 := by
      have : nt - 1 + 2 = nt + 1 := by omega
      rw [this]; exact htop.2.2.1
    rw [hlastL, htop_nt.2.2.2.1, htop_nt.2.2.2.2]
    simp only [Nat.add_zero]
    rw [← sumRangeNat_add_fn]
    exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).2.2.2.1)
  -- `sE (nt + 1)`:
  have hsE : sE (nt + 1) = sE nt + sF nt := by
    simp only [sE, sF]
    rw [sumRangeNat, htop.2.2.2.1, Nat.add_zero]
    have hpL := hpeel (nt - 1) (fun i => w2E (nt + 1) (i + 1)); rw [← hnt_s] at hpL
    have hpE := hpeel (nt - 1) (fun i => w2E nt (i + 1)); rw [← hnt_s] at hpE
    have hpF := hpeel (nt - 1) (fun i => w2F nt (i + 1)); rw [← hnt_s] at hpF
    rw [hpL, hpE, hpF, h1_eq.2.2.1]
    have hsum : sumRangeNat (nt - 1) (fun i => w2E (nt + 1) (i + 1 + 1)) =
        sumRangeNat (nt - 1) (fun i => w2E nt (i + 1 + 1)) +
        sumRangeNat (nt - 1) (fun i => w2F nt (i + 1 + 1)) := by
      rw [← sumRangeNat_add_fn]
      exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).2.2.2.2.1)
    rw [hsum]; simp only [Nat.zero_add]; omega
  -- `sF (nt + 1)`:
  have hsF : sF (nt + 1) = sA nt := by
    simp only [sF, sA]
    rw [sumRangeNat, htop.2.2.2.2, Nat.add_zero]
    have hpL := hpeel (nt - 1) (fun i => w2F (nt + 1) (i + 1)); rw [← hnt_s] at hpL
    have hpA := hpeel (nt - 1) (fun i => w2A nt (i + 1)); rw [← hnt_s] at hpA
    rw [hpL, hpA, h1_eq.2.2.2]
    congr 1
    exact sumRangeNat_congr (nt - 1) _ _ (fun i hi => (hlt_eq i hi).2.2.2.2.2)
  exact ⟨hsA, hsB, hsC, hsD, hsE, hsF⟩

/-- For all `nt ≥ 2`, `sE nt = sD nt` and `sF nt = sC nt` (hence the 4-var system is exact!). -/
theorem sE_eq_sD_sF_eq_sC (nt : Nat) (hnt : 2 ≤ nt) :
    sE nt = sD nt ∧ sF nt = sC nt := by
  cases nt with
  | zero => omega
  | succ nt =>
    cases nt with
    | zero => omega
    | succ nt =>
      cases nt with
      | zero => decide
      | succ nt =>
        have h := s_collapse_step (nt + 2) (by omega)
        have h3 : nt + 1 + 1 + 1 = nt + 2 + 1 := by omega
        rw [h3]
        exact ⟨by omega, by omega⟩

/-- Fast linear shadow of `(sA, sB, sC, sD)` starting at `nt = 2` for instant `decide` at `nt_0 = 14`! -/
def fast4Step : Nat → Nat × Nat × Nat × Nat
  | 0 => (sA 2, sB 2, sC 2, sD 2)
  | k + 1 =>
    let (a, b, c, d) := fast4Step k
    (a + b + d, 2 * b + 2 * c + 2 ^ (k + 2), a, d + c)

theorem fast4Step_le (k : Nat) :
    let (a, b, c, d) := fast4Step k
    a ≤ sA (k + 2) ∧ b ≤ sB (k + 2) ∧ c ≤ sC (k + 2) ∧ d ≤ sD (k + 2) := by
  induction k with
  | zero => simp [fast4Step]
  | succ k ih =>
    have hcol := s_collapse_step (k + 2) (by omega)
    have hEF := sE_eq_sD_sF_eq_sC (k + 2) (by omega)
    simp only [fast4Step] at ih ⊢
    rcases h : fast4Step k with ⟨a, b, c, d⟩
    simp only [h] at ih ⊢
    have hk : k + 1 + 2 = k + 2 + 1 := by omega
    rw [hk]
    omega

theorem w2_cert_base14 :
    let (a, b, c, d) := fast4Step 12
    a ≥ 258046 ∧ b ≥ 344557 ∧ c ≥ 100000 ∧ d ≥ 63273 := by
  decide +kernel

theorem w2_subeig_25804 (k : Nat) :
    10000 ^ k * sA (k + 14) ≥ 258046 * 25804 ^ k ∧
    10000 ^ k * sB (k + 14) ≥ 344557 * 25804 ^ k ∧
    10000 ^ k * sC (k + 14) ≥ 100000 * 25804 ^ k ∧
    10000 ^ k * sD (k + 14) ≥ 63273  * 25804 ^ k := by
  induction k with
  | zero =>
    have hb := w2_cert_base14
    have hle := fast4Step_le 12
    rcases h : fast4Step 12 with ⟨a, b, c, d⟩
    simp only [h] at hb hle
    change a ≤ sA 14 ∧ b ≤ sB 14 ∧ c ≤ sC 14 ∧ d ≤ sD 14 at hle
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.zero_add]
    omega
  | succ k ih =>
    have hcol := s_collapse_step (k + 14) (by omega)
    have hEF := sE_eq_sD_sF_eq_sC (k + 14) (by omega)
    have eA : 258046 * 25804 ≤ 10000 * (258046 + 344557 + 63273) := by decide
    have eB : 344557 * 25804 ≤ 10000 * (2 * 344557 + 2 * 100000) := by decide
    have eC : 100000 * 25804 ≤ 10000 * 258046 := by decide
    have eD : 63273 * 25804 ≤ 10000 * (63273 + 100000) := by decide
    have hpowQ : 10000 ^ (k + 1) = 10000 * 10000 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpowP : 25804 ^ (k + 1) = 25804 * 25804 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hk1 : k + 1 + 14 = (k + 14) + 1 := by omega
    rw [hk1, hpowQ, hpowP]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc 258046 * (25804 * 25804 ^ k)
          = (258046 * 25804) * 25804 ^ k := by rw [Nat.mul_assoc]
        _ ≤ (10000 * (258046 + 344557 + 63273)) * 25804 ^ k := Nat.mul_le_mul_right _ eA
        _ = 10000 * (258046 * 25804 ^ k + 344557 * 25804 ^ k + 63273 * 25804 ^ k) := by
            rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul]
        _ ≤ 10000 * (10000 ^ k * sA (k + 14) + 10000 ^ k * sB (k + 14) + 10000 ^ k * sD (k + 14)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 10000 * 10000 ^ k * sA (k + 14 + 1) := by
            symm; rw [hcol.1, Nat.mul_assoc 10000, Nat.mul_add (10000 ^ k), Nat.mul_add (10000 ^ k)]
    · calc 344557 * (25804 * 25804 ^ k)
          = (344557 * 25804) * 25804 ^ k := by rw [Nat.mul_assoc]
        _ ≤ (10000 * (2 * 344557 + 2 * 100000)) * 25804 ^ k := Nat.mul_le_mul_right _ eB
        _ = 10000 * (2 * (344557 * 25804 ^ k) + 2 * (100000 * 25804 ^ k)) := by
            rw [Nat.mul_assoc 10000, Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
        _ ≤ 10000 * (2 * (10000 ^ k * sB (k + 14)) + 2 * (10000 ^ k * sC (k + 14))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 10000 * 10000 ^ k * (2 * sB (k + 14) + 2 * sC (k + 14)) := by
            symm; rw [Nat.mul_assoc 10000, Nat.mul_add (10000 ^ k), Nat.mul_left_comm (10000 ^ k) 2, Nat.mul_left_comm (10000 ^ k) 2]
        _ ≤ 10000 * 10000 ^ k * sB (k + 14 + 1) :=
            Nat.mul_le_mul_left (10000 * 10000 ^ k) (by rw [hcol.2.1]; exact Nat.le_add_right _ _)
    · calc 100000 * (25804 * 25804 ^ k)
          = (100000 * 25804) * 25804 ^ k := by rw [Nat.mul_assoc]
        _ ≤ (10000 * 258046) * 25804 ^ k := Nat.mul_le_mul_right _ eC
        _ = 10000 * (258046 * 25804 ^ k) := by rw [Nat.mul_assoc]
        _ ≤ 10000 * (10000 ^ k * sA (k + 14)) := Nat.mul_le_mul_left _ ih.1
        _ = 10000 * 10000 ^ k * sC (k + 14 + 1) := by rw [hcol.2.2.1, Nat.mul_assoc]
    · calc 63273 * (25804 * 25804 ^ k)
          = (63273 * 25804) * 25804 ^ k := by rw [Nat.mul_assoc]
        _ ≤ (10000 * (63273 + 100000)) * 25804 ^ k := Nat.mul_le_mul_right _ eD
        _ = 10000 * (63273 * 25804 ^ k + 100000 * 25804 ^ k) := by rw [Nat.mul_assoc, Nat.add_mul]
        _ ≤ 10000 * (10000 ^ k * sD (k + 14) + 10000 ^ k * sC (k + 14)) := Nat.mul_le_mul_left _ (by omega)
        _ = 10000 * 10000 ^ k * sD (k + 14 + 1) := by
            symm; rw [hcol.2.2.2.1, hEF.1, hEF.2, Nat.mul_assoc 10000, Nat.mul_add]


end Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW2
