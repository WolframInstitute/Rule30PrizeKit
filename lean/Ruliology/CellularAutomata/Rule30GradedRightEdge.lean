module

public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Graded lift on the right edge of Rule 30

The nonnegative integer graded lift from *Graded Layers and Pair Sources in Rule 30*
(https://doi.org/10.5281/zenodo.22747649, §13.2 and Corollary 3) is read in the
moving frame of the right edge. The Fibonacci bound is sharp once the diagonal
has reached its depth, and the top grade is one binomial basis element modulo two.
The evaluation bridge is stated for the kit's Rule30Diagonals.R. On the central
cut, from age five onwards, the positive top grade is even and can be dropped.

This uses the bitwise-OR multiplication and Pascal laws in
Rule30MahlerLucasEastAlgebra, and does not assert a period bound for the center.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GradedRightEdge

/-- Sum over the initial segment `[0,n)`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

private theorem sumN_zero (f : Nat → Nat) (n : Nat)
    (h : ∀ i < n, f i = 0) : sumN f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumN_ge (f : Nat → Nat) (n i : Nat)
    (hi : i < n) : f i ≤ sumN f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases h : i = n
    · subst i; omega
    · have h' := ih (by omega); omega

/-- The extra nonlinear grade is counted by multiplying the product by z. -/
def pair (f g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumN (fun i => f i * g (k-i)) (k+1)

/-- The nonnegative graded lift read at depth d from the maximum right edge. -/
def coeff : Nat → Nat → Nat → Nat
  | 0, d, k => if d=0 ∧ k=0 then 1 else 0
  | t+1, 0, k => coeff t 0 k
  | t+1, 1, k => coeff t 1 k + coeff t 0 k
  | t+1, d+2, k =>
    coeff t (d+2) k + coeff t (d+1) k + coeff t d k +
      pair (coeff t (d+1)) (coeff t d) k

/-- Fibonacci upper bound minus one: g(d)+1=F_(d+1), F_1=F_2=1. -/
def grade : Nat → Nat
  | 0 => 0
  | 1 => 0
  | d+2 => grade (d+1) + grade d + 1

/-- Every coefficient above the Fibonacci grade vanishes, at every age. -/
theorem coeff_zero_above (t d k : Nat) (h : grade d < k) : coeff t d k = 0 := by
  induction t generalizing d k with
  | zero =>
    simp [coeff]
    omega
  | succ t ih =>
    cases d with
    | zero => exact ih 0 k h
    | succ d =>
      cases d with
      | zero => simp [coeff, ih 1 k h, ih 0 k (by simpa [grade] using h)]
      | succ d =>
        have ha : grade (d+2) = grade (d+1) + grade d + 1 := rfl
        change grade (d+2) < k at h
        rw [ha] at h
        have hcap : grade (d+2) < k := by rw [ha]; exact h
        simp only [coeff]
        rw [ih (d+2) k hcap, ih (d+1) k (by omega), ih d k (by omega)]
        simp only [Nat.zero_add]
        cases k with
        | zero => omega
        | succ k =>
          apply sumN_zero
          intro i hi
          by_cases h' : grade (d+1) < i
          · rw [ih _ _ h', Nat.zero_mul]
          · rw [ih d (k-i) (by omega), Nat.mul_zero]

/-- At every age at least d, the extremal grade occurs with positive coefficient. -/
theorem coeff_top_pos (t d : Nat) (h : d ≤ t) : 0 < coeff t d (grade d) := by
  induction t generalizing d with
  | zero =>
    have : d=0 := by omega
    subst d
    decide
  | succ t ih =>
    cases d with
    | zero => exact ih 0 (by omega)
    | succ d =>
      cases d with
      | zero =>
        have h0 := ih 0 (by omega)
        change 0 < coeff t 1 0 + coeff t 0 0
        change 0 < coeff t 0 0 at h0
        omega
      | succ d =>
        have h1 := ih (d+1) (by omega)
        have h0 := ih d (by omega)
        let k := grade (d+1) + grade d
        have he : k - grade (d+1) = grade d := by dsimp [k]; omega
        have hlo := sumN_ge (fun i => coeff t (d+1) i * coeff t d (k-i))
          (k+1) (grade (d+1)) (by dsimp [k]; omega)
        rw [he] at hlo
        have pos := Nat.mul_pos h1 h0
        change 0 < coeff t (d+2) (k+1) + coeff t (d+1) (k+1) +
          coeff t d (k+1) + sumN (fun i => coeff t (d+1) i * coeff t d (k-i)) (k+1)
        omega

/-- In particular, the polynomial lifting the time-t center has exact grade g(t). -/
theorem center_grade_exact (t : Nat) :
    0 < coeff t t (grade t) ∧ ∀ k, grade t < k → coeff t t k = 0 :=
  ⟨coeff_top_pos t t (Nat.le_refl t), fun k h => coeff_zero_above t t k h⟩

#print axioms center_grade_exact

/-- A sum with only its i-th term possibly nonzero is that term. -/
private theorem sumN_single (f : Nat → Nat) (n i : Nat) (hi : i < n)
    (h : ∀ j < n, j ≠ i → f j = 0) : sumN f n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases hn : n = i
    · have h0 := sumN_zero f n (fun j hj => h j (by omega) (by omega))
      rw [h0, hn, Nat.zero_add]
    · rw [ih (by omega) (fun j hj hj' => h j (by omega) hj'), h n (by omega) hn, Nat.add_zero]

/-- At the highest grade exactly one nonlinear pair of grades contributes.
There are no linear contributions from the two shallower depths. -/
theorem top_step (t d : Nat) :
    coeff (t+1) (d+2) (grade (d+2)) =
      coeff t (d+2) (grade (d+2)) +
        coeff t (d+1) (grade (d+1)) * coeff t d (grade d) := by
  let a := grade (d+1)
  let b := grade d
  let k := a+b
  have E : k-a = b := by dsimp [k]; omega
  have h1 : grade (d+1) < k+1 := by dsimp [k,a]; omega
  have h2 : grade d < k+1 := by dsimp [k,b]; omega
  change coeff t (d+2) (k+1) + coeff t (d+1) (k+1) + coeff t d (k+1) +
    sumN (fun i => coeff t (d+1) i * coeff t d (k-i)) (k+1) =
      coeff t (d+2) (k+1) + coeff t (d+1) a * coeff t d b
  rw [coeff_zero_above _ _ _ h1, coeff_zero_above _ _ _ h2]
  simp only [Nat.add_zero]
  congr 1
  have key := sumN_single (fun i => coeff t (d+1) i * coeff t d (k-i)) (k+1) a
    (by dsimp [k]; omega) (by
      intro i _ ne
      by_cases hg : a < i
      · rw [coeff_zero_above t (d+1) i hg, Nat.zero_mul]
      · have hb : grade d < k-i := by dsimp [k,b] at *; omega
        rw [coeff_zero_above t d (k-i) hb, Nat.mul_zero])
  simpa only [E] using key

#print axioms top_step


open Rule30MahlerLucasEastAlgebra (binom2 pascal or_multiplication degree_outside)

/-- Index of the one binomial basis element giving the parity of the top layer. -/
def topIndex : Nat → Nat
  | 0 => 0
  | 1 => 1
  | d+2 => (topIndex (d+1) ||| topIndex d) + 1

/-- Read the parity bit of a nonnegative layer sum. -/
def odd (n : Nat) : Bool := decide (n % 2 = 1)

private theorem odd_add (a b : Nat) : odd (a+b) = (odd a ^^ odd b) := by
  unfold odd
  rw [Nat.add_mod a b 2]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb]

private theorem odd_mul (a b : Nat) : odd (a*b) = (odd a && odd b) := by
  unfold odd
  rw [Nat.mul_mod a b 2]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb]

private theorem binom0 (t : Nat) : binom2 t 0 = true := by simp [binom2]

/-- At every age and depth, the parity of the top grade is one binomial digit. -/
theorem top_parity (t d : Nat) :
    odd (coeff t d (grade d)) = binom2 t (topIndex d) := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      have cap : 0 < topIndex (d+1) := by cases d <;> simp [topIndex]
      rw [degree_outside cap]
      simp [coeff, odd]
  | succ t ih =>
    cases d with
    | zero => simpa [coeff,topIndex,binom0] using ih 0
    | succ d =>
      cases d with
      | zero =>
        change odd (coeff t 1 0 + coeff t 0 0) = binom2 (t+1) 1
        rw [odd_add]
        have h1 : odd (coeff t 1 0) = binom2 t 1 := ih 1
        have h0 : odd (coeff t 0 0) = binom2 t 0 := ih 0
        rw [h1,h0]
        exact (pascal t 0).symm
      | succ d =>
        rw [top_step, odd_add, odd_mul, ih (d+2), ih (d+1), ih d,
          or_multiplication]
        exact (pascal t (topIndex (d+1) ||| topIndex d)).symm

private theorem topIndex_lt_succ (d : Nat) : topIndex d < topIndex (d+1) := by
  cases d with
  | zero => decide
  | succ d =>
    have h : topIndex (d+1) ≤ (topIndex (d+1) ||| topIndex d) := by
      apply Nat.le_of_testBit
      intro i hi
      simp [Nat.testBit_or, hi]
    change topIndex (d+1) < (topIndex (d+1) ||| topIndex d) + 1
    omega

private theorem depth_lt_topIndex (d : Nat) (hd : 5 ≤ d) : d < topIndex d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction i with
  | zero => decide
  | succ i ih =>
    have h := topIndex_lt_succ (5+i)
    rw [← Nat.add_assoc]
    omega

/-- At every center age from 5 onward the positive top grade is even, and
so discarding that grade preserves the center's modulo-two readout. -/
theorem center_top_even (t : Nat) (ht : 5 ≤ t) :
    coeff t t (grade t) % 2 = 0 := by
  have z := (top_parity t t).trans (degree_outside (depth_lt_topIndex t ht))
  unfold odd at z
  have ne : ¬ coeff t t (grade t) % 2 = 1 := by simpa using z
  omega

#print axioms top_parity
#print axioms center_top_even


open Rule30Diagonals (R R_zero R_one_succ R_step center_eq_R)

private theorem sumN_congr' (f g : Nat → Nat) (n : Nat)
    (h : ∀ i < n, f i = g i) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumN_add (f g : Nat → Nat) (n : Nat) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN, ih]; omega

private theorem sumN_mul (a : Nat) (f : Nat → Nat) (n : Nat) :
    sumN (fun i => a * f i) n = a * sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => simp only [sumN, ih, Nat.mul_add]

private theorem sumN_extend (f : Nat → Nat) (m n : Nat)
    (le : m ≤ n) (z : ∀ i, m ≤ i → f i = 0) : sumN f n = sumN f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m = n+1
    · simp [h]
    · rw [sumN, ih (by omega), z n (by omega), Nat.add_zero]

private theorem triangle (f g : Nat → Nat) (n : Nat) :
    sumN (pair f g) (n+1) = sumN (fun i => f i * sumN g (n-i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN, ih, sumN]
    have aux :
        sumN (fun i => f i * sumN g (n+1-i)) n =
          sumN (fun i => f i * sumN g (n-i)) n +
          sumN (fun i => f i * g (n-i)) n := by
      rw [← sumN_add]
      apply sumN_congr'
      intro i hi
      rw [show n+1-i = (n-i)+1 by omega, sumN, Nat.mul_add]
    rw [aux]
    rw [show n+1-n = 1 by omega]
    simp only [pair, sumN, Nat.sub_self, Nat.zero_add]
    omega

private theorem pair_mass (f g : Nat → Nat) (a b : Nat)
    (hf : ∀ i, a < i → f i = 0) (hg : ∀ i, b < i → g i = 0) :
    sumN (pair f g) (a+b+2) = sumN f (a+1) * sumN g (b+1) := by
  rw [show a+b+2 = (a+b+1)+1 by omega, triangle]
  rw [sumN_extend _ (a+1) (a+b+1) (by omega) (by
    intro i hi
    rw [hf i (by omega), Nat.zero_mul])]
  rw [Nat.mul_comm, ← sumN_mul]
  apply sumN_congr'
  intro i hi
  rw [sumN_extend g (b+1) (a+b+1-i) (by omega) (fun j hj => hg j (by omega)),
    Nat.mul_comm]

/-- Evaluation of the finite graded series at z=1. -/
def mass (t d : Nat) : Nat := sumN (coeff t d) (grade d + 1)

private theorem mass_at_zero (t : Nat) : mass t 0 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => exact ih

private theorem mass_at_one (t : Nat) : mass (t+1) 1 = mass t 1 + 1 := by
  simp only [mass, grade, sumN, coeff, Nat.zero_add]
  have E := mass_at_zero t
  simp only [mass, grade, sumN, Nat.zero_add] at E
  rw [E]

private theorem mass_step (t d : Nat) :
    mass (t+1) (d+2) = mass t (d+2) + mass t (d+1) + mass t d +
      mass t (d+1) * mass t d := by
  let a := grade (d+1)
  let b := grade d
  change sumN _ (a+b+2) =
    sumN _ (a+b+2) + sumN _ (a+1) + sumN _ (b+1) + sumN _ (a+1)*sumN _ (b+1)
  have he (i : Nat) : coeff (t+1) (d+2) i =
      coeff t (d+2) i + coeff t (d+1) i + coeff t d i +
      pair (coeff t (d+1)) (coeff t d) i := rfl
  rw [sumN_congr' _ (fun i => _) _ (fun i _ => he i)]
  simp only [sumN_add]
  rw [pair_mass _ _ a b (fun i hi => coeff_zero_above _ _ _ hi)
    (fun i hi => coeff_zero_above _ _ _ hi)]
  rw [sumN_extend (coeff t (d+1)) (a+1) _ (by omega)
        (fun i hi => coeff_zero_above _ _ _ (by change a < i; omega)),
      sumN_extend (coeff t d) (b+1) _ (by omega)
        (fun i hi => coeff_zero_above _ _ _ (by change b < i; omega))]

/-- Evaluating the graded lift at z=1 and taking parity gives exactly
the official Rule 30 right diagonal at every age and depth. -/
theorem mass_parity (t d : Nat) : odd (mass t d) = R d t := by
  induction t generalizing d with
  | zero =>
    cases d with
    | zero => decide
    | succ d =>
      have mz : mass 0 (d+1) = 0 := by
        apply sumN_zero
        intro i _
        simp [coeff]
      rw [mz]
      simp [odd, R, Rule30Jen.cell]
      omega
  | succ t ih =>
    cases d with
    | zero => rw [mass_at_zero, R_zero]; decide
    | succ d =>
      cases d with
      | zero =>
        rw [mass_at_one, odd_add, ih, R_one_succ]
        cases R 1 t <;> decide
      | succ d =>
        rw [mass_step, odd_add, odd_add, odd_add, odd_mul, ih, ih, ih, R_step]
        cases R (d+2) t <;> cases R (d+1) t <;> cases R d t <;> decide

/-- Above age four the top integer grade is positive but even; reading
every strictly lower grade is therefore sufficient for the actual center. -/
theorem center_parity_below_top (t : Nat) (ht : 5 ≤ t) :
    odd (sumN (coeff t t) (grade t)) = Rule30Jen.cell t 0 := by
  have bridge := mass_parity t t
  unfold mass at bridge
  rw [sumN, odd_add, center_eq_R] at *
  have E : odd (coeff t t (grade t)) = false := by simp [odd, center_top_even t ht]
  simpa [E] using bridge

#print axioms mass_parity
#print axioms center_parity_below_top

end Ruliology.CellularAutomata.Rule30GradedRightEdge

