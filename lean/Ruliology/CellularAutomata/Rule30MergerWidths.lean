module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30: a one-step merger of the zero-wall step at every width

Write the zero-wall west step of Rule 30 on a row read as a natural number (lowest bit next to the
wall) as `F y = (y >>> 1) ^^^ (y ||| (y <<< 1))`.

* `merger_every_width`: for every `k ≥ 1` and every `m`,
  `F (2 ^ k * (4 m + 3) - 1) = F (2 ^ k * (4 m + 3))`. Read from the wall, the two rows are
  `1^k 0 1 m` and `0^k 1 1 m`: they differ in exactly the `k + 1` cells next to the wall and have the
  same successor, whatever their upper part `m`.
* `merger_odd_even`: in each such pair the first row is odd and the second is even, the two branches
  of the backward transducer `Rule30ZeroBoundary.back`.
* `merger_width_four`: the case `k = 2`, `F (16 m + 11) = F (16 m + 12)`.

**Method.** Bit `i` of `F y` is `y (i + 1) xor (y i or y (i - 1))` (`testBit_F`). The two rows agree
from bit `k + 1` on; below it the black block `1^k` and the single black cell at bit `k` give the
same outputs, and at bits `k + 1` and `k + 2` the black cell at bit `k + 1` masks the difference.
No finite check is used.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30MergerWidths

/-- The zero-wall west step on a row read as a natural number. -/
def F (y : Nat) : Nat := (y >>> 1) ^^^ (y ||| (y <<< 1))

theorem testBit_F (y i : Nat) :
    (F y).testBit i =
      (y.testBit (i + 1) ^^ (y.testBit i || (decide (1 ≤ i) && y.testBit (i - 1)))) := by
  simp only [F, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  rw [Nat.add_comm 1 i]

theorem pow_split (k m : Nat) :
    2 ^ k * (4 * m + 3) = 2 ^ (k + 2) * m + 2 ^ k * 3 := by
  rw [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, show (2 : Nat) ^ 2 = 4 by rfl, Nat.mul_left_comm]

theorem bits_low (k m : Nat) :
    ∀ j, (2 ^ k * (4 * m + 3) - 1).testBit j =
      if j < k then true else if j = k then false else if j = k + 1 then true
      else m.testBit (j - (k + 2)) := by
  intro j
  have e : 2 ^ k * (4 * m + 3) - 1 = 2 ^ (k + 2) * m + (2 ^ k * 2 + (2 ^ k - 1)) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_split]
    omega
  have hr : 2 ^ k * 2 + (2 ^ k - 1) < 2 ^ (k + 2) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_add]; omega
  have hs : 2 ^ k - 1 < 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  rw [e, Nat.testBit_two_pow_mul_add m hr, Nat.testBit_two_pow_mul_add 2 hs,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : j < k
  · simp [h1, show j < k + 2 by omega]
  · by_cases h2 : j = k
    · subst h2; simp
    · by_cases h3 : j = k + 1
      · subst h3
        have t : Nat.testBit 2 1 = true := by decide
        simp [t]
      · have h4 : ¬ j < k + 2 := by omega
        simp [h1, h2, h3, h4]

theorem bits_high (k m : Nat) :
    ∀ j, (2 ^ k * (4 * m + 3)).testBit j =
      if j < k then false else if j = k then true else if j = k + 1 then true
      else m.testBit (j - (k + 2)) := by
  intro j
  have e : 2 ^ k * (4 * m + 3) = 2 ^ (k + 2) * m + (2 ^ k * 3 + 0) := by
    rw [pow_split]
    rfl
  have hr : 2 ^ k * 3 + 0 < 2 ^ (k + 2) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.pow_add]; omega
  have hs : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  rw [e, Nat.testBit_two_pow_mul_add m hr, Nat.testBit_two_pow_mul_add 3 hs]
  by_cases h1 : j < k
  · simp [h1, show j < k + 2 by omega]
  · by_cases h2 : j = k
    · subst h2; simp
    · by_cases h3 : j = k + 1
      · subst h3
        have t : Nat.testBit 3 1 = true := by decide
        simp [t]
      · have h4 : ¬ j < k + 2 := by omega
        simp [h1, h2, h3, h4]

/-- A one-step merger at every width: the rows `1^k 0 1 m` and `0^k 1 1 m` (read from the wall)
have the same successor. -/
theorem merger_every_width (k m : Nat) (hk : 1 ≤ k) :
    F (2 ^ k * (4 * m + 3) - 1) = F (2 ^ k * (4 * m + 3)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_F, testBit_F, bits_low, bits_low, bits_low, bits_high, bits_high, bits_high]
  by_cases a : i + 1 < k
  · have : i < k := by omega
    by_cases b : 1 ≤ i
    · simp [a, this, b, show i - 1 < k by omega]
    · simp [a, this, b]
  · by_cases a1 : i + 1 = k
    · subst a1
      by_cases b : 1 ≤ i
      · simp [b, show i - 1 < i + 1 by omega]
      · simp [b]
    · by_cases a2 : i = k
      · subst a2
        simp [show i - 1 < i by omega, show 1 ≤ i by omega]
      · by_cases a3 : i = k + 1
        · subst a3
          simp [show ¬ k + 1 + 1 < k by omega, show k + 1 + 1 ≠ k by omega]
        · by_cases a4 : i = k + 2
          · subst a4
            simp [show ¬ k + 2 + 1 < k by omega, show k + 2 + 1 ≠ k by omega,
              show ¬ k + 2 < k by omega]
            cases m.testBit 0 <;> cases m.testBit 1 <;> simp
          · have h1 : ¬ i + 1 < k := by omega
            have h2 : ¬ i < k := by omega
            have h3 : ¬ i - 1 < k := by omega
            simp [h1, h2, h3, a1, a2, a3, show i - 1 ≠ k by omega, show i - 1 ≠ k + 1 by omega]

theorem merger_odd_even (k m : Nat) (hk : 1 ≤ k) :
    (2 ^ k * (4 * m + 3) - 1) % 2 = 1 ∧ (2 ^ k * (4 * m + 3)) % 2 = 0 := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [h2]
  constructor
  · have : 2 * 2 ^ (k - 1) * (4 * m + 3) = 2 * (2 ^ (k - 1) * (4 * m + 3)) := by
      rw [Nat.mul_assoc]
    rw [this]
    have : 1 ≤ 2 ^ (k - 1) * (4 * m + 3) := Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · rw [Nat.mul_assoc]; omega

theorem merger_width_four (m : Nat) : F (16 * m + 11) = F (16 * m + 12) := by
  have h := merger_every_width 2 m (by decide)
  have e1 : 2 ^ 2 * (4 * m + 3) - 1 = 16 * m + 11 := by omega
  have e2 : 2 ^ 2 * (4 * m + 3) = 16 * m + 12 := by omega
  rw [e1, e2] at h
  exact h

end Rule30MergerWidths
end Ruliology.CellularAutomata
