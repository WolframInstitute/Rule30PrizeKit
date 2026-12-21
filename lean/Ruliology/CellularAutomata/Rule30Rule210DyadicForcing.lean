module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WallDeadlines
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Dyadic forcing for rule 210 beside a white wall

`Rule30WallDeadlines` runs every rule `left xor h (centre, right)` in the zero-boundary frame `zr h`
and proves, for rule 210 (`h210 b c = !b && c`), that depth `1` cannot stay black at every even
tick (`deadline_h210`). Its `even_diag_h210` shows that, while depth `1` is black at the even ticks,
the cells with depth plus tick even copy depth `1` along anti-diagonals. This module describes the
other parity class exactly and reads off which of its cells are forced.

* `closed_form`: if depth `1` is black at every even tick up to `T`, the cell at depth `n + 1` on the
  odd anti-diagonal `e` (tick `e - (n + 1)`, `e ≤ T + 1`) is the XOR over `r ≤ n` of
  `gates L e r && binom2 (n - r) r`. Here `gates L e r` is the AND of the `r` bits `!x (e - 2, 1)`,
  `!x (e - 4, 1)`, …, read from depth `1` at the odd ticks, and `binom2` is the binomial coefficient
  modulo `2` of `Rule30MahlerLucasEastAlgebra`. Given the trace, this parity class is linear over
  `GF(2)`.
* `lucas_complement`: `binom2 (2 ^ j - 1 - r) r = false` for `r ≥ 1`, since `2 ^ j - 1 - r` is the
  complement of `r` in `j` bits.
* `forced_pow`: so if depth `1` is black at every even tick up to `T`, the cell at depth `2 ^ j`
  (`j ≥ 1`) is black at every odd tick `t` with `t + 2 ^ j ≤ T + 1`, whatever depth `1` does at the
  odd ticks. (Exhaustively and by SAT, these powers of two are the only forced cells at odd ticks to
  depth 130.)
* `deadline_pow`, `deadline_two_mul_add_two`: a start supported within `[1, W]` turns depth `1`
  white at some even tick at most `2 ^ j` for every `2 ^ j ≥ W + 2`, so at most `2 * W + 2`. This
  is below the deadline of `deadline_h210` at every width `W ≥ 1`. Enumerating every start of width
  at most 20 finds the bound attained at `W = 3, 5, 11, 13`.

Rule 210 is not rule 30. For rule 30 nothing beyond depth `1` is forced in this way (exhaustively
to depth 48), so this says nothing about `Q01`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30Rule210DyadicForcing

open Rule30WallDeadlines
open Rule30MahlerLucasEastAlgebra (binom2 subset_bits degree_outside pascal)

/-! ### XOR sums -/

/-- The XOR of `f r` over `r < m`. -/
def xsum (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => xor (xsum f m) (f m)

theorem xsum_shift (f : Nat → Bool) (m : Nat) :
    xsum f (m + 1) = xor (f 0) (xsum (fun r => f (r + 1)) m) := by
  induction m with
  | zero =>
    show xor false (f 0) = xor (f 0) false
    cases f 0 <;> rfl
  | succ m ih =>
    show xor (xsum f (m + 1)) (f (m + 1)) = xor (f 0) (xor (xsum (fun r => f (r + 1)) m) (f (m + 1)))
    rw [ih]
    cases f 0 <;> cases xsum (fun r => f (r + 1)) m <;> cases f (m + 1) <;> rfl

theorem xsum_xor (f g : Nat → Bool) (m : Nat) :
    xsum (fun r => xor (f r) (g r)) m = xor (xsum f m) (xsum g m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show xor (xsum (fun r => xor (f r) (g r)) m) (xor (f m) (g m))
      = xor (xor (xsum f m) (f m)) (xor (xsum g m) (g m))
    rw [ih]
    cases xsum f m <;> cases xsum g m <;> cases f m <;> cases g m <;> rfl

theorem and_xsum (b : Bool) (f : Nat → Bool) (m : Nat) :
    (b && xsum f m) = xsum (fun r => b && f r) m := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
    show (b && xor (xsum f m) (f m)) = xor (xsum (fun r => b && f r) m) (b && f m)
    rw [← ih]
    cases b <;> cases xsum f m <;> cases f m <;> rfl

theorem xsum_congr {f g : Nat → Bool} {m : Nat} (h : ∀ r, r < m → f r = g r) :
    xsum f m = xsum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show xor (xsum f m) (f m) = xor (xsum g m) (g m)
    rw [ih (fun r hr => h r (by omega)), h m (by omega)]

/-- A sum whose only true term is the first. -/
theorem xsum_first {f : Nat → Bool} {m : Nat} (h0 : f 0 = true)
    (hr : ∀ r, 0 < r → r < m → f r = false) (hm : 0 < m) : xsum f m = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    show xor (xsum f m) (f m) = true
    cases m with
    | zero => rw [h0]; rfl
    | succ m =>
      rw [ih (fun r h1 h2 => hr r h1 (by omega)) (by omega), hr (m + 1) (by omega) (by omega)]
      rfl

/-! ### Binomial coefficients modulo 2 -/

theorem binom2_zero_right (t : Nat) : binom2 t 0 = true := by
  simp [binom2]

private theorem bool_eq {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem halvings (t a : Nat) :
    binom2 t a = (decide (a % 2 = 0 ∨ t % 2 = 1) && binom2 (t / 2) (a / 2)) := by
  apply bool_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq, subset_bits]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_cases x : a % 2 = 0
      · exact Or.inl x
      · exact Or.inr (Nat.mod_two_eq_one_iff_testBit_zero.mpr
          (h 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))))
    · intro j aBit
      rw [Nat.testBit_div_two]
      exact h (j + 1) (by simpa only [Nat.testBit_div_two] using aBit)
  · rintro ⟨low, high⟩ j aBit
    cases j with
    | zero =>
      rcases low with even | odd
      · have := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
        rw [this] at aBit
        cases aBit
      · exact Nat.mod_two_eq_one_iff_testBit_zero.mp odd
    | succ j =>
      simpa only [Nat.testBit_div_two] using high j (by simpa only [Nat.testBit_div_two] using aBit)

/-- **Lucas at a power of two.** `2 ^ j - 1 - r` is the complement of `r` in `j` bits, so the
binomial coefficient `C(2 ^ j - 1 - r, r)` is even for every `r ≥ 1`. -/
theorem lucas_complement (j : Nat) : ∀ r, 0 < r → binom2 (2 ^ j - 1 - r) r = false := by
  induction j with
  | zero =>
    intro r hr
    exact degree_outside (by rw [Nat.pow_zero]; omega)
  | succ j ih =>
    intro r hr
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    by_cases hbig : 2 ^ (j + 1) ≤ r
    · exact degree_outside (by omega)
    rw [halvings]
    by_cases hodd : r % 2 = 1
    · have : ¬ (r % 2 = 0 ∨ (2 ^ (j + 1) - 1 - r) % 2 = 1) := by omega
      simp [this]
    · have h1 : (2 ^ (j + 1) - 1 - r) / 2 = 2 ^ j - 1 - r / 2 := by omega
      rw [h1, ih (r / 2) (by omega), Bool.and_false]

/-! ### The odd parity class of rule 210 -/

/-- The AND of the `r` gate bits `!x (e - 2, 1)`, `!x (e - 4, 1)`, …, read from depth `1`. -/
def gates (L : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | e, r + 1 => (!zr h210 L (e - 2) 1) && gates L (e - 2) r

/-- One Pascal step of the closed form, for any gate sequence `G`. -/
theorem pascal_step (G : Nat → Bool) (m : Nat) :
    xsum (fun r => G r && binom2 (m + 1 - r) r) (m + 2)
      = xor (xsum (fun r => G r && binom2 (m - r) r) (m + 1))
          (xsum (fun r => G (r + 1) && binom2 (m - 1 - r) r) m) := by
  have top : (G (m + 1) && binom2 (m + 1 - (m + 1)) (m + 1)) = false := by
    rw [degree_outside (by omega), Bool.and_false]
  show xor (xsum (fun r => G r && binom2 (m + 1 - r) r) (m + 1))
      (G (m + 1) && binom2 (m + 1 - (m + 1)) (m + 1)) = _
  rw [top, Bool.xor_false, xsum_shift, xsum_shift]
  simp only [Nat.sub_zero, binom2_zero_right]
  have inner : xsum (fun r => G (r + 1) && binom2 (m + 1 - (r + 1)) (r + 1)) m
      = xor (xsum (fun r => G (r + 1) && binom2 (m - (r + 1)) (r + 1)) m)
          (xsum (fun r => G (r + 1) && binom2 (m - 1 - r) r) m) := by
    rw [← xsum_xor]
    apply xsum_congr
    intro r hr
    have e1 : m + 1 - (r + 1) = (m - 1 - r) + 1 := by omega
    have e2 : m - (r + 1) = m - 1 - r := by omega
    rw [e1, e2, pascal]
    cases G (r + 1) <;> cases binom2 (m - 1 - r) (r + 1) <;> cases binom2 (m - 1 - r) r <;> rfl
  rw [inner]
  cases G 0 <;> cases xsum (fun r => G (r + 1) && binom2 (m - (r + 1)) (r + 1)) m <;>
    cases xsum (fun r => G (r + 1) && binom2 (m - 1 - r) r) m <;> rfl

/-- **Closed form of the odd parity class.** If depth `1` is black at every even tick up to `T`, the
cell at depth `n + 1` on the odd anti-diagonal `e ≤ T + 1` is a binomial sum of gate products. -/
theorem closed_form {L : Nat → Bool} {T : Nat}
    (hblack : ∀ s, 2 * s ≤ T → zr h210 L (2 * s) 1 = true) :
    ∀ n e, e % 2 = 1 → n + 1 ≤ e → e ≤ T + 1 →
      zr h210 L (e - (n + 1)) (n + 1) = xsum (fun r => gates L e r && binom2 (n - r) r) (n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro e he hn hT
    cases n with
    | zero =>
      have h := hblack ((e - 1) / 2) (by omega)
      rw [show 2 * ((e - 1) / 2) = e - (0 + 1) by omega] at h
      rw [h]
      rfl
    | succ m =>
      have hinv := zr_inv h210 L (e - (m + 2)) m
      have hcopy := (even_diag_h210 hblack m (e - (m + 2)) (by omega) (by omega)).1
      rw [show 2 * ((m + 1 + (e - (m + 2)) - 2) / 2) + 1 = e - 2 by omega] at hcopy
      have hprev := ih m (by omega) e he (by omega) hT
      rw [show e - (m + 2) + 1 = e - (m + 1) by omega, hprev, hcopy] at hinv
      rw [show e - (m + 1 + 1) = e - (m + 2) by omega, show m + 1 + 1 = m + 2 by omega, hinv,
        pascal_step]
      congr 1
      show (!zr h210 L (e - 2) 1 && zr h210 L (e - (m + 2)) m) = _
      cases m with
      | zero =>
        rw [zr_wall, Bool.and_false]
        rfl
      | succ p =>
        have hlow := ih p (by omega) (e - 2) (by omega) (by omega) (by omega)
        rw [show e - 2 - (p + 1) = e - (p + 1 + 2) by omega] at hlow
        rw [hlow, and_xsum]
        apply xsum_congr
        intro r _
        show (!zr h210 L (e - 2) 1 && (gates L (e - 2) r && binom2 (p - r) r))
          = ((!zr h210 L (e - 2) 1 && gates L (e - 2) r) && binom2 (p + 1 - 1 - r) r)
        rw [show p + 1 - 1 - r = p - r by omega, Bool.and_assoc]

/-- **Forced black cells at the powers of two.** If depth `1` is black at every even tick up to
`T`, depth `2 ^ j` (`j ≥ 1`) is black at every odd tick `t` with `t + 2 ^ j ≤ T + 1`. -/
theorem forced_pow {L : Nat → Bool} {T : Nat}
    (hblack : ∀ s, 2 * s ≤ T → zr h210 L (2 * s) 1 = true)
    {t j : Nat} (hj : 1 ≤ j) (ht : t % 2 = 1) (hT : t + 2 ^ j ≤ T + 1) :
    zr h210 L t (2 ^ j) = true := by
  have hp : 2 ^ j = 2 * 2 ^ (j - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hpos : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _
  have h := closed_form hblack (2 ^ j - 1) (t + 2 ^ j) (by omega) (by omega) hT
  rw [show 2 ^ j - 1 + 1 = 2 ^ j by omega, show t + 2 ^ j - 2 ^ j = t by omega] at h
  rw [h]
  apply xsum_first
  · show (true && binom2 (2 ^ j - 1 - 0) 0) = true
    rw [binom2_zero_right]
    rfl
  · intro r hr _
    show (gates L (t + 2 ^ j) r && binom2 (2 ^ j - 1 - r) r) = false
    rw [lucas_complement j r hr, Bool.and_false]
  · omega

/-- **Dyadic wall deadline.** A start supported within `[1, W]` turns depth `1` white at some even
tick at most `2 ^ j`, for every `j` with `W + 2 ≤ 2 ^ j`. -/
theorem deadline_pow {L : Nat → Bool} {W j : Nat} (hW : ∀ k, W < k → L k = false)
    (hj : W + 2 ≤ 2 ^ j) : ∃ s, 2 * s ≤ 2 ^ j ∧ zr h210 L (2 * s) 1 = false := by
  apply Classical.byContradiction
  intro hno
  have hblack : ∀ s, 2 * s ≤ 2 ^ j → zr h210 L (2 * s) 1 = true := by
    intro s hs
    cases hc : zr h210 L (2 * s) 1 with
    | true => rfl
    | false => exact absurd ⟨s, hs, hc⟩ hno
  have hj1 : 1 ≤ j := by
    cases j with
    | zero => rw [Nat.pow_zero] at hj; omega
    | succ j => omega
  have hon := forced_pow hblack (t := 1) hj1 rfl (by omega)
  have hoff := zr_false_of_gt (h := h210) rfl hW 1 (2 ^ j) (by omega)
  rw [hon] at hoff
  cases hoff

/-- Every `n ≥ 1` has a power of two in `[n, 2 n)`. -/
theorem exists_pow_between : ∀ n, 1 ≤ n → ∃ j, n ≤ 2 ^ j ∧ 2 ^ j < 2 * n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, by rw [h1, Nat.pow_zero]; omega⟩
    obtain ⟨j, hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
    have p1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have p2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    by_cases hc : n ≤ 2 ^ (j + 1)
    · exact ⟨j + 1, hc, by omega⟩
    · exact ⟨j + 2, by omega, by omega⟩

/-- **Linear form of the dyadic deadline.** A start supported within `[1, W]` turns depth `1` white
at some even tick at most `2 * W + 2`. -/
theorem deadline_two_mul_add_two {L : Nat → Bool} {W : Nat} (hW : ∀ k, W < k → L k = false) :
    ∃ s, 2 * s ≤ 2 * W + 2 ∧ zr h210 L (2 * s) 1 = false := by
  obtain ⟨j, hlo, hhi⟩ := exists_pow_between (W + 2) (by omega)
  obtain ⟨s, hs, hz⟩ := deadline_pow hW hlo
  exact ⟨s, by omega, hz⟩

end Rule30Rule210DyadicForcing
end Ruliology.CellularAutomata
