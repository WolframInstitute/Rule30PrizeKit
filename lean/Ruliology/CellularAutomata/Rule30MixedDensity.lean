module

public import Ruliology.CellularAutomata.Rule30MixedOneCell

/-!
# Sharp prefix density oscillation for the mixed Rule 30/90 center

For the mixed machine of Rule30MixedOneCell, the center is black at odd ticks
and at all ticks in alternating dyadic blocks. We count the complete blocks
and a partial final block.
The exact prefix counts give sharp asymptotic extrema 2/3 and 5/6 and
refute HalfDensity for the entire initial-row family of odd_cells_free.
The machine is not Rule 30, and Problem 2 is not decided.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MixedDensity

open Rule30MixedOneCell

open Rule30LeftAntiPeriod (blackCountFor blackCountFor_succ HalfDensity)

/-- Count the first r ticks in an all-black dyadic block. -/
private theorem full_block (m : Nat) (hm : m % 2 = 0) (r : Nat)
    (hr : r ≤ 2^m) :
    blackCountFor c (2^m-1+r) = blackCountFor c (2^m-1)+r := by
  have hp := Nat.two_pow_pos m
  have hp' : 2^(m+1) = 2*2^m := by rw [Nat.pow_succ]; omega
  induction r with
  | zero => simp
  | succ r ih =>
    have hblack : c (2^m-1+r) = true := by
      unfold c
      rw [lam_eq (m := m) (by omega) (by omega)]
      simp [hm]
    calc
      blackCountFor c (2^m-1+(r+1)) =
          blackCountFor c ((2^m-1+r)+1) := by
            rw [show 2^m-1+(r+1) = (2^m-1+r)+1 by omega]
      _ = blackCountFor c (2^m-1+r) + 1 := by
        rw [blackCountFor_succ]
        simp [hblack]
      _ = (blackCountFor c (2^m-1)+r) + 1 :=
        congrArg (fun x : Nat => x + 1) (ih (by omega))
      _ = blackCountFor c (2^m-1)+(r+1) := Nat.add_assoc _ _ _

/-- The odd-indexed dyadic blocks start at an odd tick, then alternate. -/
private theorem half_block (m : Nat) (hm : m % 2 = 1) (r : Nat)
    (hr : r ≤ 2^m) :
    blackCountFor c (2^m-1+r) = blackCountFor c (2^m-1)+(r+1)/2 := by
  have hp := Nat.two_pow_pos m
  have hp' : 2^(m+1) = 2*2^m := by rw [Nat.pow_succ]; omega
  have hp2 := even_pow (u := m) (by omega)
  induction r with
  | zero => simp
  | succ r ih =>
    have hc : c (2^m-1+r) = decide (r % 2 = 0) := by
      unfold c
      rw [lam_eq (m := m) (by omega) (by omega)]
      simp [hm, show (2^m-1+r) % 2 = 1 ↔ r % 2 = 0 by omega]
    rw [show 2^m-1+(r+1) = (2^m-1+r)+1 by omega, blackCountFor_succ,
      ih (by omega), hc]
    by_cases he : r % 2 = 0
    · simp [he]
      omega
    · simp [he]
      omega

private theorem pow_even (h : Nat) : 2^(2*h) = 4^h := by
  rw [Nat.pow_mul]

private theorem pow_odd (h : Nat) : 2^(2*h+1) = 2*4^h := by
  rw [Nat.pow_succ, pow_even]
  omega

private theorem pow_next (h : Nat) : 4^(h+1) = 4*4^h := by
  rw [Nat.pow_succ]
  omega

private theorem four_pos (h : Nat) : 0 < 4^h := by
  rw [←pow_even]
  exact Nat.two_pow_pos _

theorem full_partial (h r : Nat) (hr : r ≤ 4^h) :
    blackCountFor c (4^h-1+r) = blackCountFor c (4^h-1)+r := by
  have z := full_block (2*h) (by omega) r (by rwa [pow_even])
  simpa only [pow_even] using z

theorem half_partial (h r : Nat) (hr : r ≤ 2*4^h) :
    blackCountFor c (2*4^h-1+r) = blackCountFor c (2*4^h-1)+(r+1)/2 := by
  have z := half_block (2*h+1) (by omega) r (by rwa [pow_odd])
  simpa only [pow_odd] using z

/-- Counts at the lower dyadic endpoints; no divisions in the theorem. -/
theorem lower_endpoint (h : Nat) :
    3*blackCountFor c (4^h-1)+2 = 2*4^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp := four_pos h
    have a := full_partial h (4^h) (by omega)
    rw [show 4^h-1+4^h = 2*4^h-1 by omega] at a
    have b := half_partial h (2*4^h) (by omega)
    rw [show 2*4^h-1+2*4^h = 4*4^h-1 by omega] at b
    rw [pow_next]
    omega

/-- Counts at the upper dyadic endpoints. -/
theorem upper_endpoint (h : Nat) :
    3*blackCountFor c (2*4^h-1)+2 = 5*4^h := by
  have hp := four_pos h
  have l := lower_endpoint h
  have a := full_partial h (4^h) (by omega)
  rw [show 4^h-1+4^h = 2*4^h-1 by omega] at a
  omega

/-- Every nonempty prefix has black count between the sharp asymptotic slopes. -/
theorem prefix_bounds (n : Nat) (hn : 0 < n) :
    2*n ≤ 3*blackCountFor c n ∧ 6*blackCountFor c n ≤ 5*n+2 := by
  obtain ⟨m, lo, hi⟩ := top n (by omega)
  let h := m/2
  have hp := four_pos h
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have em : m = 2*h := by dsimp [h]; omega
    rw [em, pow_even] at lo
    rw [em, pow_odd] at hi
    have p := full_partial h (n-(4^h-1)) (by omega)
    rw [show 4^h-1+(n-(4^h-1)) = n by omega] at p
    have l := lower_endpoint h
    omega
  · have em : m = 2*h+1 := by dsimp [h]; omega
    rw [em, pow_odd] at lo
    have em' : m+1 = 2*(h+1) := by omega
    rw [em', pow_even, pow_next] at hi
    have p := half_partial h (n-(2*4^h-1)) (by omega)
    rw [show 2*4^h-1+(n-(2*4^h-1)) = n by omega] at p
    have u := upper_endpoint h
    omega

/-- The finite upper bound is attained at the first tick of every half block. -/
theorem sharp_upper (h : Nat) :
    6*blackCountFor c (2*4^h) = 5*(2*4^h)+2 := by
  have hp := four_pos h
  have u := upper_endpoint h
  have p := half_partial h 1 (by omega)
  rw [show 2*4^h-1+1 = 2*4^h by omega] at p
  omega

open Rule30ThreeRepeats (mixed)

/-- The same exact prefix law holds for the entire initial-row family of odd_cells_free. -/
theorem free_prefix (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) (n : Nat) :
    blackCountFor (fun t => mixed r t 0) n = blackCountFor c n := by
  have e : (fun t => mixed r t 0) = c :=
    funext (odd_cells_free r white black first evens).1
  rw [e]

/-- Every nonempty prefix in the family satisfies the two count bounds. -/
theorem free_bounds (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) (n : Nat) (hn : 0 < n) :
    2*n ≤ 3*blackCountFor (fun t => mixed r t 0) n ∧
      6*blackCountFor (fun t => mixed r t 0) n ≤ 5*n+2 := by
  rw [free_prefix r white black first evens]
  exact prefix_bounds n hn

/-- The two dyadic endpoint counts for every first row in the family. -/
theorem free_endpoints (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) (h : Nat) :
    3*blackCountFor (fun t => mixed r t 0) (4^h-1)+2 = 2*4^h ∧
      3*blackCountFor (fun t => mixed r t 0) (2*4^h-1)+2 = 5*4^h := by
  simp only [free_prefix r white black first evens]
  exact ⟨lower_endpoint h, upper_endpoint h⟩

/-- Exact attainment of the finite upper bound throughout the family. -/
theorem free_sharp_upper (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) (h : Nat) :
    6*blackCountFor (fun t => mixed r t 0) (2*4^h) = 5*(2*4^h)+2 := by
  rw [free_prefix r white black first evens]
  exact sharp_upper h

/-- Any sequence satisfying the lower prefix bound fails half-density. -/
theorem not_half {f : Nat → Bool} (h : ∀ n, 0 < n → 2*n ≤ 3*blackCountFor f n) :
    ¬ HalfDensity f := by
  intro d
  obtain ⟨N, hN⟩ := d 4 (by decide)
  have a := hN (N+1) (by omega)
  have b := h (N+1) (by omega)
  omega

/-- The center of every first row in the family fails half-density. -/
theorem free_not_half (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) :
    ¬ HalfDensity (fun t => mixed r t 0) := by
  exact not_half fun n hn => (free_bounds r white black first evens n hn).1

end Ruliology.CellularAutomata.Rule30MixedDensity
