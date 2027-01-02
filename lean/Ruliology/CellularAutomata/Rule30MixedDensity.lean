module

public import Ruliology.CellularAutomata.Rule30MixedOneCell
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Sharp prefix density oscillation for the mixed Rule 30/90 center

Use the formula proved by Mateus Felipe da Silveira Vieira with Claude
in Rule30MixedOneCell (kit f7f9ebb41838074dc6fcaf0a13d936ca56c2021b).
The center is black at odd ticks and at all ticks in alternating dyadic
blocks. We count the complete blocks and a partial final block.
The resulting sharp asymptotic extrema are 2/3 and 5/6. All headlines
below are integer statements, not an analytic limit theorem.
This concerns the mixed machine, NOT the original Rule 30 single seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MixedDensity

open Rule30MixedOneCell

/-- Number of true entries among the first N ticks. -/
def prefixCount (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => prefixCount f n + if f n then 1 else 0

theorem prefix_eq_list (f : Nat → Bool) (n : Nat) :
    prefixCount f n = ((List.range n).filter f).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixCount, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : f n <;> simp [h]

/-- Count the first r ticks in an all-black dyadic block. -/
private theorem full_block (m : Nat) (hm : m % 2 = 0) (r : Nat)
    (hr : r ≤ 2^m) :
    prefixCount c (2^m-1+r) = prefixCount c (2^m-1)+r := by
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
      prefixCount c (2^m-1+(r+1)) =
          prefixCount c ((2^m-1+r)+1) := by
            rw [show 2^m-1+(r+1) = (2^m-1+r)+1 by omega]
      _ = prefixCount c (2^m-1+r) + 1 := by
        change prefixCount c (2^m-1+r) + (if c (2^m-1+r) then 1 else 0) = _
        simp [hblack]
      _ = (prefixCount c (2^m-1)+r) + 1 :=
        congrArg (fun x : Nat => x + 1) (ih (by omega))
      _ = prefixCount c (2^m-1)+(r+1) := Nat.add_assoc _ _ _

/-- The odd-indexed dyadic blocks start at an odd tick, then alternate. -/
private theorem half_block (m : Nat) (hm : m % 2 = 1) (r : Nat)
    (hr : r ≤ 2^m) :
    prefixCount c (2^m-1+r) = prefixCount c (2^m-1)+(r+1)/2 := by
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
    rw [show 2^m-1+(r+1) = (2^m-1+r)+1 by omega, prefixCount,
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
    prefixCount c (4^h-1+r) = prefixCount c (4^h-1)+r := by
  have z := full_block (2*h) (by omega) r (by rwa [pow_even])
  simpa only [pow_even] using z

theorem half_partial (h r : Nat) (hr : r ≤ 2*4^h) :
    prefixCount c (2*4^h-1+r) = prefixCount c (2*4^h-1)+(r+1)/2 := by
  have z := half_block (2*h+1) (by omega) r (by rwa [pow_odd])
  simpa only [pow_odd] using z

/-- Counts at the lower dyadic endpoints; no divisions in the theorem. -/
theorem lower_endpoint (h : Nat) :
    3*prefixCount c (4^h-1)+2 = 2*4^h := by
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
    3*prefixCount c (2*4^h-1)+2 = 5*4^h := by
  have hp := four_pos h
  have l := lower_endpoint h
  have a := full_partial h (4^h) (by omega)
  rw [show 4^h-1+4^h = 2*4^h-1 by omega] at a
  omega

/-- Every nonempty prefix has black count between the sharp asymptotic slopes. -/
theorem prefix_bounds (n : Nat) (hn : 0 < n) :
    2*n ≤ 3*prefixCount c n ∧ 6*prefixCount c n ≤ 5*n+2 := by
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
    6*prefixCount c (2*4^h) = 5*(2*4^h)+2 := by
  have hp := four_pos h
  have u := upper_endpoint h
  have p := half_partial h 1 (by omega)
  rw [show 2*4^h-1+1 = 2*4^h by omega] at p
  omega

open Rule30ThreeRepeats (mixed)

/-- Transfer the count results to the actual mixed singleton. -/
theorem mixed_one_prefix (n : Nat) :
    prefixCount (fun t => mixed one t 0) n = prefixCount c n := by
  have e : (fun t => mixed one t 0) = c := funext center
  rw [e]

/-- The same exact prefix law holds for the entire official odd-cells-free family. -/
theorem free_prefix (r : Int → Bool)
    (white : ∀ p, p < 0 → r p = false) (black : r 0 = true)
    (first : r 1 = false)
    (evens : ∀ p, 1 < p → p % 2 = 0 → r p = false) (n : Nat) :
    prefixCount (fun t => mixed r t 0) n = prefixCount c n := by
  have e : (fun t => mixed r t 0) = c :=
    funext (odd_cells_free r white black first evens).1
  rw [e]

theorem singleton_bounds (n : Nat) (hn : 0 < n) :
    2*n ≤ 3*prefixCount (fun t => mixed one t 0) n ∧
      6*prefixCount (fun t => mixed one t 0) n ≤ 5*n+2 := by
  rw [mixed_one_prefix]
  exact prefix_bounds n hn

theorem singleton_endpoints (h : Nat) :
    3*prefixCount (fun t => mixed one t 0) (4^h-1)+2 = 2*4^h ∧
      3*prefixCount (fun t => mixed one t 0) (2*4^h-1)+2 = 5*4^h := by
  exact ⟨by rw [mixed_one_prefix]; exact lower_endpoint h,
    by rw [mixed_one_prefix]; exact upper_endpoint h⟩

end Ruliology.CellularAutomata.Rule30MixedDensity
