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

end Ruliology.CellularAutomata.Rule30OddEdgePeriods
