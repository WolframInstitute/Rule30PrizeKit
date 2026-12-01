module

public import Ruliology.CellularAutomata.Rule30ClosingLaw

/-!
# Period doublings and conserved bits of odd right-edge orbits

The OR gate clock is the bit recurrence of the right-edge map
`r ↦ r xor ((r <<< 1) ||| (r <<< 2))`, also for infinite bit strings.
For every seed with low bit one, its first three prefix exponents are
0, 1, 1. This removes the positive-exponent hypothesis from the kit's
closing law, and gives a two-thirds bound at every prefix length.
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

theorem prefix_exp_two_thirds (x : Nat → Bool) (hx : x 0 = true) (n : Nat) :
    prefixExp gates x n ≤ (2*n+2)/3 := by
  let e := prefixExp gates x
  have hstep (i : Nat) : e (i+1) ≤ e i+1 := by
    rcases prefixExp_succ_cases gates x i with h | h
    · change e (i+1) = e i at h
      omega
    · change e (i+1) = e i+1 at h
      omega
  have hblock (i : Nat) : e (i+3) ≤ e i+2 := by
    have a := hstep i
    have b := hstep (i+1)
    have c := hstep (i+2)
    change e (i+2) ≤ e (i+1)+1 at b
    change e (i+3) ≤ e (i+2)+1 at c
    rcases no_three_doublings x hx i with h | h | h
    · change e (i+1) = e i at h
      omega
    · change e (i+2) = e (i+1) at h
      omega
    · change e (i+3) = e (i+2) at h
      omega
  change e n ≤ _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · change 0 ≤ 0
      omega
    · change prefixExp gates x 1 ≤ 1
      rw [(initial_exponents x hx).1]
      omega
    · change prefixExp gates x 2 ≤ 2
      rw [(initial_exponents x hx).2.1]
      omega
    · change e (n+3) ≤ (2*(n+3)+2)/3
      have h := ih n (by omega)
      have hb := hblock n
      omega

end Ruliology.CellularAutomata.Rule30OddEdgePeriods
