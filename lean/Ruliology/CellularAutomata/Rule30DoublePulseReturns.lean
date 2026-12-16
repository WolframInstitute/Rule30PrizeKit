module

public import Ruliology.CellularAutomata.Rule30PeriodicRestartFamilies

/-!
# Double-pulse (`0^q 11`) white-restart return dynamics and dyadic cofinality

Characterizes all-rotation `FirstFailure` of `0^q 11` (`q > 0`) by boundary hits of the return map
`sample q n` (`rotations_iff`), proves via black-cell wall transport (`black_reaches_wall`) that in
every dyadic interval `B < q ≤ 2 * B + 3` at least one `q` fails on its first return
(`dyadic_first_returns`), and derives the exact `FirstFailure` formula across all rotations whenever
the first return exits (`second_pulse_exact`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DoublePulseReturns

open Rule30Jen Rule30MarkedGaps Rule30PeriodicRestartFamilies
open Rule30PeriodTwoLadder (L orb rn testBit_L orb_succ startOf orb_zero_eq_L)

theorem first_return (q : Nat) : sample q 1 = orb (fun _ => false) 3 q := by
  change orb (fun _ => false) (L true (L true 0)) q = _
  rw [show L true (L true 0) = 3 by decide]

theorem rotations_iff {q : Nat} (hq : 0 < q) :
    (∀ r, ∃ l, FirstFailure (double q r) l) ↔ ∃ n, exits q n = true := by
  refine ⟨?_, fun h r => double_of_escape hq h r⟩
  intro all
  obtain ⟨l,h⟩ := all q
  have rem : q % (q+2) = q := Nat.mod_eq_of_lt (by omega)
  apply (burst_failure_iff_escape hq).1
  refine ⟨l, ((double_rotations hq q).2 (by omega) l).1 ?_⟩
  simpa [rem] using h

theorem black_reaches_wall (x : Nat) (i t : Nat)
    (on : (orb (fun _ => false) x t).testBit i = true) :
    ∃ u, t ≤ u ∧ u ≤ t+i ∧ (orb (fun _ => false) x u).testBit 0 = true := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    cases i with
    | zero => exact ⟨t, by omega, by omega, on⟩
    | succ i =>
      let X := orb (fun _ => false) x t
      by_cases mid : X.testBit i = true
      · obtain ⟨u, lo, hi, b⟩ := ih i (by omega) t mid
        exact ⟨u, lo, by omega, b⟩
      by_cases right : rn false X i = true
      · cases i with
        | zero => contradiction
        | succ j =>
          obtain ⟨u, lo, hi, b⟩ := ih j (by omega) t right
          exact ⟨u, lo, by omega, b⟩
      have tick : (orb (fun _ => false) x (t+1)).testBit i = true := by
        rw [orb_succ, testBit_L]
        change (X.testBit (i+1) ^^ (X.testBit i || rn false X i)) = true
        change X.testBit (i+1) = true at on
        cases b : X.testBit i <;> cases c : rn false X i <;> simp_all
      obtain ⟨u, lo, hi, b⟩ := ih i (by omega) (t+1) tick
      exact ⟨u, by omega, by omega, b⟩

theorem dyadic_first_returns (B : Nat) :
    ∃ q, B < q ∧ q ≤ 2*B+3 ∧ (sample q 1).testBit 0 = true := by
  have left : ∀ i : Int, i < -(2 : Int) → startOf 3 i = false := by
    intro i hi
    rw [startOf, ite_eq_left (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2^2)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have edge := (Rule30DrivenLeft.edge (s := startOf 3) (c := fun _ => false)
    (m := 2) left (by decide) (by decide) (B+1)).2
  rw [orb_zero_eq_L _ _ _ (by omega)] at edge
  have bit : (orb (fun _ => false) 3 (B+1)).testBit (B+2) = true := by
    simpa only [show (-1 - -((2+(B+1) : Nat) : Int)).toNat = B+2 by omega] using edge
  obtain ⟨q, lo, hi, b⟩ := black_reaches_wall 3 (B+2) (B+1) bit
  exact ⟨q, by omega, by omega, by rwa [first_return]⟩

theorem second_pulse_exact {q : Nat} (hq : 0 < q) (hit : exits q 1 = true) (r : Nat) :
    FirstFailure (double q r)
      (if r % (q+2) = q+1 then 0 else
        q - r % (q+2) + ((q+2) + if (sample q 1).testBit 0 then 0 else 1)) := by
  split
  · next h => exact (double_rotations hq r).1 h
  · next h =>
      have hr := Nat.mod_lt r (show 0 < q+2 by omega)
      apply ((double_rotations hq r).2 (by omega) _).2
      have ff := burst_first (n := 1) hq hit (fun k hk => by
        have e : k = 0 := by omega
        subst k
        simp [exits,sample])
      simpa only [Nat.one_mul] using ff


end Ruliology.CellularAutomata.Rule30DoublePulseReturns
