module

public import Ruliology.CellularAutomata.Rule30PeriodicRestartFamilies

/-!
# Double-pulse (`0^q 11`) white-restart return dynamics, dyadic cofinality, and `q ≤ 2048`

Characterizes all-rotation `FirstFailure` of `0^q 11` (`q > 0`) by boundary hits of the return map
`sample q n` (`rotations_iff`), proves that in every dyadic interval `B < q ≤ 2 * B + 3` at least
one `q` fails on its first return (`dyadic_first_returns`), certifies all rotations of `0^q 11`
through `1 ≤ q ≤ 2048` within `≤ 5` returns (`double_2048`), and proves the exact 7th-return
failure of `q = 2624` (`seventh_return`, `double_2624`).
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

def lowOn (x : Nat) : Bool := x.testBit 0 || x.testBit 1

def visits (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, x => lowOn x || visits q n (returnRow q x)

theorem visits_sound (q : Nat) : ∀ k n, visits q k (sample q n) = true →
    ∃ j, n ≤ j ∧ j < n+k ∧ exits q j = true
  | 0, _, h => by simp [visits] at h
  | k+1, n, h => by
    rw [visits, Bool.or_eq_true] at h
    rcases h with yes | more
    · exact ⟨n, by omega, by omega, yes⟩
    · obtain ⟨j, lo, hi, yes⟩ := visits_sound q k (n+1) more
      exact ⟨j, by omega, by omega, yes⟩

def sweep : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, q, x => visits q 5 x && sweep n (q+1) (L false x)

theorem sweep_sound : ∀ len start q, sweep len start (sample start 1) = true →
    start ≤ q → q < start+len → ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ exits q j = true
  | 0, _, _, _, _, h => by omega
  | n+1, a, q, h, lo, hi => by
    rw [sweep, Bool.and_eq_true] at h
    by_cases eq : q=a
    · subst q
      obtain ⟨j,hj,hk,good⟩ := visits_sound a 5 1 h.1
      exact ⟨j,hj,by omega,good⟩
    · have next : sample (a+1) 1 = L false (sample a 1) := by rw [first_return, first_return, orb_succ]
      apply sweep_sound n (a+1) q (by rw [next]; exact h.2) (by omega) (by omega)

def page (b : Nat) : Bool := (List.range 8).all fun i =>
  let a := 32*(8*b+i)+1
  sweep 32 a (sample a 1)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem pages : ∀ b, b < 8 → page b = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | _+8, h => by omega

theorem blocks (k : Nat) (hk : k < 64) : sweep 32 (32*k+1) (sample (32*k+1) 1) = true := by
  have h := List.all_eq_true.1 (pages (k/8) (by omega)) (k%8) (List.mem_range.2 (by omega))
  change sweep 32 (32*(8*(k/8)+k%8)+1) _ = true at h
  rwa [show 8*(k/8)+k%8 = k by omega] at h

theorem double_2048 {q : Nat} (lo : 0 < q) (hi : q ≤ 2048) (r : Nat) :
    ∃ l, l ≤ q + 5*(q+2)+1 ∧ FirstFailure (double q r) l := by
  let k := (q-1)/32
  obtain ⟨n, _, nle, bad⟩ := sweep_sound 32 (32*k+1) q (blocks k (by dsimp [k]; omega))
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨j, good, least⟩ := Rule30DrivenLeft.exists_least_nat (P := fun i => exits q i = true) ⟨n,bad⟩
  have jl : j ≤ n := Nat.le_of_not_lt (fun h => least n h bad)
  have m := Nat.mul_le_mul_right (q+2) (show j ≤ 5 by omega)
  have f := burst_first lo good (fun i h => by
    cases e : exits q i <;> first | rfl | exact False.elim (least i h e))
  have hr := Nat.mod_lt r (show 0 < q+2 by omega)
  by_cases last : r % (q+2) = q+1
  · exact ⟨0, by omega, (double_rotations lo r).1 last⟩
  · refine ⟨_, ?_, ((double_rotations lo r).2 (by omega) _).2 f⟩
    split <;> omega

theorem seventh_return :
    (∀ n : Fin 7, exits 2624 n.val = false) ∧ (sample 2624 7).testBit 0 = true := by
  decide +kernel

theorem double_2624 (r : Nat) :
    FirstFailure (double 2624 r)
      (if r % 2626 = 2625 then 0 else 2624 - r % 2626 + 18382) := by
  split
  · next h => exact (double_rotations (q := 2624) (by decide) r).1 h
  · next h =>
      have hr := Nat.mod_lt r (by decide : 0 < 2626)
      apply ((double_rotations (q := 2624) (by decide) r).2 (by omega) 18382).2
      have f := burst_first (n := 7) (q := 2624) (by decide)
        (by simp only [exits, seventh_return.2, Bool.true_or])
        (fun k hk => seventh_return.1 ⟨k, hk⟩)
      simpa only [seventh_return.2, ite_true] using f

end Ruliology.CellularAutomata.Rule30DoublePulseReturns
