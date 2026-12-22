module

public import Ruliology.CellularAutomata.Rule30Certificates.FixedWalsh

/-!
# Center balance from spatial spin products of order at least four

A fixed integer-valued score on sites −2 through 9, evaluated in a single
row, has zero Walsh coefficients at every mask of weight below four.
Its sum on any time interval of the single-seed evolution differs from
the center spin sum by at most 296. Thus the official Problem 2 is
equivalent to cancellation of this score. Cancellation itself remains open.

The eight-site potential is a witness. The proof checks its entire
twelve-site spectrum by exact integer butterflies and verifies telescoping
directly on the official evolution.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FixedWalsh

open Rule30Prize Rule30Jen

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem reconstruction (x : Nat → Bool) :
    sum (fun m : Word 12 => if 4 ≤ order m then
      coefficient (fun w : Word 12 => observable (readBit w)) m * character m (window x 12)
      else 0) = 4096 * observable x := by
  have entry (m : Word 12) :
      (if 4 ≤ order m then coefficient (fun w : Word 12 => observable (readBit w)) m *
        character m (window x 12) else 0) =
        coefficient (fun w : Word 12 => observable (readBit w)) m * character m (window x 12) := by
    by_cases h : 4 ≤ order m
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,support m (by omega),Int.zero_mul]
  simp only [entry]
  simpa only [fixed_window,show (2:Int)^12=4096 by decide] using
    inversion 12 (fun w : Word 12 => observable (readBit w)) (window x 12)

private theorem bound_even (x : Nat → Bool) : (evenPotential x).natAbs ≤ 74 := by
  unfold evenPotential
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> decide

theorem potential_bound (x : Nat → Bool) : (potential x).natAbs ≤ 74 := by
  unfold potential
  split <;> simpa using bound_even x

private theorem updated (t j : Nat) : sample (t+1) j = updateRay (sample t (j+1)) := by
  funext i
  simp only [sample,updateRay,cell,rule]
  rw [show -(j:Int)+(i:Int)-1 = -((j+1:Nat):Int)+(i:Int) by omega,
    show -(j:Int)+(i:Int) = -((j+1:Nat):Int)+((i+1:Nat):Int) by omega,
    show -((j+1:Nat):Int)+((i+1:Nat):Int)+1 = -((j+1:Nat):Int)+((i+2:Nat):Int) by omega]

private theorem shift (t : Nat) : (fun i => sample t 2 (i+2)) = sample t 0 := by
  funext i
  unfold sample
  congr 1
  omega

theorem two_tick (t : Nat) :
    observable (sample t 2) = potential (sample (t+2) 0) - potential (sample t 0) +
      spin (center t) := by
  unfold observable
  rw [← updated t 1, ← updated (t+1) 0,shift]
  rfl

def score (s n : Nat) := timeSum (fun i => observable (sample (s+i) 2)) n
def centerSpin (s n : Nat) := timeSum (fun i => spin (center (s+i))) n

theorem interval_identity (s n : Nat) : score s n = centerSpin s n +
    (potential (sample (s+n) 0) + potential (sample (s+n+1) 0)) -
    (potential (sample s 0) + potential (sample (s+1) 0)) := by
  induction n with
  | zero => simp [score,centerSpin,timeSum]
  | succ n ih =>
    change score s n + observable (sample (s+n) 2) =
      _ + _ - _
    rw [ih,two_tick]
    change _ = (centerSpin s n + spin (center (s+n))) + _ - _
    rw [show s+(n+1)=s+n+1 by omega]
    rw [show s+n+2=s+n+1+1 by omega]
    omega

theorem endpoint_error (s n : Nat) : (score s n - centerSpin s n).natAbs ≤ 296 := by
  rw [interval_identity]
  have a := potential_bound (sample s 0)
  have b := potential_bound (sample (s+1) 0)
  have c := potential_bound (sample (s+n) 0)
  have d := potential_bound (sample (s+n+1) 0)
  omega


/-- The actual signed prefix count, with black assigned spin −1. -/
theorem center_count (n : Nat) :
    centerSpin 0 n = (n:Int) - 2*(blackCount n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change centerSpin 0 n + spin (center (0+n)) = _
    rw [ih,Nat.zero_add]
    cases h : center n <;>
      simp [blackCount,List.range_succ,h,spin] <;> omega

/-- Bounds the difference with the exact discrepancy used in the kit. -/
theorem prefix_error (n : Nat) :
    (score 0 n + (2*(blackCount n:Int) - (n:Int))).natAbs ≤ 296 := by
  have h := endpoint_error 0 n
  rwa [center_count,Int.sub_eq_add_neg,Int.neg_sub] at h

/-- Sublinear absolute score sum, tested by all positive integer multipliers. -/
def Cancellation : Prop :=
  ∀ e : Nat, 0 < e → ∃ N, ∀ n, N ≤ n → e*(score 0 n).natAbs ≤ n

private def Vanishes (f : Nat → Nat) : Prop :=
  ∀ e : Nat, 0 < e → ∃ N, ∀ n, N ≤ n → e*f n ≤ n

private theorem transfer (f g : Nat → Nat) (c : Nat) (near : ∀ n, f n ≤ g n+c)
    (tends : Vanishes g) : Vanishes f := by
  intro e pos
  obtain ⟨N, low⟩ := tends (2*e) (by omega)
  refine ⟨max N (2*(e*c)), ?_⟩
  intro n large
  have lhs := Nat.mul_le_mul_left e (near n)
  rw [Nat.mul_add] at lhs
  have h := low n (by omega)
  rw [Nat.mul_assoc] at h
  omega

/-- This is an equivalence. No asymptotic estimate on the physical score is assumed. -/
theorem criterion_iff_problem2 : Cancellation ↔ Problem2 := by
  let f := fun n => (score 0 n).natAbs
  let g := fun n => (2*(blackCount n:Int) - (n:Int)).natAbs
  change Vanishes f ↔ Vanishes g
  constructor
  · exact transfer g f 296 (fun n => by
      have h := prefix_error n
      dsimp [f,g]
      omega)
  · exact transfer f g 296 (fun n => by
      have h := prefix_error n
      dsimp [f,g]
      omega)

end Ruliology.CellularAutomata.Rule30FixedWalsh
