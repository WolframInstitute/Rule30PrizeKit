module

public import Ruliology.CellularAutomata.Rule30PairProjection

/-!
# Adjacent interior collisions of late black-pair windows

The previous obstruction compares a right-edge point and a point in the
exterior. Here both centers are strictly inside the singleton light cone
and adjacent. Their input windows may still cross the right boundary.
The proof uses the white interval preceding the right edge at suitable
multiples of dyadic periods.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30InteriorPairProjection
open Rule30Jen Rule30Diagonals Rule30RightPeriods Rule30PairProjection

/-- At every prescribed radius and after every onset, adjacent interior
positions have identical all-white pair windows and opposite successor pair
bits. They are the two sites just west of the right edge. -/
theorem late_adjacent_interior_pair_collision (r T : Nat) :
    ∃ (t : Nat) (a b : Int), T ≤ t ∧ -(t:Int) < b ∧ b+1 = a ∧ a < t ∧
      (∀ j : Int, -(r:Int) ≤ j → j ≤ r → pair t (a+j) = pair t (b+j)) ∧
      pair (t+1) a = true ∧ pair (t+1) b = false := by
  let t := 2^(r+3)*(T+1)
  have hp : 8 ≤ 2^(r+3) := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 3 ≤ r+3 by omega)
    exact this
  have ht : T ≤ t := by
    have e := Nat.mul_le_mul_right (T+1) (show 1 ≤ 2^(r+3) by omega)
    simp only [Nat.one_mul] at e
    dsimp [t]
    omega
  have big : 8 ≤ t := by
    have e := Nat.mul_le_mul_left (2^(r+3)) (show 1 ≤ T+1 by omega)
    simp only [Nat.mul_one] at e
    dsimp [t]
    omega
  have gap (k : Nat) (hk : 1 ≤ k) (hkr : k ≤ r+3) :
      cell t ((t:Int)-k) = false := by
    change R k (2^(r+3)*(T+1)) = false
    rw [((per_R_periodic k).pow_mono hkr).at_mul, R_init hk]
  have atEdge : cell t (t:Int) = true := by simpa [R] using R_zero t
  have out (j : Int) (h : (t:Int)<j) : cell t j = false := cell_eq_false_of_gt t j h
  have pred : cell t ((t:Int)-1) = false := by simpa using gap 1 (by omega) (by omega)
  let a : Int := (t:Int)-1
  let b : Int := (t:Int)-2
  have two : cell t ((t:Int)-2) = false := by simpa using gap 2 (by omega) (by omega)
  have three : cell t ((t:Int)-3) = false := by simpa using gap 3 (by omega) (by omega)
  have blank (j : Int) (hj : (t:Int)-r-3 ≤ j) : pair t j = false := by
    unfold pair
    by_cases hj' : j < (t:Int)
    · have hneg : 0 ≤ (t:Int)-j := by omega
      have cast : ((((t:Int)-j).toNat : Nat) : Int) = (t:Int)-j := Int.toNat_of_nonneg hneg
      have h := gap ((t:Int)-j).toNat (by omega) (by omega)
      have eq : j = (t:Int)-((((t:Int)-j).toNat : Nat):Int) := by omega
      rw [eq, h, Bool.false_and]
    · rw [out (j+1) (by omega), Bool.and_false]
  refine ⟨t,a,b,ht, by dsimp [b]; omega, by dsimp [a,b]; omega, by dsimp [a]; omega, ?_, ?_⟩
  · intro j low high
    rw [blank _ (by dsimp [a] <;> omega), blank _ (by dsimp [b] <;> omega)]
  · have rightt : cell (t+1) (t:Int) = true := by
      change rule (cell t ((t:Int)-1)) (cell t (t:Int)) (cell t ((t:Int)+1)) = true
      rw [pred, atEdge, out _ (by omega)]
      rfl
    have righta : cell (t+1) a = true := by
      rw [cell_succ' t a ((t:Int)-2) ((t:Int)-1) (t:Int)
        (by dsimp [a] <;> omega) (by dsimp [a] <;> omega) (by dsimp [a] <;> omega), two, pred, atEdge]
      rfl
    have righta' : cell (t+1) (a+1) = true := by
      rwa [show a+1 = (t:Int) by dsimp [a] <;> omega]
    have rightb : cell (t+1) b = false := by
      rw [cell_succ' t b ((t:Int)-3) ((t:Int)-2) ((t:Int)-1)
        (by dsimp [b] <;> omega) (by dsimp [b] <;> omega) (by dsimp [b] <;> omega), three, two, pred]
      rfl
    simp [pair,righta,righta',rightb]

/-- Even if the prediction is only required at spatial positions strictly
inside the cone, no spatially uniform fixed-radius rule works on a tail.
The update may depend on the age. -/
theorem no_tail_uniform_pair_update_interior (r T : Nat)
    (update : Nat → (Int → Bool) → Bool) (respects :
      ∀ t (u v : Int → Bool), (∀ j : Int, -(r:Int) ≤ j → j ≤ r → u j = v j) →
        update t u = update t v) :
    ¬ ∀ t, T ≤ t → ∀ x : Int, -(t:Int) < x → x < t →
      pair (t+1) x = update t (fun j => pair t (x+j)) := by
  intro works
  obtain ⟨t,a,b,ht,hb,ab,ha,same,nexta,nextb⟩ := late_adjacent_interior_pair_collision r T
  have h := respects t _ _ same
  rw [← works t ht a (by omega) ha, ← works t ht b hb (by omega), nexta, nextb] at h
  exact Bool.noConfusion h

end Ruliology.CellularAutomata.Rule30InteriorPairProjection
