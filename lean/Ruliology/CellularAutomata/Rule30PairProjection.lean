module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Nonautonomy of the adjacent black-pair projection of Rule 30

Specializes the pair-source projection of *Graded Layers and Pair Sources in
Rule 30* (https://doi.org/10.5281/zenodo.22747649, Theorem 9 and Remarks 21–22)
to the singleton orbit. Arbitrarily late, two positions with the same pair
window at any prescribed radius have unequal successor pair bits.
The two positions are the right edge, preceded by r + 1 white cells, and a
site r + 3 further east in the white exterior; positions inside the light cone
are not treated.
The argument uses Rule30RightPeriods.per_R_periodic and Rule30RightPeriods.R_init
to obtain a sufficiently long white region before the isolated right edge.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PairProjection
open Rule30Jen Rule30Diagonals Rule30RightPeriods

/-- Adjacent black pairs are the nonlinear source in the additive pair-source decomposition of Rule 30. -/
def pair (t : Nat) (x : Int) : Bool := cell t x && cell t (x+1)

/-- At arbitrarily late singleton times two spatial points have identical pair fields throughout a prescribed radius but different next pair bits. -/
theorem late_pair_window_collision (r T : Nat) :
    ∃ (t : Nat) (a b : Int), T ≤ t ∧
      (∀ j : Int, -(r:Int) ≤ j → j ≤ r → pair t (a+j) = pair t (b+j)) ∧
      pair (t+1) a ≠ pair (t+1) b := by
  let t := 2^(r+1)*(T+1)
  have ht : T ≤ t := by
    have e := Nat.mul_le_mul_right (T+1) (show 1 ≤ 2^(r+1) from Nat.two_pow_pos _)
    simp only [Nat.one_mul] at e
    dsimp [t]
    omega
  have gap (k : Nat) (hk : 1 ≤ k) (hkr : k ≤ r+1) :
      cell t ((t:Int)-k) = false := by
    change R k (2^(r+1)*(T+1)) = false
    rw [((per_R_periodic k).pow_mono hkr).at_mul, R_init hk]
  have atEdge : cell t (t:Int) = true := by simpa [R] using R_zero t
  have out (j : Int) (h : (t:Int)<j) : cell t j = false := cell_eq_false_of_gt t j h
  have pred : cell t ((t:Int)-1) = false := by simpa using gap 1 (by omega) (by omega)
  let a : Int := t
  let b : Int := (t:Int)+r+3
  refine ⟨t,a,b,ht, ?_, ?_⟩
  · intro j low high
    have hb : (t:Int)<b+j := by dsimp [b]; omega
    unfold pair
    rw [out _ hb, Bool.false_and]
    by_cases hj : j < 0
    · have hneg : 0 ≤ -j := by omega
      have cast : (((-j).toNat : Nat) : Int) = -j := Int.toNat_of_nonneg hneg
      have h := gap (-j).toNat (by omega) (by omega)
      have eq : a+j = (t:Int)-(((-j).toNat : Nat):Int) := by dsimp [a]; omega
      rw [eq, h, Bool.false_and]
    · have ho : (t:Int)<a+j+1 := by dsimp [a]; omega
      rw [out _ ho, Bool.and_false]
  · have rightt : cell (t+1) a = true := by
      change rule (cell t (a-1)) (cell t a) (cell t (a+1)) = true
      dsimp [a]
      rw [pred, atEdge, out _ (by omega)]
      rfl
    have rightnext : cell (t+1) (a+1) = true := by
      have eq : (a+1:Int) = ((t+1:Nat):Int) - 0 := by dsimp [a]; omega
      rw [eq]
      exact R_zero (t+1)
    have far : cell (t+1) b = false := cell_eq_false_of_gt _ _ (by dsimp [b]; omega)
    simp [pair,rightt,rightnext,far]

/-- No translation-invariant finite-radius update computes the pair projection on a tail of the singleton orbit. The local update can even depend on time. -/
theorem no_tail_uniform_pair_update (r T : Nat)
    (update : Nat → (Int → Bool) → Bool) (respects :
      ∀ t (u v : Int → Bool), (∀ j : Int, -(r:Int) ≤ j → j ≤ r → u j = v j) →
        update t u = update t v) :
    ¬ ∀ t, T ≤ t → ∀ x : Int, pair (t+1) x = update t (fun j => pair t (x+j)) := by
  intro works
  obtain ⟨t,a,b,ht,eq,diff⟩ := late_pair_window_collision r T
  apply diff
  rw [works t ht a, works t ht b]
  exact respects t _ _ eq

#print axioms late_pair_window_collision
#print axioms no_tail_uniform_pair_update
end Ruliology.CellularAutomata.Rule30PairProjection
