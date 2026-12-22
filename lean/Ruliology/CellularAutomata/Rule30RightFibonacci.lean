module

public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Fibonacci bound on right-ray Newton support

The Fibonacci budget of Theorem 13 and Corollary 9 in *Diagonal Bases and
Diagonal Periods of Elementary Cellular Automata*
(https://arxiv.org/abs/2609.25078) is applied here to the
kit's binary Rule 30 right-ray recurrence. This improves the generic
`Rule30FiniteDiagonals.Rd_periodic` guarantee for rows white to the right of
a fixed position. It does not improve the sharper singleton bound.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightFibonacci
open Rule30FiniteDiagonals Rule30MahlerLucasEastAlgebra

/-- Fibonacci interpolation budgets: 1, 2, 3, 5, 8, … . -/
def budget : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k+2 => budget k + budget (k+1)

/-- The interpolation budget is positive in every right diagonal. -/
theorem budgetPos : ∀ k, 0 < budget k
  | 0 => by decide
  | 1 => by decide
  | k+2 => Nat.add_pos_left (budgetPos k) _

private theorem or_le_sum (u v : Nat) : (u ||| v) ≤ u+v := by
  obtain ⟨w, hw⟩ : ∃ w, u+v = w := ⟨u+v,rfl⟩
  induction w using Nat.strongRecOn generalizing u v with
  | ind w ih =>
    by_cases zero : w = 0
    · have h0 : u = 0 := by omega
      have h1 : v = 0 := by omega
      simp [h0,h1]
    · have hlt : u/2+v/2 < w := by omega
      have hsub := ih (u/2+v/2) hlt (u/2) (v/2) rfl
      rw [← Nat.or_div_two] at hsub
      have bit : (u ||| v)%2 ≤ u%2 + v%2 := by
        by_cases h : (u ||| v)%2 = 1
        · rcases Nat.or_mod_two_eq_one.mp h with hu | hv <;> omega
        · omega
      omega

private theorem toggleOrigin {a x : Nat} {ys : List Nat} (h : x ∈ toggle a ys) :
    x=a ∨ x∈ys := by
  unfold toggle at h
  split at h
  · exact Or.inr (List.mem_of_mem_erase h)
  · exact List.mem_cons.mp h

private theorem symOrigin {p q : List Nat} {a : Nat} (h : a ∈ sym p q) : a∈p ∨ a∈q := by
  induction p with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases toggleOrigin h with e | rest
    · exact Or.inl (List.mem_cons.mpr (Or.inl e))
    · exact (ih rest).imp (List.mem_cons_of_mem _) id

private theorem mulOrigin {p q : List Nat} {a : Nat} (h : a ∈ orMul p q) :
    ∃ x∈p, ∃ y∈q, a=x|||y := by
  induction p with
  | nil => simp [orMul] at h
  | cons x xs ih =>
    rcases symOrigin h with branch | branch
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp branch
      exact ⟨x,List.mem_cons_self,y,hy,e.symm⟩
    · obtain ⟨b,hb,c,hc,e⟩ := ih branch
      exact ⟨b,List.mem_cons_of_mem _ hb,c,hc,e⟩

private theorem constOrigin {b : Bool} {a : Nat} (h : a ∈ constant b) : a=0 := by
  cases b <;> simp [constant] at h ⊢ <;> exact h

/-- Every Rule 30 right-ray Newton degree is strictly below the Fibonacci
budget at its depth. This holds for arbitrary initial Boolean data. -/
theorem supportBelowBudget (x : Int → Bool) (M : Int) :
    ∀ k a, a ∈ U x M k → a < budget k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha
    cases k with
    | zero =>
      have e := constOrigin ha
      simp [e,budget]
    | succ k =>
      cases k with
      | zero =>
        change a ∈ sym (constant (x (M-1))) ((U x M 0).map (·+1)) at ha
        rcases symOrigin ha with h | h
        · have e := constOrigin h
          simp [e,budget]
        · obtain ⟨r, hr, e⟩ := List.mem_map.mp h
          have re := constOrigin hr
          change r+1=a at e
          simp [re,← e,budget]
      | succ k =>
        change a ∈ sym (constant (x (M-(↑(k+2) : Int))))
          ((combined (U x M (k+1)) (U x M k)).map (·+1)) at ha
        change a < budget k + budget (k+1)
        rcases symOrigin ha with h | h
        · have e := constOrigin h
          have hp := budgetPos k
          omega
        · obtain ⟨r,hr,e⟩ := List.mem_map.mp h
          change r+1=a at e
          unfold combined at hr
          rcases symOrigin hr with h | h
          · rcases symOrigin h with h | h
            · have bound := ih (k+1) (by omega) r h
              have pos := budgetPos k
              omega
            · have bound := ih k (by omega) r h
              have pos := budgetPos (k+1)
              omega
          · obtain ⟨u,hu,v,hv,re⟩ := mulOrigin h
            have ub := ih (k+1) (by omega) u hu
            have vb := ih k (by omega) v hv
            have rb := or_le_sum u v
            rw [← re] at rb
            omega

/-- Any dyadic period at least the Fibonacci budget is a period
of the right ray for every configuration with white cells right of M. -/
theorem rightPeriodOfBudget (x : Int → Bool) (M : Int)
    (outside : ∀ p > M, x p = false) (k e t : Nat) (he : budget k ≤ 2^e) :
    Rd x M k (t+2^e) = Rd x M k t := by
  rw [← diagonal_recurrence x M outside, ← diagonal_recurrence x M outside]
  exact eval_period _ _ _ (fun a ha => Nat.lt_of_lt_of_le (supportBelowBudget x M k a ha) he)

end Ruliology.CellularAutomata.Rule30RightFibonacci
