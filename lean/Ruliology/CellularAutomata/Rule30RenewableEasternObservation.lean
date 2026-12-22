module

public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Renewable eastern observation and Problem 1 reduction

A common observed center window starting at age `u` can recover all white
phases of a hypothetical center period without knowing the eastern starting
configuration (`Forces`, `CofinalObservationWindows`), implying
`Rule30Prize.Problem1` (`problem1_of_cofinal_observation_windows`).

Partial result only; Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RenewableEasternObservation

set_option autoImplicit false

open Rule30Jen (cell rule)
open Rule30Prize (center Problem1)
open Rule30Realization (rh)

/-- The finite center prefix starting at age `u` determines the first
eastern cell `j` updates later, for every initial eastern half. -/
def Forces (u j : Nat) : Prop :=
  ∀ east : Int → Bool,
    rh east (fun k => center (u + k)) j 1 = cell (u + j) 1

/-- All required observations use the same starting age `u`. At a black
center the eastern bit need not be recovered. -/
def CofinalObservationWindows : Prop :=
  ∀ n T : Nat, ∃ u v : Nat, T ≤ u ∧
    ∀ j < n, center (u + (v + j)) = false → Forces u (v + j)

private theorem restart_right (u j : Nat) (p : Int) (hp : 1 ≤ p) :
    rh (cell u) (fun k => center (u + k)) j p = cell (u + j) p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    change rule (if p = 1 then center (u + j) else rh (cell u) _ j (p - 1))
      (rh (cell u) _ j p) (rh (cell u) _ j (p + 1)) =
      cell (u + (j + 1)) p
    rw [ih p hp, ih (p + 1) (by omega), show u + (j + 1) = u + j + 1 by omega]
    change rule _ _ _ = rule _ _ _
    congr 1
    by_cases h : p = 1
    · subst p
      rfl
    · rw [ite_eq_right h, ih _ (by omega)]

private theorem rh_prefix (east : Int → Bool) (a b : Nat → Bool) (n : Nat)
    (h : ∀ i < n, a i = b i) (p : Int) :
    rh east a n p = rh east b n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [rh, h n (by omega), ih (fun i hi => h i (by omega))]

private theorem periodic_multiple {T p : Nat}
    (h : ∀ a, T ≤ a → center (a + p) = center a) (a : Nat) (ha : T ≤ a) (k : Nat) :
    center (a + k * p) = center a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

private theorem forwards {u j T p : Nat}
    (hu : T ≤ u) (periodic : ∀ a, T ≤ a → center (a + p) = center a)
    (forced : Forces u j) (k : Nat) :
    cell (u + j + k * p) 1 = cell (u + j) 1 := by
  rw [show u + j + k * p = u + k * p + j by omega, ← restart_right (u + k * p) j 1 (by decide)]
  rw [rh_prefix (cell (u + k * p)) _ (fun i => center (u + i)) j (fun i _ => by
    rw [show u + k * p + i = u + i + k * p by omega]
    exact periodic_multiple periodic (u + i) (by omega) k)]
  exact forced _

/-- Cofinal renewable eastern observation windows imply Problem 1. -/
theorem problem1_of_cofinal_observation_windows (h : CofinalObservationWindows) : Problem1 := by
  rintro ⟨T, p, hp, periodic⟩
  obtain ⟨u, v, hu, window⟩ := h p T
  apply Rule30MaskedJen.masked_jen_center hp periodic (u + v)
  intro t ht white
  let j := (t - (u + v)) % p
  let k := (t - (u + v)) / p
  have fit : j < p := Nat.mod_lt _ hp
  have split := Nat.mod_add_div (t - (u + v)) p
  have index : u + (v + j) + k * p = t := by
    change j + p * k = t - (u + v) at split
    rw [Nat.mul_comm p k] at split
    omega
  have whiteBase : center (u + (v + j)) = false := by
    have same := periodic_multiple periodic (u + (v + j)) (by omega) k
    rw [index] at same
    exact same.symm.trans white
  have earlier := forwards hu periodic (window j fit whiteBase) k
  have later := forwards hu periodic (window j fit whiteBase) (k + 1)
  rw [Nat.succ_mul, ← Nat.add_assoc, index] at later
  rw [index] at earlier
  exact later.trans earlier.symm

end Ruliology.CellularAutomata.Rule30RenewableEasternObservation
