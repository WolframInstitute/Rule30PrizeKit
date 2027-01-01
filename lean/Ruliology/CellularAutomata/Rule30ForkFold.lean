module

public import Ruliology.CellularAutomata.Rule30AllFolds
public import Ruliology.CellularAutomata.Rule30Certificates.ForkLeaves
public import Ruliology.CellularAutomata.Rule30Certificates.ForkTreeBlack
public import Ruliology.CellularAutomata.Rule30Certificates.ForkTwins

/-!
# The nearest fold beside `01`

Every row has a leftmost black cell and the column `i` ends with the repeating word `01`. Then

* `marker_01`: the times at which the column is white and the next three cells are `001` do not repeat;
* `fold_01`: the XOR of the cells `i - 2` and `i + 1` is not eventually periodic. It is `0` at white ticks, and at the black tick after
  it is `0` exactly if the cells at the white tick were `001`;
* `folds_01`: with `Rule30AllFolds.between_01`, the same for the cells `i - b - 1` and `i + b` for every `b ≥ 1`.

These are limits on what can repeat beside `01`. They do not exclude the word.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ForkFold
open Rule30Jen Rule30Realization Rule30ShortFolds Rule30AllFolds Rule30TwinPaths
open Rule30Certificates
open Rule30FiniteStrips (EventuallyWord)
open Alternating (w01)

variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {i : Int}
include hlo hzero

/-- Beside `01` the pattern `001` right of the column, read at white ticks, is not eventually periodic. -/
theorem marker_01 (h : EventuallyWord x i w01) :
    ¬ EventuallyPeriodic fun t => !evol x t i && (!evol x t (i + 1) && !evol x t (i + 2) && evol x t (i + 3)) := by
  obtain ⟨T, h⟩ := h
  exact marker_not_periodic hlo hzero (show Reads x i Twins.alt T from h) ForkTree.white_ok ForkTreeBlack.black_ok (by decide +kernel)
    ForkLeaves.white_leaves ForkLeaves.black_leaves ForkTwins.groups_ok

/-- **The nearest fold beside `01`.** The XOR of the cells `i - 2` and `i + 1` is not eventually periodic. -/
theorem fold_01 (h : EventuallyWord x i w01) : ¬ EventuallyPeriodic fun t => xor (evol x t (i - 2)) (evol x t (i + 1)) := by
  intro ⟨S, P, hP, per⟩
  refine marker_01 hlo hzero h ?_
  obtain ⟨T, h⟩ := h
  have h : Reads x i w01 T := h
  have col : ∀ t, T ≤ t → evol x t i = decide ((t - T) % 2 = 1) := fun t ht => by rw [h t ht]; exact Twins.letter_alt _
  have east := fun t j => (Rule30StripTrees.row_rule30 hlo hzero i).east t j
  have key : ∀ t, T ≤ t → (!evol x t i && (!evol x t (i + 1) && !evol x t (i + 2) && evol x t (i + 3))) =
      (!evol x t i && !xor (evol x (t + 1) (i - 2)) (evol x (t + 1) (i + 1))) := fun t ht => by
    have c₀ := col (t + 1) (by omega)
    have c₁ := col (t + 2) (by omega)
    have c := col t ht
    have a₁ := east (t + 1) i (Int.le_refl _)
    have a₂ : evol x (t + 2) (i - 1) = xor (evol x (t + 1) (i - 2)) (evol x (t + 1) (i - 1) || evol x (t + 1) i) := by
      show xor (evol x (t + 1) (i - 1 - 1)) (evol x (t + 1) (i - 1) || evol x (t + 1) (i - 1 + 1)) = _
      rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega]
    have a₃ := east (t + 2) i (Int.le_refl _)
    have c₂ := col (t + 2 + 1) (by omega)
    have b₁ := east t (i + 1) (by omega)
    have b₂ := east t (i + 2) (by omega)
    have b₃ := east (t + 1) (i + 1) (by omega)
    simp only [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega, show i + 2 - 1 = i + 1 by omega,
      show i + 2 + 1 = i + 3 by omega, show t + 1 + 1 = t + 2 by omega] at b₁ b₂ b₃ a₁
    obtain q | q : (t - T) % 2 = 0 ∨ (t - T) % 2 = 1 := by omega
    · rw [q] at c
      rw [show (t + 1 - T) % 2 = 1 by omega] at c₀
      rw [show (t + 2 - T) % 2 = 0 by omega] at c₁
      rw [show (t + 2 + 1 - T) % 2 = 1 by omega] at c₂
      have c : evol x t i = false := c
      have c₀ : evol x (t + 1) i = true := c₀
      have c₁ : evol x (t + 2) i = false := c₁
      have c₂ : evol x (t + 2 + 1) i = true := c₂
      rw [c₂, c₁] at a₃
      rw [c₀] at a₂ b₃
      rw [c] at b₁
      rw [c]
      generalize evol x (t + 1) (i - 2) = l at *
      generalize evol x (t + 2) (i - 1) = m at *
      generalize evol x (t + 2) (i + 1) = n at *
      generalize evol x (t + 1) (i + 1) = u at *
      generalize evol x (t + 1) (i + 2) = v at *
      generalize evol x t (i + 1) = a at *
      generalize evol x t (i + 2) = b at *
      generalize evol x t (i + 3) = d at *
      generalize evol x (t + 1) (i - 1) = e at *
      subst b₁ b₂ b₃
      subst a₂
      clear a₁
      revert a₃
      revert l a b d e
      decide
    · rw [q] at c
      have c : evol x t i = true := c
      rw [c]; rfl
  refine ⟨max S T, 2 * P, by omega, fun t ht => ?_⟩
  show (!evol x (t + 2 * P) i && _) = (!evol x t i && _)
  rw [key t (by omega), key (t + 2 * P) (by omega), col t (by omega), col (t + 2 * P) (by omega),
    show t + 2 * P - T = (t - T) + 2 * P by omega, Nat.add_mul_mod_self_left]
  have a := (per (t + 1 + P) (by omega)).trans (per (t + 1) (by omega))
  dsimp only at a
  rw [show t + 2 * P + 1 = t + 1 + P + P by omega, a]

/-- Beside `01` the XOR of the cells `i - b - 1` and `i + b` is not eventually periodic, for every `b ≥ 1`. -/
theorem folds_01 (h : EventuallyWord x i w01) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - (b + 1 : Nat))) (evol x t (i + b)) := by
  by_cases e : b = 1
  · subst e; exact fold_01 hlo hzero h
  · exact between_01 hlo hzero h b (by omega)

end Ruliology.CellularAutomata.Rule30ForkFold
