module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30BlackRunErosion
public import Ruliology.CellularAutomata.Rule30BlackTimeGrowth

/-!
# A white-count companion to the black-time bound

Apply the catalogue's single-seed black-run erosion inequality at the first
tick after a white. With the additive shift six, the next white date grows
by a factor of at most 8/5. Counts refer to half-open time intervals.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteCountGrowth

open Rule30Prize (center blackCount)
open Rule30CenterRuns (whiteCount whiteCount_lt whiteCount_mono)

/-- Starting immediately after any date `t`, find a white tick with a
uniform upper bound on the shifted time. -/
theorem later_white (t : Nat) :
    ∃ u, t < u ∧ center u = false ∧ 5*(u+6) ≤ 8*(t+6) := by
  obtain ⟨u,hu,limit,hwhite⟩ :=
    Rule30BlackRunErosion.exists_white_erosion (t+1) (by omega)
  exact ⟨u, by omega, hwhite, by omega⟩

/-- The window after a given date contains at least `j` whites by the
time its shifted endpoint has grown by a factor of `(8/5)^j`. -/
theorem white_witness (start j : Nat) :
    ∃ t, start ≤ t ∧ whiteCount (start+1) + j ≤ whiteCount (t+1) ∧
      5^j * (t+6) ≤ 8^j * (start+6) := by
  induction j with
  | zero => exact ⟨start, Nat.le_refl _, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨t,hs,hcount,ht⟩ := ih
    obtain ⟨u,hu,hw,hstep⟩ := later_white t
    have gained := whiteCount_lt (a := t+1) (b := u+1) (t := u) hu (by omega) hw
    refine ⟨u, by omega, by omega, ?_⟩
    calc 5^(j+1) * (u+6) = 5^j * (5*(u+6)) := by rw [Nat.pow_succ, Nat.mul_assoc]
         _ ≤ 5^j * (8*(t+6)) := Nat.mul_le_mul_left _ hstep
         _ = 8 * (5^j * (t+6)) := by ac_rfl
         _ ≤ 8 * (8^j * (start+6)) := Nat.mul_le_mul_left 8 ht
         _ = 8^(j+1) * (start+6) := by rw [Nat.pow_succ]; ac_rfl

theorem interval_white_count (start j N : Nat) (h : 8^j * (start+6) ≤ 5^j * (N+5)) :
    whiteCount (start+1) + j ≤ whiteCount N := by
  obtain ⟨t,_,hc,ht⟩ := white_witness start j
  have cmp := Nat.le_of_mul_le_mul_left (Nat.le_trans ht h) (Nat.pow_pos (by decide : 0 < 5))
  exact Nat.le_trans hc (whiteCount_mono _ _ (by omega))

/-- If `8 · 8^j ≤ 5^j · (N+5)` then the first N center ticks include
at least `j+1` whites. The first white occurs at time 2. -/
theorem log_eight_fifths_le_whiteCount (j N : Nat) (h : 8 * 8^j ≤ 5^j * (N+5)) :
    j+1 ≤ whiteCount N := by
  have count := interval_white_count 2 j N (by simpa [Nat.mul_comm] using h)
  have init : whiteCount (2+1) = 1 := by decide
  omega

/-- Both colors have the same base-8/5 logarithmic lower bound with the
catalogue's black-count prefactor for prefixes containing at least five dates. -/
theorem both_colors (j N : Nat) (hN : 5 ≤ N) (h : 20 * 8^j ≤ 5^j * (N+19)) :
    j+1 ≤ blackCount N ∧ j+1 ≤ whiteCount N := by
  refine ⟨Rule30BlackTimeGrowth.log_eight_fifths_le_blackCount j N h, ?_⟩
  apply log_eight_fifths_le_whiteCount
  have cmp : 8*(N+19) ≤ 20*(N+5) := by omega
  have scale := Nat.mul_le_mul_left (5^j) cmp
  have scaled := Nat.mul_le_mul_left 8 h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 20)
  calc 20*(8*8^j) = 8*(20*8^j) := by ac_rfl
       _ ≤ 8*(5^j*(N+19)) := scaled
       _ = 5^j*(8*(N+19)) := by ac_rfl
       _ ≤ 5^j*(20*(N+5)) := scale
       _ = 20*(5^j*(N+5)) := by ac_rfl

end Ruliology.CellularAutomata.Rule30WhiteCountGrowth
