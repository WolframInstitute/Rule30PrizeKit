module

public import Ruliology.CellularAutomata.Rule30InterfaceProfile
public import Ruliology.CellularAutomata.Rule30BlackRuns

/-!
# Long black–white switches and temporal factors of a fixed Rule 30 column

For any target column p and k ≥ 5 in the single-seed diagram, mark every
distance d < k such that column p+d contains 2k black cells immediately
followed by k white cells. There are k pairwise different length-2k factors
per marked distance, including across different distances. The first
differing symbol and the k symbols starting there identify the mark.

Unboundedly many marked distances at a common scale imply unbounded
normalized factor complexity. A single mark at arbitrarily large scales
already suffices for non-eventual periodicity of the target column.

Related work: `Rule30RunReadoutFactors.white_factors` counts center words
from a single eastern white interval. Here each source with a black-to-white
switch produces a disjoint family of words at any chosen target column.

Contributed by A-lex-Ra and OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoRunMarkers

open Rule30Jen Rule30InterfaceProfile

theorem right_at_switch (k : Nat) (hk : 5 ≤ k) (j : Int) (T : Nat)
    (sw : Switch cell j T (2*k) k) : RightAtSwitch cell j T (2*k) k := by
  intro n hn
  let u := T+2*k-9
  have finish : u+9=T+2*k := by dsimp [u]; omega
  have blacks (v : Nat) (hv : v<9) : cell (u+v) j = true := by
    have q := sw.1 (2*k-9+v) (by omega)
    rwa [show T+(2*k-9+v)=u+v by dsimp [u]; omega] at q
  have whites (v : Nat) (hv : v≤n) : cell (u+9+v) j = false := by
    rw [finish]
    exact sw.2 v (by omega)
  simpa only [finish] using (Rule30BlackRuns.col_in_white_run' j n u blacks whites).1

theorem single_seed_windows (p : Int) (k : Nat) (hk : 5≤k) :
    WindowsSeparate cell p k :=
  of_reset cell cell_left p k (by omega) (right_at_switch k hk)

theorem not_eventually_periodic_of_marks (p : Int)
    (marks : ∀ n : Nat, ∃ k : Nat, n≤k ∧ Nonempty (Eligible cell p k)) :
    ¬ EventuallyPeriodic (fun t => cell t p) := by
  intro ⟨T,P,hP,period⟩
  obtain ⟨k,hk,⟨d⟩⟩ := marks (T+P+5)
  obtain ⟨A,before,atCut⟩ := visible_switch cell cell_left p k d
    (right_at_switch k (by omega))
  have eqn := period (A+k-P) (by omega)
  change cell (A+k-P+P) p = cell (A+k-P) p at eqn
  rw [show A+k-P+P=A+k by omega, atCut, show A+k-P=A+(k-P) by omega,
    before (k-P) (by omega)] at eqn
  cases h : odd d.val.val <;> simp [h] at eqn

theorem problem1_of_marks
    (marks : ∀ n : Nat, ∃ k : Nat, n≤k ∧ Nonempty (Eligible cell 0 k)) :
    Rule30Prize.Problem1 :=
  not_eventually_periodic_of_marks 0 marks

end Ruliology.CellularAutomata.Rule30TwoRunMarkers
