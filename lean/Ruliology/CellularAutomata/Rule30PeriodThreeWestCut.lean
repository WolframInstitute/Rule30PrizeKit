module

public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# Zero-boundary reduction beside an `011` column

The second column west of an `011` wall can be replaced by a white boundary
for the evolution farther west. The first cell west of that new boundary
reads the three-letter code `[b, b, !b]` of each successive eastern sample
`b`, starting one physical tick after the first white phase. On the
single-seed trajectory, the row west of the cut retains its moving edge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeWestCut

open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30DrivenLeft

/-- Column `j` reads the periodic word `011` starting at time `T`. -/
def Wall (x : Int → Bool) (T : Nat) (j : Int) : Prop :=
  ∀ k, evol x (T + 3 * k) j = false ∧
    evol x (T + 3 * k + 1) j = true ∧ evol x (T + 3 * k + 2) j = true

/-- The eastern neighbor observed on the white phase at sample `k`. -/
def gate (x : Int → Bool) (T : Nat) (j : Int) (k : Nat) : Bool :=
  evol x (T + 3 * k) (j + 1)

private theorem col1 {x T j} (w : Wall x T j) (k : Nat) :
    evol x (T + 3 * k) (j - 1) = !(gate x T j k) ∧
    evol x (T + 3 * k + 1) (j - 1) = false ∧
    evol x (T + 3 * k + 2) (j - 1) = true := by
  have next : T + 3 * k + 2 + 1 = T + 3 * (k + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_left, (w k).1, (w k).2.1]
    change (true ^^ (false || gate x T j k)) = !(gate x T j k)
    cases gate x T j k <;> rfl
  · rw [evol_left, (w k).2.1, (w k).2.2]
    rfl
  · rw [evol_left, next, (w (k + 1)).1, (w k).2.2]
    rfl

private theorem col2 {x T j} (w : Wall x T j) (k : Nat) :
    evol x (T + 3 * k) (j - 2) = !(gate x T j k) ∧
    evol x (T + 3 * k + 1) (j - 2) = false ∧
    evol x (T + 3 * k + 2) (j - 2) = gate x T j (k + 1) := by
  have next : T + 3 * k + 2 + 1 = T + 3 * (k + 1) := by omega
  rw [show j - 2 = (j - 1) - 1 by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_left, (col1 w k).2.1, (col1 w k).1, show j - 1 + 1 = j by omega, (w k).1]
    cases gate x T j k <;> rfl
  · rw [evol_left, (col1 w k).2.2, (col1 w k).2.1, show j - 1 + 1 = j by omega, (w k).2.1]
    rfl
  · rw [evol_left, next, (col1 w (k + 1)).1, (col1 w k).2.2]
    cases gate x T j (k + 1) <;> rfl

/-- The third western column on the three phases of the wall. -/
theorem col3 {x T j} (w : Wall x T j) (k : Nat) :
    evol x (T + 3 * k) (j - 3) = !(gate x T j k) ∧
    evol x (T + 3 * k + 1) (j - 3) = gate x T j (k + 1) ∧
    evol x (T + 3 * k + 2) (j - 3) = gate x T j (k + 1) := by
  have next : T + 3 * k + 2 + 1 = T + 3 * (k + 1) := by omega
  rw [show j - 3 = (j - 2) - 1 by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_left, (col2 w k).2.1, (col2 w k).1,
      show j - 2 + 1 = j - 1 by omega, (col1 w k).1]
    cases gate x T j k <;> rfl
  · rw [evol_left, (col2 w k).2.2, (col2 w k).2.1,
      show j - 2 + 1 = j - 1 by omega, (col1 w k).2.1]
    cases gate x T j (k + 1) <;> rfl
  · rw [evol_left, next, (col2 w (k + 1)).1, (col2 w k).2.2,
      show j - 2 + 1 = j - 1 by omega, (col1 w k).2.2]
    cases gate x T j (k + 1) <;> rfl

/-- At every tick the second western column is absorbed by its western neighbor. -/
theorem cut_or {x T j} (w : Wall x T j) (t : Nat) :
    (evol x (T + t) (j - 3) || evol x (T + t) (j - 2)) =
      evol x (T + t) (j - 3) := by
  let k := t / 3
  have phases : t = 3 * k ∨ t = 3 * k + 1 ∨ t = 3 * k + 2 := by dsimp [k]; omega
  rcases phases with h | h | h
  · rw [h, (col3 w k).1, (col2 w k).1]
    exact Bool.or_self _
  · rw [h, ← Nat.add_assoc, (col3 w k).2.1, (col2 w k).2.1]
    exact Bool.or_false _
  · rw [h, ← Nat.add_assoc, (col3 w k).2.2, (col2 w k).2.2]
    exact Bool.or_self _

/-- The whole half to the west of the cut follows the zero-boundary evolution. -/
theorem zero_boundary {x T j} (w : Wall x T j) (t : Nat) (p : Int) (hp : p < 0) :
    L (fun _ => false) (fun q => evol x T (j - 2 + q)) t p =
      evol x (T + t) (j - 2 + p) := by
  induction t generalizing p with
  | zero => simp [L_zero hp]
  | succ t ih =>
    rw [L_succ hp, ih (p - 1) (by omega), ih p hp]
    rw [show T + (t + 1) = T + t + 1 by omega, evol]
    rw [show j - 2 + (p - 1) = j - 2 + p - 1 by omega]
    by_cases adjacent : p = -1
    · subst p
      rw [show (-1 : Int) + 1 = 0 by omega, L_col0,
        show j - 2 + (-1 : Int) = j - 3 by omega,
        show j - 3 + 1 = j - 2 by omega]
      simp only [rule, Bool.or_false, cut_or w t]
    · rw [ih (p + 1) (by omega), show j - 2 + (p + 1) = j - 2 + p + 1 by omega]

/-- From relative time one, the third western column reads `[b,b,!b]`
for each successive eastern sample `b`, starting with sample one. -/
theorem code_at_cut {x T j} (w : Wall x T j) (k : Nat) :
    let trace := fun t => L (fun _ => false) (fun q => evol x T (j - 2 + q)) t (-1)
    let b := gate x T j (k + 1)
    [trace (3*k+1), trace (3*k+2), trace (3*k+3)] = [b, b, !b] := by
  dsimp only
  simp only [zero_boundary w _ _ (by decide : (-1 : Int) < 0),
    show j - 2 + (-1 : Int) = j - 3 by omega, ← Nat.add_assoc,
    (col3 w k).2.1, (col3 w k).2.2]
  rw [show T + 3 * k + 3 = T + 3 * (k + 1) by omega, (col3 w (k + 1)).1]

/-- For the single black seed at age at least three, the zero-boundary row
has its leftmost black cell at relative position `-(T-2)`. -/
theorem single_seed_reduction {T : Nat} (old : 3 ≤ T) (w : Wall seed T 0) :
    ∃ s : Int → Bool,
      s (-((T - 2 : Nat) : Int)) = true ∧
      (∀ p < -((T - 2 : Nat) : Int), s p = false) ∧
      ∀ k,
        let trace := fun t => L (fun _ => false) s t (-1)
        let b := gate seed T 0 (k + 1)
        [trace (3 * k + 1), trace (3 * k + 2), trace (3 * k + 3)] = [b, b, !b] := by
  refine ⟨fun p => evol seed T (0 - 2 + p), ?_, ?_, code_at_cut w⟩
  · change evol seed T ((0 : Int) - 2 + -((T - 2 : Nat) : Int)) = true
    rw [show (0 : Int) - 2 + -((T - 2 : Nat) : Int) = 0 - (T : Int) by omega]
    exact evol_left_edge (x := seed) (lo := 0) (by decide)
      (fun p hp => by simp [seed, show p ≠ 0 by omega]) T
  · intro p hp
    exact evol_eq_false_of_lt (x := seed) (lo := 0)
      (fun q hq => by simp [seed, show q ≠ 0 by omega]) T _ (by omega)

end Ruliology.CellularAutomata.Rule30PeriodThreeWestCut
