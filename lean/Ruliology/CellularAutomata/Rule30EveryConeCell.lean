module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy

/-!
# Every cell of the light cone can change the center

Run rule 30 for `t` steps from an arbitrary row `x` (`Rule30Realization.evol`). For every `t` and `p`,
some row changes its center cell `evol x t 0` when cell `p` is flipped if and only if
`-t ≤ p ≤ t` (`every_cone_cell_relevant`). The converse is the light cone,
`Rule30EvasivenessCertificate.evol_cone`.

* `p = -t` and `p = t`: the row with one black cell at `p` has a black center
  (`Rule30Diagonals.R_zero`, `Rule30Jen.cell_left_edge`) and the white row a white one
  (`Rule30LightCone.evol_const_false`) (`left_end_relevant`, `right_end_relevant`).
* `2 - t ≤ p ≤ t`: the subcube parity of the center over these `2t - 1` cells is `1`
  (`Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n`, from
  `Rule30TopCoefficient.rule30_top_coefficient`), and a subcube parity `1` makes every cell of the
  subcube relevant (`relevant_of_subcubeXorSum`).
* `p = 1 - t`, `t ≥ 1` (`second_left_relevant`). For odd `t`, flip it in the white row: the row with
  one black cell at `1 - t` has center `Rule30Diagonals.R 1 t`, black at odd `t`
  (`Rule30RightPeriods.R_one_eq`). For even `t = s + 1`, flip it in the row with one black cell at
  `t`, whose center is black (`Rule30Jen.cell_left_edge`). With both cells black, the cells `-1, 0, 1`
  at time `s` are black (`R 1 s`, `R_zero` and `cell_left_edge`, with `evol_cone`), so the center at
  time `t` is `rule true true true = false`. For odd `t ≥ 3` the case also follows from
  `Rule30EdgeFlips.evol_second_left_edge_deriv`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EveryConeCell

open Rule30Jen Rule30Realization Rule30Diagonals Rule30LinearComplexity Rule30AlgebraicDegree

/-! ### Single black cells -/

/-- The row with one black cell at `a` evolves into the single-seed pattern moved to `a`. -/
theorem evol_single (a : Int) (t : Nat) (p : Int) :
    evol (fun q => decide (q = a)) t p = cell t (p - a) := by
  have h : (fun q : Int => decide (q = a)) = fun q => seed (q + -a) := by
    funext q
    unfold seed
    by_cases hq : q = a
    · simp [hq, show a + -a = 0 by omega]
    · have : q + -a ≠ 0 := by omega
      simp [hq, this]
  rw [h, Rule30TwoColumnEntropy.evol_shift seed (-a) t p, evol_seed, show p + -a = p - a by omega]

/-! ### The cells at the two ends and the second cell from the left -/

/-- Setting cell `p` of the white row to black gives the row with one black cell at `p`. -/
theorem setCell_white (p : Int) : setCell (fun _ => false) p true = fun q => decide (q = p) := by
  funext q
  unfold setCell
  by_cases hq : q = p <;> simp [hq]

/-- Flipping cell `-t` of the white row changes the center cell at time `t`. -/
theorem left_end_relevant (t : Nat) :
    ∃ x : Int → Bool, evol (setCell x (-(t : Int)) (!x (-(t : Int)))) t 0 ≠ evol x t 0 := by
  refine ⟨fun _ => false, ?_⟩
  rw [show (!(fun _ : Int => false) (-(t : Int))) = true from rfl, setCell_white, evol_single,
    Rule30LightCone.evol_const_false]
  have h : cell t (0 - -(t : Int)) = R 0 t := cell_congr (by simp)
  rw [h, R_zero]
  decide

/-- Flipping cell `t` of the white row changes the center cell at time `t`. -/
theorem right_end_relevant (t : Nat) :
    ∃ x : Int → Bool, evol (setCell x (t : Int) (!x (t : Int))) t 0 ≠ evol x t 0 := by
  refine ⟨fun _ => false, ?_⟩
  rw [show (!(fun _ : Int => false) (t : Int)) = true from rfl, setCell_white, evol_single,
    Rule30LightCone.evol_const_false]
  have h : cell t (0 - (t : Int)) = cell t (-(t : Int)) := cell_congr (by omega)
  rw [h, cell_left_edge]
  decide

/-- For `t ≥ 1`, flipping cell `1 - t` of some row changes the center cell at time `t`: the white row
for odd `t`, the row with one black cell at `t` for even `t`. -/
theorem second_left_relevant (t : Nat) (ht : 1 ≤ t) :
    ∃ x : Int → Bool, evol (setCell x (1 - t) (!x (1 - t))) t 0 ≠ evol x t 0 := by
  rcases Nat.mod_two_eq_zero_or_one t with he | ho
  · -- even `t = s + 1`: flip `1 - t` in the row with one black cell at `t`
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hs : s % 2 = 1 := by omega
    let x : Int → Bool := fun q => decide (q = ((s + 1 : Nat) : Int))
    let L : Int → Bool := fun q => decide (q = 1 - ((s + 1 : Nat) : Int))
    refine ⟨x, ?_⟩
    have hx : evol x (s + 1) 0 = true := by
      show evol (fun q => decide (q = ((s + 1 : Nat) : Int))) (s + 1) 0 = true
      rw [evol_single, show (0 : Int) - ((s + 1 : Nat) : Int) = -((s + 1 : Nat) : Int) by omega,
        cell_left_edge]
    have hz : ∀ q, setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int))) q =
        (L q || x q) := by
      intro q
      unfold setCell
      by_cases hq : q = 1 - ((s + 1 : Nat) : Int)
      · have hne : x (1 - ((s + 1 : Nat) : Int)) = false := by
          show decide (1 - ((s + 1 : Nat) : Int) = ((s + 1 : Nat) : Int)) = false
          simp only [decide_eq_false_iff_not]
          omega
        rw [ite_eq_left hq, hne]
        have hL : L q = true := by
          show decide (q = 1 - ((s + 1 : Nat) : Int)) = true
          simp only [decide_eq_true_eq]
          exact hq
        rw [hL]
        rfl
      · have hL : L q = false := by
          show decide (q = 1 - ((s + 1 : Nat) : Int)) = false
          simp only [decide_eq_false_iff_not]
          exact hq
        rw [ite_eq_right hq, hL, Bool.false_or]
    -- the three cells under the center at time `s`
    have hm1 : evol (setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int)))) s (-1)
        = true := by
      rw [Rule30EvasivenessCertificate.evol_cone s _ L (-1) (fun q h1 h2 => by
            rw [hz q]
            have : x q = false := by
              show decide (q = ((s + 1 : Nat) : Int)) = false
              simp only [decide_eq_false_iff_not]
              omega
            rw [this, Bool.or_false])]
      show evol (fun q => decide (q = 1 - ((s + 1 : Nat) : Int))) s (-1) = true
      rw [evol_single]
      have h : cell s (-1 - (1 - ((s + 1 : Nat) : Int))) = R 1 s := cell_congr (by simp; omega)
      rw [h, Rule30RightPeriods.R_one_eq, hs]
      rfl
    have h0 : evol (setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int)))) s 0
        = true := by
      rw [Rule30EvasivenessCertificate.evol_cone s _ L 0 (fun q h1 h2 => by
            rw [hz q]
            have : x q = false := by
              show decide (q = ((s + 1 : Nat) : Int)) = false
              simp only [decide_eq_false_iff_not]
              omega
            rw [this, Bool.or_false])]
      show evol (fun q => decide (q = 1 - ((s + 1 : Nat) : Int))) s 0 = true
      rw [evol_single]
      have h : cell s (0 - (1 - ((s + 1 : Nat) : Int))) = R 0 s := cell_congr (by simp; omega)
      rw [h, R_zero]
    have h1 : evol (setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int)))) s 1
        = true := by
      rw [Rule30EvasivenessCertificate.evol_cone s _ x 1 (fun q h1 h2 => by
            rw [hz q]
            have : L q = false := by
              show decide (q = 1 - ((s + 1 : Nat) : Int)) = false
              simp only [decide_eq_false_iff_not]
              omega
            rw [this, Bool.false_or])]
      show evol (fun q => decide (q = ((s + 1 : Nat) : Int))) s 1 = true
      rw [evol_single, show (1 : Int) - ((s + 1 : Nat) : Int) = -(s : Int) by omega, cell_left_edge]
    have hc : evol (setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int)))) (s + 1) 0
        = false := by
      show rule (evol _ s (0 - 1)) (evol _ s 0) (evol _ s (0 + 1)) = false
      rw [show (0 : Int) - 1 = -1 by rfl, show (0 : Int) + 1 = 1 by rfl, hm1, h0, h1]
      rfl
    rw [hc, hx]
    decide
  · -- odd `t`: flip `1 - t` in the white row
    refine ⟨fun _ => false, ?_⟩
    rw [show (!(fun _ : Int => false) (1 - (t : Int))) = true from rfl, setCell_white, evol_single,
      Rule30LightCone.evol_const_false]
    have h : cell t (0 - (1 - (t : Int))) = R 1 t := cell_congr (by simp; omega)
    rw [h, Rule30RightPeriods.R_one_eq, ho]
    decide

/-! ### Subcube parities -/

/-- Setting the same cell twice keeps the second value. -/
theorem setCell_setCell_same (x : Int → Bool) (v : Int) (b c : Bool) :
    setCell (setCell x v b) v c = setCell x v c := by
  funext q
  unfold setCell
  by_cases hq : q = v <;> simp [hq]

/-- If `f` does not depend on `v`, the subcube parity does not see the value of `v` in the base. -/
theorem subcubeXorSum_setCell (f : (Int → Bool) → Bool) (v : Int)
    (hf : ∀ x b, f (setCell x v b) = f x) :
    ∀ (vs : List Int) (base : Int → Bool) (b : Bool),
      subcubeXorSum (setCell base v b) vs f = subcubeXorSum base vs f
  | [], base, b => hf base b
  | w :: ws, base, b => by
    simp only [subcubeXorSum]
    by_cases hw : w = v
    · subst hw
      rw [setCell_setCell_same, setCell_setCell_same]
    · rw [Rule30EvasivenessCertificate.setCell_comm' base _ _ (Ne.symm hw), Rule30EvasivenessCertificate.setCell_comm' base _ _ (Ne.symm hw), subcubeXorSum_setCell f v hf ws,
        subcubeXorSum_setCell f v hf ws]

/-- If `f` does not depend on `v`, every subcube parity over a list containing `v` is `0`. -/
theorem subcubeXorSum_eq_false (f : (Int → Bool) → Bool) (v : Int)
    (hf : ∀ x b, f (setCell x v b) = f x) :
    ∀ (vars : List Int) (base : Int → Bool), v ∈ vars → subcubeXorSum base vars f = false
  | [], _, h => absurd h (List.not_mem_nil)
  | w :: ws, base, h => by
    simp only [subcubeXorSum]
    by_cases hw : w = v
    · subst hw
      rw [subcubeXorSum_setCell f w hf ws base false, subcubeXorSum_setCell f w hf ws base true]
      simp
    · have hv : v ∈ ws := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hw
        · exact h
      rw [subcubeXorSum_eq_false f v hf ws _ hv, subcubeXorSum_eq_false f v hf ws _ hv]
      rfl

/-- If the subcube parity `subcubeXorSum base vars f` is `1`, then flipping any cell of `vars` changes
`f` on some row. -/
theorem relevant_of_subcubeXorSum (f : (Int → Bool) → Bool) (base : Int → Bool) (vars : List Int)
    (h : subcubeXorSum base vars f = true) {v : Int} (hv : v ∈ vars) :
    ∃ x : Int → Bool, f (setCell x v (!x v)) ≠ f x := by
  refine Classical.byContradiction fun hno => ?_
  have hflip : ∀ x, f (setCell x v (!x v)) = f x := fun x =>
    Classical.byContradiction fun hne => hno ⟨x, hne⟩
  have hf : ∀ x b, f (setCell x v b) = f x := by
    intro x b
    by_cases hb : b = x v
    · have : setCell x v b = x := by
        funext q
        unfold setCell
        by_cases hq : q = v
        · subst hq; simp [hb]
        · simp [hq]
      rw [this]
    · have : b = !x v := by cases b <;> cases hxv : x v <;> simp_all
      rw [this, hflip]
  rw [subcubeXorSum_eq_false f v hf vars base hv] at h
  exact Bool.false_ne_true h

/-! ### Every cell of the cone -/

/-- A flip of cell `p` changes the center cell at time `t` for some row if and only if `p` lies in the
cone `-t, …, t`. -/
theorem every_cone_cell_relevant (t : Nat) (p : Int) :
    (∃ x : Int → Bool, evol (setCell x p (!x p)) t 0 ≠ evol x t 0) ↔
      -(t : Int) ≤ p ∧ p ≤ (t : Int) := by
  constructor
  · rintro ⟨x, hx⟩
    refine Classical.byContradiction fun hp => hx ?_
    refine Rule30EvasivenessCertificate.evol_cone t _ x 0 fun q h1 h2 => ?_
    unfold setCell
    rw [ite_eq_right (by omega)]
  · rintro ⟨h1, h2⟩
    by_cases hl : p = -(t : Int)
    · subst hl; exact left_end_relevant t
    by_cases hr : p = (t : Int)
    · subst hr; exact right_end_relevant t
    by_cases h2l : p = 1 - (t : Int)
    · subst h2l; exact second_left_relevant t (by omega)
    have ht : 2 ≤ t := by omega
    have hdeg := ((rule30_exact_anf_degree_all_n).2.2 t ht).2.2.1
    have hmem : p ∈ coneVarsDesc (t : Int) (2 * t - 1) := by
      rw [Rule30EvasivenessCertificate.mem_coneVarsDesc']
      omega
    exact relevant_of_subcubeXorSum (fun x => evol x t 0) _ _ hdeg hmem

end Rule30EveryConeCell
end Ruliology.CellularAutomata
