module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree

/-!
# Every cell of the light cone can change the center

Run rule 30 for `t` steps from an arbitrary row `x` (`Rule30Realization.evol`). The center cell
`evol x t 0` reads only the cells `-t, …, t`. **Each of these `2t + 1` cells is relevant: for every
`p` with `-t ≤ p ≤ t` some row changes its center cell at time `t` when cell `p` is flipped**
(`every_cone_cell_relevant`).

* `p = -t`, the left end: the row with one black cell at `-t` has a black center (the right edge of
  its pattern, `Rule30Diagonals.R_zero`), the white row a white one.
* `p = t`, the right end: likewise, with the left edge `Rule30Jen.cell_left_edge`.
* `2 - t ≤ p ≤ t`: the monomial `x_{2-t} ⋯ x_t` has coefficient `1` in the algebraic normal form of
  the center cell (David Condrey's `Rule30TopCoefficient.rule30_top_coefficient`, as packaged by
  G.P.J.W. Quint in `Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n`), and a
  function whose subcube parity over a list of cells is `1` depends on each of them
  (`relevant_of_subcubeXorSum`).
* `p = 1 - t`, the second cell from the left, is the one cell of the cone in no monomial of top
  degree (`second_left_relevant`). For odd `t` it also follows from
  `Rule30EdgeFlips.evol_second_left_edge_deriv` (Mateo Molina), whose second derivative at
  `1 - t, 2 - t` is `t % 2`; for even `t` that derivative is `0`, and the witness below is new:
  - for odd `t`, flip it in the white row: the row with one black cell at `1 - t` has center
    `cell t (t - 1)`, the diagonal next to the right edge, which alternates and is black at odd
    times (`R_one_eq_parity`);
  - for even `t = s + 1`, flip it in the row with one black cell at `t`, whose center is black
    (the left edge of its pattern). With both cells black, at time `s` the two patterns are still
    apart: cells `-1` and `0` see only the left pattern, at its diagonal next to the right edge
    (black, `s` odd) and at its right edge (black), and cell `1` sees only the right pattern, at its
    left edge (black). So the center at time `t` is `rule 1 1 1 = 0`.

The light cone itself (`evol_congr`) and the translation of a row (`evol_shift`) are proved here
for `evol`.

This is a statement about arbitrary initial rows, not about the single seed: it says the center
cell after `t` steps, as a Boolean function of the row, depends on all `2t + 1` cells of its cone.
It is weaker than the decision-tree bounds `2t ≤ depth ≤ 2t + 1` of
`Rule30AlgebraicDegree.evol_dtree_universal_two_mul_bounds`, and Problems 1 to 3 stay open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EveryConeCell

open Rule30Jen Rule30Realization Rule30Diagonals Rule30LinearComplexity Rule30AlgebraicDegree

/-! ### The light cone and translations for `evol` -/

/-- The light cone: the cell `(t, p)` depends only on the cells `p - t, …, p + t` of the row. -/
theorem evol_congr {x y : Int → Bool} : ∀ (t : Nat) (p : Int),
    (∀ q, p - t ≤ q → q ≤ p + t → x q = y q) → evol x t p = evol y t p
  | 0, p, h => h p (by omega) (by omega)
  | t + 1, p, h => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) =
      rule (evol y t (p - 1)) (evol y t p) (evol y t (p + 1))
    rw [evol_congr t (p - 1) (fun q h1 h2 => h q (by omega) (by omega)),
      evol_congr t p (fun q h1 h2 => h q (by omega) (by omega)),
      evol_congr t (p + 1) (fun q h1 h2 => h q (by omega) (by omega))]

/-- Translating the row translates the evolution. -/
theorem evol_shift (x : Int → Bool) (a : Int) : ∀ (t : Nat) (p : Int),
    evol (fun q => x (q - a)) t p = evol x t (p - a)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun q => x (q - a)) t (p - 1)) (evol (fun q => x (q - a)) t p)
        (evol (fun q => x (q - a)) t (p + 1)) =
      rule (evol x t (p - a - 1)) (evol x t (p - a)) (evol x t (p - a + 1))
    rw [evol_shift x a t (p - 1), evol_shift x a t p, evol_shift x a t (p + 1),
      show p - 1 - a = p - a - 1 by omega, show p + 1 - a = p - a + 1 by omega]

/-- The row with one black cell at `a` evolves into the single-seed pattern moved to `a`. -/
theorem evol_single (a : Int) (t : Nat) (p : Int) :
    evol (fun q => decide (q = a)) t p = cell t (p - a) := by
  have h : (fun q : Int => decide (q = a)) = fun q => seed (q - a) := by
    funext q
    unfold seed
    by_cases hq : q = a
    · simp [hq]
    · have : q - a ≠ 0 := by omega
      simp [hq, this]
  rw [h, evol_shift seed a t p, evol_seed]

/-- The white row stays white. -/
theorem evol_white : ∀ (t : Nat) (p : Int), evol (fun _ => false) t p = false
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun _ => false) t (p - 1)) (evol (fun _ => false) t p)
      (evol (fun _ => false) t (p + 1)) = false
    rw [evol_white t (p - 1), evol_white t p, evol_white t (p + 1)]
    rfl

/-- The diagonal next to the right edge of the single-seed pattern alternates, black at odd times. -/
theorem R_one_eq_parity : ∀ s : Nat, R 1 s = (s % 2 == 1)
  | 0 => by simp [R, cell]
  | s + 1 => by rw [R_one_succ, R_one_eq_parity s, parity_succ]

/-! ### The cells at the two ends and the second cell from the left -/

theorem setCell_white (p : Int) : setCell (fun _ => false) p true = fun q => decide (q = p) := by
  funext q
  unfold setCell
  by_cases hq : q = p <;> simp [hq]

/-- **The left end of the cone is relevant.** -/
theorem left_end_relevant (t : Nat) :
    ∃ x : Int → Bool, evol (setCell x (-(t : Int)) (!x (-(t : Int)))) t 0 ≠ evol x t 0 := by
  refine ⟨fun _ => false, ?_⟩
  rw [show (!(fun _ : Int => false) (-(t : Int))) = true from rfl, setCell_white, evol_single,
    evol_white]
  have h : cell t (0 - -(t : Int)) = R 0 t := cell_congr (by simp)
  rw [h, R_zero]
  decide

/-- **The right end of the cone is relevant.** -/
theorem right_end_relevant (t : Nat) :
    ∃ x : Int → Bool, evol (setCell x (t : Int) (!x (t : Int))) t 0 ≠ evol x t 0 := by
  refine ⟨fun _ => false, ?_⟩
  rw [show (!(fun _ : Int => false) (t : Int)) = true from rfl, setCell_white, evol_single,
    evol_white]
  have h : cell t (0 - (t : Int)) = cell t (-(t : Int)) := cell_congr (by omega)
  rw [h, cell_left_edge]
  decide

/-- **The second cell from the left of the cone is relevant** (`t ≥ 1`). -/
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
      rw [evol_congr (y := L) s (-1) (fun q h1 h2 => by
            rw [hz q]
            have : x q = false := by
              show decide (q = ((s + 1 : Nat) : Int)) = false
              simp only [decide_eq_false_iff_not]
              omega
            rw [this, Bool.or_false])]
      show evol (fun q => decide (q = 1 - ((s + 1 : Nat) : Int))) s (-1) = true
      rw [evol_single]
      have h : cell s (-1 - (1 - ((s + 1 : Nat) : Int))) = R 1 s := cell_congr (by simp; omega)
      rw [h, R_one_eq_parity, hs]
      rfl
    have h0 : evol (setCell x (1 - ((s + 1 : Nat) : Int)) (!x (1 - ((s + 1 : Nat) : Int)))) s 0
        = true := by
      rw [evol_congr (y := L) s 0 (fun q h1 h2 => by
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
      rw [evol_congr (y := x) s 1 (fun q h1 h2 => by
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
      evol_white]
    have h : cell t (0 - (1 - (t : Int))) = R 1 t := cell_congr (by simp; omega)
    rw [h, R_one_eq_parity, ho]
    decide

/-! ### Subcube parities -/

theorem setCell_setCell_same (x : Int → Bool) (v : Int) (b c : Bool) :
    setCell (setCell x v b) v c = setCell x v c := by
  funext q
  unfold setCell
  by_cases hq : q = v <;> simp [hq]

theorem setCell_comm (x : Int → Bool) {v w : Int} (h : w ≠ v) (b c : Bool) :
    setCell (setCell x v b) w c = setCell (setCell x w c) v b := by
  funext q
  unfold setCell
  by_cases hw : q = w
  · have hv : q ≠ v := by omega
    simp only [hw, ite_true]
    rw [ite_eq_right (show ¬ w = v from h)]
  · by_cases hv : q = v
    · have hvw : ¬ v = w := fun e => hw (hv.trans e)
      simp only [hv, hvw, ite_false, ite_true]
    · simp [hw, hv]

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
    · rw [setCell_comm base hw, setCell_comm base hw, subcubeXorSum_setCell f v hf ws,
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

/-- **A subcube parity `1` makes every cell of the subcube relevant.** -/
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

theorem mem_coneVarsDesc (n q : Int) : ∀ K : Nat,
    q ∈ coneVarsDesc n K ↔ n - K < q ∧ q ≤ n
  | 0 => by simp [coneVarsDesc] <;> omega
  | K + 1 => by
    simp only [coneVarsDesc, List.mem_cons, mem_coneVarsDesc n q K]
    omega

/-! ### The headline -/

/-- **Every cell of the light cone can change the center.** For every `t` and every `p` with
`-t ≤ p ≤ t` there is a row whose center at time `t` changes when cell `p` is flipped. -/
theorem every_cone_cell_relevant (t : Nat) (p : Int) (h1 : -(t : Int) ≤ p) (h2 : p ≤ (t : Int)) :
    ∃ x : Int → Bool, evol (setCell x p (!x p)) t 0 ≠ evol x t 0 := by
  by_cases hl : p = -(t : Int)
  · subst hl; exact left_end_relevant t
  by_cases hr : p = (t : Int)
  · subst hr; exact right_end_relevant t
  by_cases h2l : p = 1 - (t : Int)
  · subst h2l; exact second_left_relevant t (by omega)
  have ht : 2 ≤ t := by omega
  have hdeg := ((rule30_exact_anf_degree_all_n).2.2 t ht).2.2.1
  have hmem : p ∈ coneVarsDesc (t : Int) (2 * t - 1) := by
    rw [mem_coneVarsDesc]
    omega
  exact relevant_of_subcubeXorSum (fun x => evol x t 0) _ _ hdeg hmem

end Rule30EveryConeCell
end Ruliology.CellularAutomata
