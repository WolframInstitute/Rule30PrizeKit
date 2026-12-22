module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30Centralizer

/-!
# All-width left-permutive Boolean factors of Rule 30: width-3 classification, descent, and complete lag-1 classification

Unconditional classification and descent theory for minimal-span left-permutive Boolean
sliding-block observations `(piLP w Q x)_i = x_i ⊕ Q(x_{i+1}, …, x_{i+w-1})` on bi-infinite
Rule 30 configurations (`Rule30Realization.evol`), allowing arbitrary local cellular-automaton
updates `G` of unbounded radius `r` (`Rule30CurtisHedlundShift.OriginLocal r G`):

1. `leftPermutive_width3_classification`: for `w = 3` and every lag `k ≥ 1`, every minimal-span
   left-permutive local factor is `shift_1 ∘ evol · 1` up to Boolean complement.
2. `leftPermutive_f1_descent_step`: for every `w ≥ 4` and every lag `k ≥ 1`, if `piLP w Q`
   factors through one Rule 30 step (`evol · 1`) and admits a local update `G`, constructive
   finite-word lifting (`liftWord`, zero König's lemma) descends it to a minimal-span
   width-`(w - 2)` left-permutive observation with a shift-equivariant local update `G1` of the
   same radius `r`.
3. `leftPermutive_caseB_lag1_forces_r30_comm`: for every `w ≥ 4` and lag `k = 1`, Case B
   normalization `Q 0^{w-1} = Q 1^{w-1} = false` collapses any arbitrary-radius local update `G`
   to Rule 30 itself (`∀ x, piLP w Q (evol x 1) = evol (piLP w Q x) 1`).
4. `leftPermutive_lag1_classification`: combining Case B commutation with
   `Rule30Centralizer.rule30_centralizer`, all-width delta reduction, width-2 exclusion, width-3
   classification, and `leftPermutive_f1_descent_step` by strong induction on `w`, proves the
   complete all-width (`w ≥ 2`, both even and odd) lag-1 classification: every minimal-span
   left-permutive local factor at lag `k = 1` has odd width `w = 2 * t + 1` (`t ≥ 1`) and equals
   `fun x i => xor (evol x t (i + t)) q0` for some `q0 : Bool`. In particular, no even-width
   minimal-span left-permutive observation admits any local update `G` at lag `k = 1`
   (`leftPermutive_even_width_lag1_impossible`).

Additional public structural lemmas (`leftPermutive_window_localization`,
`leftPermutive_kernel_invariance`, `leftPermutive_delta_zero_forces_f1_factor`,
`leftPermutive_non_f1_forces_caseB`, `leftPermutive_const_fiber_halfline_law`) hold at all
widths `w ≥ 4` and all lags `k ≥ 1`; full classification at lags `k ≥ 2` for widths `w ≥ 4`
is not treated here.

### Relation to existing kit modules

- `Rule30ElementaryFactors.classification` classifies all nonconstant observations whose target
  update `G` is assumed to be an elementary radius-1 rule (`eca g`). Here `G` is an arbitrary
  local cellular automaton of unbounded radius `r` (`OriginLocal r G`) and the observation is
  left-permutive.
- `Rule30OverlappingFactors.left_closing` excludes observations admitting right-asymptotic
  identical-image pairs; every left-permutive map is already left-closing, so `left_closing` does
  not exclude them.
- `Rule30Centralizer.rule30_centralizer` is imported directly to classify the Case B lag-1
  commuting maps as shifted Rule 30 iterates `shiftCfg d ∘ evolOp t`.
- Finite-word left-permutive lifting (`liftWord`) follows the same left-permutive retrodiction as
  `Rule30Emulation.rule_leftPermutive` and `Rule30EntropicBorders.uniform_four_pow_lightcone_preimages`.
- Companion to `Rule30RightPermutiveFactors` (PR #776), which likewise uses `OriginLocal`
  and excludes all right-permutive and bipermutive Boolean observations at all `w ≥ 2, k ≥ 1`.
- These statements concern arbitrary bi-infinite Rule 30 configurations and make no claim about
  Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftPermutiveFactors

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_const_false evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift
  (stepCfg evolOp shiftCfg flipSite ShiftCommutes OriginLocal)
open Ruliology.CellularAutomata.Rule30Centralizer (rule30_centralizer evolOp_add)

/-! ## Section 0: Internal Rule 30 Helpers on `stepCfg` / `evolOp` / `evol` -/

private theorem dite_pos {p : Prop} [Decidable p] {α : Sort u} {t : p → α} {e : ¬p → α} (h : p) :
    (if hp : p then t hp else e hp) = t h := by
  split
  · rfl
  · contradiction

private theorem dite_neg {p : Prop} [Decidable p] {α : Sort u} {t : p → α} {e : ¬p → α} (h : ¬p) :
    (if hp : p then t hp else e hp) = e h := by
  split
  · contradiction
  · rfl

private theorem evolOp_succ : ∀ (t : Nat) (u : Int → Bool), evolOp (t + 1) u = stepCfg (evolOp t u)
  | 0, _ => rfl
  | t + 1, u => evolOp_succ t (stepCfg u)

private theorem evolOp_eq_evol : ∀ (t : Nat) (u : Int → Bool), evolOp t u = evol u t
  | 0, _ => rfl
  | t + 1, u => by
    rw [evolOp_succ, evolOp_eq_evol t u]
    funext i; rfl

private theorem stepCfg_eq_evol1 (u : Int → Bool) : stepCfg u = evol u 1 :=
  evolOp_eq_evol 1 u

private theorem stepCfg_shift (s : Int) (u : Int → Bool) (i : Int) :
    stepCfg (fun j => u (j + s)) i = stepCfg u (i + s) := by
  unfold stepCfg; dsimp only
  rw [show i - 1 + s = i + s - 1 by omega, show i + 1 + s = i + s + 1 by omega]

private theorem evolOp_shift (t : Nat) (s : Int) (u : Int → Bool) :
    evolOp t (fun j => u (j + s)) = fun i => evolOp t u (i + s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i; rw [evolOp_succ, evolOp_succ, ih, stepCfg_shift]

private theorem evolOp_cone_agree (t : Nat) (u v : Int → Bool) (a b : Int)
    (h : ∀ i : Int, a - t ≤ i → i ≤ b + t → u i = v i) :
    ∀ i : Int, a ≤ i → i ≤ b → evolOp t u i = evolOp t v i := by
  intro i hi1 hi2
  rw [evolOp_eq_evol, evolOp_eq_evol]
  exact evol_window (fun q hq1 hq2 => h q (by omega) (by omega))

private theorem lemma_L1_flip_right_edge (t : Nat) (p : Int) (u : Int → Bool) :
    evolOp t (flipSite p u) (p + t) = !(evolOp t u (p + t)) ∧
    ∀ i : Int, p + t < i → evolOp t (flipSite p u) i = evolOp t u i := by
  rw [evolOp_eq_evol, evolOp_eq_evol]
  constructor
  · exact evol_flip_leftmost t (p + t)
      (fun q hq1 _ => by simp [flipSite]; omega)
      (by simp [flipSite, show p + (t : Int) - (t : Int) = p by omega])
  · intro i hi
    exact evol_window (fun q hq1 _ => by simp [flipSite]; omega)


/-- Lemma L2: If `evolOp r u (q - 1 - r) = false` for all `r < t`, then flipping `q`
    flips `evolOp t` at `q - t` and preserves `evolOp t` on `(-∞, q - t)`. -/
private theorem lemma_L2_flip_left_diag (t : Nat) (q : Int) (u : Int → Bool)
    (hdiag : ∀ r : Nat, r < t → evolOp r u (q - 1 - r) = false) :
    evolOp t (flipSite q u) (q - t) = !(evolOp t u (q - t)) ∧
    ∀ i : Int, i < q - t → evolOp t (flipSite q u) i = evolOp t u i := by
  induction t with
  | zero =>
    simp only [evolOp, Int.ofNat_zero, Int.sub_zero, flipSite, ↓reduceIte]
    refine ⟨trivial, fun i hi => ?_⟩
    have hne : i ≠ q := by omega
    simp [hne]
  | succ t ih =>
    obtain ⟨hflip, hleft⟩ := ih (fun r hr => hdiag r (by omega))
    have hd := hdiag t (by omega)
    constructor
    · rw [evolOp_succ, evolOp_succ]; unfold stepCfg rule
      have hidx : q - ((t + 1 : Nat) : Int) = q - 1 - (t : Int) := by omega
      have hR : q - ((t + 1 : Nat) : Int) + 1 = q - (t : Int) := by omega
      rw [hleft (q - ((t + 1 : Nat) : Int) - 1) (by omega),
          hleft (q - ((t + 1 : Nat) : Int)) (by omega),
          hR, hflip, hidx, hd]
      cases evolOp t u (q - 1 - (t : Int) - 1) <;> cases evolOp t u (q - (t : Int)) <;> rfl
    · intro i hi
      rw [evolOp_succ, evolOp_succ]; unfold stepCfg
      rw [hleft (i - 1) (by omega), hleft i (by omega), hleft (i + 1) (by omega)]

/-- One backward-step solver for `lemma_L3_right_diagonal_steering`:
    given `a : Fin m → Bool`, builds `b : Fin (m + 2) → Bool` with `b (m + 1) = false`
    and `rule (b j) (b (j + 1)) (b (j + 2)) = a j` for all `j < m`. -/
private def backSolveWord (m : Nat) (a : Fin m → Bool) : Nat → Bool
  | 0 => false
  | 1 => false
  | d + 2 =>
    if h : m - (d + 1) < m then
      xor (a ⟨m - (d + 1), h⟩) (backSolveWord m a (d + 1) || backSolveWord m a d)
    else false

/-- Lemma L3 (Right-Diagonal Steering): For ALL `t : Nat`, `m : Nat`, `a : Fin m → Bool`,
    there exists `x : Int → Bool` with `evolOp t x j = a j` for all `j < m` AND
    `evolOp r x (m + t - 1 - r) = false` for all `r < t`. -/
private theorem lemma_L3_right_diagonal_steering (t : Nat) :
    ∀ (m : Nat) (a : Fin m → Bool),
      ∃ x : Int → Bool,
        (∀ j : Nat, (hj : j < m) → evolOp t x (j : Int) = a ⟨j, hj⟩) ∧
        (∀ r : Nat, r < t → evolOp r x ((m + t - 1 - r : Nat) : Int) = false) := by
  induction t with
  | zero =>
    intro m a
    refine ⟨fun i => if h : 0 ≤ i ∧ i.toNat < m then a ⟨i.toNat, h.2⟩ else false, ?_, fun r hr => by omega⟩
    intro j hj
    simp only [evolOp]
    have hc : 0 ≤ (j : Int) ∧ (j : Int).toNat < m := ⟨by omega, by omega⟩
    rw [dite_pos hc]
    exact congrArg a (Fin.ext (by simp))
  | succ t ih =>
    intro m a
    let b : Fin (m + 2) → Bool := fun ⟨i, _⟩ => backSolveWord m a (m + 1 - i)
    have hb_last : b ⟨m + 1, by omega⟩ = false := by
      change backSolveWord m a (m + 1 - (m + 1)) = false
      simp [backSolveWord]
    have hb_step : ∀ j : Nat, (hj : j < m) →
        rule (b ⟨j, by omega⟩) (b ⟨j + 1, by omega⟩) (b ⟨j + 2, by omega⟩) = a ⟨j, hj⟩ := by
      intro j hj
      dsimp only [b]
      have hd : m + 1 - j = (m - 1 - j) + 2 := by omega
      have hd1 : m + 1 - (j + 1) = (m - 1 - j) + 1 := by omega
      have hd2 : m + 1 - (j + 2) = m - 1 - j := by omega
      rw [hd, hd1, hd2]
      have hlt : m - ((m - 1 - j) + 1) < m := by omega
      have hidx : m - ((m - 1 - j) + 1) = j := by omega
      have hbw : backSolveWord m a ((m - 1 - j) + 2) =
          xor (a ⟨j, hj⟩) (backSolveWord m a ((m - 1 - j) + 1) || backSolveWord m a (m - 1 - j)) := by
        change (if h : m - ((m - 1 - j) + 1) < m then
            xor (a ⟨m - ((m - 1 - j) + 1), h⟩) (backSolveWord m a ((m - 1 - j) + 1) || backSolveWord m a (m - 1 - j))
          else false) = _
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨m - ((m - 1 - j) + 1), hlt⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext hidx
        rw [heq]
      unfold rule
      rw [hbw]
      cases a ⟨j, hj⟩ <;> cases (backSolveWord m a (m - 1 - j + 1) || backSolveWord m a (m - 1 - j)) <;> rfl
    obtain ⟨x', hx'a, hx'd⟩ := ih (m + 2) b
    refine ⟨fun i => x' (i + 1), ?_, ?_⟩
    · intro j hj
      rw [evolOp_shift, evolOp_succ]
      change rule (evolOp t x' ((j : Int) + 1 - 1))
                     (evolOp t x' ((j : Int) + 1))
                     (evolOp t x' ((j : Int) + 1 + 1)) = a ⟨j, hj⟩
      rw [show (j : Int) + 1 - 1 = (j : Int) by omega,
          show (j : Int) + 1 = ((j + 1 : Nat) : Int) by omega,
          show ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) by omega,
          hx'a j (by omega), hx'a (j + 1) (by omega), hx'a (j + 2) (by omega)]
      exact hb_step j hj
    · intro r hr
      rw [evolOp_shift]
      by_cases hrt : r < t
      · have h1 := hx'd r hrt
        have hidx : ((m + (t + 1) - 1 - r : Nat) : Int) + 1 = ((m + 2 + t - 1 - r : Nat) : Int) := by omega
        dsimp only
        rw [hidx]; exact h1
      · have hreq : r = t := by omega
        rw [hreq]
        dsimp only
        rw [show ((m + (t + 1) - 1 - t : Nat) : Int) + 1 = ((m + 1 : Nat) : Int) by omega]
        rw [hx'a (m + 1) (by omega)]
        exact hb_last


-- ============================================================================
-- Section 1: Left-Permutive Sliding-Block Maps & Leftward Solver
-- ============================================================================

private def phiLP (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (z : Fin w → Bool) : Bool :=
  if h : 0 < w then
    xor (z ⟨0, h⟩) (Q (fun j => z ⟨j.1 + 1, by omega⟩))
  else false

def piLP (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (x : Int → Bool) (i : Int) : Bool :=
  xor (x i) (Q (fun j => x (i + 1 + (j.1 : Int))))

def MinimalSpanLP (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) : Prop :=
  2 ≤ w ∧
  ∃ b : Fin (w - 2) → Bool,
    Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) ≠
    Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true)

private abbrev ReadsWindow (L R : Nat) (Psi : (Int → Bool) → Bool) : Prop :=
  ∀ z1 z2 : Int → Bool, (∀ i : Int, -(L : Int) ≤ i → i ≤ (R : Int) → z1 i = z2 i) → Psi z1 = Psi z2

private abbrev LocalCA (L R : Nat) (G : (Int → Bool) → (Int → Bool)) : Prop :=
  ReadsWindow L R (fun z => G z 0)

/-- Solve leftward `n` steps from anchor `p` to prescribe `piLP w Q x (p - 1 - d) = u (p - 1 - d)`
    for `0 ≤ d < n`, leaving `x` unchanged on `[p, ∞)`. -/
private def solveLeft (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) : Nat → Int → Bool
  | 0 => base
  | n + 1 =>
    let prev := solveLeft w Q u p base n
    let pos := p - 1 - (n : Int)
    let val := xor (u pos) (Q (fun j => prev (pos + 1 + (j.1 : Int))))
    fun i => if i = pos then val else prev i

private theorem solveLeft_right (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) (n : Nat) :
    ∀ i : Int, p - (n : Int) ≤ i → p ≤ i → solveLeft w Q u p base n i = base i := by
  induction n with
  | zero => intro i _ _; rfl
  | succ n ih =>
    intro i _ hi2
    unfold solveLeft; dsimp only
    have hne : i ≠ p - 1 - (n : Int) := by omega
    simp only [hne, ↓reduceIte]
    exact ih i (by omega) hi2

private theorem solveLeft_ge (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) (n : Nat) :
    ∀ i : Int, p ≤ i → solveLeft w Q u p base n i = base i :=
  fun i hi => solveLeft_right w Q u p base n i (by omega) hi

private theorem solveLeft_pi (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) (n : Nat) :
    ∀ i : Int, p - (n : Int) ≤ i → i < p → piLP w Q (solveLeft w Q u p base n) i = u i := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    intro i hi1 hi2
    by_cases hlast : i = p - 1 - (n : Int)
    · subst hlast
      unfold piLP solveLeft; dsimp only
      simp only [↓reduceIte]
      have harg : (fun j : Fin (w - 1) =>
          if p - 1 - (n : Int) + 1 + (j.1 : Int) = p - 1 - (n : Int) then
            xor (u (p - 1 - (n : Int))) (Q (fun j => solveLeft w Q u p base n (p - 1 - (n : Int) + 1 + (j.1 : Int))))
          else solveLeft w Q u p base n (p - 1 - (n : Int) + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveLeft w Q u p base n (p - 1 - (n : Int) + 1 + (j.1 : Int))) := by
        funext j
        have hne : p - 1 - (n : Int) + 1 + (j.1 : Int) ≠ p - 1 - (n : Int) := by omega
        simp [hne]
      rw [harg]
      cases u (p - 1 - (n : Int)) <;>
      cases Q (fun j => solveLeft w Q u p base n (p - 1 - (n : Int) + 1 + (j.1 : Int))) <;> rfl
    · have hi_prev : p - (n : Int) ≤ i := by omega
      have heq_above : ∀ j : Int, p - (n : Int) ≤ j →
          solveLeft w Q u p base (n + 1) j = solveLeft w Q u p base n j := by
        intro j hj
        change (if j = p - 1 - (n : Int) then _ else solveLeft w Q u p base n j) = solveLeft w Q u p base n j
        have hne : j ≠ p - 1 - (n : Int) := by omega
        simp [hne]
      unfold piLP
      rw [heq_above i hi_prev]
      have harg : (fun j : Fin (w - 1) => solveLeft w Q u p base (n + 1) (i + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveLeft w Q u p base n (i + 1 + (j.1 : Int))) := by
        funext j; exact heq_above _ (by omega)
      rw [harg]
      exact ih i hi_prev hi2

private theorem solveLeft_agree (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base1 base2 : Int → Bool) (n : Nat)
    (hagree : ∀ j : Int, p ≤ j → j < p + ((w - 1 : Nat) : Int) → base1 j = base2 j) :
    ∀ i : Int, p - (n : Int) ≤ i → i < p + ((w - 1 : Nat) : Int) →
      solveLeft w Q u p base1 n i = solveLeft w Q u p base2 n i := by
  induction n with
  | zero =>
    intro i hi1 hi2; exact hagree i (by omega) hi2
  | succ n ih =>
    intro i hi1 hi2
    unfold solveLeft; dsimp only
    by_cases hlast : i = p - 1 - (n : Int)
    · subst hlast
      simp only [↓reduceIte]
      have harg : (fun j : Fin (w - 1) => solveLeft w Q u p base1 n (p - 1 - (n : Int) + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveLeft w Q u p base2 n (p - 1 - (n : Int) + 1 + (j.1 : Int))) := by
        funext j; exact ih _ (by omega) (by omega)
      rw [harg]
    · simp only [hlast, ↓reduceIte]
      exact ih i (by omega) hi2

/-- Build the `MinimalSpan` boundary base at site `r` (`x_r = c ⊕ Q(b*, c)` independent of `c`,
    `x|_{[r+1, r+w-2]} = b*`, `x_{r+w-1} = c`). -/
private def msBase (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (b : Fin (w - 2) → Bool) (r : Int) (c : Bool) (i : Int) : Bool :=
  if i = r then
    xor c (Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else c))
  else if h : r + 1 ≤ i ∧ i < r + 1 + ((w - 2 : Nat) : Int) then
    b ⟨(i - (r + 1)).toNat, by omega⟩
  else if i = r + ((w - 1 : Nat) : Int) then
    c
  else false

private theorem msBase_agree_on_left (w : Nat) (hw : 2 ≤ w) (Q : (Fin (w - 1) → Bool) → Bool)
    (b : Fin (w - 2) → Bool)
    (hb : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) ≠
          Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true))
    (r : Int) :
    ∀ i : Int, r ≤ i → i < r + ((w - 1 : Nat) : Int) →
      msBase w Q b r false i = msBase w Q b r true i := by
  intro i hi1 hi2
  unfold msBase
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte]
    cases ha : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) <;>
    cases hb' : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true) <;>
    rw [ha, hb'] at hb <;> simp_all
  · simp only [hir, ↓reduceIte]
    have hmid : r + 1 ≤ i ∧ i < r + 1 + ((w - 2 : Nat) : Int) := by omega
    rw [dite_pos hmid, dite_pos hmid]

private theorem msBase_pi_at_r (w : Nat) (hw : 2 ≤ w) (Q : (Fin (w - 1) → Bool) → Bool)
    (b : Fin (w - 2) → Bool) (r : Int) (c : Bool) :
    piLP w Q (msBase w Q b r c) r = c := by
  unfold piLP
  have h0 : msBase w Q b r c r = xor c (Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else c)) := by
    unfold msBase; simp
  have harg : (fun j : Fin (w - 1) => msBase w Q b r c (r + 1 + (j.1 : Int))) =
      (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else c) := by
    funext j
    unfold msBase
    have hne : r + 1 + (j.1 : Int) ≠ r := by omega
    simp only [hne, ↓reduceIte]
    by_cases hlt : j.1 < w - 2
    · have hmid : r + 1 ≤ r + 1 + (j.1 : Int) ∧ r + 1 + (j.1 : Int) < r + 1 + ((w - 2 : Nat) : Int) := by omega
      rw [dite_pos hmid, dite_pos hlt]
      congr 1; apply Fin.ext; dsimp only; omega
    · have hnotmid : ¬(r + 1 ≤ r + 1 + (j.1 : Int) ∧ r + 1 + (j.1 : Int) < r + 1 + ((w - 2 : Nat) : Int)) := by omega
      have hlast : r + 1 + (j.1 : Int) = r + ((w - 1 : Nat) : Int) := by omega
      rw [dite_neg hnotmid, dite_neg hlt,
          ite_eq_left_iff.mpr (fun h => absurd hlast h)]
  rw [h0, harg]
  cases c <;> cases Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else _) <;> rfl


-- ============================================================================
-- Section 3: Window localization (`LP-WinLoc`)
-- ============================================================================

/-- Rightmost-sensitive `localized-window` normal form for `piLP w Q ∘ F^k`. -/
private def LocNormalForm_aux (w k : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool) : Prop :=
  (∀ x : Int → Bool,
    piLP w Q (evolOp k x) 0 =
      xor (piLP w Q x (-(k : Int)))
          (Gamma0 (fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int))))) ∧
  (∃ u : Fin (2 * k - 1) → Bool,
    Gamma0 (fun j => if h : j.1 < 2 * k - 1 then u ⟨j.1, h⟩ else false) ≠
    Gamma0 (fun j => if h : j.1 < 2 * k - 1 then u ⟨j.1, h⟩ else true))

private theorem piLP_evolOp_cone (w k : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (u v : Int → Bool)
    (h : ∀ i : Int, -(k : Int) ≤ i → i ≤ ((w - 1 + k : Nat) : Int) → u i = v i) :
    piLP w Q (evolOp k u) 0 = piLP w Q (evolOp k v) 0 := by
  have hc := evolOp_cone_agree k u v 0 ((w - 1 : Nat) : Int) (fun i h1 h2 => h i (by omega) (by omega))
  unfold piLP
  rw [hc 0 (by omega) (by omega)]
  have harg : (fun j : Fin (w - 1) => evolOp k u (0 + 1 + (j.1 : Int))) =
      (fun j : Fin (w - 1) => evolOp k v (0 + 1 + (j.1 : Int))) := by
    funext j; exact hc _ (by omega) (by omega)
  rw [harg]

private theorem lp_window_localization_aux
    (w k : Nat) (hk : 1 ≤ k) (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x)) :
    ∃ Gamma0 : (Fin (2 * k) → Bool) → Bool, LocNormalForm_aux w k Q Gamma0 := by
  rcases hMS with ⟨hw, b, hb⟩
  have hFac0 : ∀ x : Int → Bool, piLP w Q (evolOp k x) 0 = G (piLP w Q x) 0 :=
    fun x => congrFun (hFac x) 0
  -- Pad L and R to at least k
  let L0 := max L k
  let R0 := max R k
  have hWin0 : ReadsWindow L0 R0 (fun z => G z 0) := fun z1 z2 hag =>
    hLoc z1 z2 (fun i h1 h2 => hag i (by omega) (by omega))
  -- Step 1: Reduce right edge from R0 down to k
  have hRedR : ∀ d : Nat, ReadsWindow L0 (k + d) (fun z => G z 0) → ReadsWindow L0 k (fun z => G z 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      apply ih
      intro z1 z2 hag
      let r : Int := ((k + d + 1 : Nat) : Int)
      let x0 := solveLeft w Q z1 r (msBase w Q b r false) (L0 + k + d + 1)
      let x1 := solveLeft w Q z1 r (msBase w Q b r true) (L0 + k + d + 1)
      have hx_ag : ∀ i : Int, -(L0 : Int) ≤ i → i < r + ((w - 1 : Nat) : Int) → x0 i = x1 i :=
        fun i h1 h2 => solveLeft_agree w Q z1 r _ _ (L0 + k + d + 1)
          (msBase_agree_on_left w hw Q b hb r) i (by omega) h2
      have hLHS : piLP w Q (evolOp k x0) 0 = piLP w Q (evolOp k x1) 0 :=
        piLP_evolOp_cone w k Q x0 x1 (fun i h1 h2 => hx_ag i (by omega) (by omega))
      have hG01 : G (piLP w Q x0) 0 = G (piLP w Q x1) 0 := by
        rw [← hFac0 x0, ← hFac0 x1, hLHS]
      have hpi_r : ∀ c : Bool,
          piLP w Q (solveLeft w Q z1 r (msBase w Q b r c) (L0 + k + d + 1)) r = c := by
        intro c
        have hge := solveLeft_ge w Q z1 r (msBase w Q b r c) (L0 + k + d + 1)
        unfold piLP; rw [hge r (by omega)]
        have harg : (fun j : Fin (w - 1) =>
            solveLeft w Q z1 r (msBase w Q b r c) (L0 + k + d + 1) (r + 1 + (j.1 : Int))) =
            (fun j : Fin (w - 1) => msBase w Q b r c (r + 1 + (j.1 : Int))) := by
          funext j; exact hge _ (by omega)
        rw [harg]; exact msBase_pi_at_r w hw Q b r c
      have hEqOf : ∀ z : Int → Bool,
          (∀ i : Int, -(L0 : Int) ≤ i → i ≤ ((k + d : Nat) : Int) → z i = z1 i) →
          G z 0 = G (piLP w Q x0) 0 := by
        intro z hz
        cases hzr : z r
        · exact hd z (piLP w Q x0) (fun i h1 h2 => by
            by_cases hi : i = r
            · subst hi; rw [hzr, hpi_r false]
            · rw [hz i h1 (by omega), solveLeft_pi w Q z1 r _ (L0 + k + d + 1) i (by omega) (by omega)])
        · rw [hG01]
          exact hd z (piLP w Q x1) (fun i h1 h2 => by
            by_cases hi : i = r
            · subst hi; rw [hzr, hpi_r true]
            · rw [hz i h1 (by omega), solveLeft_pi w Q z1 r _ (L0 + k + d + 1) i (by omega) (by omega)])
      dsimp only
      rw [hEqOf z1 (fun _ _ _ => rfl), hEqOf z2 (fun i h1 h2 => (hag i h1 h2).symm)]
  have hWinR : ReadsWindow L0 k (fun z => G z 0) :=
    hRedR (R0 - k) (by rwa [show k + (R0 - k) = R0 by omega])
  -- Step 2: Reduce left edge from L0 down to k
  have hRedL : ∀ d : Nat, ReadsWindow (k + d) k (fun z => G z 0) → ReadsWindow k k (fun z => G z 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      apply ih
      intro z1 z2 hag
      let m : Int := -((k + d + 1 : Nat) : Int)
      let xbase := solveLeft w Q z1 ((k + 1 : Nat) : Int) (fun _ => false) (2 * k + d + 1)
      let mkX (c : Bool) (i : Int) : Bool :=
        if i = m then xor c (Q (fun j => xbase (m + 1 + (j.1 : Int)))) else xbase i
      have hLHS : piLP w Q (evolOp k (mkX false)) 0 = piLP w Q (evolOp k (mkX true)) 0 :=
        piLP_evolOp_cone w k Q _ _ (fun i h1 _ => by
          dsimp only [mkX]
          have hne : i ≠ m := by omega
          simp [hne])
      have hG01 : G (piLP w Q (mkX false)) 0 = G (piLP w Q (mkX true)) 0 := by
        rw [← hFac0 _, ← hFac0 _, hLHS]
      have hpi_gt : ∀ c : Bool, ∀ i : Int, m < i → i ≤ (k : Int) → piLP w Q (mkX c) i = z1 i := by
        intro c i h1 h2
        have hmk : ∀ j : Int, m < j → mkX c j = xbase j := fun j hj => by
          dsimp only [mkX]
          have hne : j ≠ m := by omega
          simp [hne]
        unfold piLP; rw [hmk i h1]
        have harg : (fun j : Fin (w - 1) => mkX c (i + 1 + (j.1 : Int))) =
            (fun j : Fin (w - 1) => xbase (i + 1 + (j.1 : Int))) := by
          funext j; exact hmk _ (by omega)
        rw [harg]
        exact solveLeft_pi w Q z1 ((k + 1 : Nat) : Int) (fun _ => false) (2 * k + d + 1) i (by omega) (by omega)
      have hpi_m : ∀ c : Bool, piLP w Q (mkX c) m = c := by
        intro c; unfold piLP; dsimp only [mkX]; simp only [↓reduceIte]
        have harg : (fun j : Fin (w - 1) =>
            if m + 1 + (j.1 : Int) = m then xor c (Q (fun j => xbase (m + 1 + (j.1 : Int))))
            else xbase (m + 1 + (j.1 : Int))) = (fun j : Fin (w - 1) => xbase (m + 1 + (j.1 : Int))) := by
          funext j
          have hne : m + 1 + (j.1 : Int) ≠ m := by omega
          simp [hne]
        rw [harg]
        cases c <;> cases Q (fun j => xbase (m + 1 + (j.1 : Int))) <;> rfl
      have hEqOf : ∀ z : Int → Bool,
          (∀ i : Int, -((k + d : Nat) : Int) ≤ i → i ≤ (k : Int) → z i = z1 i) →
          G z 0 = G (piLP w Q (mkX false)) 0 := by
        intro z hz
        cases hzm : z m
        · exact hd z (piLP w Q (mkX false)) (fun i h1 h2 => by
            by_cases hi : i = m
            · subst hi; rw [hzm, hpi_m false]
            · rw [hz i (by omega) h2, hpi_gt false i (by omega) h2])
        · rw [hG01]
          exact hd z (piLP w Q (mkX true)) (fun i h1 h2 => by
            by_cases hi : i = m
            · subst hi; rw [hzm, hpi_m true]
            · rw [hz i (by omega) h2, hpi_gt true i (by omega) h2])
      dsimp only
      rw [hEqOf z1 (fun _ _ _ => rfl), hEqOf z2 (fun i h1 h2 => (hag i h1 h2).symm)]
  have hWinK : ReadsWindow k k (fun z => G z 0) :=
    hRedL (L0 - k) (by rwa [show k + (L0 - k) = L0 by omega])
  -- Step 3: Define Gamma0 and prove left-permutivity at -k via lemma_L1_flip_right_edge
  let embed (c0 : Bool) (v : Fin (2 * k) → Bool) (i : Int) : Bool :=
    if i = -(k : Int) then c0
    else if h : -(k : Int) + 1 ≤ i ∧ i ≤ (k : Int) then v ⟨(i - (-(k : Int) + 1)).toNat, by omega⟩
    else false
  let Gamma0 : (Fin (2 * k) → Bool) → Bool := fun v => G (embed false v) 0
  have hLP_G : ∀ x : Int → Bool,
      piLP w Q (evolOp k x) 0 =
        xor (piLP w Q x (-(k : Int)))
            (Gamma0 (fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int)))) := by
    intro x
    let v : Fin (2 * k) → Bool := fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int))
    -- Construct x0 matching embed false v on [-k, k]
    let x0 := solveLeft w Q (embed false v) ((k + 1 : Nat) : Int) (fun _ => false) (2 * k + 1)
    have hx0_pi : ∀ i : Int, -(k : Int) ≤ i → i ≤ (k : Int) → piLP w Q x0 i = embed false v i :=
      fun i h1 h2 => solveLeft_pi w Q (embed false v) ((k + 1 : Nat) : Int) (fun _ => false) (2 * k + 1) i (by omega) (by omega)
    have hG0 : G (embed false v) 0 = G (piLP w Q x0) 0 :=
      hWinK _ _ (fun i h1 h2 => (hx0_pi i h1 h2).symm)
    -- Flip x0 at -k to get x1 matching embed true v on [-k, k]
    let x1 := flipSite (-(k : Int)) x0
    have hx1_pi : ∀ i : Int, -(k : Int) ≤ i → i ≤ (k : Int) → piLP w Q x1 i = embed true v i := by
      intro i h1 h2
      by_cases hi : i = -(k : Int)
      · subst hi
        have h0 := hx0_pi (-(k : Int)) (by omega) (by omega)
        simp only [embed, ↓reduceIte] at h0 ⊢
        unfold piLP at h0 ⊢
        have harg : (fun j : Fin (w - 1) => x1 (-(k : Int) + 1 + (j.1 : Int))) =
            (fun j : Fin (w - 1) => x0 (-(k : Int) + 1 + (j.1 : Int))) := by
          funext j; dsimp only [x1, flipSite]
          have hne : -(k : Int) + 1 + (j.1 : Int) ≠ -(k : Int) := by omega
          simp [hne]
        rw [harg]; dsimp only [x1, flipSite]; simp only [↓reduceIte]
        cases ha : x0 (-(k : Int)) <;> cases hb' : Q (fun j => x0 (-(k : Int) + 1 + (j.1 : Int))) <;>
        rw [ha, hb'] at h0 <;> simp_all
      · have h0 := hx0_pi i h1 h2
        have hem : embed true v i = embed false v i := by simp [embed, hi]
        rw [hem, ← h0]
        unfold piLP
        have hge : ∀ j : Int, -(k : Int) < j → x1 j = x0 j := fun j hj => by
          dsimp only [x1, flipSite]
          have hne : j ≠ -(k : Int) := by omega
          simp [hne]
        rw [hge i (by omega)]
        have harg : (fun j : Fin (w - 1) => x1 (i + 1 + (j.1 : Int))) =
            (fun j : Fin (w - 1) => x0 (i + 1 + (j.1 : Int))) := by
          funext j; exact hge _ (by omega)
        rw [harg]
    have hL1 := lemma_L1_flip_right_edge k (-(k : Int)) x0
    simp only [Int.add_left_neg] at hL1
    have hFlipLHS : piLP w Q (evolOp k x1) 0 = !(piLP w Q (evolOp k x0) 0) := by
      unfold piLP
      rw [hL1.1]
      have harg : (fun j : Fin (w - 1) => evolOp k x1 (0 + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => evolOp k x0 (0 + 1 + (j.1 : Int))) := by
        funext j; exact hL1.2 _ (by omega)
      rw [harg]
      cases evolOp k x0 0 <;> cases Q (fun j => evolOp k x0 (0 + 1 + (j.1 : Int))) <;> rfl
    have hG1 : G (embed true v) 0 = !(G (embed false v) 0) := by
      have h1 : G (embed true v) 0 = G (piLP w Q x1) 0 :=
        hWinK _ (piLP w Q x1) (fun i h1 h2 => (hx1_pi i h1 h2).symm)
      rw [h1, ← hFac0 x1, hFlipLHS, hFac0 x0, ← hG0]
    rw [hFac0 x]
    have hmatch : G (piLP w Q x) 0 = G (embed (piLP w Q x (-(k : Int))) v) 0 := by
      apply hWinK
      intro i h1 h2
      by_cases hi : i = -(k : Int)
      · subst hi; simp [embed]
      · simp only [embed, hi, ↓reduceIte]
        have hmid : -(k : Int) + 1 ≤ i ∧ i ≤ (k : Int) := by omega
        rw [dite_pos hmid]; dsimp only [v]; congr 1; omega
    rw [hmatch]
    cases piLP w Q x (-(k : Int))
    · exact (Bool.false_xor _).symm
    · rw [hG1]; exact (Bool.true_xor _).symm
  -- Step 4: Essential dependence on +k via lemma_L3_right_diagonal_steering + lemma_L2_flip_left_diag
  refine ⟨Gamma0, hLP_G, ?_⟩
  let a : Fin (w - 1) → Bool := fun j =>
    if h : 0 < j.1 then b ⟨j.1 - 1, by omega⟩ else false
  obtain ⟨xhat, hxhat_a, hxhat_d⟩ := lemma_L3_right_diagonal_steering k (w - 1) a
  let q : Int := ((w - 1 + k : Nat) : Int)
  let xhat' := flipSite q xhat
  have hL2 := lemma_L2_flip_left_diag k q xhat (fun r hr => by
    have h := hxhat_d r hr
    rwa [show q - 1 - (r : Int) = ((w - 1 + k - 1 - r : Nat) : Int) by omega])
  have hqsub : q - (k : Int) = ((w - 1 : Nat) : Int) := by omega
  rw [hqsub] at hL2
  have hLHS_ne : piLP w Q (evolOp k xhat') 0 ≠ piLP w Q (evolOp k xhat) 0 := by
    unfold piLP
    rw [hL2.2 0 (by omega)]
    have harg1 : (fun j : Fin (w - 1) => evolOp k xhat (0 + 1 + (j.1 : Int))) =
        (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else evolOp k xhat ((w - 1 : Nat) : Int)) := by
      funext j
      by_cases hlt : j.1 < w - 2
      · simp only [hlt, ↓reduceDIte]
        rw [show 0 + 1 + (j.1 : Int) = ((j.1 + 1 : Nat) : Int) by omega, hxhat_a (j.1 + 1) (by omega)]
        dsimp only [a]; simp [show 0 < j.1 + 1 by omega]
      · simp only [hlt, ↓reduceDIte]; congr 1; omega
    have harg2 : (fun j : Fin (w - 1) => evolOp k xhat' (0 + 1 + (j.1 : Int))) =
        (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else !(evolOp k xhat ((w - 1 : Nat) : Int))) := by
      funext j
      by_cases hlt : j.1 < w - 2
      · simp only [hlt, ↓reduceDIte]
        rw [hL2.2 _ (by omega), show 0 + 1 + (j.1 : Int) = ((j.1 + 1 : Nat) : Int) by omega,
            hxhat_a (j.1 + 1) (by omega)]
        dsimp only [a]; simp [show 0 < j.1 + 1 by omega]
      · simp only [hlt, ↓reduceDIte]
        rw [show 0 + 1 + (j.1 : Int) = ((w - 1 : Nat) : Int) by omega, hL2.1]
    rw [harg1, harg2]
    have hneq_Q :
        Q (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else !(evolOp k xhat ((w - 1 : Nat) : Int))) ≠
        Q (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else evolOp k xhat ((w - 1 : Nat) : Int)) := by
      cases evolOp k xhat ((w - 1 : Nat) : Int)
      · exact Ne.symm hb
      · exact hb
    intro heq
    apply hneq_Q
    cases h0 : evolOp k xhat 0 <;>
    cases hq1 : Q (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else !(evolOp k xhat ((w - 1 : Nat) : Int))) <;>
    cases hq2 : Q (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else evolOp k xhat ((w - 1 : Nat) : Int)) <;>
    rw [h0, hq1, hq2] at heq <;> simp_all
  have hpi_lt_k : ∀ i : Int, i < (k : Int) → piLP w Q xhat' i = piLP w Q xhat i := by
    intro i hi
    unfold piLP
    have hltq : ∀ j : Int, j < q → xhat' j = xhat j := fun j hj => by
      dsimp only [xhat', flipSite]
      have hne : j ≠ q := by omega
      simp [hne]
    rw [hltq i (by omega)]
    have harg : (fun j : Fin (w - 1) => xhat' (i + 1 + (j.1 : Int))) =
        (fun j : Fin (w - 1) => xhat (i + 1 + (j.1 : Int))) := by
      funext j; exact hltq _ (by omega)
    rw [harg]
  rw [hLP_G xhat', hLP_G xhat, hpi_lt_k (-(k : Int)) (by omega)] at hLHS_ne
  have hGam_ne :
      Gamma0 (fun j => piLP w Q xhat' (-(k : Int) + 1 + (j.1 : Int))) ≠
      Gamma0 (fun j => piLP w Q xhat (-(k : Int) + 1 + (j.1 : Int))) := by
    intro heq; apply hLHS_ne; rw [heq]
  let ustar : Fin (2 * k - 1) → Bool := fun j => piLP w Q xhat (-(k : Int) + 1 + (j.1 : Int))
  refine ⟨ustar, ?_⟩
  have hfn : ∀ y : Int → Bool,
      (∀ i : Int, -(k : Int) + 1 ≤ i → i < (k : Int) → piLP w Q y i = piLP w Q xhat i) →
      (fun j : Fin (2 * k) => piLP w Q y (-(k : Int) + 1 + (j.1 : Int))) =
      (fun j : Fin (2 * k) => if h : j.1 < 2 * k - 1 then ustar ⟨j.1, h⟩ else piLP w Q y (k : Int)) := by
    intro y hy; funext j
    by_cases hlt : j.1 < 2 * k - 1
    · rw [dite_pos hlt]; exact hy _ (by omega) (by omega)
    · rw [dite_neg hlt]; congr 1; omega
  rw [hfn xhat' (fun i _ h2 => hpi_lt_k i h2), hfn xhat (fun _ _ _ => rfl)] at hGam_ne
  cases hc1 : piLP w Q xhat' (k : Int) <;> cases hc2 : piLP w Q xhat (k : Int) <;>
  rw [hc1, hc2] at hGam_ne
  · exact absurd rfl hGam_ne
  · exact hGam_ne
  · exact Ne.symm hGam_ne
  · exact absurd rfl hGam_ne


-- ============================================================================
-- Section 4: Headlines 3, 4, 5 — Theorem kernel-invariance (Steps A & B + Kernel Corollary)
-- ============================================================================

/-- Finite-word Rule 30 step: maps a length-`n` word (`n ≥ 2`) to a length-`(n - 2)` word. -/
def wordStep (n : Nat) (z : Fin n → Bool) : Fin (n - 2) → Bool :=
  fun j => rule (z ⟨j.1, by omega⟩) (z ⟨j.1 + 1, by omega⟩) (z ⟨j.1 + 2, by omega⟩)

/-- Helper: place a length-`w` word `z` on `[k, k + w - 1]` and `false` elsewhere. -/
private def placeWord (k w : Nat) (z : Fin w → Bool) (i : Int) : Bool :=
  if h : (k : Int) ≤ i ∧ i < (k : Int) + (w : Int) then
    z ⟨(i - (k : Int)).toNat, by omega⟩
  else false

/-- Helper: extend `placeWord k w z` leftward using `u*` on `[-k + 1, k - 1]` and `false` at `-k`. -/
private def buildConfigKer (w k : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (ustar : Fin (2 * k - 1) → Bool) (z : Fin w → Bool) : Int → Bool :=
  let uInt (i : Int) : Bool :=
    if h : -(k : Int) + 1 ≤ i ∧ i < (k : Int) then
      ustar ⟨(i - (-(k : Int) + 1)).toNat, by omega⟩
    else false
  let x := solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1)
  fun i => if i < -(k : Int) + 1 then false else x i

private theorem buildConfigKer_ge_k (w k : Nat) (hk : 1 ≤ k) (Q : (Fin (w - 1) → Bool) → Bool)
    (ustar : Fin (2 * k - 1) → Bool) (z : Fin w → Bool)
    (j : Int) (hj1 : (k : Int) ≤ j) (hj2 : j < (k : Int) + (w : Int)) :
    buildConfigKer w k Q ustar z j = z ⟨(j - (k : Int)).toNat, by omega⟩ := by
  unfold buildConfigKer
  have hnot : ¬(j < -(k : Int) + 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), solveLeft_ge _ _ _ _ _ _ _ hj1]
  unfold placeWord
  have hc : (k : Int) ≤ j ∧ j < (k : Int) + (w : Int) := ⟨hj1, hj2⟩
  rw [dite_pos hc]

private theorem buildConfigKer_conclude
    (w k : Nat) (hw : 3 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (ustar : Fin (2 * k - 1) → Bool)
    (hNF : ∀ x : Int → Bool,
      piLP w Q (evolOp k x) 0 =
        xor (piLP w Q x (-(k : Int)))
            (Gamma0 (fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int)))))
    (hustar : Gamma0 (fun j => if h : j.1 < 2 * k - 1 then ustar ⟨j.1, h⟩ else false) ≠
              Gamma0 (fun j => if h : j.1 < 2 * k - 1 then ustar ⟨j.1, h⟩ else true))
    (z1 z2 : Fin w → Bool)
    (hFk : piLP w Q (evolOp k (buildConfigKer w k Q ustar z1)) 0 =
           piLP w Q (evolOp k (buildConfigKer w k Q ustar z2)) 0)
    (hpi_negk : piLP w Q (buildConfigKer w k Q ustar z1) (-(k : Int)) =
                piLP w Q (buildConfigKer w k Q ustar z2) (-(k : Int))) :
    phiLP w Q z1 = phiLP w Q z2 := by
  let uInt (i : Int) : Bool :=
    if h : -(k : Int) + 1 ≤ i ∧ i < (k : Int) then
      ustar ⟨(i - (-(k : Int) + 1)).toNat, by omega⟩
    else false
  have hpi_mid : ∀ (z : Fin w → Bool) (i : Int), (h1 : -(k : Int) + 1 ≤ i) → (h2 : i < (k : Int)) →
      piLP w Q (buildConfigKer w k Q ustar z) i = ustar ⟨(i - (-(k : Int) + 1)).toNat, by omega⟩ := by
    intro z i h1 h2
    unfold buildConfigKer piLP; dsimp only
    have hnot : ¬(i < -(k : Int) + 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    have harg : (fun j : Fin (w - 1) =>
        if i + 1 + (j.1 : Int) < -(k : Int) + 1 then false
        else solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) (i + 1 + (j.1 : Int))) =
        (fun j : Fin (w - 1) => solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) (i + 1 + (j.1 : Int))) := by
      funext j
      have hnj : ¬(i + 1 + (j.1 : Int) < -(k : Int) + 1) := by omega
      exact ite_eq_right_iff.mpr (fun h => absurd h hnj)
    rw [harg]
    have hp := solveLeft_pi w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) i (by omega) h2
    unfold piLP at hp; rw [hp]; dsimp only [uInt]
    have hc : -(k : Int) + 1 ≤ i ∧ i < (k : Int) := ⟨h1, h2⟩
    rw [dite_pos hc]
  have hpi_k : ∀ z : Fin w → Bool, piLP w Q (buildConfigKer w k Q ustar z) (k : Int) = phiLP w Q z := by
    intro z
    unfold piLP phiLP
    have hwpos : 0 < w := by omega
    rw [dite_pos hwpos]
    rw [buildConfigKer_ge_k w k hk Q ustar z (k : Int) (by omega) (by omega)]
    have e0 : (⟨((k : Int) - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨0, hwpos⟩ := Fin.ext (by dsimp only; omega)
    rw [e0]
    have harg : (fun j : Fin (w - 1) => buildConfigKer w k Q ustar z ((k : Int) + 1 + (j.1 : Int))) =
        (fun j : Fin (w - 1) => z ⟨j.1 + 1, by omega⟩) := by
      funext j
      rw [buildConfigKer_ge_k w k hk Q ustar z _ (by omega) (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [harg]
  rw [hNF _, hNF _, hpi_negk] at hFk
  have hGam_eq :
      Gamma0 (fun j => piLP w Q (buildConfigKer w k Q ustar z1) (-(k : Int) + 1 + (j.1 : Int))) =
      Gamma0 (fun j => piLP w Q (buildConfigKer w k Q ustar z2) (-(k : Int) + 1 + (j.1 : Int))) := by
    cases ha : piLP w Q (buildConfigKer w k Q ustar z2) (-(k : Int)) <;>
    cases hb1 : Gamma0 (fun j => piLP w Q (buildConfigKer w k Q ustar z1) (-(k : Int) + 1 + (j.1 : Int))) <;>
    cases hb2 : Gamma0 (fun j => piLP w Q (buildConfigKer w k Q ustar z2) (-(k : Int) + 1 + (j.1 : Int))) <;>
    simp [ha, hb1, hb2] at hFk ⊢
  have hvec : ∀ z : Fin w → Bool,
      (fun j : Fin (2 * k) => piLP w Q (buildConfigKer w k Q ustar z) (-(k : Int) + 1 + (j.1 : Int))) =
      (fun j : Fin (2 * k) => if h : j.1 < 2 * k - 1 then ustar ⟨j.1, h⟩ else phiLP w Q z) := by
    intro z; funext j
    by_cases hlt : j.1 < 2 * k - 1
    · rw [dite_pos hlt, hpi_mid z _ (by omega) (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · rw [dite_neg hlt,
          show -(k : Int) + 1 + (j.1 : Int) = (k : Int) by omega, hpi_k z]
  rw [hvec z1, hvec z2] at hGam_eq
  cases hc1 : phiLP w Q z1 <;> cases hc2 : phiLP w Q z2
  · rfl
  · rw [hc1, hc2] at hGam_eq; exact absurd hGam_eq hustar
  · rw [hc1, hc2] at hGam_eq; exact absurd hGam_eq.symm hustar
  · rfl

private theorem lp3_stepA_rightmost_invariance
    (w k : Nat) (hw : 3 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (hLP2 : LocNormalForm_aux w k Q Gamma0)
    (z1 z2 : Fin w → Bool)
    (hstep : wordStep w z1 = wordStep w z2)
    (hag : ∀ j : Nat, (hj : j < w - 1) → z1 ⟨j, by omega⟩ = z2 ⟨j, by omega⟩)
    (hdiff : z1 ⟨w - 1, by omega⟩ ≠ z2 ⟨w - 1, by omega⟩) :
    phiLP w Q z1 = phiLP w Q z2 := by
  rcases hLP2 with ⟨hNF, ustar, hustar⟩
  have hwm2 : z1 ⟨w - 2, by omega⟩ = true := by
    have hs := congrFun hstep ⟨w - 3, by omega⟩
    unfold wordStep rule at hs
    have h1 := hag (w - 3) (by omega)
    have h2 := hag (w - 2) (by omega)
    have eq1 : (⟨w - 3 + 1, by omega⟩ : Fin w) = ⟨w - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    have eq2 : (⟨w - 3 + 2, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [eq1, eq2, h1, h2] at hs
    cases ha : z2 ⟨w - 2, by omega⟩
    · rw [ha] at hs h2
      cases hb1 : z1 ⟨w - 1, by omega⟩ <;> cases hb2 : z2 ⟨w - 1, by omega⟩ <;>
      cases hc : z2 ⟨w - 3, by omega⟩ <;> rw [hb1, hb2] at hdiff <;> rw [hb1, hb2, hc] at hs <;> simp_all
    · rw [h2, ha]
  let x1 := buildConfigKer w k Q ustar z1
  let x2 := buildConfigKer w k Q ustar z2
  have hx_ag : ∀ i : Int, i < (k : Int) + ((w - 1 : Nat) : Int) → x1 i = x2 i := by
    intro i hi
    dsimp only [x1, x2]; unfold buildConfigKer
    by_cases hlt : i < -(k : Int) + 1
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact solveLeft_agree w Q _ (k : Int) (placeWord k w z1) (placeWord k w z2) (2 * k - 1)
        (fun j hj1 hj2 => by
          unfold placeWord
          have hc : (k : Int) ≤ j ∧ j < (k : Int) + (w : Int) := by omega
          rw [dite_pos hc, dite_pos hc]
          exact hag (j - (k : Int)).toNat (by omega))
        i (by omega) (by omega)
  have hF1 : ∀ i : Int, -(k : Int) + 1 ≤ i → i ≤ (k : Int) + ((w - 2 : Nat) : Int) →
      stepCfg x1 i = stepCfg x2 i := by
    intro i hi1 hi2
    unfold stepCfg rule
    by_cases htop : i = (k : Int) + ((w - 2 : Nat) : Int)
    · subst htop
      rw [hx_ag _ (by omega), hx_ag _ (by omega)]
      have hmid : x2 ((k : Int) + ((w - 2 : Nat) : Int)) = true := by
        dsimp only [x2]
        rw [buildConfigKer_ge_k w k hk Q ustar z2 _ (by omega) (by omega)]
        have heq : (⟨((k : Int) + ((w - 2 : Nat) : Int) - (k : Int)).toNat, by omega⟩ : Fin w) =
            ⟨w - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, ← hag (w - 2) (by omega), hwm2]
      rw [hmid]; simp
    · rw [hx_ag (i - 1) (by omega), hx_ag i (by omega), hx_ag (i + 1) (by omega)]
  have hFk : piLP w Q (evolOp k x1) 0 = piLP w Q (evolOp k x2) 0 := by
    have hsplit : ∀ y : Int → Bool, evolOp k y = evolOp (k - 1) (stepCfg y) := by
      intro y
      have hadd : ∀ a b, evolOp (a + b) y = evolOp a (evolOp b y) := by
        intro a b; induction a with
        | zero => simp [evolOp]
        | succ a iha => rw [Nat.succ_add, evolOp_succ, iha, evolOp_succ]
      rw [show k = (k - 1) + 1 by omega, hadd (k - 1) 1]; rfl
    rw [hsplit x1, hsplit x2]
    exact piLP_evolOp_cone w (k - 1) Q (stepCfg x1) (stepCfg x2)
      (fun i hi1 hi2 => hF1 i (by omega) (by omega))
  have hpi_negk : piLP w Q x1 (-(k : Int)) = piLP w Q x2 (-(k : Int)) := by
    unfold piLP; rw [hx_ag _ (by omega)]
    congr 1; congr 1; funext j; exact hx_ag _ (by omega)
  exact buildConfigKer_conclude w k hw hk Q Gamma0 ustar hNF hustar z1 z2 hFk hpi_negk

private theorem lp3_stepB_downward_invariance
    (w k : Nat) (hw : 3 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (hLP2 : LocNormalForm_aux w k Q Gamma0) :
    ∀ (l : Nat), (hl : l < w) →
      (2 ≤ l ∨ (l = 1)) →
      ∀ (z1 z2 : Fin w → Bool),
        (l = 1 → z1 ⟨0, by omega⟩ = true) →
        wordStep w z1 = wordStep w z2 →
        (∀ j : Nat, (hj : j < l) → z1 ⟨j, by omega⟩ = z2 ⟨j, by omega⟩) →
        z1 ⟨l, hl⟩ ≠ z2 ⟨l, hl⟩ →
        phiLP w Q z1 = phiLP w Q z2 := by
  -- Strong downward induction on d = w - 1 - l
  suffices hdown : ∀ (d : Nat), ∀ (l : Nat), (hl : l < w) → d = w - 1 - l →
      (2 ≤ l ∨ l = 1) →
      ∀ (z1 z2 : Fin w → Bool),
        (l = 1 → z1 ⟨0, by omega⟩ = true) →
        wordStep w z1 = wordStep w z2 →
        (∀ j : Nat, (hj : j < l) → z1 ⟨j, by omega⟩ = z2 ⟨j, by omega⟩) →
        z1 ⟨l, hl⟩ ≠ z2 ⟨l, hl⟩ →
        phiLP w Q z1 = phiLP w Q z2 by
    intro l hl hlor z1 z2 hz0 hstep hag hdiff
    exact hdown (w - 1 - l) l hl rfl hlor z1 z2 hz0 hstep hag hdiff
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l hl hd hlor z1 z2 hz0 hstep hag hdiff
    by_cases htop : l = w - 1
    · subst htop
      exact lp3_stepA_rightmost_invariance w k hw hk Q Gamma0 hLP2 z1 z2 hstep hag hdiff
    · rcases hLP2 with ⟨hNF, ustar, hustar⟩
      -- Note: z1_0 = z2_0 AND (z1_0 || z1_1) = (z2_0 || z2_1)
      have hz0_eq : z1 ⟨0, by omega⟩ = z2 ⟨0, by omega⟩ := hag 0 (by omega)
      have hor01 : (z1 ⟨0, by omega⟩ || z1 ⟨1, by omega⟩) = (z2 ⟨0, by omega⟩ || z2 ⟨1, by omega⟩) := by
        rcases hlor with hge2 | rfl
        · rw [hz0_eq, hag 1 (by omega)]
        · rw [hz0 rfl, ← hz0_eq, hz0 rfl]; rfl
      -- Build x1, x2 via buildConfigKer
      let uInt (i : Int) : Bool :=
        if h : -(k : Int) + 1 ≤ i ∧ i < (k : Int) then
          ustar ⟨(i - (-(k : Int) + 1)).toNat, by omega⟩
        else false
      let s1 := solveLeft w Q uInt (k : Int) (placeWord k w z1) (2 * k - 1)
      let s2 := solveLeft w Q uInt (k : Int) (placeWord k w z2) (2 * k - 1)
      -- Key shift-window lemma: for any t ≥ 1, if s1 and s2 agree on [k - t + 1, k - 1],
      -- then Q(s1[k-t+1 .. k-t+w-1]) = Q(s2[k-t+1 .. k-t+w-1])!
      have hQ_shift : ∀ (t : Nat), 1 ≤ t →
          (∀ j : Int, (k : Int) - (t : Int) + 1 ≤ j → j < (k : Int) → s1 j = s2 j) →
          Q (fun j : Fin (w - 1) => s1 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) =
          Q (fun j : Fin (w - 1) => s2 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) := by
        intro t ht hprev
        -- Form the shifted w-words w1, w2 with leading bit false
        let w1 : Fin w → Bool := fun j =>
          if j.1 = 0 then false else s1 ((k : Int) - (t : Int) + (j.1 : Int))
        let w2 : Fin w → Bool := fun j =>
          if j.1 = 0 then false else s2 ((k : Int) - (t : Int) + (j.1 : Int))
        -- Clean evaluation of s1, s2 on [k, k + w - 1]
        have hs1_ge : ∀ m : Nat, (hm : m < w) → s1 ((k : Int) + (m : Int)) = z1 ⟨m, hm⟩ := by
          intro m hm; dsimp only [s1]
          rw [solveLeft_ge _ _ _ _ _ _ _ (by omega)]
          unfold placeWord
          have hc : (k : Int) ≤ (k : Int) + (m : Int) ∧ (k : Int) + (m : Int) < (k : Int) + (w : Int) := by omega
          rw [dite_pos hc]; congr 1; apply Fin.ext; dsimp only; omega
        have hs2_ge : ∀ m : Nat, (hm : m < w) → s2 ((k : Int) + (m : Int)) = z2 ⟨m, hm⟩ := by
          intro m hm; dsimp only [s2]
          rw [solveLeft_ge _ _ _ _ _ _ _ (by omega)]
          unfold placeWord
          have hc : (k : Int) ≤ (k : Int) + (m : Int) ∧ (k : Int) + (m : Int) < (k : Int) + (w : Int) := by omega
          rw [dite_pos hc]; congr 1; apply Fin.ext; dsimp only; omega
        have hw1_ge : ∀ m : Nat, (hm : m < w) → t ≤ m → w1 ⟨m, hm⟩ = z1 ⟨m - t, by omega⟩ := by
          intro m hm htm
          dsimp only [w1]
          simp only [show m ≠ 0 by omega, ↓reduceIte]
          rw [show (k : Int) - (t : Int) + (m : Int) = (k : Int) + ((m - t : Nat) : Int) by omega]
          exact hs1_ge (m - t) (by omega)
        have hw2_ge : ∀ m : Nat, (hm : m < w) → t ≤ m → w2 ⟨m, hm⟩ = z2 ⟨m - t, by omega⟩ := by
          intro m hm htm
          dsimp only [w2]
          simp only [show m ≠ 0 by omega, ↓reduceIte]
          rw [show (k : Int) - (t : Int) + (m : Int) = (k : Int) + ((m - t : Nat) : Int) by omega]
          exact hs2_ge (m - t) (by omega)
        have hw_ag_lt : ∀ j : Nat, (hj : j < min w (l + t)) → w1 ⟨j, by omega⟩ = w2 ⟨j, by omega⟩ := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; simp [w1, w2]
          · by_cases htj : t ≤ j
            · rw [hw1_ge j (by omega) htj, hw2_ge j (by omega) htj]
              exact hag (j - t) (by omega)
            · dsimp only [w1, w2]; simp only [hj0, ↓reduceIte]
              exact hprev _ (by omega) (by omega)
        -- Case 1: l + t ≥ w => w1 = w2 identically!
        by_cases hltw : w ≤ l + t
        · have heq : w1 = w2 := by
            funext ⟨j, hj⟩; exact hw_ag_lt j (by omega)
          have hphi : phiLP w Q w1 = phiLP w Q w2 := by rw [heq]
          unfold phiLP at hphi
          have hwpos : 0 < w := by omega
          simp only [hwpos, ↓reduceDIte] at hphi
          have h01 : w1 ⟨0, hwpos⟩ = false := by simp [w1]
          have h02 : w2 ⟨0, hwpos⟩ = false := by simp [w2]
          rw [h01, h02, Bool.false_xor, Bool.false_xor] at hphi
          have hw1a : (fun j : Fin (w - 1) => w1 ⟨j.1 + 1, by omega⟩) =
              (fun j : Fin (w - 1) => s1 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) := by
            funext j; dsimp only [w1]; simp only [show j.1 + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          have hw2a : (fun j : Fin (w - 1) => w2 ⟨j.1 + 1, by omega⟩) =
              (fun j : Fin (w - 1) => s2 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) := by
            funext j; dsimp only [w2]; simp only [show j.1 + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          rwa [hw1a, hw2a] at hphi
        · -- Case 2: l + t < w => leftmost disagreement is l_t = l + t ≥ 2, strictly > l!
          have hw_step : wordStep w w1 = wordStep w w2 := by
            funext ⟨j, hj⟩
            unfold wordStep
            by_cases h1 : j + 2 < t
            · rw [hw_ag_lt j (by omega), hw_ag_lt (j + 1) (by omega), hw_ag_lt (j + 2) (by omega)]
            · by_cases h2 : j + 2 = t
              · rw [hw_ag_lt j (by omega), hw_ag_lt (j + 1) (by omega),
                    hw1_ge (j + 2) (by omega) (by omega), hw2_ge (j + 2) (by omega) (by omega),
                    show (⟨j + 2 - t, by omega⟩ : Fin w) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega), hz0_eq]
              · by_cases h3 : j + 1 = t
                · rw [hw_ag_lt j (by omega)]
                  unfold rule
                  rw [hw1_ge (j + 1) (by omega) (by omega), hw2_ge (j + 1) (by omega) (by omega),
                      hw1_ge (j + 2) (by omega) (by omega), hw2_ge (j + 2) (by omega) (by omega),
                      show (⟨j + 1 - t, by omega⟩ : Fin w) = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega),
                      show (⟨j + 2 - t, by omega⟩ : Fin w) = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega),
                      hor01]
                · rw [hw1_ge j (by omega) (by omega), hw2_ge j (by omega) (by omega),
                      hw1_ge (j + 1) (by omega) (by omega), hw2_ge (j + 1) (by omega) (by omega),
                      hw1_ge (j + 2) (by omega) (by omega), hw2_ge (j + 2) (by omega) (by omega)]
                  have hs := congrFun hstep ⟨j - t, by omega⟩
                  unfold wordStep at hs
                  have e1 : (⟨j + 1 - t, by omega⟩ : Fin w) = ⟨j - t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  have e2 : (⟨j + 2 - t, by omega⟩ : Fin w) = ⟨j - t + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [e1, e2]; exact hs
          have hw_diff : w1 ⟨l + t, by omega⟩ ≠ w2 ⟨l + t, by omega⟩ := by
            rw [hw1_ge (l + t) (by omega) (by omega), hw2_ge (l + t) (by omega) (by omega),
                show (⟨l + t - t, by omega⟩ : Fin w) = ⟨l, hl⟩ from Fin.ext (by dsimp only; omega)]
            exact hdiff
          have hphi := ih (w - 1 - (l + t)) (by omega) (l + t) (by omega) rfl (Or.inl (by omega))
            w1 w2 (fun h => by omega) hw_step (fun j hj => hw_ag_lt j (by omega)) hw_diff
          unfold phiLP at hphi
          have hwpos : 0 < w := by omega
          simp only [hwpos, ↓reduceDIte] at hphi
          have h01 : w1 ⟨0, hwpos⟩ = false := by simp [w1]
          have h02 : w2 ⟨0, hwpos⟩ = false := by simp [w2]
          rw [h01, h02, Bool.false_xor, Bool.false_xor] at hphi
          have hw1a : (fun j : Fin (w - 1) => w1 ⟨j.1 + 1, by omega⟩) =
              (fun j : Fin (w - 1) => s1 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) := by
            funext j; dsimp only [w1]; simp only [show j.1 + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          have hw2a : (fun j : Fin (w - 1) => w2 ⟨j.1 + 1, by omega⟩) =
              (fun j : Fin (w - 1) => s2 ((k : Int) - (t : Int) + 1 + (j.1 : Int))) := by
            funext j; dsimp only [w2]; simp only [show j.1 + 1 ≠ 0 by omega, ↓reduceIte]; congr 1; omega
          rwa [hw1a, hw2a] at hphi
      -- By induction on n ≤ 2 * k - 1, s1 and s2 agree on [k - n, k - 1]!
      have hs_ag : ∀ n : Nat, n ≤ 2 * k - 1 →
          ∀ j : Int, (k : Int) - (n : Int) ≤ j → j < (k : Int) → s1 j = s2 j := by
        intro n
        induction n with
        | zero => intro _ j h1 h2; omega
        | succ n ihn =>
          intro hn j hj1 hj2
          have hprev := ihn (by omega)
          by_cases hlast : j = (k : Int) - ((n + 1 : Nat) : Int)
          · subst hlast
            -- s1 and s2 at k - (n + 1) are solved at step n of solveLeft
            have hstep_eq : ∀ (z : Fin w → Bool),
                solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) ((k : Int) - ((n + 1 : Nat) : Int)) =
                xor (uInt ((k : Int) - ((n + 1 : Nat) : Int)))
                    (Q (fun m : Fin (w - 1) =>
                      solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1)
                        ((k : Int) - ((n + 1 : Nat) : Int) + 1 + (m.1 : Int)))) := by
              intro z
              have hp := solveLeft_pi w Q uInt (k : Int) (placeWord k w z) (2 * k - 1)
                ((k : Int) - ((n + 1 : Nat) : Int)) (by omega) (by omega)
              unfold piLP at hp
              cases ha : solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) ((k : Int) - ((n + 1 : Nat) : Int)) <;>
              cases hb' : Q (fun m : Fin (w - 1) =>
                solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1)
                  ((k : Int) - ((n + 1 : Nat) : Int) + 1 + (m.1 : Int))) <;>
              cases hc : uInt ((k : Int) - ((n + 1 : Nat) : Int)) <;>
              rw [ha, hb', hc] at hp <;> simp_all
            dsimp only [s1, s2]
            rw [hstep_eq z1, hstep_eq z2]
            congr 1
            exact hQ_shift (n + 1) (by omega) (fun i hi1 hi2 => hprev i (by omega) hi2)
          · exact hprev j (by omega) hj2
      let x1 := buildConfigKer w k Q ustar z1
      let x2 := buildConfigKer w k Q ustar z2
      have hx_lt_k : ∀ i : Int, i < (k : Int) → x1 i = x2 i := by
        intro i hi
        dsimp only [x1, x2]; unfold buildConfigKer
        by_cases hlt : i < -(k : Int) + 1
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          exact hs_ag (2 * k - 1) (by omega) i (by omega) hi
      have hF1 : ∀ i : Int, -(k : Int) + 1 ≤ i → i ≤ (k : Int) + ((w - 2 : Nat) : Int) →
          stepCfg x1 i = stepCfg x2 i := by
        intro i hi1 hi2
        unfold stepCfg rule
        by_cases h1 : i + 1 < (k : Int)
        · rw [hx_lt_k (i - 1) (by omega), hx_lt_k i (by omega), hx_lt_k (i + 1) h1]
        · by_cases h2 : i + 1 = (k : Int)
          · rw [hx_lt_k (i - 1) (by omega), hx_lt_k i (by omega), h2]
            dsimp only [x1, x2]
            rw [buildConfigKer_ge_k w k hk Q ustar z1 (k : Int) (by omega) (by omega),
                buildConfigKer_ge_k w k hk Q ustar z2 (k : Int) (by omega) (by omega)]
            have e0 : (⟨((k : Int) - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [e0, hz0_eq]
          · by_cases h3 : i = (k : Int)
            · subst h3
              rw [hx_lt_k ((k : Int) - 1) (by omega)]
              dsimp only [x1, x2]
              rw [buildConfigKer_ge_k w k hk Q ustar z1 (k : Int) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z2 (k : Int) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z1 ((k : Int) + 1) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z2 ((k : Int) + 1) (by omega) (by omega)]
              have e0 : (⟨((k : Int) - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              have e1 : (⟨((k : Int) + 1 - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [e0, e1, hor01]
            · dsimp only [x1, x2]
              rw [buildConfigKer_ge_k w k hk Q ustar z1 (i - 1) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z2 (i - 1) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z1 i (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z2 i (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z1 (i + 1) (by omega) (by omega),
                  buildConfigKer_ge_k w k hk Q ustar z2 (i + 1) (by omega) (by omega)]
              have hs := congrFun hstep ⟨(i - 1 - (k : Int)).toNat, by omega⟩
              unfold wordStep rule at hs
              have e1 : (⟨(i - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨(i - 1 - (k : Int)).toNat + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have e2 : (⟨(i + 1 - (k : Int)).toNat, by omega⟩ : Fin w) = ⟨(i - 1 - (k : Int)).toNat + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [e1, e2]; exact hs
      have hFk : piLP w Q (evolOp k x1) 0 = piLP w Q (evolOp k x2) 0 := by
        have hsplit : ∀ y : Int → Bool, evolOp k y = evolOp (k - 1) (stepCfg y) := by
          intro y
          have hadd : ∀ a b, evolOp (a + b) y = evolOp a (evolOp b y) := by
            intro a b; induction a with
            | zero => simp [evolOp]
            | succ a iha => rw [Nat.succ_add, evolOp_succ, iha, evolOp_succ]
          rw [show k = (k - 1) + 1 by omega, hadd (k - 1) 1]; rfl
        rw [hsplit x1, hsplit x2]
        exact piLP_evolOp_cone w (k - 1) Q (stepCfg x1) (stepCfg x2)
          (fun i hi1 hi2 => hF1 i (by omega) (by omega))
      have hpi_negk : piLP w Q x1 (-(k : Int)) = piLP w Q x2 (-(k : Int)) := by
        dsimp only [x1, x2]; unfold piLP buildConfigKer
        have hlt : -(k : Int) < -(k : Int) + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        have harg : ∀ (z : Fin w → Bool),
            (fun j : Fin (w - 1) =>
              if -(k : Int) + 1 + (j.1 : Int) < -(k : Int) + 1 then false
              else solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) (-(k : Int) + 1 + (j.1 : Int))) =
            (fun j : Fin (w - 1) =>
              solveLeft w Q uInt (k : Int) (placeWord k w z) (2 * k - 1) ((k : Int) - ((2 * k : Nat) : Int) + 1 + (j.1 : Int))) := by
          intro z; funext j
          have hnj : ¬(-(k : Int) + 1 + (j.1 : Int) < -(k : Int) + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnj)]; congr 1; omega
        rw [harg z1, harg z2]
        congr 1
        exact hQ_shift (2 * k) (by omega) (fun i hi1 hi2 => hs_ag (2 * k - 1) (by omega) i (by omega) hi2)
      exact buildConfigKer_conclude w k hw hk Q Gamma0 ustar hNF hustar z1 z2 hFk hpi_negk

/-- Helper: find the least index where two finite words differ, if they are not equal. -/
private theorem exists_first_diff (n : Nat) (u v : Fin n → Bool) (hne : u ≠ v) :
    ∃ l : Nat, ∃ hl : l < n,
      (∀ j : Nat, (hj : j < l) → u ⟨j, by omega⟩ = v ⟨j, by omega⟩) ∧
      u ⟨l, hl⟩ ≠ v ⟨l, hl⟩ := by
  have hgo : ∀ m : Nat, (hm : m ≤ n) →
      (∃ j : Nat, ∃ hj : j < m, u ⟨j, by omega⟩ ≠ v ⟨j, by omega⟩) →
      ∃ l : Nat, ∃ hl : l < m,
        (∀ j : Nat, (hj : j < l) → u ⟨j, by omega⟩ = v ⟨j, by omega⟩) ∧
        u ⟨l, by omega⟩ ≠ v ⟨l, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _ ⟨j, hj, _⟩; omega
    | succ m ih =>
      intro hm ⟨j, hj, hne'⟩
      by_cases hex : ∃ j' : Nat, ∃ hj' : j' < m, u ⟨j', by omega⟩ ≠ v ⟨j', by omega⟩
      · obtain ⟨l, hl, hag, hd⟩ := ih (by omega) hex
        exact ⟨l, by omega, hag, hd⟩
      · refine ⟨m, by omega, ?_, ?_⟩
        · intro k hk
          cases hu : u ⟨k, by omega⟩ <;> cases hv : v ⟨k, by omega⟩
          · rfl
          · exfalso; exact hex ⟨k, hk, by rw [hu, hv]; decide⟩
          · exfalso; exact hex ⟨k, hk, by rw [hu, hv]; decide⟩
          · rfl
        · have hjm : j = m := by
            apply Classical.byContradiction; intro hne_jm; exact hex ⟨j, by omega, hne'⟩
          subst hjm; exact hne'
  have hex : ∃ j : Nat, ∃ hj : j < n, u ⟨j, hj⟩ ≠ v ⟨j, hj⟩ := by
    apply Classical.byContradiction; intro hall
    apply hne; funext ⟨j, hj⟩
    cases hu : u ⟨j, hj⟩ <;> cases hv : v ⟨j, hj⟩
    · rfl
    · exfalso; exact hall ⟨j, hj, by rw [hu, hv]; decide⟩
    · exfalso; exact hall ⟨j, hj, by rw [hu, hv]; decide⟩
    · rfl
  exact hgo n (by omega) hex

private theorem lp3_kernel_corollary
    (w k : Nat) (hw : 3 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (v1 v2 : Fin (w - 1) → Bool)
    (hstep : wordStep (w - 1) v1 = wordStep (w - 1) v2)
    (hor : (v1 ⟨0, by omega⟩ || v1 ⟨1, by omega⟩) = (v2 ⟨0, by omega⟩ || v2 ⟨1, by omega⟩)) :
    Q v1 = Q v2 := by
  by_cases heq : v1 = v2
  · rw [heq]
  · obtain ⟨Gamma0, hLP2⟩ := lp_window_localization_aux w k hk Q hMS L R G hLoc hFac
    let z1 : Fin w → Bool := fun j => if h : j.1 = 0 then true else v1 ⟨j.1 - 1, by omega⟩
    let z2 : Fin w → Bool := fun j => if h : j.1 = 0 then true else v2 ⟨j.1 - 1, by omega⟩
    have hz_step : wordStep w z1 = wordStep w z2 := by
      funext ⟨j, hj⟩
      unfold wordStep rule
      cases j with
      | zero =>
        simp only [z1, z2, ↓reduceDIte, Nat.zero_add, show (1 : Nat) ≠ 0 by omega,
          show (2 : Nat) ≠ 0 by omega, Nat.sub_self, show 2 - 1 = 1 by rfl]
        rw [hor]
      | succ j =>
        simp only [z1, z2, show j + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 0 by omega,
          show j + 1 + 2 ≠ 0 by omega, ↓reduceDIte]
        have hs := congrFun hstep ⟨j, by omega⟩
        unfold wordStep rule at hs
        have e0 : (⟨j + 1 - 1, by omega⟩ : Fin (w - 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
        have e1 : (⟨j + 1 + 1 - 1, by omega⟩ : Fin (w - 1)) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have e2 : (⟨j + 1 + 2 - 1, by omega⟩ : Fin (w - 1)) = ⟨j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [e0, e1, e2]; exact hs
    have hzne : z1 ≠ z2 := by
      intro h; apply heq; funext ⟨j, hj⟩
      have h' := congrFun h ⟨j + 1, by omega⟩
      simp only [z1, z2, show j + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel] at h'
      exact h'
    obtain ⟨l, hl, hag, hdiff⟩ := exists_first_diff w z1 z2 hzne
    have hl_ge1 : 1 ≤ l := by
      apply Classical.byContradiction; intro h0
      have hl0 : l = 0 := by omega
      subst hl0
      exact hdiff (by simp [z1, z2])
    have hlor : 2 ≤ l ∨ l = 1 := by omega
    have hphi := lp3_stepB_downward_invariance w k hw hk Q Gamma0 hLP2 l hl hlor z1 z2
      (fun _ => by simp [z1]) hz_step hag hdiff
    unfold phiLP at hphi
    have hwpos : 0 < w := by omega
    simp only [hwpos, ↓reduceDIte] at hphi
    have h01 : z1 ⟨0, hwpos⟩ = true := by simp [z1]
    have h02 : z2 ⟨0, hwpos⟩ = true := by simp [z2]
    have ha1 : (fun j : Fin (w - 1) => z1 ⟨j.1 + 1, by omega⟩) = v1 := by
      funext ⟨j, hj⟩; simp [z1]
    have ha2 : (fun j : Fin (w - 1) => z2 ⟨j.1 + 1, by omega⟩) = v2 := by
      funext ⟨j, hj⟩; simp [z2]
    rw [h01, h02, ha1, ha2] at hphi
    cases hq1 : Q v1 <;> cases hq2 : Q v2 <;> rw [hq1, hq2] at hphi <;> simp_all


/-! ### 1. Domain `I(d) = O_0(d) ∩ O_1(d)` and `DeltaZero` -/

/-- `u : Fin d -> Bool` lies in `O_0(d)`: `wordStep (d + 2) v = u` for some `v` starting with `(0, 0)`. -/
def InO0 (d : Nat) (u : Fin d → Bool) : Prop :=
  ∃ v : Fin (d + 2) → Bool,
    v ⟨0, by omega⟩ = false ∧ v ⟨1, by omega⟩ = false ∧ wordStep (d + 2) v = u

/-- `u : Fin d -> Bool` lies in `O_1(d)`: `wordStep (d + 2) v = u` for some `v` with `v_0 || v_1 = true`. -/
def InO1 (d : Nat) (u : Fin d → Bool) : Prop :=
  ∃ v : Fin (d + 2) → Bool,
    (v ⟨0, by omega⟩ || v ⟨1, by omega⟩) = true ∧ wordStep (d + 2) v = u

/-- Refined intersection domain `I(d) = O_0(d) ∩ O_1(d)`. -/
def InDomainI (d : Nat) (u : Fin d → Bool) : Prop :=
  InO0 d u ∧ InO1 d u

/-- `delta(u) = 0`: every `(0, 0)`-prefix preimage `v0` and `(v_0 || v_1 = 1)`-prefix preimage `v1`
    of `u : Fin (w - 3) -> Bool` satisfy `Q v0 ≠ Q v1`. -/
def DeltaZero (w : Nat) (hw : 4 ≤ w) (Q : (Fin (w - 1) → Bool) → Bool)
    (u : Fin (w - 3) → Bool) : Prop :=
  ∀ v0 v1 : Fin (w - 1) → Bool,
    v0 ⟨0, by omega⟩ = false →
    v0 ⟨1, by omega⟩ = false →
    (v1 ⟨0, by omega⟩ || v1 ⟨1, by omega⟩) = true →
    (∀ j : Fin (w - 3), wordStep (w - 1) v0 ⟨j.1, by omega⟩ = u j) →
    (∀ j : Fin (w - 3), wordStep (w - 1) v1 ⟨j.1, by omega⟩ = u j) →
    Q v0 ≠ Q v1

/-! ### 2. 6-State OR-Pair Automaton -/

private inductive PairState where
  | P | Q | R | sP | sQ | sR
  deriving DecidableEq

private def pairSetA : PairState → Bool × Bool → Bool
  | .P,  (a, b) => !a && !b
  | .Q,  (a, b) => !a && b
  | .R,  (a, _) => a
  | .sP, (a, b) => a || b
  | .sQ, (a, b) => a || !b
  | .sR, (a, _) => !a

private def pairSetB : PairState → Bool × Bool → Bool
  | .P,  (a, b) => a || b
  | .Q,  (a, b) => a || !b
  | .R,  (a, _) => !a
  | .sP, (a, b) => !a && !b
  | .sQ, (a, b) => !a && b
  | .sR, (a, _) => a

private def stepSet (S : Bool × Bool → Bool) (b : Bool) (p : Bool × Bool) : Bool :=
  (S (false, p.1) && (rule false p.1 p.2 == b)) ||
  (S (true,  p.1) && (rule true  p.1 p.2 == b))

private def pairStep : PairState → Bool → Option PairState
  | .P,  false => some .P
  | .P,  true  => some .Q
  | .Q,  false => none
  | .Q,  true  => some .R
  | .R,  false => some .sP
  | .R,  true  => some .P
  | .sP, false => some .sP
  | .sP, true  => some .sQ
  | .sQ, false => none
  | .sQ, true  => some .sR
  | .sR, false => some .P
  | .sR, true  => some .sP

private def runPairFin : (n : Nat) → PairState → (Fin n → Bool) → Option PairState
  | 0, st, _ => some st
  | n + 1, st, u =>
    match runPairFin n st (fun j => u ⟨j.1, by omega⟩) with
    | none => none
    | some st' => pairStep st' (u ⟨n, Nat.lt_succ_self n⟩)

private theorem leftPermutive_or_pair_automaton :
    (∀ st b st', pairStep st b = some st' →
      (∀ p, stepSet (pairSetA st) b p = pairSetA st' p) ∧
      (∀ p, stepSet (pairSetB st) b p = pairSetB st' p)) ∧
    (∀ st b, pairStep st b = none →
      (∀ p, stepSet (pairSetA st) b p = false) ∨
      (∀ p, stepSet (pairSetB st) b p = false)) ∧
    (∀ st, (st = .P ∨ st = .R ∨ st = .sP ∨ st = .sR) →
      (pairSetA st (false, false) = true ∧ pairSetB st (true, true) = true) ∨
      (pairSetA st (true, true) = true ∧ pairSetB st (false, false) = true)) ∧
    (∀ st, (st = .Q ∨ st = .sQ) →
      ∃ st', pairStep st true = some st' ∧ (st' = .R ∨ st' = .sR)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st b st' hstep
    cases st <;> cases b <;> simp only [pairStep] at hstep <;> cases hstep <;>
      constructor <;> intro ⟨p1, p2⟩ <;> cases p1 <;> cases p2 <;> rfl
  · intro st b hnone
    match st, b with
    | .Q, false => left; intro ⟨p1, p2⟩; cases p1 <;> cases p2 <;> rfl
    | .sQ, false => right; intro ⟨p1, p2⟩; cases p1 <;> cases p2 <;> rfl
    | .P, false | .P, true | .Q, true | .R, false | .R, true
    | .sP, false | .sP, true | .sQ, true | .sR, false | .sR, true =>
      simp only [pairStep] at hnone; cases hnone
  · intro st hst
    rcases hst with rfl | rfl | rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
  · intro st hst
    rcases hst with rfl | rfl
    · exact ⟨.R, rfl, Or.inl rfl⟩
    · exact ⟨.sR, rfl, Or.inr rfl⟩

/-! ### 3. Constructive Backtracking on the 6-State Automaton -/

private theorem stepSet_pred (S : Bool × Bool → Bool) (b s1 s2 : Bool)
    (h : stepSet S b (s1, s2) = true) :
    ∃ s0 : Bool, S (s0, s1) = true ∧ rule s0 s1 s2 = b := by
  unfold stepSet at h
  cases hF : S (false, s1) <;> cases hT : S (true, s1)
  · rw [hF, hT] at h; simp at h
  · rw [hF, hT] at h; simp only [Bool.false_and, Bool.false_or, Bool.true_and] at h
    exact ⟨true, hT, eq_of_beq h⟩
  · rw [hF, hT] at h; simp only [Bool.false_and, Bool.or_false, Bool.true_and] at h
    exact ⟨false, hF, eq_of_beq h⟩
  · rw [hF, hT] at h; simp only [Bool.true_and] at h
    cases h1 : (rule false s1 s2 == b)
    · rw [h1, Bool.false_or] at h; exact ⟨true, hT, eq_of_beq h⟩
    · exact ⟨false, hF, eq_of_beq h1⟩

private theorem runPairFin_of_domainI (n : Nat) (u : Fin n → Bool) (hI : InDomainI n u) :
    ∃ st : PairState, runPairFin n .P u = some st := by
  rcases hI with ⟨⟨v0, hv00, hv01, hstep0⟩, ⟨v1, hv1or, hstep1⟩⟩
  suffices h : ∀ m (_hm : m ≤ n),
      ∃ st : PairState,
        runPairFin m .P (fun j => u ⟨j.1, by omega⟩) = some st ∧
        pairSetA st (v0 ⟨m, by omega⟩, v0 ⟨m + 1, by omega⟩) = true ∧
        pairSetB st (v1 ⟨m, by omega⟩, v1 ⟨m + 1, by omega⟩) = true by
    obtain ⟨st, hrun, _, _⟩ := h n (Nat.le_refl n)
    exact ⟨st, hrun⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨.P, rfl, ?_, ?_⟩
    · simp only [pairSetA, hv00, hv01]; rfl
    · simp only [pairSetB, hv1or]
  | succ m ih =>
    intro hm
    obtain ⟨st, hrun, hA, hB⟩ := ih (by omega)
    have hb0 : rule (v0 ⟨m, by omega⟩) (v0 ⟨m + 1, by omega⟩) (v0 ⟨m + 2, by omega⟩) = u ⟨m, by omega⟩ := by
      have h := congrFun hstep0 ⟨m, by omega⟩
      simpa [wordStep] using h
    have hb1 : rule (v1 ⟨m, by omega⟩) (v1 ⟨m + 1, by omega⟩) (v1 ⟨m + 2, by omega⟩) = u ⟨m, by omega⟩ := by
      have h := congrFun hstep1 ⟨m, by omega⟩
      simpa [wordStep] using h
    have hsA : stepSet (pairSetA st) (u ⟨m, by omega⟩) (v0 ⟨m + 1, by omega⟩, v0 ⟨m + 2, by omega⟩) = true := by
      unfold stepSet
      cases hv : v0 ⟨m, by omega⟩ <;> rw [hv] at hA hb0 <;> simp [hA, hb0]
    have hsB : stepSet (pairSetB st) (u ⟨m, by omega⟩) (v1 ⟨m + 1, by omega⟩, v1 ⟨m + 2, by omega⟩) = true := by
      unfold stepSet
      cases hv : v1 ⟨m, by omega⟩ <;> rw [hv] at hB hb1 <;> simp [hB, hb1]
    cases hst' : pairStep st (u ⟨m, by omega⟩) with
    | none =>
      rcases leftPermutive_or_pair_automaton.2.1 st (u ⟨m, by omega⟩) hst' with hEA | hEB
      · rw [hEA] at hsA; exact Bool.noConfusion hsA
      · rw [hEB] at hsB; exact Bool.noConfusion hsB
    | some st' =>
      have ⟨hEqA, hEqB⟩ := leftPermutive_or_pair_automaton.1 st (u ⟨m, by omega⟩) st' hst'
      refine ⟨st', ?_, ?_, ?_⟩
      · simp only [runPairFin, hrun, hst']
      · rw [← hEqA]; exact hsA
      · rw [← hEqB]; exact hsB

private theorem backtrack_path (useA : Bool) (n : Nat) (st0 stEnd : PairState)
    (u : Fin n → Bool) (hrun : runPairFin n st0 u = some stEnd)
    (e1 e2 : Bool)
    (hend : (if useA then pairSetA stEnd (e1, e2) else pairSetB stEnd (e1, e2)) = true) :
    ∃ v : Fin (n + 2) → Bool,
      (if useA then pairSetA st0 (v ⟨0, by omega⟩, v ⟨1, by omega⟩)
       else pairSetB st0 (v ⟨0, by omega⟩, v ⟨1, by omega⟩)) = true ∧
      v ⟨n, by omega⟩ = e1 ∧ v ⟨n + 1, by omega⟩ = e2 ∧
      wordStep (n + 2) v = u := by
  induction n generalizing stEnd e1 e2 with
  | zero =>
    simp only [runPairFin] at hrun
    cases hrun
    refine ⟨fun j => if j.1 = 0 then e1 else e2, ?_, rfl, rfl, ?_⟩
    · simpa using hend
    · funext j; exact Fin.elim0 j
  | succ n ih =>
    simp only [runPairFin] at hrun
    cases hprev : runPairFin n st0 (fun j => u ⟨j.1, by omega⟩) with
    | none => rw [hprev] at hrun; cases hrun
    | some stMid =>
      rw [hprev] at hrun
      have ⟨hEqA, hEqB⟩ := leftPermutive_or_pair_automaton.1 stMid (u ⟨n, Nat.lt_succ_self n⟩) stEnd hrun
      have hstep_mem : stepSet (if useA then pairSetA stMid else pairSetB stMid)
          (u ⟨n, Nat.lt_succ_self n⟩) (e1, e2) = true := by
        cases useA
        · simp only [Bool.false_eq_true, ↓reduceIte] at hend ⊢; rw [hEqB]; exact hend
        · simp only [↓reduceIte] at hend ⊢; rw [hEqA]; exact hend
      obtain ⟨e0, he0_mem, he0_r30⟩ := stepSet_pred _ _ e1 e2 hstep_mem
      have he0_mem' : (if useA then pairSetA stMid (e0, e1) else pairSetB stMid (e0, e1)) = true := by
        cases useA <;> simpa using he0_mem
      obtain ⟨vPrev, hv0, hvn, hvn1, hvstep⟩ := ih stMid (fun j => u ⟨j.1, by omega⟩) hprev e0 e1 he0_mem'
      let v : Fin (n + 3) → Bool := fun j => if h : j.1 < n + 2 then vPrev ⟨j.1, h⟩ else e2
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · have h0 : v ⟨0, by omega⟩ = vPrev ⟨0, by omega⟩ := by simp [v]
        have h1 : v ⟨1, by omega⟩ = vPrev ⟨1, by omega⟩ := by simp [v]
        rw [h0, h1]; exact hv0
      · have h1 : v ⟨n + 1, by omega⟩ = vPrev ⟨n + 1, by omega⟩ := by simp [v]
        rw [h1, hvn1]
      · simp [v]
      · funext ⟨j, hj⟩
        unfold wordStep
        by_cases hjn : j < n
        · have hs := congrFun hvstep ⟨j, hjn⟩
          unfold wordStep at hs
          have h0 : v ⟨j, by omega⟩ = vPrev ⟨j, by omega⟩ := by simp [v, show j < n + 2 by omega]
          have h1 : v ⟨j + 1, by omega⟩ = vPrev ⟨j + 1, by omega⟩ := by simp [v, show j + 1 < n + 2 by omega]
          have h2 : v ⟨j + 2, by omega⟩ = vPrev ⟨j + 2, by omega⟩ := by simp [v, show j + 2 < n + 2 by omega]
          rw [h0, h1, h2, hs]
        · have hjeq : j = n := by omega
          subst j
          have h0 : v ⟨n, by omega⟩ = e0 := by simp [v, hvn]
          have h1 : v ⟨n + 1, by omega⟩ = e1 := by simp [v, hvn1]
          have h2 : v ⟨n + 2, by omega⟩ = e2 := by simp [v]
          rw [h0, h1, h2, he0_r30]

/-! ### 4. Core `F^1`-Collision Forcing Lemma & `evolOp` Helpers -/

private theorem evolOp_succ_right (n : Nat) (u : Int → Bool) :
    evolOp (n + 1) u = evolOp n (stepCfg u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolOp_succ, ih, evolOp_succ]

private theorem delta_zero_of_collision_window
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (x y : Int → Bool)
    (hxk : x (-(k : Int)) = false) (hyk : y (-(k : Int)) = true)
    (hx1 : x (-(k : Int) + 1) = false) (hx2 : x (-(k : Int) + 2) = false)
    (hy12 : (y (-(k : Int) + 1) || y (-(k : Int) + 2)) = true)
    (hf1 : ∀ i : Int, -(k : Int) + 1 ≤ i → stepCfg x i = stepCfg y i)
    (hwin : ∀ t : Nat, 1 ≤ t → t ≤ 2 * k →
      (x (-(k : Int) + (t : Int) + 1) || x (-(k : Int) + (t : Int) + 2)) =
      (y (-(k : Int) + (t : Int) + 1) || y (-(k : Int) + (t : Int) + 2)) ∨
      DeltaZero w hw Q (fun j => stepCfg x (-(k : Int) + (t : Int) + 2 + (j.1 : Int)))) :
    DeltaZero w hw Q (fun j => stepCfg x (-(k : Int) + 2 + (j.1 : Int))) := by
  obtain ⟨Gamma0, hLP2⟩ := lp_window_localization_aux w k hk Q hMS L R G hLoc hFac
  have hrk : piLP w Q (evolOp k x) 0 = piLP w Q (evolOp k y) 0 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hcone := evolOp_cone_agree (k - 1) (stepCfg x) (stepCfg y) 0 ((w - 1 : Nat) : Int)
      (fun i hi1 _ => hf1 i (by omega))
    rw [hk_eq, evolOp_succ_right (k - 1) x, evolOp_succ_right (k - 1) y]
    unfold piLP
    rw [hcone 0 (Int.le_refl 0) (by omega)]
    congr 1; congr 1; funext j; exact hcone _ (by omega) (by omega)
  have hpi_t : ∀ t : Nat, 1 ≤ t → t ≤ 2 * k →
      piLP w Q x (-(k : Int) + (t : Int)) = piLP w Q y (-(k : Int) + (t : Int)) := by
    intro t ht1 ht2
    let p : Int := -(k : Int) + (t : Int)
    let vx : Fin (w - 1) → Bool := fun j => x (p + 1 + (j.1 : Int))
    let vy : Fin (w - 1) → Bool := fun j => y (p + 1 + (j.1 : Int))
    have hv_step : wordStep (w - 1) vx = wordStep (w - 1) vy := by
      funext ⟨j, hj⟩
      unfold wordStep
      have h1 : stepCfg x (p + 2 + (j : Int)) = stepCfg y (p + 2 + (j : Int)) := hf1 _ (by omega)
      unfold stepCfg at h1
      have ha1 : p + 2 + (j : Int) - 1 = p + 1 + (j : Int) := by omega
      have ha2 : p + 2 + (j : Int) = p + 1 + ((j + 1 : Nat) : Int) := by omega
      have ha3 : p + 2 + (j : Int) + 1 = p + 1 + ((j + 2 : Nat) : Int) := by omega
      rw [ha3, ha1, ha2] at h1
      exact h1
    have hxp_yp : xor (x p) (x (p + 1) || x (p + 2)) = xor (y p) (y (p + 1) || y (p + 2)) := by
      have h1 := hf1 (p + 1) (by omega)
      unfold stepCfg rule at h1
      have ha : p + 1 - 1 = p := by omega
      have hb : p + 1 + 1 = p + 2 := by omega
      rw [ha, hb] at h1
      exact h1
    have hagree_of_or : (x (p + 1) || x (p + 2)) = (y (p + 1) || y (p + 2)) →
        piLP w Q x p = piLP w Q y p := by
      intro hor
      have hQ_eq : Q vx = Q vy :=
        lp3_kernel_corollary w k (by omega) hk Q hMS L R G hLoc hFac vx vy hv_step (by
          dsimp only [vx, vy]
          have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
          have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
          rw [h1, h2]
          exact hor)
      have hx_eq : x p = y p := by
        rw [hor] at hxp_yp
        cases h1 : x p <;> cases h2 : y p <;> cases h3 : (y (p + 1) || y (p + 2)) <;>
          rw [h1, h2, h3] at hxp_yp <;> simp_all
      unfold piLP
      rw [hx_eq, hQ_eq]
    rcases hwin t ht1 ht2 with hor | hdz
    · exact hagree_of_or hor
    · by_cases hor : (x (p + 1) || x (p + 2)) = (y (p + 1) || y (p + 2))
      · exact hagree_of_or hor
      · have hstep_x : ∀ j : Fin (w - 3), wordStep (w - 1) vx ⟨j.1, by omega⟩ = stepCfg x (p + 2 + (j.1 : Int)) := by
          intro ⟨j, hj⟩
          unfold wordStep stepCfg; dsimp only [vx]
          have ha1 : p + 2 + (j : Int) - 1 = p + 1 + (j : Int) := by omega
          have ha2 : p + 2 + (j : Int) = p + 1 + ((j + 1 : Nat) : Int) := by omega
          have ha3 : p + 2 + (j : Int) + 1 = p + 1 + ((j + 2 : Nat) : Int) := by omega
          rw [ha3, ha1, ha2]
        have hstep_y : ∀ j : Fin (w - 3), wordStep (w - 1) vy ⟨j.1, by omega⟩ = stepCfg x (p + 2 + (j.1 : Int)) := by
          intro j; rw [← hv_step]; exact hstep_x j
        have hQ_ne : Q vx ≠ Q vy := by
          cases hox : (x (p + 1) || x (p + 2)) <;> cases hoy : (y (p + 1) || y (p + 2))
          · exact absurd (by rw [hox, hoy]) hor
          · have hx1' : x (p + 1) = false := by cases h : x (p + 1) <;> simp_all
            have hx2' : x (p + 2) = false := by cases h : x (p + 2) <;> simp_all
            exact hdz vx vy
              (by dsimp only [vx]; have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                  rw [h1, hx1'])
              (by dsimp only [vx]; have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                  rw [h2, hx2'])
              (by dsimp only [vy]
                  have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                  have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                  rw [h1, h2, hoy])
              hstep_x hstep_y
          · have hy1' : y (p + 1) = false := by cases h : y (p + 1) <;> simp_all
            have hy2' : y (p + 2) = false := by cases h : y (p + 2) <;> simp_all
            exact Ne.symm (hdz vy vx
              (by dsimp only [vy]; have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                  rw [h1, hy1'])
              (by dsimp only [vy]; have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                  rw [h2, hy2'])
              (by dsimp only [vx]
                  have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                  have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                  rw [h1, h2, hox])
              hstep_y hstep_x)
          · exact absurd (by rw [hox, hoy]) hor
        have hx_ne : x p ≠ y p := by
          intro hxy; rw [hxy] at hxp_yp
          apply hor
          cases y p <;> cases (x (p + 1) || x (p + 2)) <;> cases (y (p + 1) || y (p + 2)) <;> simp_all
        unfold piLP
        cases h1 : x p <;> cases h2 : y p <;> cases h3 : Q vx <;> cases h4 : Q vy <;> simp_all
  have hpi_k : piLP w Q x (-(k : Int)) = piLP w Q y (-(k : Int)) := by
    have hx_lp := hLP2.1 x
    have hy_lp := hLP2.1 y
    have hgam :
        (fun j : Fin (2 * k) => piLP w Q x (-(k : Int) + 1 + (j.1 : Int))) =
        (fun j : Fin (2 * k) => piLP w Q y (-(k : Int) + 1 + (j.1 : Int))) := by
      funext ⟨j, hj⟩
      have h1 : -(k : Int) + 1 + (j : Int) = -(k : Int) + ((j + 1 : Nat) : Int) := by omega
      rw [h1]
      exact hpi_t (j + 1) (by omega) (by omega)
    rw [hrk, hy_lp, ← hgam] at hx_lp
    cases h1 : piLP w Q x (-(k : Int)) <;> cases h2 : piLP w Q y (-(k : Int)) <;>
    cases Gamma0 (fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int))) <;>
      rw [h1, h2] at hx_lp <;> simp_all
  intro v0 v1 hv00 hv01 hv1or hs0 hs1
  let vx0 : Fin (w - 1) → Bool := fun j => x (-(k : Int) + 1 + (j.1 : Int))
  let vy0 : Fin (w - 1) → Bool := fun j => y (-(k : Int) + 1 + (j.1 : Int))
  have hQ0_ne : Q vx0 ≠ Q vy0 := by
    unfold piLP at hpi_k
    rw [hxk, hyk] at hpi_k
    cases h1 : Q vx0 <;> cases h2 : Q vy0 <;> rw [h1, h2] at hpi_k <;> simp_all
  have hst_vx0 : wordStep (w - 1) v0 = wordStep (w - 1) vx0 := by
    funext ⟨j, hj⟩
    rw [hs0 ⟨j, by omega⟩]
    unfold wordStep stepCfg; dsimp only [vx0]
    have ha1 : -(k : Int) + 2 + (j : Int) - 1 = -(k : Int) + 1 + (j : Int) := by omega
    have ha2 : -(k : Int) + 2 + (j : Int) = -(k : Int) + 1 + ((j + 1 : Nat) : Int) := by omega
    have ha3 : -(k : Int) + 2 + (j : Int) + 1 = -(k : Int) + 1 + ((j + 2 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2]
  have hst_vy0 : wordStep (w - 1) v1 = wordStep (w - 1) vy0 := by
    funext ⟨j, hj⟩
    rw [hs1 ⟨j, by omega⟩]
    dsimp only
    rw [hf1 (-(k : Int) + 2 + (j : Int)) (by omega)]
    unfold wordStep stepCfg; dsimp only [vy0]
    have ha1 : -(k : Int) + 2 + (j : Int) - 1 = -(k : Int) + 1 + (j : Int) := by omega
    have ha2 : -(k : Int) + 2 + (j : Int) = -(k : Int) + 1 + ((j + 1 : Nat) : Int) := by omega
    have ha3 : -(k : Int) + 2 + (j : Int) + 1 = -(k : Int) + 1 + ((j + 2 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2]
  have hQ_v0 : Q v0 = Q vx0 :=
    lp3_kernel_corollary w k (by omega) hk Q hMS L R G hLoc hFac v0 vx0 hst_vx0 (by
      dsimp only [vx0]
      have h1 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
      have h2 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
      rw [hv00, hv01, h1, h2, hx1, hx2])
  have hQ_v1 : Q v1 = Q vy0 :=
    lp3_kernel_corollary w k (by omega) hk Q hMS L R G hLoc hFac v1 vy0 hst_vy0 (by
      dsimp only [vy0]
      have h1 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
      have h2 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
      rw [hv1or, h1, h2, hy12])
  rw [hQ_v0, hQ_v1]
  exact hQ0_ne

/-- Helper: if `x` and `y` agree under `stepCfg` on `[p + 2, p + d + 1]` and their OR-bits
    at `(p + 1, p + 2)` differ, then the length-`d` output word at `p + 2` lies in `I(d)`. -/
private theorem inDomainI_of_or_diff (d : Nat) (x y : Int → Bool) (p : Int)
    (hf1 : ∀ j : Fin d, stepCfg x (p + 2 + (j.1 : Int)) = stepCfg y (p + 2 + (j.1 : Int)))
    (hne : (x (p + 1) || x (p + 2)) ≠ (y (p + 1) || y (p + 2))) :
    InDomainI d (fun j => stepCfg x (p + 2 + (j.1 : Int))) := by
  let vx : Fin (d + 2) → Bool := fun j => x (p + 1 + (j.1 : Int))
  let vy : Fin (d + 2) → Bool := fun j => y (p + 1 + (j.1 : Int))
  have hwx : wordStep (d + 2) vx = (fun j : Fin d => stepCfg x (p + 2 + (j.1 : Int))) := by
    funext ⟨j, hj⟩; unfold wordStep stepCfg; dsimp only [vx]
    have ha1 : p + 2 + (j : Int) - 1 = p + 1 + (j : Int) := by omega
    have ha2 : p + 2 + (j : Int) = p + 1 + ((j + 1 : Nat) : Int) := by omega
    have ha3 : p + 2 + (j : Int) + 1 = p + 1 + ((j + 2 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2]
  have hwy : wordStep (d + 2) vy = (fun j : Fin d => stepCfg x (p + 2 + (j.1 : Int))) := by
    funext j; rw [hf1 j]; unfold wordStep stepCfg; dsimp only [vy]
    have ha1 : p + 2 + (j.1 : Int) - 1 = p + 1 + (j.1 : Int) := by omega
    have ha2 : p + 2 + (j.1 : Int) = p + 1 + ((j.1 + 1 : Nat) : Int) := by omega
    have ha3 : p + 2 + (j.1 : Int) + 1 = p + 1 + ((j.1 + 2 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2]
  cases hox : (x (p + 1) || x (p + 2)) <;> cases hoy : (y (p + 1) || y (p + 2))
  · exact absurd (by rw [hox, hoy]) hne
  · have hx1' : x (p + 1) = false := by cases h : x (p + 1) <;> simp_all
    have hx2' : x (p + 2) = false := by cases h : x (p + 2) <;> simp_all
    exact ⟨⟨vx,
              by dsimp only [vx]
                 have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                 rw [h1, hx1'],
              by dsimp only [vx]
                 have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                 rw [h2, hx2'],
              hwx⟩,
           ⟨vy,
              by dsimp only [vy]
                 have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                 have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                 rw [h1, h2, hoy],
              hwy⟩⟩
  · have hy1' : y (p + 1) = false := by cases h : y (p + 1) <;> simp_all
    have hy2' : y (p + 2) = false := by cases h : y (p + 2) <;> simp_all
    exact ⟨⟨vy,
              by dsimp only [vy]
                 have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                 rw [h1, hy1'],
              by dsimp only [vy]
                 have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                 rw [h2, hy2'],
              hwy⟩,
           ⟨vx,
              by dsimp only [vx]
                 have h1 : p + 1 + ((0 : Nat) : Int) = p + 1 := by omega
                 have h2 : p + 1 + ((1 : Nat) : Int) = p + 2 := by omega
                 rw [h1, h2, hox],
              hwx⟩⟩
  · exact absurd (by rw [hox, hoy]) hne

/-- Factored `mk_collision` helper: turns finite `(vA, vB)` paths ending in `{(0,0), (1,1)}`
    into an infinite `F^1`-collision and applies `delta_zero_of_collision_window`. -/
private theorem delta_zero_of_finite_pair
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (u : Fin (w - 3) → Bool) (m : Nat) (hdm : w - 3 ≤ m) (ext : Fin m → Bool)
    (hext_u : ∀ j : Fin (w - 3), ext ⟨j.1, by omega⟩ = u j)
    (vA vB : Fin (m + 2) → Bool)
    (hA0 : vA ⟨0, by omega⟩ = false) (hA1 : vA ⟨1, by omega⟩ = false)
    (hBor : (vB ⟨0, by omega⟩ || vB ⟨1, by omega⟩) = true)
    (hEnd : (vA ⟨m, by omega⟩ = false ∧ vA ⟨m + 1, by omega⟩ = false ∧
             vB ⟨m, by omega⟩ = true  ∧ vB ⟨m + 1, by omega⟩ = true) ∨
            (vA ⟨m, by omega⟩ = true  ∧ vA ⟨m + 1, by omega⟩ = true ∧
             vB ⟨m, by omega⟩ = false ∧ vB ⟨m + 1, by omega⟩ = false))
    (hstA : wordStep (m + 2) vA = ext) (hstB : wordStep (m + 2) vB = ext)
    (hwin_all : ∀ t : Nat, 1 ≤ t → t ≤ 2 * k →
      let winT : Fin (w - 3) → Bool := fun j => if h : t + j.1 < m then ext ⟨t + j.1, h⟩ else false
      DeltaZero w hw Q winT ∨ ¬ InDomainI (w - 3) winT) :
    DeltaZero w hw Q u := by
  let x : Int → Bool := fun i =>
    if i ≤ -(k : Int) then false
    else
      let idx := (i - (-(k : Int) + 1)).toNat
      if h : idx < m + 2 then vA ⟨idx, h⟩ else vA ⟨m, by omega⟩
  let y : Int → Bool := fun i =>
    if i ≤ -(k : Int) then true
    else
      let idx := (i - (-(k : Int) + 1)).toNat
      if h : idx < m + 2 then vB ⟨idx, h⟩ else vB ⟨m, by omega⟩
  have hxy_at : ∀ n : Nat,
      x (-(k : Int) + 1 + (n : Int)) = (if h : n < m + 2 then vA ⟨n, h⟩ else vA ⟨m, by omega⟩) ∧
      y (-(k : Int) + 1 + (n : Int)) = (if h : n < m + 2 then vB ⟨n, h⟩ else vB ⟨m, by omega⟩) := by
    intro n
    have hnot : ¬ (-(k : Int) + 1 + (n : Int) ≤ -(k : Int)) := by omega
    have hto : (-(k : Int) + 1 + (n : Int) - (-(k : Int) + 1)).toNat = n := by omega
    constructor
    · dsimp only [x]; simp only [hnot, ↓reduceIte, hto]
    · dsimp only [y]; simp only [hnot, ↓reduceIte, hto]
  have hconst_tail : ∀ (v : Fin (m + 2) → Bool) (c : Bool),
      v ⟨m, by omega⟩ = c → v ⟨m + 1, by omega⟩ = c →
      ∀ r : Nat, m ≤ r → (if h : r < m + 2 then v ⟨r, h⟩ else v ⟨m, by omega⟩) = c := by
    intro v c hvm hvm1 r hr
    by_cases hr2 : r < m + 2
    · simp only [hr2, dite_true]
      by_cases hrm : r = m
      · subst hrm; exact hvm
      · have hrm1 : r = m + 1 := by omega
        subst hrm1; exact hvm1
    · simp only [hr2, dite_false, hvm]
  have hr30_xy : ∀ n : Nat,
      stepCfg x (-(k : Int) + 2 + (n : Int)) = (if h : n < m then ext ⟨n, h⟩ else false) ∧
      stepCfg y (-(k : Int) + 2 + (n : Int)) = (if h : n < m then ext ⟨n, h⟩ else false) := by
    intro n
    have ha1 : -(k : Int) + 2 + (n : Int) - 1 = -(k : Int) + 1 + (n : Int) := by omega
    have ha2 : -(k : Int) + 2 + (n : Int) = -(k : Int) + 1 + ((n + 1 : Nat) : Int) := by omega
    have ha3 : -(k : Int) + 2 + (n : Int) + 1 = -(k : Int) + 1 + ((n + 2 : Nat) : Int) := by omega
    constructor <;> (unfold stepCfg; rw [ha3, ha1, ha2])
    · rw [(hxy_at n).1, (hxy_at (n + 1)).1, (hxy_at (n + 2)).1]
      by_cases hlt : n < m
      · simp only [hlt, show n < m + 2 by omega, show n + 1 < m + 2 by omega,
          show n + 2 < m + 2 by omega, dite_true]
        have hA := congrFun hstA ⟨n, hlt⟩; simpa [wordStep] using hA
      · simp only [hlt, dite_false]
        rcases hEnd with ⟨hAm, hAm1, _, _⟩ | ⟨hAm, hAm1, _, _⟩ <;>
        · rw [hconst_tail vA _ hAm hAm1 n (by omega),
              hconst_tail vA _ hAm hAm1 (n + 1) (by omega),
              hconst_tail vA _ hAm hAm1 (n + 2) (by omega)]; rfl
    · rw [(hxy_at n).2, (hxy_at (n + 1)).2, (hxy_at (n + 2)).2]
      by_cases hlt : n < m
      · simp only [hlt, show n < m + 2 by omega, show n + 1 < m + 2 by omega,
          show n + 2 < m + 2 by omega, dite_true]
        have hB := congrFun hstB ⟨n, hlt⟩; simpa [wordStep] using hB
      · simp only [hlt, dite_false]
        rcases hEnd with ⟨_, _, hBm, hBm1⟩ | ⟨_, _, hBm, hBm1⟩ <;>
        · rw [hconst_tail vB _ hBm hBm1 n (by omega),
              hconst_tail vB _ hBm hBm1 (n + 1) (by omega),
              hconst_tail vB _ hBm hBm1 (n + 2) (by omega)]; rfl
  have hf1 : ∀ i : Int, -(k : Int) + 1 ≤ i → stepCfg x i = stepCfg y i := by
    intro i hi
    by_cases hi1 : i = -(k : Int) + 1
    · subst hi1
      unfold stepCfg rule
      have hxm1 : x (-(k : Int) + 1 - 1) = false := by simp [x]
      have hym1 : y (-(k : Int) + 1 - 1) = true := by simp [y]
      have hx0 : x (-(k : Int) + 1) = false := by
        have h := (hxy_at 0).1
        have h0 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
        rw [h0] at h
        simp only [show 0 < m + 2 by omega, dite_true] at h
        rw [h]; exact hA0
      have hx1 : x (-(k : Int) + 1 + 1) = false := by
        have h := (hxy_at 1).1
        have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 1 + 1 := by omega
        rw [h1] at h
        simp only [show 1 < m + 2 by omega, dite_true] at h
        rw [h]; exact hA1
      have hy01 : (y (-(k : Int) + 1) || y (-(k : Int) + 1 + 1)) = true := by
        have hy0 : y (-(k : Int) + 1) = vB ⟨0, by omega⟩ := by
          have h := (hxy_at 0).2
          have h0 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
          rw [h0] at h
          simp only [show 0 < m + 2 by omega, dite_true] at h
          exact h
        have hy1 : y (-(k : Int) + 1 + 1) = vB ⟨1, by omega⟩ := by
          have h := (hxy_at 1).2
          have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 1 + 1 := by omega
          rw [h1] at h
          simp only [show 1 < m + 2 by omega, dite_true] at h
          exact h
        rw [hy0, hy1, hBor]
      rw [hxm1, hym1, hx0, hx1, hy01]; rfl
    · have hi_eq : i = -(k : Int) + 2 + (((i - (-(k : Int) + 2)).toNat : Nat) : Int) := by omega
      rw [hi_eq, (hr30_xy _).1, (hr30_xy _).2]
  have hdz_x := delta_zero_of_collision_window w k hw hk Q hMS L R G hLoc hFac x y
    (by simp [x]) (by simp [y])
    (by have h := (hxy_at 0).1
        have h0 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
        rw [h0] at h; simp only [show 0 < m + 2 by omega, dite_true] at h
        rw [h]; exact hA0)
    (by have h := (hxy_at 1).1
        have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
        rw [h1] at h; simp only [show 1 < m + 2 by omega, dite_true] at h
        rw [h]; exact hA1)
    (by have hy0 : y (-(k : Int) + 1) = vB ⟨0, by omega⟩ := by
          have h := (hxy_at 0).2
          have h0 : -(k : Int) + 1 + ((0 : Nat) : Int) = -(k : Int) + 1 := by omega
          rw [h0] at h; simp only [show 0 < m + 2 by omega, dite_true] at h; exact h
        have hy1 : y (-(k : Int) + 2) = vB ⟨1, by omega⟩ := by
          have h := (hxy_at 1).2
          have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
          rw [h1] at h; simp only [show 1 < m + 2 by omega, dite_true] at h; exact h
        rw [hy0, hy1, hBor])
    hf1
    (fun t ht1 ht2 => by
      have hwin_eq : (fun j : Fin (w - 3) => stepCfg x (-(k : Int) + (t : Int) + 2 + (j.1 : Int))) =
          (fun j : Fin (w - 3) => if h : t + j.1 < m then ext ⟨t + j.1, h⟩ else false) := by
        funext j
        have ha : -(k : Int) + (t : Int) + 2 + (j.1 : Int) = -(k : Int) + 2 + ((t + j.1 : Nat) : Int) := by omega
        rw [ha, (hr30_xy _).1]
      rcases hwin_all t ht1 ht2 with hdz | hnotI
      · right; rw [hwin_eq]; exact hdz
      · left; apply Classical.byContradiction; intro hne
        have hI := inDomainI_of_or_diff (w - 3) x y (-(k : Int) + (t : Int))
          (fun j => hf1 _ (by omega)) hne
        rw [hwin_eq] at hI
        exact hnotI hI)
  have hu_eq : (fun j : Fin (w - 3) => stepCfg x (-(k : Int) + 2 + (j.1 : Int))) = u := by
    funext j
    rw [(hr30_xy j.1).1]
    have hjlt : j.1 < m := by omega
    simp only [hjlt, dite_true]
    exact hext_u j
  rwa [hu_eq] at hdz_x

/-! ### 5. Well-Founded Measure for Theorem 1 -/

private def tzAux (d : Nat) (u : Fin d → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : n < d then
      if u ⟨n, h⟩ then 0 else 1 + tzAux d u n
    else 0

private def tz (d : Nat) (u : Fin d → Bool) : Nat := tzAux d u d

private theorem tzAux_le (d : Nat) (u : Fin d → Bool) (n : Nat) : tzAux d u n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [tzAux]; split
    · split <;> omega
    · omega

private theorem tz_le (d : Nat) (u : Fin d → Bool) : tz d u ≤ d := tzAux_le d u d

private theorem tz_zero_of_last_true {d : Nat} (hd : 1 ≤ d) (u : Fin d → Bool)
    (h : u ⟨d - 1, by omega⟩ = true) : tz d u = 0 := by
  unfold tz
  have hdeq : d = (d - 1) + 1 := by omega
  conv => lhs; arg 3; rw [hdeq]
  simp only [tzAux, show d - 1 < d by omega, dite_true, h, ↓reduceIte]

private theorem tz_eq_d_iff_all_false (d : Nat) (u : Fin d → Bool) :
    tz d u = d ↔ u = (fun _ => false) := by
  suffices h : ∀ n, n ≤ d → (tzAux d u n = n ↔ ∀ j : Fin d, j.1 < n → u j = false) by
    have h0 := h d (Nat.le_refl d)
    constructor
    · intro htz; funext j; exact h0.mp htz j j.2
    · intro hu; exact h0.mpr (fun j _ => by rw [hu])
  intro n
  induction n with
  | zero =>
    intro _; constructor
    · intro _ j hj; omega
    · intro _; rfl
  | succ n ih =>
    intro hn
    have hlt : n < d := by omega
    unfold tzAux
    simp only [hlt, dite_true]
    cases hu : u ⟨n, hlt⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih (by omega)
      constructor
      · intro heq j hj
        by_cases hjn : j.1 < n
        · exact hih.mp (by omega) j hjn
        · have hjeq : j = ⟨n, hlt⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq, hu]
      · intro hall
        have h1 : tzAux d u n = n := hih.mpr (fun j hj => hall j (by omega))
        omega
    · simp only [↓reduceIte]
      constructor
      · intro h0; omega
      · intro hall; have h := hall ⟨n, hlt⟩ (Nat.lt_succ_self n); rw [hu] at h; exact Bool.noConfusion h

private theorem tz_shift_zero {d : Nat} (hd : 1 ≤ d) (u : Fin d → Bool)
    (hnot0 : ∃ j, u j = true) :
    let u' : Fin d → Bool := fun j => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else false
    tz d u < tz d u' ∨ u' = (fun _ => false) := by
  intro u'
  by_cases hu'0 : u' = (fun _ => false)
  · exact Or.inr hu'0
  · left
    have haux : ∀ m, m < d →
        (∃ j : Fin d, j.1 ≤ m ∧ u j = true) →
        tzAux d u' m = tzAux d u (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro hm ⟨⟨j, hj⟩, hj0, hju⟩
        dsimp only at hj0
        have hj0' : j = 0 := by omega
        subst hj0'
        simp only [tzAux, show 0 < d by omega, dite_true, hju, ↓reduceIte]
      | succ m ih =>
        intro hm ⟨⟨j, hj⟩, hjm, hju⟩
        dsimp only at hjm
        conv => lhs; unfold tzAux
        conv => rhs; unfold tzAux
        have hlt1 : m < d := by omega
        have hlt2 : m + 1 < d := hm
        simp only [hlt1, hlt2, dite_true]
        have hu'm : u' ⟨m, hlt1⟩ = u ⟨m + 1, hlt2⟩ := by simp [u', hlt2]
        rw [hu'm]
        cases hval : u ⟨m + 1, hlt2⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : j ≠ m + 1 := by intro heq; subst heq; rw [hval] at hju; exact Bool.noConfusion hju
          rw [ih (by omega) ⟨⟨j, hj⟩, by dsimp only; omega, hju⟩]
        · simp only [↓reduceIte]
    have htr : ∃ j : Fin d, j.1 ≤ d - 1 ∧ u j = true := by
      rcases hnot0 with ⟨j, hj⟩; exact ⟨j, by omega, hj⟩
    unfold tz
    have hdeq : d = (d - 1) + 1 := by omega
    conv => rhs; arg 3; rw [hdeq]
    simp only [tzAux, show d - 1 < d by omega, dite_true]
    have hu'last : u' ⟨d - 1, by omega⟩ = false := by
      simp only [u', show ¬ (d - 1 + 1 < d) by omega, dite_false]
    simp only [hu'last, Bool.false_eq_true, ↓reduceIte]
    have h1 := haux (d - 1) (by omega) htr
    have h2 : d - 1 + 1 = d := by omega
    rw [h2] at h1
    omega

private def leadRun (d : Nat) (u : Fin d → Bool) (target : Bool) (idx : Nat) : Nat :=
  if h : idx < d then
    have : d - (idx + 1) < d - idx := by omega
    if u ⟨idx, h⟩ == target then 1 + leadRun d u target (idx + 1) else 0
  else 0
termination_by d - idx

private theorem leadRun_le (d : Nat) (u : Fin d → Bool) (target : Bool) (idx : Nat) :
    leadRun d u target idx ≤ d - idx := by
  unfold leadRun
  split
  · rename_i h
    dsimp only
    split
    · have ih := leadRun_le d u target (idx + 1); omega
    · omega
  · omega
termination_by d - idx

private theorem leadRun_shift_eq (d : Nat) (u : Fin d → Bool) (target b_end : Bool)
    (idx : Nat) (hidx : idx < d) (hex : ∃ j : Fin d, idx + 1 ≤ j.1 ∧ u j ≠ target) :
    leadRun d (fun j => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else b_end) target idx =
    leadRun d u target (idx + 1) := by
  rcases hex with ⟨j, hj1, hju⟩
  have hnext : idx + 1 < d := by omega
  unfold leadRun
  simp only [hidx, hnext, dite_true]
  cases hval : (u ⟨idx + 1, hnext⟩ == target)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    have hne : j.1 ≠ idx + 1 := by
      intro heq; have hjeq : j = ⟨idx + 1, hnext⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq] at hju; exact hju (eq_of_beq hval)
    have : d - (idx + 1) < d - idx := by omega
    rw [leadRun_shift_eq d u target b_end (idx + 1) hnext ⟨j, by omega, hju⟩]
termination_by d - idx

private theorem leadRun_shift_dec {d : Nat} (hd : 1 ≤ d) (u : Fin d → Bool) (target b_end : Bool)
    (h0 : u ⟨0, by omega⟩ = target) (hdiff : ∃ j : Fin d, u j ≠ target) :
    leadRun d (fun j => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else b_end) target 0 <
    leadRun d u target 0 := by
  have hstep0 : leadRun d u target 0 = 1 + leadRun d u target 1 := by
    conv => lhs; unfold leadRun
    simp only [show 0 < d by omega, dite_true, h0, beq_self_eq_true, ↓reduceIte]
  rcases hdiff with ⟨j, hj⟩
  have hj_pos : 1 ≤ j.1 := by
    apply Classical.byContradiction; intro h0j
    have hjeq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hjeq, h0] at hj; exact hj rfl
  rw [leadRun_shift_eq d u target b_end 0 (by omega) ⟨j, hj_pos, hj⟩, hstep0]
  simp only [Nat.zero_add]
  omega

private def wordRank (d : Nat) (u : Fin d → Bool) : Nat :=
  if tz d u = d then 0
  else (((d - tz d u) * (d + 1) + leadRun d u false 0) * (d + 1) + leadRun d u true 0) + 1

private theorem wordRank_lt_of_tz_lt {d : Nat} (u v : Fin d → Bool)
    (hu : tz d u < d) (hlt : tz d u < tz d v) :
    wordRank d v < wordRank d u := by
  unfold wordRank
  by_cases hvd : tz d v = d
  · simp only [hvd, ↓reduceIte, show tz d u ≠ d by omega]; omega
  · simp only [hvd, show tz d u ≠ d by omega, ↓reduceIte]
    have hle1 : leadRun d v false 0 ≤ d := by have := leadRun_le d v false 0; omega
    have hle2 : leadRun d v true 0 ≤ d := by have := leadRun_le d v true 0; omega
    have hsub : d - tz d v + 1 ≤ d - tz d u := by omega
    have hB : (d - tz d v) * (d + 1) + leadRun d v false 0 < (d - tz d u) * (d + 1) := by
      have hmul := Nat.mul_le_mul_right (d + 1) hsub
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hC : ((d - tz d v) * (d + 1) + leadRun d v false 0) * (d + 1) + leadRun d v true 0 <
        ((d - tz d u) * (d + 1) + leadRun d u false 0) * (d + 1) + leadRun d u true 0 := by
      have hmul := Nat.mul_le_mul_right (d + 1) (by omega :
        (d - tz d v) * (d + 1) + leadRun d v false 0 + 1 ≤ (d - tz d u) * (d + 1) + leadRun d u false 0)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    omega

/-- Factored Subcase (D) of Theorem 1: `u = 1^d` with `d % 3 = 1`. -/
private theorem delta_zero_all_ones_subcaseD
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (hd_mod3 : (w - 3) % 3 = 1)
    (h_ih : ∀ v : Fin (w - 3) → Bool, 1 ≤ tz (w - 3) v → InDomainI (w - 3) v → DeltaZero w hw Q v) :
    DeltaZero w hw Q (fun _ => true) := by
  let d := w - 3
  have hd_mod3' : d % 3 = 1 := hd_mod3
  let x : Int → Bool := fun i =>
    if i ≤ -(k : Int) then false
    else
      let idx := (i - (-(k : Int) + 1)).toNat
      if idx < d + 2 then (idx % 3 == 2) else true
  let y : Int → Bool := fun i =>
    if i ≤ -(k : Int) then true
    else
      let idx := (i - (-(k : Int) + 1)).toNat
      if idx < d + 2 then (idx % 3 == 1) else false
  have hxy_at : ∀ n : Nat,
      x (-(k : Int) + 1 + (n : Int)) = (if n < d + 2 then (n % 3 == 2) else true) ∧
      y (-(k : Int) + 1 + (n : Int)) = (if n < d + 2 then (n % 3 == 1) else false) := by
    intro n
    have hnot : ¬ (-(k : Int) + 1 + (n : Int) ≤ -(k : Int)) := by omega
    have hto : (-(k : Int) + 1 + (n : Int) - (-(k : Int) + 1)).toNat = n := by omega
    constructor
    · dsimp only [x]; simp only [hnot, ↓reduceIte, hto]
    · dsimp only [y]; simp only [hnot, ↓reduceIte, hto]
  have hr30_xy : ∀ n : Nat,
      stepCfg x (-(k : Int) + 2 + (n : Int)) = (if n ≤ d then true else false) ∧
      stepCfg y (-(k : Int) + 2 + (n : Int)) = (if n ≤ d then true else false) := by
    intro n
    have ha1 : -(k : Int) + 2 + (n : Int) - 1 = -(k : Int) + 1 + (n : Int) := by omega
    have ha2 : -(k : Int) + 2 + (n : Int) = -(k : Int) + 1 + ((n + 1 : Nat) : Int) := by omega
    have ha3 : -(k : Int) + 2 + (n : Int) + 1 = -(k : Int) + 1 + ((n + 2 : Nat) : Int) := by omega
    constructor <;> (unfold stepCfg rule; rw [ha3, ha1, ha2])
    · rw [(hxy_at n).1, (hxy_at (n + 1)).1, (hxy_at (n + 2)).1]
      by_cases hlt : n < d
      · simp only [show n ≤ d by omega, show n < d + 2 by omega,
          show n + 1 < d + 2 by omega, show n + 2 < d + 2 by omega, ↓reduceIte]
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hm with h0 | h1 | h2
        · simp [h0, show (n + 1) % 3 = 1 by omega, show (n + 2) % 3 = 2 by omega]
        · simp [h1, show (n + 1) % 3 = 2 by omega, show (n + 2) % 3 = 0 by omega]
        · simp [h2, show (n + 1) % 3 = 0 by omega, show (n + 2) % 3 = 1 by omega]
      · by_cases heq : n = d
        · subst heq
          simp only [Nat.le_refl, show d < d + 2 by omega, show d + 1 < d + 2 by omega,
            show ¬ (d + 2 < d + 2) by omega, ↓reduceIte, hd_mod3',
            show (d + 1) % 3 = 2 by omega]; rfl
        · by_cases heq1 : n = d + 1
          · subst heq1
            simp only [show ¬ (d + 1 ≤ d) by omega, show d + 1 < d + 2 by omega,
              show ¬ (d + 1 + 1 < d + 2) by omega, show ¬ (d + 1 + 2 < d + 2) by omega,
              ↓reduceIte, show (d + 1) % 3 = 2 by omega]; rfl
          · simp only [show ¬ (n ≤ d) by omega, show ¬ (n < d + 2) by omega,
              show ¬ (n + 1 < d + 2) by omega, show ¬ (n + 2 < d + 2) by omega, ↓reduceIte]; rfl
    · rw [(hxy_at n).2, (hxy_at (n + 1)).2, (hxy_at (n + 2)).2]
      by_cases hlt : n < d
      · simp only [show n ≤ d by omega, show n < d + 2 by omega,
          show n + 1 < d + 2 by omega, show n + 2 < d + 2 by omega, ↓reduceIte]
        have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hm with h0 | h1 | h2
        · simp [h0, show (n + 1) % 3 = 1 by omega, show (n + 2) % 3 = 2 by omega]
        · simp [h1, show (n + 1) % 3 = 2 by omega, show (n + 2) % 3 = 0 by omega]
        · simp [h2, show (n + 1) % 3 = 0 by omega, show (n + 2) % 3 = 1 by omega]
      · by_cases heq : n = d
        · subst heq
          simp only [Nat.le_refl, show d < d + 2 by omega, show d + 1 < d + 2 by omega,
            show ¬ (d + 2 < d + 2) by omega, ↓reduceIte, hd_mod3',
            show (d + 1) % 3 = 2 by omega]; rfl
        · by_cases heq1 : n = d + 1
          · subst heq1
            simp only [show ¬ (d + 1 ≤ d) by omega, show d + 1 < d + 2 by omega,
              show ¬ (d + 1 + 1 < d + 2) by omega, show ¬ (d + 1 + 2 < d + 2) by omega,
              ↓reduceIte, show (d + 1) % 3 = 2 by omega]; rfl
          · simp only [show ¬ (n ≤ d) by omega, show ¬ (n < d + 2) by omega,
              show ¬ (n + 1 < d + 2) by omega, show ¬ (n + 2 < d + 2) by omega, ↓reduceIte]; rfl
  have hf1 : ∀ i : Int, -(k : Int) + 1 ≤ i → stepCfg x i = stepCfg y i := by
    intro i hi
    by_cases hi1 : i = -(k : Int) + 1
    · subst hi1
      unfold stepCfg rule
      have hxm1 : x (-(k : Int) + 1 - 1) = false := by simp [x]
      have hym1 : y (-(k : Int) + 1 - 1) = true := by simp [y]
      have hx0 : x (-(k : Int) + 1) = false := by have h := (hxy_at 0).1; simpa using h
      have hx1 : x (-(k : Int) + 1 + 1) = false := by
        have h := (hxy_at 1).1; have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 1 + 1 := by omega
        rw [h1] at h; simpa [show 1 < d + 2 by omega] using h
      have hy0 : y (-(k : Int) + 1) = false := by have h := (hxy_at 0).2; simpa using h
      have hy1 : y (-(k : Int) + 1 + 1) = true := by
        have h := (hxy_at 1).2; have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 1 + 1 := by omega
        rw [h1] at h; simpa [show 1 < d + 2 by omega] using h
      rw [hxm1, hym1, hx0, hx1, hy0, hy1]; rfl
    · have hi_eq : i = -(k : Int) + 2 + (((i - (-(k : Int) + 2)).toNat : Nat) : Int) := by omega
      rw [hi_eq, (hr30_xy _).1, (hr30_xy _).2]
  have hdz_x := delta_zero_of_collision_window w k hw hk Q hMS L R G hLoc hFac x y
    (by simp [x]) (by simp [y])
    (by have h := (hxy_at 0).1; simpa using h)
    (by have h := (hxy_at 1).1; have ha : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
        rw [ha] at h; simpa [show 1 < d + 2 by omega] using h)
    (by have hy1 := (hxy_at 1).2; have ha : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
        rw [ha] at hy1; rw [hy1]; simp [show 1 < d + 2 by omega])
    hf1
    (fun t ht1 _ => by
      by_cases ht_eq1 : t = 1
      · subst ht_eq1; left
        have ha1 : -(k : Int) + ((1 : Nat) : Int) + 1 = -(k : Int) + 1 + ((1 : Nat) : Int) := by omega
        have ha2 : -(k : Int) + ((1 : Nat) : Int) + 2 = -(k : Int) + 1 + ((2 : Nat) : Int) := by omega
        rw [ha1, ha2, (hxy_at 1).1, (hxy_at 2).1, (hxy_at 1).2, (hxy_at 2).2]
        simp [show 1 < d + 2 by omega, show 2 < d + 2 by omega]
      · let winT : Fin d → Bool := fun j => stepCfg x (-(k : Int) + (t : Int) + 2 + (j.1 : Int))
        by_cases hI_t : InDomainI d winT
        · right
          have hlast_F : winT ⟨d - 1, by omega⟩ = false := by
            dsimp only [winT]
            have ha : -(k : Int) + (t : Int) + 2 + ((d - 1 : Nat) : Int) = -(k : Int) + 2 + ((t + (d - 1) : Nat) : Int) := by omega
            rw [ha, (hr30_xy _).1]; simp [show ¬ (t + (d - 1) ≤ d) by omega]
          have htz_pos : 1 ≤ tz d winT := by
            unfold tz
            have hdeq : d = (d - 1) + 1 := by omega
            conv => rhs; arg 3; rw [hdeq]
            simp only [tzAux, show d - 1 < d by omega, dite_true, hlast_F, Bool.false_eq_true, ↓reduceIte]
            omega
          exact h_ih winT htz_pos hI_t
        · left; apply Classical.byContradiction; intro hne
          exact hI_t (inDomainI_of_or_diff d x y (-(k : Int) + (t : Int)) (fun j => hf1 _ (by omega)) hne))
  have hu_eq : (fun j : Fin d => stepCfg x (-(k : Int) + 2 + (j.1 : Int))) = (fun _ => true) := by
    funext j; rw [(hr30_xy j.1).1]; simp [show j.1 ≤ d by omega]
  rwa [hu_eq] at hdz_x

private theorem leftPermutive_delta_zero_forces_factor_aux
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (hd0 : DeltaZero w hw Q (fun _ => false)) :
    (∀ u : Fin (w - 3) → Bool, InDomainI (w - 3) u → DeltaZero w hw Q u) ∧
    (∀ x y : Int → Bool, stepCfg x = stepCfg y → piLP w Q x = piLP w Q y) := by
  let d := w - 3
  have hd1 : 1 ≤ d := by omega
  have hall : ∀ r : Nat, ∀ u : Fin d → Bool, wordRank d u = r → InDomainI d u → DeltaZero w hw Q u := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro u hr hI
      by_cases hu0 : u = (fun _ => false)
      · subst hu0; exact hd0
      · have hnot_all0 : ∃ j, u j = true := by
          apply Classical.byContradiction; intro hallF
          apply hu0
          funext j
          cases h : u j
          · rfl
          · exact absurd ⟨j, h⟩ hallF
        have htz_lt : tz d u < d := by
          have hle := tz_le d u
          have hne : tz d u ≠ d := fun h => hu0 ((tz_eq_d_iff_all_false d u).mp h)
          omega
        obtain ⟨st, hrun⟩ := runPairFin_of_domainI d u hI
        by_cases hPR : st = .P ∨ st = .R ∨ st = .sP ∨ st = .sR
        · -- Case 1: suffix = [], every t >= 1 increases tz (or hits 0^d)!
          have hpaths : ∃ vA vB : Fin (d + 2) → Bool,
              vA ⟨0, by omega⟩ = false ∧ vA ⟨1, by omega⟩ = false ∧
              (vB ⟨0, by omega⟩ || vB ⟨1, by omega⟩) = true ∧
              ((vA ⟨d, by omega⟩ = false ∧ vA ⟨d + 1, by omega⟩ = false ∧
                vB ⟨d, by omega⟩ = true  ∧ vB ⟨d + 1, by omega⟩ = true) ∨
               (vA ⟨d, by omega⟩ = true  ∧ vA ⟨d + 1, by omega⟩ = true ∧
                vB ⟨d, by omega⟩ = false ∧ vB ⟨d + 1, by omega⟩ = false)) ∧
              wordStep (d + 2) vA = u ∧ wordStep (d + 2) vB = u := by
            rcases leftPermutive_or_pair_automaton.2.2.1 st hPR with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · obtain ⟨vA, hA01, hAd, hAd1, hstA⟩ := backtrack_path true d .P st u hrun false false (by simpa using hA)
              obtain ⟨vB, hB01, hBd, hBd1, hstB⟩ := backtrack_path false d .P st u hrun true true (by simpa using hB)
              simp only [pairSetA, pairSetB, ↓reduceIte, Bool.false_eq_true] at hA01 hB01
              have hA0 : vA ⟨0, by omega⟩ = false := by cases h : vA ⟨0, by omega⟩ <;> simp_all
              have hA1 : vA ⟨1, by omega⟩ = false := by cases h : vA ⟨1, by omega⟩ <;> simp_all
              exact ⟨vA, vB, hA0, hA1, hB01, Or.inl ⟨hAd, hAd1, hBd, hBd1⟩, hstA, hstB⟩
            · obtain ⟨vA, hA01, hAd, hAd1, hstA⟩ := backtrack_path true d .P st u hrun true true (by simpa using hA)
              obtain ⟨vB, hB01, hBd, hBd1, hstB⟩ := backtrack_path false d .P st u hrun false false (by simpa using hB)
              simp only [pairSetA, pairSetB, ↓reduceIte, Bool.false_eq_true] at hA01 hB01
              have hA0 : vA ⟨0, by omega⟩ = false := by cases h : vA ⟨0, by omega⟩ <;> simp_all
              have hA1 : vA ⟨1, by omega⟩ = false := by cases h : vA ⟨1, by omega⟩ <;> simp_all
              exact ⟨vA, vB, hA0, hA1, hB01, Or.inr ⟨hAd, hAd1, hBd, hBd1⟩, hstA, hstB⟩
          obtain ⟨vA, vB, hA0, hA1, hBor, hEnd, hstA, hstB⟩ := hpaths
          apply delta_zero_of_finite_pair w k hw hk Q hMS L R G hLoc hFac u d (Nat.le_refl d) u
            (fun _ => rfl) vA vB hA0 hA1 hBor hEnd hstA hstB
          intro t ht1 _
          let winT : Fin d → Bool := fun j => if h : t + j.1 < d then u ⟨t + j.1, h⟩ else false
          by_cases hI_t : InDomainI d winT
          · left
            have htz_inc : ∀ n (v : Fin d → Bool), 1 ≤ n →
                let v' : Fin d → Bool := fun j => if h : n + j.1 < d then v ⟨n + j.1, h⟩ else false
                v' = (fun _ => false) ∨ tz d v < tz d v' := by
              intro n; induction n with
              | zero => intro _ h; omega
              | succ n ihn =>
                intro v _
                cases n with
                | zero =>
                  by_cases hv0 : v = (fun _ => false)
                  · left; funext j; simp [hv0]
                  · have htr : ∃ j, v j = true := by
                      apply Classical.byContradiction; intro hF
                      apply hv0
                      funext j
                      cases h : v j
                      · rfl
                      · exact absurd ⟨j, h⟩ hF
                    rcases tz_shift_zero hd1 v htr with hlt | hz
                    · right
                      have heq : (fun j : Fin d => if h : 1 + j.1 < d then v ⟨1 + j.1, h⟩ else false) =
                          (fun j : Fin d => if h : j.1 + 1 < d then v ⟨j.1 + 1, h⟩ else false) := by
                        funext j; by_cases h : j.1 + 1 < d
                        · have h' : 1 + j.1 < d := by omega
                          simp only [h', h, dite_true]; congr 1; apply Fin.ext; dsimp only; omega
                        · have h' : ¬ (1 + j.1 < d) := by omega
                          simp only [h', h, dite_false]
                      rwa [heq]
                    · left; funext j; have h := congrFun hz j
                      by_cases hc : j.1 + 1 < d
                      · have h' : 0 + 1 + j.1 < d := by omega
                        simp only [h', hc, dite_true] at h ⊢
                        have hidx : (⟨0 + 1 + j.1, h'⟩ : Fin d) = ⟨j.1 + 1, hc⟩ := by apply Fin.ext; dsimp only; omega
                        rw [hidx]; exact h
                      · have h' : ¬ (0 + 1 + j.1 < d) := by omega
                        simp only [h', dite_false]
                | succ n' =>
                  let v1 : Fin d → Bool := fun j => if h : (n' + 1) + j.1 < d then v ⟨(n' + 1) + j.1, h⟩ else false
                  have hshift : (fun j : Fin d => if h : (n' + 2) + j.1 < d then v ⟨(n' + 2) + j.1, h⟩ else false) =
                      (fun j : Fin d => if h : j.1 + 1 < d then v1 ⟨j.1 + 1, h⟩ else false) := by
                    funext j
                    by_cases h1 : (n' + 2) + j.1 < d
                    · have h2 : j.1 + 1 < d := by omega
                      have h3 : (n' + 1) + (j.1 + 1) < d := by omega
                      simp only [h1, h2, dite_true, v1, h3]; congr 1; apply Fin.ext; dsimp only; omega
                    · by_cases h2 : j.1 + 1 < d
                      · simp only [h1, h2, dite_false, dite_true, v1, show ¬ ((n' + 1) + (j.1 + 1) < d) by omega]
                      · simp only [h1, h2, dite_false]
                  rcases ihn v (by omega) with hv1_0 | htz1
                  · left; rw [hshift]; funext j
                    simp only [v1] at hv1_0 ⊢
                    by_cases h2 : j.1 + 1 < d
                    · simp only [h2, dite_true]
                      exact congrFun hv1_0 ⟨j.1 + 1, h2⟩
                    · simp only [h2, dite_false]
                  · rw [hshift]
                    by_cases hv1_0 : v1 = (fun _ => false)
                    · left; funext j
                      by_cases h2 : j.1 + 1 < d
                      · simp only [h2, dite_true, hv1_0]
                      · simp only [h2, dite_false]
                    · have hv1_tr : ∃ j, v1 j = true := by
                        apply Classical.byContradiction; intro hF
                        apply hv1_0
                        funext j
                        cases h : v1 j
                        · rfl
                        · exact absurd ⟨j, h⟩ hF
                      rcases tz_shift_zero hd1 v1 hv1_tr with hlt2 | hz2
                      · right
                        have htz1' : tz d v < tz d v1 := htz1
                        omega
                      · left; exact hz2
            have hlt_rank : wordRank d winT < r := by
              rw [← hr]
              rcases htz_inc t u ht1 with h0 | hlt
              · have htz_w : tz d winT = d := (tz_eq_d_iff_all_false d winT).mpr h0
                exact wordRank_lt_of_tz_lt u winT htz_lt (by omega)
              · exact wordRank_lt_of_tz_lt u winT htz_lt hlt
            exact ih (wordRank d winT) hlt_rank winT rfl hI_t
          · exact Or.inr hI_t
        · -- Case 2: st in {Q, sQ}
          have hQ : st = .Q ∨ st = .sQ := by cases st <;> simp_all
          have hu_last : u ⟨d - 1, by omega⟩ = true := by
            by_cases hval : u ⟨d - 1, by omega⟩ = true
            · exact hval
            · have hF : u ⟨d - 1, by omega⟩ = false := by cases h : u ⟨d - 1, by omega⟩ <;> simp_all
              exfalso
              have hstep_ex : ∃ stPrev, pairStep stPrev (u ⟨d - 1, by omega⟩) = some st := by
                have : ∀ (m : Nat) (_hm : m = d) (v : Fin m → Bool),
                    runPairFin m .P v = some st →
                    ∃ stPrev, pairStep stPrev (v ⟨m - 1, by omega⟩) = some st := by
                  intro m hm v hv
                  cases m with
                  | zero => omega
                  | succ m' =>
                    simp only [runPairFin] at hv
                    cases hprev : runPairFin m' .P (fun j => v ⟨j.1, by omega⟩) with
                    | none => rw [hprev] at hv; cases hv
                    | some stPrev => rw [hprev] at hv; exact ⟨stPrev, hv⟩
                exact this d rfl u hrun
              rcases hstep_ex with ⟨stPrev, hps⟩
              rw [hF] at hps
              cases stPrev <;> rcases hQ with rfl | rfl <;> simp [pairStep] at hps
          have htz_u0 : tz d u = 0 := tz_zero_of_last_true hd1 u hu_last
          by_cases hu_all1 : u = (fun _ => true)
          · -- Subcase (D): u = 1^d!
            have hd_mod3 : d % 3 = 1 := by
              have hcyc : ∀ m : Nat, runPairFin m .P (fun _ => true) =
                  some (if m % 3 = 0 then .P else if m % 3 = 1 then .Q else .R) := by
                intro m; induction m with
                | zero => rfl
                | succ m ihm =>
                  simp only [runPairFin, ihm]
                  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
                  rcases hmod with h0 | h1 | h2
                  · simp [h0, show (m + 1) % 3 = 1 by omega, pairStep]
                  · simp [h1, show (m + 1) % 3 = 2 by omega, pairStep]
                  · simp [h2, show (m + 1) % 3 = 0 by omega, pairStep]
              rw [hu_all1, hcyc d] at hrun
              have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
              rcases hmod with h0 | h1 | h2
              · simp [h0] at hrun; subst hrun; rcases hQ with h | h <;> cases h
              · exact h1
              · simp [h2] at hrun; subst hrun; rcases hQ with h | h <;> cases h
            rw [hu_all1]
            exact delta_zero_all_ones_subcaseD w k hw hk Q hMS L R G hLoc hFac hd_mod3
              (fun v htzv hIv => by
                have htzv' : tz d v ≥ 1 := htzv
                exact ih (wordRank d v) (by rw [← hr]; exact wordRank_lt_of_tz_lt u v htz_lt (by omega)) v rfl hIv)
          · -- Subcases (A), (B), (C): append suffix [true]
            obtain ⟨st', hst'_step, hst'_R⟩ := leftPermutive_or_pair_automaton.2.2.2 st hQ
            let ext : Fin (d + 1) → Bool := fun j => if h : j.1 < d then u ⟨j.1, h⟩ else true
            have hrun_ext : runPairFin (d + 1) .P ext = some st' := by
              simp only [runPairFin]
              have hpre : (fun j : Fin d => ext ⟨j.1, by omega⟩) = u := by funext j; simp [ext, j.2]
              have hlast : ext ⟨d, Nat.lt_succ_self d⟩ = true := by simp [ext]
              rw [hpre, hrun, hlast]
              exact hst'_step
            have hPR' : st' = .P ∨ st' = .R ∨ st' = .sP ∨ st' = .sR := by
              rcases hst'_R with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr rfl))
            have hpaths : ∃ vA vB : Fin (d + 3) → Bool,
                vA ⟨0, by omega⟩ = false ∧ vA ⟨1, by omega⟩ = false ∧
                (vB ⟨0, by omega⟩ || vB ⟨1, by omega⟩) = true ∧
                ((vA ⟨d + 1, by omega⟩ = false ∧ vA ⟨d + 2, by omega⟩ = false ∧
                  vB ⟨d + 1, by omega⟩ = true  ∧ vB ⟨d + 2, by omega⟩ = true) ∨
                 (vA ⟨d + 1, by omega⟩ = true  ∧ vA ⟨d + 2, by omega⟩ = true ∧
                  vB ⟨d + 1, by omega⟩ = false ∧ vB ⟨d + 2, by omega⟩ = false)) ∧
                wordStep (d + 3) vA = ext ∧ wordStep (d + 3) vB = ext := by
              rcases leftPermutive_or_pair_automaton.2.2.1 st' hPR' with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · obtain ⟨vA, hA01, hAd, hAd1, hstA⟩ := backtrack_path true (d + 1) .P st' ext hrun_ext false false (by simpa using hA)
                obtain ⟨vB, hB01, hBd, hBd1, hstB⟩ := backtrack_path false (d + 1) .P st' ext hrun_ext true true (by simpa using hB)
                simp only [pairSetA, pairSetB, ↓reduceIte, Bool.false_eq_true] at hA01 hB01
                have hA0 : vA ⟨0, by omega⟩ = false := by cases h : vA ⟨0, by omega⟩ <;> simp_all
                have hA1 : vA ⟨1, by omega⟩ = false := by cases h : vA ⟨1, by omega⟩ <;> simp_all
                exact ⟨vA, vB, hA0, hA1, hB01, Or.inl ⟨hAd, hAd1, hBd, hBd1⟩, hstA, hstB⟩
              · obtain ⟨vA, hA01, hAd, hAd1, hstA⟩ := backtrack_path true (d + 1) .P st' ext hrun_ext true true (by simpa using hA)
                obtain ⟨vB, hB01, hBd, hBd1, hstB⟩ := backtrack_path false (d + 1) .P st' ext hrun_ext false false (by simpa using hB)
                simp only [pairSetA, pairSetB, ↓reduceIte, Bool.false_eq_true] at hA01 hB01
                have hA0 : vA ⟨0, by omega⟩ = false := by cases h : vA ⟨0, by omega⟩ <;> simp_all
                have hA1 : vA ⟨1, by omega⟩ = false := by cases h : vA ⟨1, by omega⟩ <;> simp_all
                exact ⟨vA, vB, hA0, hA1, hB01, Or.inr ⟨hAd, hAd1, hBd, hBd1⟩, hstA, hstB⟩
            obtain ⟨vA, vB, hA0, hA1, hBor, hEnd, hstA, hstB⟩ := hpaths
            apply delta_zero_of_finite_pair w k hw hk Q hMS L R G hLoc hFac u (d + 1) (by omega) ext
              (fun j => by
                have hj : j.1 < d := j.2
                simp only [ext, hj, dite_true]; rfl) vA vB hA0 hA1 hBor hEnd hstA hstB
            intro t ht1 _
            let winT : Fin d → Bool := fun j => if h : t + j.1 < d + 1 then ext ⟨t + j.1, h⟩ else false
            by_cases hI_t : InDomainI d winT
            · left
              have hlt_rank : wordRank d winT < r := by
                rw [← hr]
                by_cases ht_ge2 : 2 ≤ t
                · have hlast_F : winT ⟨d - 1, by omega⟩ = false := by
                    dsimp only [winT]; simp [show ¬ (t + (d - 1) < d + 1) by omega]
                  have htz_pos : 1 ≤ tz d winT := by
                    unfold tz; have hdeq : d = (d - 1) + 1 := by omega
                    conv => rhs; arg 3; rw [hdeq]
                    simp only [tzAux, show d - 1 < d by omega, dite_true, hlast_F, Bool.false_eq_true, ↓reduceIte]
                    omega
                  exact wordRank_lt_of_tz_lt u winT htz_lt (by omega)
                · have ht1_eq : t = 1 := by omega
                  subst ht1_eq
                  have hwin1 : winT = (fun j : Fin d => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else true) := by
                    funext j; dsimp only [winT, ext]
                    by_cases h1 : j.1 + 1 < d
                    · simp only [show 1 + j.1 < d + 1 by omega, show 1 + j.1 < d by omega, h1, dite_true]
                      congr 1; apply Fin.ext; dsimp only; omega
                    · simp only [show 1 + j.1 < d + 1 by omega, show ¬ (1 + j.1 < d) by omega, h1, dite_true, dite_false]
                  have htz_w0 : tz d winT = 0 := tz_zero_of_last_true hd1 winT (by
                    rw [hwin1]; simp only [show ¬ (d - 1 + 1 < d) by omega, dite_false])
                  rw [hwin1] at htz_w0 ⊢
                  unfold wordRank
                  simp only [htz_w0, htz_u0, show ¬ (0 = d) by omega, ↓reduceIte]
                  cases hu0_bit : u ⟨0, by omega⟩
                  · have hlz_dec := leadRun_shift_dec hd1 u false true hu0_bit
                      (by rcases hnot_all0 with ⟨j, hj⟩; exact ⟨j, by rw [hj]; exact Bool.noConfusion⟩)
                    have hle2 : leadRun d (fun j : Fin d => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else true) true 0 ≤ d := by
                      have := leadRun_le d (fun j : Fin d => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else true) true 0; omega
                    have hmul := Nat.mul_le_mul_right (d + 1) (by omega :
                      (d - 0) * (d + 1) + leadRun d (fun j : Fin d => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else true) false 0 + 1 ≤
                      (d - 0) * (d + 1) + leadRun d u false 0)
                    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                  · have h10_imposs : ∀ (v : Fin d → Bool), InO0 d v → (h2 : 2 ≤ d) →
                        v ⟨0, by omega⟩ = true → v ⟨1, by omega⟩ = true := by
                      intro v ⟨pre, hp0, hp1, hst⟩ h2 hv0
                      have h0 := congrFun hst ⟨0, by omega⟩
                      have h1 := congrFun hst ⟨1, by omega⟩
                      unfold wordStep rule at h0 h1
                      rw [hp0, hp1, hv0] at h0
                      have hp2 : pre ⟨2, by omega⟩ = true := by
                        cases h : pre ⟨2, by omega⟩
                        · rw [h] at h0; simp_all
                        · rfl
                      rw [hp1, hp2] at h1
                      cases pre ⟨3, by omega⟩ <;> simp_all
                    have hfalse_ex : ∃ j : Fin d, u j = false := by
                      apply Classical.byContradiction; intro hF
                      apply hu_all1
                      funext j
                      cases h : u j
                      · exact absurd ⟨j, h⟩ hF
                      · rfl
                    have hd2 : 2 ≤ d := by
                      rcases hfalse_ex with ⟨⟨j, hj⟩, hju⟩
                      apply Classical.byContradiction; intro hlt2; have hj0 : j = 0 := by omega
                      subst hj0; rw [hu0_bit] at hju; exact Bool.noConfusion hju
                    have hu1 : u ⟨1, by omega⟩ = true := h10_imposs u hI.1 hd2 hu0_bit
                    have hlz_u : leadRun d u false 0 = 0 := by unfold leadRun; simp [show 0 < d by omega, hu0_bit]
                    have hlz_w : leadRun d (fun j : Fin d => if h : j.1 + 1 < d then u ⟨j.1 + 1, h⟩ else true) false 0 = 0 := by
                      unfold leadRun; simp [show 0 < d by omega, show 0 + 1 < d by omega, hu1]
                    have hlo_dec := leadRun_shift_dec hd1 u true true hu0_bit
                      (by rcases hfalse_ex with ⟨j, hj⟩; exact ⟨j, by rw [hj]; exact Bool.noConfusion⟩)
                    rw [hlz_u, hlz_w]; omega
              exact ih (wordRank d winT) hlt_rank winT rfl hI_t
            · exact Or.inr hI_t
  have hpart1 : ∀ u : Fin d → Bool, InDomainI d u → DeltaZero w hw Q u :=
    fun u hI => hall (wordRank d u) u rfl hI
  refine ⟨hpart1, ?_⟩
  intro x y hf1
  funext i
  let vx : Fin (w - 1) → Bool := fun j => x (i + 1 + (j.1 : Int))
  let vy : Fin (w - 1) → Bool := fun j => y (i + 1 + (j.1 : Int))
  have hv_step : wordStep (w - 1) vx = wordStep (w - 1) vy := by
    funext ⟨j, hj⟩; unfold wordStep
    have h1 := congrFun hf1 (i + 2 + (j : Int))
    unfold stepCfg at h1
    have ha1 : i + 2 + (j : Int) - 1 = i + 1 + (j : Int) := by omega
    have ha2 : i + 2 + (j : Int) = i + 1 + ((j + 1 : Nat) : Int) := by omega
    have ha3 : i + 2 + (j : Int) + 1 = i + 1 + ((j + 2 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2] at h1; exact h1
  have hxi_yi : xor (x i) (x (i + 1) || x (i + 2)) = xor (y i) (y (i + 1) || y (i + 2)) := by
    have h1 := congrFun hf1 (i + 1)
    unfold stepCfg rule at h1
    have ha : i + 1 - 1 = i := by omega
    have hb : i + 1 + 1 = i + 2 := by omega
    rw [ha, hb] at h1; exact h1
  by_cases hor : (x (i + 1) || x (i + 2)) = (y (i + 1) || y (i + 2))
  · have hQ_eq : Q vx = Q vy :=
      lp3_kernel_corollary w k (by omega) hk Q hMS L R G hLoc hFac vx vy hv_step (by
        dsimp only [vx, vy]
        have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
        have h2 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
        rw [h1, h2]; exact hor)
    have hx_eq : x i = y i := by
      rw [hor] at hxi_yi
      cases h1 : x i <;> cases h2 : y i <;> cases h3 : (y (i + 1) || y (i + 2)) <;>
        rw [h1, h2, h3] at hxi_yi <;> simp_all
    unfold piLP; rw [hx_eq, hQ_eq]
  · have hI_u := inDomainI_of_or_diff d x y i (fun j => congrFun hf1 (i + 2 + (j.1 : Int))) hor
    have hdz := hpart1 _ hI_u
    have hstep_x : ∀ j : Fin d, wordStep (w - 1) vx ⟨j.1, by omega⟩ = stepCfg x (i + 2 + (j.1 : Int)) := by
      intro ⟨j, hj⟩; unfold wordStep stepCfg; dsimp only [vx]
      have ha1 : i + 2 + (j : Int) - 1 = i + 1 + (j : Int) := by omega
      have ha2 : i + 2 + (j : Int) = i + 1 + ((j + 1 : Nat) : Int) := by omega
      have ha3 : i + 2 + (j : Int) + 1 = i + 1 + ((j + 2 : Nat) : Int) := by omega
      rw [ha3, ha1, ha2]
    have hstep_y : ∀ j : Fin d, wordStep (w - 1) vy ⟨j.1, by omega⟩ = stepCfg x (i + 2 + (j.1 : Int)) := by
      intro j; rw [← hv_step]; exact hstep_x j
    have hQ_ne : Q vx ≠ Q vy := by
      cases hox : (x (i + 1) || x (i + 2)) <;> cases hoy : (y (i + 1) || y (i + 2))
      · exact absurd (by rw [hox, hoy]) hor
      · have hx1' : x (i + 1) = false := by cases h : x (i + 1) <;> simp_all
        have hx2' : x (i + 2) = false := by cases h : x (i + 2) <;> simp_all
        exact hdz vx vy
          (by dsimp only [vx]
              have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
              rw [h1, hx1'])
          (by dsimp only [vx]
              have h2 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
              rw [h2, hx2'])
          (by dsimp only [vy]
              have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
              have h2 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
              rw [h1, h2, hoy])
          hstep_x hstep_y
      · have hy1' : y (i + 1) = false := by cases h : y (i + 1) <;> simp_all
        have hy2' : y (i + 2) = false := by cases h : y (i + 2) <;> simp_all
        exact Ne.symm (hdz vy vx
          (by dsimp only [vy]
              have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
              rw [h1, hy1'])
          (by dsimp only [vy]
              have h2 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
              rw [h2, hy2'])
          (by dsimp only [vx]
              have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
              have h2 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
              rw [h1, h2, hox])
          hstep_y hstep_x)
      · exact absurd (by rw [hox, hoy]) hor
    have hx_ne : x i ≠ y i := by
      intro hxy; rw [hxy] at hxi_yi; apply hor
      cases y i <;> cases (x (i + 1) || x (i + 2)) <;> cases (y (i + 1) || y (i + 2)) <;> simp_all
    unfold piLP
    cases h1 : x i <;> cases h2 : y i <;> cases h3 : Q vx <;> cases h4 : Q vy <;> simp_all

/-! ### 6. Internal Lemma: `leftPermutive_delta_one_forces_delta_zero` -/

private def zerosOnes (d m : Nat) : Fin d → Bool :=
  fun j => decide (m ≤ j.1)

private theorem leftPermutive_delta_one_forces_delta_zero
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (hd1 : DeltaZero w hw Q (fun _ => true)) :
    DeltaZero w hw Q (fun _ => false) := by
  let d := w - 3
  suffices h : ∀ m : Nat, m ≤ d → DeltaZero w hw Q (zerosOnes d m) by
    have h0 := h d (Nat.le_refl d)
    have heq : zerosOnes d d = (fun _ => false) := by
      funext ⟨j, hj⟩; simp [zerosOnes, show ¬ (d ≤ j) by omega]
    rwa [heq] at h0
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    cases m with
    | zero =>
      have heq : zerosOnes d 0 = (fun _ => true) := by funext j; simp [zerosOnes]
      rw [heq]; exact hd1
    | succ m =>
      let x : Int → Bool := fun i =>
        if i ≤ -(k : Int) then false
        else
          let n := (i - (-(k : Int) + 1)).toNat
          if n ≤ m + 2 then false else ((n - (m + 1)) % 3 == 2)
      let y : Int → Bool := fun i =>
        if i ≤ -(k : Int) then true
        else
          let n := (i - (-(k : Int) + 1)).toNat
          if n ≤ m + 1 then true else ((n - (m + 1)) % 3 == 0)
      have hxy_at : ∀ n : Nat,
          x (-(k : Int) + 1 + (n : Int)) = (if n ≤ m + 2 then false else ((n - (m + 1)) % 3 == 2)) ∧
          y (-(k : Int) + 1 + (n : Int)) = (if n ≤ m + 1 then true else ((n - (m + 1)) % 3 == 0)) := by
        intro n
        have hnot : ¬ (-(k : Int) + 1 + (n : Int) ≤ -(k : Int)) := by omega
        have hto : (-(k : Int) + 1 + (n : Int) - (-(k : Int) + 1)).toNat = n := by omega
        constructor
        · dsimp only [x]; simp only [hnot, ↓reduceIte, hto]
        · dsimp only [y]; simp only [hnot, ↓reduceIte, hto]
      have hr30_xy : ∀ n : Nat,
          stepCfg x (-(k : Int) + 2 + (n : Int)) = decide (m + 1 ≤ n) ∧
          stepCfg y (-(k : Int) + 2 + (n : Int)) = decide (m + 1 ≤ n) := by
        intro n
        have ha1 : -(k : Int) + 2 + (n : Int) - 1 = -(k : Int) + 1 + (n : Int) := by omega
        have ha2 : -(k : Int) + 2 + (n : Int) = -(k : Int) + 1 + ((n + 1 : Nat) : Int) := by omega
        have ha3 : -(k : Int) + 2 + (n : Int) + 1 = -(k : Int) + 1 + ((n + 2 : Nat) : Int) := by omega
        constructor <;> (unfold stepCfg rule; rw [ha3, ha1, ha2])
        · rw [(hxy_at n).1, (hxy_at (n + 1)).1, (hxy_at (n + 2)).1]
          by_cases hlt : n < m + 1
          · simp [show n ≤ m + 2 by omega, show n + 1 ≤ m + 2 by omega, show n + 2 ≤ m + 2 by omega,
              show ¬ (m + 1 ≤ n) by omega]
          · by_cases heq1 : n = m + 1
            · subst heq1
              simp
            · by_cases heq2 : n = m + 2
              · subst heq2
                simp
              · simp only [show ¬ (n ≤ m + 2) by omega, show ¬ (n + 1 ≤ m + 2) by omega,
                  show ¬ (n + 2 ≤ m + 2) by omega, show m + 1 ≤ n by omega, decide_true, ↓reduceIte]
                have hr1 : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
                have hr2 : n + 2 - (m + 1) = (n - (m + 1)) + 2 := by omega
                rw [hr1, hr2]
                generalize n - (m + 1) = r
                have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
                rcases hmod with h0 | h1 | h2
                · simp [h0, show (r + 1) % 3 = 1 by omega, show (r + 2) % 3 = 2 by omega]
                · simp [h1, show (r + 1) % 3 = 2 by omega, show (r + 2) % 3 = 0 by omega]
                · simp [h2, show (r + 1) % 3 = 0 by omega, show (r + 2) % 3 = 1 by omega]
        · rw [(hxy_at n).2, (hxy_at (n + 1)).2, (hxy_at (n + 2)).2]
          by_cases hlt : n < m
          · simp [show n ≤ m + 1 by omega, show n + 1 ≤ m + 1 by omega, show n + 2 ≤ m + 1 by omega,
              show ¬ (m + 1 ≤ n) by omega]
          · by_cases heq0 : n = m
            · subst heq0
              simp
            · by_cases heq1 : n = m + 1
              · subst heq1
                simp
              · simp only [show ¬ (n ≤ m + 1) by omega, show ¬ (n + 1 ≤ m + 1) by omega,
                  show ¬ (n + 2 ≤ m + 1) by omega, show m + 1 ≤ n by omega, decide_true, ↓reduceIte]
                have hr1 : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
                have hr2 : n + 2 - (m + 1) = (n - (m + 1)) + 2 := by omega
                rw [hr1, hr2]
                generalize n - (m + 1) = r
                have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
                rcases hmod with h0 | h1 | h2
                · simp [h0, show (r + 1) % 3 = 1 by omega, show (r + 2) % 3 = 2 by omega]
                · simp [h1, show (r + 1) % 3 = 2 by omega, show (r + 2) % 3 = 0 by omega]
                · simp [h2, show (r + 1) % 3 = 0 by omega, show (r + 2) % 3 = 1 by omega]
      have hf1 : ∀ i : Int, -(k : Int) + 1 ≤ i → stepCfg x i = stepCfg y i := by
        intro i hi
        by_cases hi1 : i = -(k : Int) + 1
        · subst hi1
          unfold stepCfg rule
          have hxm1 : x (-(k : Int) + 1 - 1) = false := by simp [x]
          have hym1 : y (-(k : Int) + 1 - 1) = true := by simp [y]
          have hx0 : x (-(k : Int) + 1) = false := by have h := (hxy_at 0).1; simpa using h
          have hx1 : x (-(k : Int) + 1 + 1) = false := by
            have h := (hxy_at 1).1; have h1 : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 1 + 1 := by omega
            rw [h1] at h; simpa [show 1 ≤ m + 2 by omega] using h
          have hy0 : y (-(k : Int) + 1) = true := by have h := (hxy_at 0).2; simpa using h
          rw [hxm1, hym1, hx0, hx1, hy0]; rfl
        · have hi_eq : i = -(k : Int) + 2 + (((i - (-(k : Int) + 2)).toNat : Nat) : Int) := by omega
          rw [hi_eq, (hr30_xy _).1, (hr30_xy _).2]
      have hdz_x := delta_zero_of_collision_window w k hw hk Q hMS L R G hLoc hFac x y
        (by simp [x]) (by simp [y])
        (by have h := (hxy_at 0).1; simpa using h)
        (by have h := (hxy_at 1).1; have ha : -(k : Int) + 1 + ((1 : Nat) : Int) = -(k : Int) + 2 := by omega
            rw [ha] at h; simpa [show 1 ≤ m + 2 by omega] using h)
        (by have hy0 : y (-(k : Int) + 1) = true := by have h := (hxy_at 0).2; simpa using h
            rw [hy0]; rfl)
        hf1
        (fun t ht1 _ => by
          right
          have hwin_eq : (fun j : Fin d => stepCfg x (-(k : Int) + (t : Int) + 2 + (j.1 : Int))) =
              zerosOnes d (m + 1 - t) := by
            funext j
            have ha : -(k : Int) + (t : Int) + 2 + (j.1 : Int) = -(k : Int) + 2 + ((t + j.1 : Nat) : Int) := by omega
            rw [ha, (hr30_xy _).1]
            dsimp only [zerosOnes]
            by_cases h1 : m + 1 ≤ t + j.1
            · simp [h1, show m + 1 - t ≤ j.1 by omega]
            · simp [h1, show ¬ (m + 1 - t ≤ j.1) by omega]
          rw [hwin_eq]
          exact ih (m + 1 - t) (by omega) (by omega))
      have hu_eq : (fun j : Fin d => stepCfg x (-(k : Int) + 2 + (j.1 : Int))) = zerosOnes d (m + 1) := by
        funext j; rw [(hr30_xy j.1).1]; rfl
      rwa [hu_eq] at hdz_x

/-! ### 7. Internal Corollary: `leftPermutive_mixed_delta_reduced_to_allzero_allone` -/

private theorem leftPermutive_mixed_delta_reduced_to_allzero_allone_aux
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x))
    (hNoF1 : ¬ (∀ x y : Int → Bool, stepCfg x = stepCfg y → piLP w Q x = piLP w Q y)) :
    ¬ DeltaZero w hw Q (fun _ => false) ∧ ¬ DeltaZero w hw Q (fun _ => true) := by
  constructor
  · intro hd0
    exact hNoF1 (leftPermutive_delta_zero_forces_factor_aux w k hw hk Q hMS L R G hLoc hFac hd0).2
  · intro hd1
    have hd0 := leftPermutive_delta_one_forces_delta_zero w k hw hk Q hMS L R G hLoc hFac hd1
    exact hNoF1 (leftPermutive_delta_zero_forces_factor_aux w k hw hk Q hMS L R G hLoc hFac hd0).2

/-! ### 8. Structural Lemma: `leftPermutive_const_fiber_halfline_law` -/

private theorem evolOp_all_false (t : Nat) (i : Int) :
    evolOp t (fun _ => false) i = false := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [evolOp_succ]; simp [stepCfg, rule, ih]

private theorem evolOp_all_true (t : Nat) (ht : 1 ≤ t) (i : Int) :
    evolOp t (fun _ => true) i = false := by
  cases t with
  | zero => omega
  | succ t =>
    have hstep : stepCfg (fun _ => true) = (fun _ => false) := by funext j; rfl
    rw [evolOp_succ_right t (fun _ => true), hstep]
    exact evolOp_all_false t i

private theorem evolOp_shift_pt (t : Nat) (s : Int) (y : Int → Bool) (i : Int) :
    evolOp t (fun j => y (j + s)) i = evolOp t y (i + s) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [evolOp_succ, evolOp_succ]; simp only [stepCfg]
    have ha : i - 1 + s = i + s - 1 := by omega
    have hb : i + 1 + s = i + s + 1 := by omega
    rw [ih (i - 1), ih i, ih (i + 1), ha, hb]

private theorem leftPermutive_const_fiber_halfline_law_aux
    (w k : Nat) (_hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (hLP2 : LocNormalForm_aux w k Q Gamma0)
    (hQ0 : Q (fun _ => false) = false)
    (hQ1 : Q (fun _ => true) = false) :
    Gamma0 (fun _ => false) = false ∧
    Gamma0 (fun _ => true) = true ∧
    (∀ (y : Int → Bool) (s : Int),
      (∀ i : Int, s - (k : Int) + 1 ≤ i → i ≤ s + (k : Int) → piLP w Q y i = true) →
      piLP w Q (evolOp k y) s = !(piLP w Q y (s - (k : Int)))) ∧
    (∀ (y : Int → Bool) (s : Int),
      (∀ i : Int, s - (k : Int) + 1 ≤ i → i ≤ s + (k : Int) → piLP w Q y i = false) →
      piLP w Q (evolOp k y) s = piLP w Q y (s - (k : Int))) := by
  have hpi0 : ∀ i : Int, piLP w Q (fun _ => false) i = false := by
    intro i; unfold piLP; rw [hQ0]; rfl
  have hpi1 : ∀ i : Int, piLP w Q (fun _ => true) i = true := by
    intro i; unfold piLP; rw [hQ1]; rfl
  have hG0 : Gamma0 (fun _ => false) = false := by
    have h := hLP2.1 (fun _ => false)
    have hrk : evolOp k (fun _ => false) = (fun _ => false) := funext (evolOp_all_false k)
    rw [hrk] at h
    have harg : (fun j : Fin (2 * k) => piLP w Q (fun _ => false) (-(k : Int) + 1 + (j.1 : Int))) =
        (fun _ => false) := by funext j; exact hpi0 _
    rw [harg, hpi0 0, hpi0 (-(k : Int)), Bool.false_xor] at h
    exact h.symm
  have hG1 : Gamma0 (fun _ => true) = true := by
    have h := hLP2.1 (fun _ => true)
    have hrk : evolOp k (fun _ => true) = (fun _ => false) := funext (evolOp_all_true k hk)
    rw [hrk] at h
    have harg : (fun j : Fin (2 * k) => piLP w Q (fun _ => true) (-(k : Int) + 1 + (j.1 : Int))) =
        (fun _ => true) := by funext j; exact hpi1 _
    rw [harg, hpi0 0, hpi1 (-(k : Int))] at h
    cases hg : Gamma0 (fun _ => true)
    · rw [hg] at h; exact Bool.noConfusion h
    · rfl
  refine ⟨hG0, hG1, ?_, ?_⟩
  · intro y s hwin
    let ys : Int → Bool := fun j => y (j + s)
    have hpi_s : ∀ i : Int, piLP w Q ys i = piLP w Q y (i + s) := by
      intro i; unfold piLP; dsimp only [ys]
      congr 2; funext j; congr 1; omega
    have hrk_s : piLP w Q (evolOp k ys) 0 = piLP w Q (evolOp k y) s := by
      unfold piLP
      rw [evolOp_shift_pt k s y 0, Int.zero_add]
      congr 2; funext j
      rw [evolOp_shift_pt k s y _]
      congr 1; omega
    have h := hLP2.1 ys
    rw [hrk_s, hpi_s (-(k : Int))] at h
    have hsk : -(k : Int) + s = s - (k : Int) := by omega
    rw [hsk] at h
    have harg : (fun j : Fin (2 * k) => piLP w Q ys (-(k : Int) + 1 + (j.1 : Int))) = (fun _ => true) := by
      funext ⟨j, hj⟩
      rw [hpi_s]
      exact hwin _ (by omega) (by omega)
    rw [harg, hG1] at h
    rw [h]
    cases piLP w Q y (s - (k : Int)) <;> rfl
  · intro y s hwin
    let ys : Int → Bool := fun j => y (j + s)
    have hpi_s : ∀ i : Int, piLP w Q ys i = piLP w Q y (i + s) := by
      intro i; unfold piLP; dsimp only [ys]
      congr 2; funext j; congr 1; omega
    have hrk_s : piLP w Q (evolOp k ys) 0 = piLP w Q (evolOp k y) s := by
      unfold piLP
      rw [evolOp_shift_pt k s y 0, Int.zero_add]
      congr 2; funext j
      rw [evolOp_shift_pt k s y _]
      congr 1; omega
    have h := hLP2.1 ys
    rw [hrk_s, hpi_s (-(k : Int))] at h
    have hsk : -(k : Int) + s = s - (k : Int) := by omega
    rw [hsk] at h
    have harg : (fun j : Fin (2 * k) => piLP w Q ys (-(k : Int) + 1 + (j.1 : Int))) = (fun _ => false) := by
      funext ⟨j, hj⟩
      rw [hpi_s]
      exact hwin _ (by omega) (by omega)
    rw [harg, hG0] at h
    rw [h]
    cases piLP w Q y (s - (k : Int)) <;> rfl



/-! ## Section 5: Private Finite-Word `liftWord` Helpers (Zero-König `F^1`-Descent) -/

private def finiteR30Step {n : Nat} (w : Fin (n + 2) → Bool) : Fin n → Bool :=
  fun i => rule (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩) (w ⟨i.val + 2, by omega⟩)

private def liftWord {n : Nat} (u : Fin n → Bool) (b c : Bool) : Fin (n + 2) → Bool :=
  let rec go (d : Nat) : Bool :=
    match d with
    | 0 => c
    | 1 => b
    | d' + 2 =>
      let idx := n - (d' + 1)
      if h : idx < n then
        xor (u ⟨idx, h⟩) (go (d' + 1) || go d')
      else false
  fun i => go (n + 1 - i.val)

private def piLocal {α : Type} (w : Nat) (Phi : (Fin w → Bool) → α) (x : Int → Bool) (i : Int) : α :=
  Phi (fun j => x (i + (j.val : Int)))

private def MinimalSpan {α : Type} (w : Nat) (_hw : 1 ≤ w) (H : (Fin w → Bool) → α) : Prop :=
  (∃ u1 u2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ 0 → u1 j = u2 j) ∧ H u1 ≠ H u2) ∧
  (∃ v1 v2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ w - 1 → v1 j = v2 j) ∧ H v1 ≠ H v2)

private theorem liftWord_tail_b {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    liftWord u b c ⟨n, by omega⟩ = b := by
  unfold liftWord; simp [show n + 1 - n = 1 by omega]; rfl

private theorem liftWord_tail_c {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    liftWord u b c ⟨n + 1, by omega⟩ = c := by
  unfold liftWord; simp; rfl

private theorem liftWord_step {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    finiteR30Step (liftWord u b c) = u := by
  funext i
  unfold finiteR30Step liftWord rule
  have hi := i.isLt
  have h1 : n + 1 - i.val = (n - 1 - i.val) + 2 := by omega
  have h2 : n + 1 - (i.val + 1) = (n - 1 - i.val) + 1 := by omega
  have h3 : n + 1 - (i.val + 2) = n - 1 - i.val := by omega
  have hidx : n - ((n - 1 - i.val) + 1) = i.val := by omega
  dsimp only
  rw [h1, h2, h3]
  change xor (if h : n - ((n - 1 - i.val) + 1) < n then
      xor (u ⟨n - ((n - 1 - i.val) + 1), h⟩) (liftWord.go u b c ((n - 1 - i.val) + 1) || liftWord.go u b c (n - 1 - i.val))
    else false) (liftWord.go u b c ((n - 1 - i.val) + 1) || liftWord.go u b c (n - 1 - i.val)) = u i
  simp only [hidx, hi, ↓reduceDIte]
  cases u i <;> cases (liftWord.go u b c ((n - 1 - i.val) + 1) || liftWord.go u b c (n - 1 - i.val)) <;> rfl

private theorem liftWord_unique {n : Nat} (w : Fin (n + 2) → Bool) :
    w = liftWord (finiteR30Step w) (w ⟨n, by omega⟩) (w ⟨n + 1, by omega⟩) := by
  let lw := liftWord (finiteR30Step w) (w ⟨n, by omega⟩) (w ⟨n + 1, by omega⟩)
  have hstrong : ∀ k : Nat, (hk : k ≤ n) →
      w ⟨n + 1 - k, by omega⟩ = lw ⟨n + 1 - k, by omega⟩ ∧
      w ⟨n - k, by omega⟩ = lw ⟨n - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨(liftWord_tail_c (finiteR30Step w) _ _).symm, (liftWord_tail_b (finiteR30Step w) _ _).symm⟩
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      refine ⟨by simpa [show n + 1 - (k + 1) = n - k by omega] using hih.2, ?_⟩
      have hstep := congrFun (liftWord_step (finiteR30Step w) (w ⟨n, by omega⟩) (w ⟨n + 1, by omega⟩)) ⟨n - (k + 1), by omega⟩
      unfold finiteR30Step rule at hstep
      have h1 : w ⟨n - (k + 1) + 1, by omega⟩ = lw ⟨n - (k + 1) + 1, by omega⟩ := by
        simpa [show n - (k + 1) + 1 = n - k by omega] using hih.2
      have h2 : w ⟨n - (k + 1) + 2, by omega⟩ = lw ⟨n - (k + 1) + 2, by omega⟩ := by
        simpa [show n - (k + 1) + 2 = n + 1 - k by omega] using hih.1
      change xor (lw ⟨n - (k + 1), by omega⟩) (lw ⟨n - (k + 1) + 1, by omega⟩ || lw ⟨n - (k + 1) + 2, by omega⟩) =
        xor (w ⟨n - (k + 1), by omega⟩) (w ⟨n - (k + 1) + 1, by omega⟩ || w ⟨n - (k + 1) + 2, by omega⟩) at hstep
      rw [h1, h2] at hstep
      cases hw' : w ⟨n - (k + 1), by omega⟩ <;> cases hlw : lw ⟨n - (k + 1), by omega⟩ <;>
        cases hA : lw ⟨n - (k + 1) + 1, by omega⟩ <;> cases hB : lw ⟨n - (k + 1) + 2, by omega⟩ <;>
        rw [hw', hlw, hA, hB] at hstep <;> cases hstep
  funext i
  by_cases hi : i.val = n + 1
  · have : i = ⟨n + 1, by omega⟩ := Fin.ext hi
    rw [this]; exact (hstrong 0 (by omega)).1
  · have := (hstrong (n - i.val) (by omega)).2
    have heq : (⟨n - (n - i.val), by omega⟩ : Fin (n + 2)) = i := by ext; dsimp; omega
    rw [heq] at this; exact this

private theorem f1_descent_of_fiber_const {α : Type}
    (w : Nat) (hw : 3 ≤ w) (Phi : (Fin w → Bool) → α)
    (hconst : ∀ (u : Fin (w - 2) → Bool) (b1 c1 b2 c2 : Bool),
      Phi (fun j => liftWord u b1 c1 ⟨j.val, by omega⟩) =
      Phi (fun j => liftWord u b2 c2 ⟨j.val, by omega⟩)) :
    ∀ (x : Int → Bool) (i : Int),
      piLocal w Phi x i =
        piLocal (w - 2) (fun u => Phi (fun j => liftWord u false false ⟨j.val, by omega⟩)) (stepCfg x) (i + 1) := by
  intro x i
  unfold piLocal
  let z : Fin ((w - 2) + 2) → Bool := fun j => x (i + (j.val : Int))
  have hz_uniq := liftWord_unique z
  have hstep_z : finiteR30Step z = (fun j : Fin (w - 2) => stepCfg x (i + 1 + (j.val : Int))) := by
    funext j; unfold finiteR30Step stepCfg z
    congr 1
    · congr 1; dsimp only; omega
    · congr 1; dsimp only; omega
    · congr 1; dsimp only; omega
  have h1 : (fun j : Fin w => x (i + (j.val : Int))) =
      (fun j : Fin w => liftWord (finiteR30Step z) (z ⟨w - 2, by omega⟩) (z ⟨w - 2 + 1, by omega⟩) ⟨j.val, by omega⟩) := by
    funext j
    exact congrFun hz_uniq ⟨j.val, by omega⟩
  rw [h1, hconst (finiteR30Step z) (z ⟨w - 2, by omega⟩) (z ⟨w - 2 + 1, by omega⟩) false false, hstep_z]

private theorem f1_descent_preserves_minimal_span {α : Type}
    (w : Nat) (hw : 3 ≤ w) (Phi : (Fin w → Bool) → α)
    (Psi : (Fin (w - 2) → Bool) → α)
    (hPsi : ∀ (x : Int → Bool) (i : Int), piLocal w Phi x i = piLocal (w - 2) Psi (stepCfg x) (i + 1))
    (hMS : MinimalSpan w (by omega) Phi) :
    MinimalSpan (w - 2) (by omega) Psi := by
  have hfin : ∀ (z : Fin ((w - 2) + 2) → Bool),
      Phi (fun j => z ⟨j.val, by omega⟩) = Psi (finiteR30Step z) := by
    intro z
    let x : Int → Bool := fun p => if h : 0 ≤ p ∧ p < (w : Int) then z ⟨p.toNat, by omega⟩ else false
    have hx := hPsi x 0
    unfold piLocal at hx
    have hx_at : ∀ (k : Nat) (hk : k < w), x (k : Int) = z ⟨k, by omega⟩ := by
      intro k hk; dsimp only [x]; simp [hk]
    have hl : (fun j : Fin w => x (0 + (j.val : Int))) = (fun j => z ⟨j.val, by omega⟩) := by
      funext j; rw [show (0 : Int) + (j.val : Int) = (j.val : Int) by omega]
      exact hx_at j.val j.isLt
    have hr : (fun j : Fin (w - 2) => stepCfg x (0 + 1 + (j.val : Int))) = finiteR30Step z := by
      funext j; unfold stepCfg finiteR30Step; have := j.isLt
      rw [show (0 : Int) + 1 + (j.val : Int) - 1 = (j.val : Int) by omega,
          show (0 : Int) + 1 + (j.val : Int) = ((j.val + 1 : Nat) : Int) by omega,
          show ((j.val + 1 : Nat) : Int) + 1 = ((j.val + 2 : Nat) : Int) by omega,
          hx_at j.val (by omega), hx_at (j.val + 1) (by omega), hx_at (j.val + 2) (by omega)]
    rw [hl, hr] at hx; exact hx
  constructor
  · obtain ⟨u1, u2, hagree, hne⟩ := hMS.1
    let z1 : Fin ((w - 2) + 2) → Bool := fun j => u1 ⟨j.val, by omega⟩
    let z2 : Fin ((w - 2) + 2) → Bool := fun j => u2 ⟨j.val, by omega⟩
    refine ⟨finiteR30Step z1, finiteR30Step z2, ?_, ?_⟩
    · intro j hj; unfold finiteR30Step z1 z2
      rw [hagree ⟨j.val, by omega⟩ (by simpa using hj),
          hagree ⟨j.val + 1, by omega⟩ (by simp),
          hagree ⟨j.val + 2, by omega⟩ (by simp)]
    · rw [← hfin z1, ← hfin z2]; exact hne
  · obtain ⟨v1, v2, hagree, hne⟩ := hMS.2
    let z1 : Fin ((w - 2) + 2) → Bool := fun j => v1 ⟨j.val, by omega⟩
    let z2 : Fin ((w - 2) + 2) → Bool := fun j => v2 ⟨j.val, by omega⟩
    refine ⟨finiteR30Step z1, finiteR30Step z2, ?_, ?_⟩
    · intro j hj; unfold finiteR30Step z1 z2
      rw [hagree ⟨j.val, by omega⟩ (by dsimp; omega),
          hagree ⟨j.val + 1, by omega⟩ (by dsimp; omega),
          hagree ⟨j.val + 2, by omega⟩ (by dsimp; omega)]
    · rw [← hfin z1, ← hfin z2]; exact hne


/-! ### Section 0: Basic Rule 30 & `piLP` Shift Helpers -/

private theorem stepCfg_zero : stepCfg (fun _ => false) = fun _ => false := by
  funext i; rfl

private theorem stepCfg_one : stepCfg (fun _ => true) = fun _ => false := by
  funext i; rfl

private theorem evolOp_zero_cfg (t : Nat) : evolOp t (fun _ => false) = fun _ => false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolOp_succ, ih, stepCfg_zero]

private theorem stepCfg_shift_eq (s : Int) (x : Int → Bool) :
    stepCfg (fun j => x (j + s)) = fun i => stepCfg x (i + s) := by
  funext i
  unfold stepCfg; dsimp only
  rw [show i - 1 + s = i + s - 1 by omega, show i + 1 + s = i + s + 1 by omega]

private theorem evolOp_shift_eq (t : Nat) (s : Int) (x : Int → Bool) :
    evolOp t (fun j => x (j + s)) = fun i => evolOp t x (i + s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolOp_succ, evolOp_succ, ih, stepCfg_shift_eq]

private theorem evolOp_step_comm (t : Nat) (x : Int → Bool) :
    evolOp t (stepCfg x) = stepCfg (evolOp t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolOp_succ, evolOp_succ, ih]

private theorem piLP_shift_eq (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (s : Int) (x : Int → Bool) :
    piLP w Q (fun j => x (j + s)) = fun i => piLP w Q x (i + s) := by
  funext i
  unfold piLP; dsimp only
  congr 1; congr 1; funext j; congr 1; omega

private theorem liftWord_step_eq {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    finiteR30Step (liftWord u b c) = u := by
  funext ⟨i, hi⟩
  unfold finiteR30Step liftWord rule
  have hd : n + 1 - i = (n - 1 - i) + 2 := by omega
  have hd1 : n + 1 - (i + 1) = (n - 1 - i) + 1 := by omega
  have hd2 : n + 1 - (i + 2) = n - 1 - i := by omega
  have hidx : n - ((n - 1 - i) + 1) = i := by omega
  rw [hd, hd1, hd2]
  simp only [liftWord.go, hidx, hi, ↓reduceDIte]
  cases u ⟨i, hi⟩ <;>
    cases (liftWord.go u b c (n - 1 - i + 1) || liftWord.go u b c (n - 1 - i)) <;> rfl

private theorem liftWord_b_eq {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    liftWord u b c ⟨n, by omega⟩ = b := by
  unfold liftWord
  have h : n + 1 - n = 1 := by omega
  rw [h]; rfl

private theorem liftWord_c_eq {n : Nat} (u : Fin n → Bool) (b c : Bool) :
    liftWord u b c ⟨n + 1, by omega⟩ = c := by
  unfold liftWord
  have h : n + 1 - (n + 1) = 0 := by omega
  rw [h]; rfl

/-! ### Case B Lag-1 Commutation Core -/

private theorem leftPermutive_caseB_lag1_forces_r30_comm_aux
    (w : Nat) (hw : 4 ≤ w)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin 2 → Bool) → Bool)
    (hLP2 : LocNormalForm_aux w 1 Q Gamma0)
    (hLP3 : ∀ v1 v2 : Fin (w - 1) → Bool,
      wordStep (w - 1) v1 = wordStep (w - 1) v2 →
      (v1 ⟨0, by omega⟩ || v1 ⟨1, by omega⟩) = (v2 ⟨0, by omega⟩ || v2 ⟨1, by omega⟩) →
      Q v1 = Q v2)
    (hQ0 : Q (fun _ => false) = false)
    (hQ1 : Q (fun _ => true) = false) :
    ∀ x : Int → Bool, piLP w Q (stepCfg x) = stepCfg (piLP w Q x) := by
  let v01 : Fin (w - 1) → Bool := fun j => decide (0 < j.1)
  let v10 : Fin (w - 1) → Bool := fun j => decide (j.1 = 0)
  have hv_step : wordStep (w - 1) v01 = wordStep (w - 1) v10 := by
    funext ⟨j, hj⟩
    unfold wordStep rule
    dsimp only [v01, v10]
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [show 0 < j' + 1 by omega, show 0 < j' + 1 + 1 by omega, show 0 < j' + 1 + 2 by omega,
        show ¬ (j' + 1 = 0) by omega, show ¬ (j' + 1 + 1 = 0) by omega, show ¬ (j' + 1 + 2 = 0) by omega,
        decide_true, decide_false]
      rfl
  have hQ01 : Q v01 = Q v10 := hLP3 v01 v10 hv_step (by dsimp only [v01, v10]; rfl)
  have hG00 : Gamma0 (fun _ => false) = false := by
    have h := hLP2.1 (fun _ => false)
    have hpi0 : ∀ i : Int, piLP w Q (fun _ => false) i = false := by
      intro i; unfold piLP; rw [hQ0]; rfl
    have hstep0 : evolOp 1 (fun _ => false) = fun _ => false := stepCfg_zero
    rw [hstep0] at h
    simp only [hpi0] at h
    cases hg : Gamma0 (fun _ => false)
    · rfl
    · rw [hg] at h; cases h
  have hG11 : Gamma0 (fun _ => true) = true := by
    have h := hLP2.1 (fun _ => true)
    have hpi1 : ∀ i : Int, piLP w Q (fun _ => true) i = true := by
      intro i; unfold piLP; rw [hQ1]; rfl
    have hstep1 : evolOp 1 (fun _ => true) = fun _ => false := stepCfg_one
    rw [hstep1] at h
    have hpi0 : piLP w Q (fun _ => false) 0 = false := by unfold piLP; rw [hQ0]; rfl
    rw [hpi0] at h
    simp only [hpi1] at h
    cases hg : Gamma0 (fun _ => true)
    · rw [hg] at h; cases h
    · rfl
  have hG01 : Gamma0 (fun j : Fin 2 => decide (j.1 = 1)) = true := by
    let y1 : Int → Bool := fun i => decide (1 ≤ i)
    have h := hLP2.1 y1
    have hpi_m1 : piLP w Q y1 (-((1 : Nat) : Int)) = Q v01 := by
      unfold piLP
      have h0 : y1 (-((1 : Nat) : Int)) = false := rfl
      have harg : (fun j : Fin (w - 1) => y1 (-((1 : Nat) : Int) + 1 + (j.1 : Int))) = v01 := by
        funext ⟨j, hj⟩; dsimp only [y1, v01]
        by_cases hj0 : 0 < j
        · simp only [show 1 ≤ -((1 : Nat) : Int) + 1 + (j : Int) by omega, hj0, decide_true]
        · simp only [show ¬ (1 ≤ -((1 : Nat) : Int) + 1 + (j : Int)) by omega, hj0, decide_false]
      rw [h0, harg, Bool.false_xor]
    have hpi_0 : piLP w Q y1 0 = false := by
      unfold piLP
      have h0 : y1 0 = false := rfl
      have harg : (fun j : Fin (w - 1) => y1 (0 + 1 + (j.1 : Int))) = fun _ => true := by
        funext ⟨j, hj⟩; dsimp only [y1]
        simp only [show 1 ≤ 0 + 1 + (j : Int) by omega, decide_true]
      rw [h0, harg, hQ1]; rfl
    have hpi_1 : piLP w Q y1 1 = true := by
      unfold piLP
      have h0 : y1 1 = true := rfl
      have harg : (fun j : Fin (w - 1) => y1 (1 + 1 + (j.1 : Int))) = fun _ => true := by
        funext ⟨j, hj⟩; dsimp only [y1]
        simp only [show 1 ≤ 1 + 1 + (j : Int) by omega, decide_true]
      rw [h0, harg, hQ1]; rfl
    have hfy1 : piLP w Q (evolOp 1 y1) 0 = xor true (Q v10) := by
      unfold piLP; rw [show evolOp 1 y1 = stepCfg y1 from rfl]
      have hs0 : stepCfg y1 0 = true := rfl
      have harg : (fun j : Fin (w - 1) => stepCfg y1 (0 + 1 + (j.1 : Int))) = v10 := by
        funext ⟨j, hj⟩; unfold stepCfg rule; dsimp only [y1, v10]
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [show 1 ≤ 0 + 1 + ((j' + 1 : Nat) : Int) - 1 by omega,
            show 1 ≤ 0 + 1 + ((j' + 1 : Nat) : Int) by omega,
            show 1 ≤ 0 + 1 + ((j' + 1 : Nat) : Int) + 1 by omega,
            show ¬ (j' + 1 = 0) by omega, decide_true, decide_false]
          rfl
      rw [hs0, harg]
    have hwin : (fun j : Fin (2 * 1) => piLP w Q y1 (-((1 : Nat) : Int) + 1 + (j.1 : Int))) =
        (fun j : Fin 2 => decide (j.1 = 1)) := by
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => simpa using hpi_0
      | 1, _ => simpa using hpi_1
    rw [hfy1, hpi_m1, hwin, hQ01] at h
    cases hq : Q v10 <;> cases hg : Gamma0 (fun j : Fin 2 => decide (j.1 = 1))
    · rw [hq, hg] at h; cases h
    · rfl
    · rw [hq, hg] at h; cases h
    · rfl
  have hG10 : Gamma0 (fun j : Fin 2 => decide (j.1 = 0)) = true := by
    let y2 : Int → Bool := fun i => decide (i = 0)
    have h := hLP2.1 y2
    have hpi_m1 : piLP w Q y2 (-((1 : Nat) : Int)) = Q v10 := by
      unfold piLP
      have h0 : y2 (-((1 : Nat) : Int)) = false := rfl
      have harg : (fun j : Fin (w - 1) => y2 (-((1 : Nat) : Int) + 1 + (j.1 : Int))) = v10 := by
        funext ⟨j, hj⟩; dsimp only [y2, v10]
        by_cases hj0 : j = 0
        · subst hj0; rfl
        · simp only [show ¬ (-((1 : Nat) : Int) + 1 + (j : Int) = 0) by omega, hj0, decide_false]
      rw [h0, harg, Bool.false_xor]
    have hpi_0 : piLP w Q y2 0 = true := by
      unfold piLP
      have h0 : y2 0 = true := rfl
      have harg : (fun j : Fin (w - 1) => y2 (0 + 1 + (j.1 : Int))) = fun _ => false := by
        funext ⟨j, hj⟩; dsimp only [y2]
        simp only [show ¬ (0 + 1 + (j : Int) = 0) by omega, decide_false]
      rw [h0, harg, hQ0]; rfl
    have hpi_1 : piLP w Q y2 1 = false := by
      unfold piLP
      have h0 : y2 1 = false := rfl
      have harg : (fun j : Fin (w - 1) => y2 (1 + 1 + (j.1 : Int))) = fun _ => false := by
        funext ⟨j, hj⟩; dsimp only [y2]
        simp only [show ¬ (1 + 1 + (j : Int) = 0) by omega, decide_false]
      rw [h0, harg, hQ0]; rfl
    have hfy2 : piLP w Q (evolOp 1 y2) 0 = xor true (Q v10) := by
      unfold piLP; rw [show evolOp 1 y2 = stepCfg y2 from rfl]
      have hs0 : stepCfg y2 0 = true := rfl
      have harg : (fun j : Fin (w - 1) => stepCfg y2 (0 + 1 + (j.1 : Int))) = v10 := by
        funext ⟨j, hj⟩; unfold stepCfg rule; dsimp only [y2, v10]
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [show ¬ (0 + 1 + ((j' + 1 : Nat) : Int) - 1 = 0) by omega,
            show ¬ (0 + 1 + ((j' + 1 : Nat) : Int) = 0) by omega,
            show ¬ (0 + 1 + ((j' + 1 : Nat) : Int) + 1 = 0) by omega,
            show ¬ (j' + 1 = 0) by omega, decide_false]
          rfl
      rw [hs0, harg]
    have hwin : (fun j : Fin (2 * 1) => piLP w Q y2 (-((1 : Nat) : Int) + 1 + (j.1 : Int))) =
        (fun j : Fin 2 => decide (j.1 = 0)) := by
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ => simpa using hpi_0
      | 1, _ => simpa using hpi_1
    rw [hfy2, hpi_m1, hwin] at h
    cases hq : Q v10 <;> cases hg : Gamma0 (fun j : Fin 2 => decide (j.1 = 0))
    · rw [hq, hg] at h; cases h
    · rfl
    · rw [hq, hg] at h; cases h
    · rfl
  have hGamma_or : ∀ u : Fin 2 → Bool, Gamma0 u = (u ⟨0, by omega⟩ || u ⟨1, by omega⟩) := by
    intro u
    cases hu0 : u ⟨0, by omega⟩ <;> cases hu1 : u ⟨1, by omega⟩
    · have heq : u = fun _ => false := by
        funext ⟨j, hj⟩; match j, hj with | 0, _ => exact hu0 | 1, _ => exact hu1
      rw [heq]; exact hG00
    · have heq : u = fun j : Fin 2 => decide (j.1 = 1) := by
        funext ⟨j, hj⟩; match j, hj with | 0, _ => exact hu0 | 1, _ => exact hu1
      rw [heq]; exact hG01
    · have heq : u = fun j : Fin 2 => decide (j.1 = 0) := by
        funext ⟨j, hj⟩; match j, hj with | 0, _ => exact hu0 | 1, _ => exact hu1
      rw [heq]; exact hG10
    · have heq : u = fun _ => true := by
        funext ⟨j, hj⟩; match j, hj with | 0, _ => exact hu0 | 1, _ => exact hu1
      rw [heq]; exact hG11
  intro x
  funext i
  have h := hLP2.1 (fun j => x (j + i))
  have hlhs : piLP w Q (evolOp 1 (fun j => x (j + i))) 0 = piLP w Q (stepCfg x) i := by
    change piLP w Q (stepCfg (fun j => x (j + i))) 0 = piLP w Q (stepCfg x) i
    rw [stepCfg_shift_eq, piLP_shift_eq]; simp
  rw [hlhs, hGamma_or] at h
  rw [piLP_shift_eq] at h
  dsimp only at h
  rw [show -((1 : Nat) : Int) + i = i - 1 by omega,
      show -((1 : Nat) : Int) + 1 + ((0 : Nat) : Int) + i = i by omega,
      show -((1 : Nat) : Int) + 1 + ((1 : Nat) : Int) + i = i + 1 by omega] at h
  exact h


/-! ### Width-2 Base Case: `leftPermutive_width2_not_factor` -/

private theorem evolOp_leftmost_true (t : Nat) (u : Int → Bool) (p : Int)
    (hzero : ∀ i : Int, i < p → u i = false) (hp : u p = true) :
    (∀ i : Int, i < p - (t : Int) → evolOp t u i = false) ∧
    evolOp t u (p - (t : Int)) = true := by
  induction t with
  | zero =>
    simp only [evolOp, Int.ofNat_zero, Int.sub_zero]
    exact ⟨hzero, hp⟩
  | succ t ih =>
    obtain ⟨hz, hpt⟩ := ih
    constructor
    · intro i hi
      rw [evolOp_succ]; unfold stepCfg rule
      rw [hz (i - 1) (by omega), hz i (by omega), hz (i + 1) (by omega)]
      rfl
    · rw [evolOp_succ]; unfold stepCfg rule
      rw [hz (p - ((t + 1 : Nat) : Int) - 1) (by omega),
          hz (p - ((t + 1 : Nat) : Int)) (by omega),
          show p - ((t + 1 : Nat) : Int) + 1 = p - (t : Int) by omega,
          hpt]
      rfl

private theorem leftPermutive_width2_not_factor
    (Q : (Fin 1 → Bool) → Bool)
    (hMS : MinimalSpanLP 2 Q)
    (k : Nat) (hk : 1 ≤ k)
    (G : (Int → Bool) → (Int → Bool)) :
    ¬ (∀ x : Int → Bool, piLP 2 Q (evolOp k x) = G (piLP 2 Q x)) := by
  intro hFac
  obtain ⟨_, b, hb⟩ := hMS
  let c0 := Q (fun _ => false)
  have hQ_ne : Q (fun _ => false) ≠ Q (fun _ => true) := by
    have h1 : (fun j : Fin 1 => if h : j.1 < 0 then b ⟨j.1, h⟩ else false) = fun _ => false := by
      funext ⟨j, hj⟩; simp [show ¬ (j < 0) by omega]
    have h2 : (fun j : Fin 1 => if h : j.1 < 0 then b ⟨j.1, h⟩ else true) = fun _ => true := by
      funext ⟨j, hj⟩; simp [show ¬ (j < 0) by omega]
    rw [h1, h2] at hb; exact hb
  have hQ_eq : ∀ v : Fin 1 → Bool, Q v = xor (v ⟨0, by omega⟩) c0 := by
    intro v
    cases hv : v ⟨0, by omega⟩
    · have heq : v = fun _ => false := by
        funext ⟨j, hj⟩
        have : j = 0 := by omega
        subst this; exact hv
      rw [heq]; simp [c0]
    · have heq : v = fun _ => true := by
        funext ⟨j, hj⟩
        have : j = 0 := by omega
        subst this; exact hv
      rw [heq]
      cases hc0 : c0 <;> cases hqt : Q (fun _ => true) <;> simp_all [c0]
  have hpi_eq : ∀ (x : Int → Bool) (i : Int), piLP 2 Q x i = xor (xor (x i) (x (i + 1))) c0 := by
    intro x i; unfold piLP; rw [hQ_eq]
    have h1 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
    rw [h1]; cases x i <;> cases x (i + 1) <;> cases c0 <;> rfl
  let y : Int → Bool := fun i => decide (i ≤ (k : Int))
  let z : Int → Bool := fun i => decide ((k : Int) < i)
  have hpi_yz : piLP 2 Q y = piLP 2 Q z := by
    funext i; rw [hpi_eq, hpi_eq]
    dsimp only [y, z]
    by_cases h1 : i ≤ (k : Int) <;> by_cases h2 : i + 1 ≤ (k : Int)
    · simp [h1, h2, show ¬ ((k : Int) < i) by omega, show ¬ ((k : Int) < i + 1) by omega]
    · simp [h1, h2, show ¬ ((k : Int) < i) by omega, show (k : Int) < i + 1 by omega]
    · omega
    · simp [h1, h2, show (k : Int) < i by omega, show (k : Int) < i + 1 by omega]
  have hfy : (∀ i : Int, i < (k : Int) + 1 → stepCfg y i = false) ∧ stepCfg y ((k : Int) + 1) = true := by
    constructor
    · intro i hi; unfold stepCfg rule; dsimp only [y]
      by_cases hi2 : i + 1 ≤ (k : Int)
      · simp [show i - 1 ≤ (k : Int) by omega, show i ≤ (k : Int) by omega, hi2]
      · simp [show i - 1 ≤ (k : Int) by omega, show i ≤ (k : Int) by omega, hi2]
    · unfold stepCfg rule; dsimp only [y]
      simp only [show (k : Int) + 1 - 1 ≤ (k : Int) by omega, show ¬ ((k : Int) + 1 ≤ (k : Int)) by omega,
        show ¬ ((k : Int) + 1 + 1 ≤ (k : Int)) by omega, decide_true, decide_false]; rfl
  have hfz : (∀ i : Int, i < (k : Int) → stepCfg z i = false) ∧ stepCfg z (k : Int) = true := by
    constructor
    · intro i hi; unfold stepCfg rule; dsimp only [z]
      simp [show ¬ ((k : Int) < i - 1) by omega, show ¬ ((k : Int) < i) by omega,
        show ¬ ((k : Int) < i + 1) by omega]
    · unfold stepCfg rule; dsimp only [z]
      simp only [show ¬ ((k : Int) < (k : Int) - 1) by omega, show ¬ ((k : Int) < (k : Int)) by omega,
        show (k : Int) < (k : Int) + 1 by omega, decide_true, decide_false]; rfl
  have hk_eq : k = (k - 1) + 1 := by omega
  have hky : evolOp k y = evolOp (k - 1) (stepCfg y) := by
    rw [hk_eq]; rfl
  have hkz : evolOp k z = evolOp (k - 1) (stepCfg z) := by
    rw [hk_eq]; rfl
  have hly := evolOp_leftmost_true (k - 1) (stepCfg y) ((k : Int) + 1) hfy.1 hfy.2
  have hlz := evolOp_leftmost_true (k - 1) (stepCfg z) (k : Int) hfz.1 hfz.2
  have hy0 : evolOp k y 0 = false := by rw [hky]; exact hly.1 0 (by omega)
  have hy1 : evolOp k y 1 = false := by rw [hky]; exact hly.1 1 (by omega)
  have hz0 : evolOp k z 0 = false := by rw [hkz]; exact hlz.1 0 (by omega)
  have hz1 : evolOp k z 1 = true := by
    rw [hkz, show (1 : Int) = (k : Int) - ((k - 1 : Nat) : Int) by omega]; exact hlz.2
  have hcontra := congrFun (hFac y) 0
  rw [hpi_yz, ← hFac z] at hcontra
  rw [hpi_eq, hpi_eq, show (0 : Int) + 1 = 1 by omega, hy0, hy1, hz0, hz1] at hcontra
  cases hc0 : c0 <;> rw [hc0] at hcontra <;> cases hcontra

/-! ### Width-3 Classification Core -/

private theorem leftPermutive_width3_classification_aux
    (Q : (Fin 2 → Bool) → Bool)
    (hMS : MinimalSpanLP 3 Q)
    (k : Nat) (hk : 1 ≤ k)
    (L R : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP 3 Q (evolOp k x) = G (piLP 3 Q x)) :
    ∃ q0 : Bool, ∀ (x : Int → Bool) (i : Int), piLP 3 Q x i = xor (stepCfg x (i + 1)) q0 := by
  have hLP3 := lp3_kernel_corollary 3 k (by omega) hk Q hMS L R G hLoc hFac
  let v00 : Fin 2 → Bool := fun _ => false
  let v01 : Fin 2 → Bool := fun j => decide (j.1 = 1)
  let v10 : Fin 2 → Bool := fun j => decide (j.1 = 0)
  let v11 : Fin 2 → Bool := fun _ => true
  have hstep_triv : ∀ u1 u2 : Fin 2 → Bool, wordStep 2 u1 = wordStep 2 u2 := by
    intro u1 u2; funext ⟨j, hj⟩; omega
  have h01_10 : Q v01 = Q v10 := hLP3 v01 v10 (hstep_triv v01 v10) rfl
  have h01_11 : Q v01 = Q v11 := hLP3 v01 v11 (hstep_triv v01 v11) rfl
  have h00_01 : Q v00 ≠ Q v01 := by
    obtain ⟨_, b, hb⟩ := hMS
    have h1 : (fun j : Fin 2 => if h : j.1 < 1 then b ⟨j.1, h⟩ else false) =
        if b ⟨0, by omega⟩ then v10 else v00 := by
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ =>
        dsimp only [v10, v00]
        cases h : b ⟨0, by omega⟩
        · simp only [show (0 : Nat) < 1 by omega, dite_true, h, Bool.false_eq_true, ↓reduceIte]
        · simp only [show (0 : Nat) < 1 by omega, dite_true, h, ↓reduceIte]; rfl
      | 1, _ =>
        dsimp only [v10, v00]
        cases h : b ⟨0, by omega⟩
        · simp only [show ¬ ((1 : Nat) < 1) by omega, dite_false, Bool.false_eq_true, ↓reduceIte]
        · simp only [show ¬ ((1 : Nat) < 1) by omega, dite_false, ↓reduceIte]; rfl
    have h2 : (fun j : Fin 2 => if h : j.1 < 1 then b ⟨j.1, h⟩ else true) =
        if b ⟨0, by omega⟩ then v11 else v01 := by
      funext ⟨j, hj⟩
      match j, hj with
      | 0, _ =>
        dsimp only [v11, v01]
        cases h : b ⟨0, by omega⟩
        · simp only [show (0 : Nat) < 1 by omega, dite_true, h, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [show (0 : Nat) < 1 by omega, dite_true, h, ↓reduceIte]
      | 1, _ =>
        dsimp only [v11, v01]
        cases h : b ⟨0, by omega⟩
        · simp only [show ¬ ((1 : Nat) < 1) by omega, dite_false, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [show ¬ ((1 : Nat) < 1) by omega, dite_false, ↓reduceIte]
    rw [h1, h2] at hb
    cases h : b ⟨0, by omega⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hb; exact hb
    · simp only [h, ↓reduceIte] at hb; exact absurd (h01_10.symm.trans h01_11) hb
  refine ⟨Q v00, fun x i => ?_⟩
  unfold piLP stepCfg rule
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  have hQ_eval : Q (fun j : Fin 2 => x (i + 1 + (j.1 : Int))) =
      xor (x (i + 1) || x (i + 2)) (Q v00) := by
    have ha0 : i + 1 + ((0 : Nat) : Int) = i + 1 := by omega
    have ha1 : i + 1 + ((1 : Nat) : Int) = i + 2 := by omega
    cases hx1 : x (i + 1) <;> cases hx2 : x (i + 2)
    · have heq : (fun j : Fin 2 => x (i + 1 + (j.1 : Int))) = v00 := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => rw [ha0, hx1]
        | 1, _ => rw [ha1, hx2]
      rw [heq]; simp
    · have heq : (fun j : Fin 2 => x (i + 1 + (j.1 : Int))) = v01 := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => rw [ha0, hx1]; rfl
        | 1, _ => rw [ha1, hx2]; rfl
      rw [heq]; cases hq0 : Q v00 <;> cases hq1 : Q v01 <;> simp_all
    · have heq : (fun j : Fin 2 => x (i + 1 + (j.1 : Int))) = v10 := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => rw [ha0, hx1]; rfl
        | 1, _ => rw [ha1, hx2]; rfl
      rw [heq, ← h01_10]; cases hq0 : Q v00 <;> cases hq1 : Q v01 <;> simp_all
    · have heq : (fun j : Fin 2 => x (i + 1 + (j.1 : Int))) = v11 := by
        funext ⟨j, hj⟩; match j, hj with
        | 0, _ => rw [ha0, hx1]
        | 1, _ => rw [ha1, hx2]
      rw [heq, ← h01_11]; cases hq0 : Q v00 <;> cases hq1 : Q v01 <;> simp_all
  rw [hQ_eval]
  cases x i <;> cases (x (i + 1) || x (i + 2)) <;> cases Q v00 <;> rfl

/-! ### Constructive `liftWord` Induction Step -/

private theorem leftPermutive_liftWord_induction_step
    (w : Nat) (hw : 4 ≤ w)
    (k : Nat) (_hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (Q1 : (Fin (w - 3) → Bool) → Bool)
    (hDesc : ∀ (x : Int → Bool) (i : Int), piLP w Q x i = piLP (w - 2) Q1 (stepCfg x) (i + 1))
    (L R : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : LocalCA L R G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x)) :
    let G1 : (Int → Bool) → (Int → Bool) := fun z i => G (fun j => z (j + i)) 0
    LocalCA L R G1 ∧
    (∀ (s : Int) (z : Int → Bool), G1 (fun j => z (j + s)) = fun i => G1 z (i + s)) ∧
    (∀ y : Int → Bool, piLP (w - 2) Q1 (evolOp k y) = G1 (piLP (w - 2) Q1 y)) ∧
    MinimalSpanLP (w - 2) Q1 := by
  intro G1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- LocalCA L R G1
    intro z1 z2 hag
    dsimp only [G1]
    exact hLoc (fun j => z1 (j + 0)) (fun j => z2 (j + 0))
      (fun j hj1 hj2 => by simp only [Int.add_zero]; exact hag j hj1 hj2)
  · -- Shift-equivariance of G1
    intro s z; funext i; dsimp only [G1]
    congr 1; funext j; congr 1; omega
  · -- Factor equation for all `y : Int → Bool` via finite `liftWord`
    intro y; funext i
    let A := max k L
    let B := max k R + (w - 3)
    let n := A + B + 1
    have hA : A = max k L := rfl
    have hB : B = max k R + (w - 3) := rfl
    have hn : n = A + B + 1 := rfl
    let u : Fin n → Bool := fun j => y (i - (A : Int) + (j.1 : Int))
    let lw : Fin (n + 2) → Bool := liftWord u false false
    let x : Int → Bool := fun p =>
      if h : i - (A : Int) - 1 ≤ p ∧ p ≤ i + (B : Int) + 1 then
        lw ⟨(p - (i - (A : Int) - 1)).toNat, by omega⟩
      else false
    have hstep_agree : ∀ p : Int, i - (A : Int) ≤ p → p ≤ i + (B : Int) → stepCfg x p = y p := by
      intro p hp1 hp2
      let j := (p - (i - (A : Int))).toNat
      have hj : j < n := by omega
      have hs := congrFun (liftWord_step_eq u false false) ⟨j, hj⟩
      unfold finiteR30Step at hs
      have hxj : ∀ (d : Nat) (hd : d ≤ 2),
          x (p - 1 + (d : Int)) = lw ⟨j + d, by omega⟩ := by
        intro d hd
        dsimp only [x]
        have hcond : i - (A : Int) - 1 ≤ p - 1 + (d : Int) ∧ p - 1 + (d : Int) ≤ i + (B : Int) + 1 := by omega
        simp only [hcond, and_self, dite_true]
        congr 1; apply Fin.ext; dsimp only; omega
      have hp_eq : p = i - (A : Int) + (j : Int) := by omega
      have hx0 : x (p - 1) = lw ⟨j, by omega⟩ := by
        rw [show p - 1 = p - 1 + ((0 : Nat) : Int) by omega]; exact hxj 0 (by omega)
      have hx1 : x p = lw ⟨j + 1, by omega⟩ := by
        have h := hxj 1 (by omega)
        rwa [show p - 1 + ((1 : Nat) : Int) = p by omega] at h
      have hx2 : x (p + 1) = lw ⟨j + 2, by omega⟩ := by
        rw [show p + 1 = p - 1 + ((2 : Nat) : Int) by omega]; exact hxj 2 (by omega)
      unfold stepCfg
      rw [hx0, hx1, hx2]
      change rule (lw ⟨j, by omega⟩) (lw ⟨j + 1, by omega⟩) (lw ⟨j + 2, by omega⟩) = y p
      rw [hs]; dsimp only [u]; rw [← hp_eq]
    -- Step 1: LHS agrees with `stepCfg x`
    have hlhs : piLP (w - 2) Q1 (evolOp k y) i = piLP (w - 2) Q1 (evolOp k (stepCfg x)) i := by
      have hcone := evolOp_cone_agree k y (stepCfg x) i (i + ((w - 3 : Nat) : Int))
        (fun p hp1 hp2 => (hstep_agree p (by omega) (by omega)).symm)
      unfold piLP
      rw [hcone i (by omega) (by omega)]
      congr 1; congr 1; funext ⟨j, hj⟩
      exact hcone (i + 1 + (j : Int)) (by omega) (by omega)
    -- Step 2: Move `stepCfg` outside `evolOp k`, apply `hDesc` and `hFac` on `shiftCfg (i - 1) x`
    have hmid : piLP (w - 2) Q1 (evolOp k (stepCfg x)) i =
        G (fun j => piLP (w - 2) Q1 (stepCfg x) (j + i)) 0 := by
      rw [evolOp_step_comm]
      have h1 := hDesc (evolOp k x) (i - 1)
      rw [show i - 1 + 1 = i by omega] at h1
      rw [← h1]
      have h2 := congrFun (hFac (fun j => x (j + (i - 1)))) 0
      rw [evolOp_shift_eq, piLP_shift_eq] at h2
      dsimp only at h2
      rw [show (0 : Int) + (i - 1) = i - 1 by omega] at h2
      rw [h2]
      congr 1; funext j
      rw [piLP_shift_eq]; dsimp only
      rw [hDesc x (j + (i - 1))]
      congr 1; omega
    -- Step 3: RHS agrees with `y` via `hLoc`
    have hrhs : G (fun j => piLP (w - 2) Q1 (stepCfg x) (j + i)) 0 = G1 (piLP (w - 2) Q1 y) i := by
      dsimp only [G1]
      apply hLoc
      intro j hj1 hj2
      unfold piLP
      rw [hstep_agree (j + i) (by omega) (by omega)]
      congr 1; congr 1; funext ⟨t, ht⟩
      exact hstep_agree (j + i + 1 + (t : Int)) (by omega) (by omega)
    rw [hlhs, hmid, hrhs]
  · -- MinimalSpanLP (w - 2) Q1 via descent Part 2
    have hpi_eq_w : ∀ x i, piLP w Q x i = piLocal w (phiLP w Q) x i := by
      intro x i; unfold piLP piLocal phiLP
      simp only [show 0 < w by omega, dite_true, show i + ((0 : Nat) : Int) = i by omega]
      congr 1; congr 1; funext ⟨j, hj⟩; congr 1; omega
    have hpi_eq_w2 : ∀ x i, piLP (w - 2) Q1 x i = piLocal (w - 2) (phiLP (w - 2) Q1) x i := by
      intro x i; unfold piLP piLocal phiLP
      simp only [show 0 < w - 2 by omega, dite_true, show i + ((0 : Nat) : Int) = i by omega]
      congr 1; congr 1; funext ⟨j, hj⟩; congr 1; omega
    have hDescLoc : ∀ (x : Int → Bool) (i : Int),
        piLocal w (phiLP w Q) x i = piLocal (w - 2) (phiLP (w - 2) Q1) (stepCfg x) (i + 1) := by
      intro x i; rw [← hpi_eq_w, ← hpi_eq_w2]; exact hDesc x i
    have hMS_loc : MinimalSpan w (by omega) (phiLP w Q) := by
      obtain ⟨_, b, hb⟩ := hMS
      constructor
      · refine ⟨fun _ => false, fun j => decide (j.1 = 0), ?_, ?_⟩
        · intro j hj; dsimp only; simp [hj]
        · unfold phiLP; simp only [show 0 < w by omega, dite_true]
          have harg : (fun j : Fin (w - 1) => decide (j.1 + 1 = 0)) = fun _ => false := by
            funext ⟨j, hj⟩; simp
          rw [harg]; simp
      · refine ⟨fun j => if h0 : j.1 = 0 then false else if h1 : j.1 - 1 < w - 2 then b ⟨j.1 - 1, h1⟩ else false,
                fun j => if h0 : j.1 = 0 then false else if h1 : j.1 - 1 < w - 2 then b ⟨j.1 - 1, h1⟩ else true,
                ?_, ?_⟩
        · intro ⟨j, hj⟩ hjne
          dsimp only at hjne
          by_cases h0 : j = 0
          · simp [h0]
          · have hlt : j - 1 < w - 2 := by omega
            simp [h0, hlt]
        · unfold phiLP; simp only [show 0 < w by omega, dite_true, Bool.false_xor]
          have h1 : (fun j : Fin (w - 1) =>
              if h0 : j.1 + 1 = 0 then false else if h1 : j.1 + 1 - 1 < w - 2 then b ⟨j.1 + 1 - 1, h1⟩ else false) =
              (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) := by
            funext ⟨j, hj⟩; simp
          have h2 : (fun j : Fin (w - 1) =>
              if h0 : j.1 + 1 = 0 then false else if h1 : j.1 + 1 - 1 < w - 2 then b ⟨j.1 + 1 - 1, h1⟩ else true) =
              (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true) := by
            funext ⟨j, hj⟩; simp
          rw [h1, h2]; exact hb
    have hMS_w2 := f1_descent_preserves_minimal_span w (by omega) (phiLP w Q)
      (phiLP (w - 2) Q1) hDescLoc hMS_loc
    obtain ⟨_, u1, u2, hu_ag, hu_ne⟩ := hMS_w2
    refine ⟨by omega, fun j => u1 ⟨j.1 + 1, by omega⟩, ?_⟩
    have hu0 : u1 ⟨0, by omega⟩ = u2 ⟨0, by omega⟩ :=
      hu_ag ⟨0, by omega⟩ (by dsimp only; omega)
    unfold phiLP at hu_ne
    simp only [show 0 < w - 2 by omega, dite_true] at hu_ne
    rw [hu0] at hu_ne
    have hQ1_ne : Q1 (fun j : Fin (w - 3) => u1 ⟨j.1 + 1, by omega⟩) ≠
        Q1 (fun j : Fin (w - 3) => u2 ⟨j.1 + 1, by omega⟩) := by
      intro heq; apply hu_ne; congr 1
    have htail_ag : ∀ j : Fin (w - 3), j.1 < w - 4 → u1 ⟨j.1 + 1, by omega⟩ = u2 ⟨j.1 + 1, by omega⟩ := by
      intro ⟨j, hj⟩ hlt
      dsimp only at hlt
      exact hu_ag ⟨j + 1, by omega⟩ (by dsimp only; omega)
    have hlast_ne : u1 ⟨w - 3, by omega⟩ ≠ u2 ⟨w - 3, by omega⟩ := by
      intro heq
      apply hQ1_ne; congr 1; funext ⟨j, hj⟩
      by_cases hlt : j < w - 4
      · exact htail_ag ⟨j, hj⟩ hlt
      · have hjeq : j + 1 = w - 3 := by omega
        have hidx : (⟨j + 1, by omega⟩ : Fin (w - 2)) = ⟨w - 3, by omega⟩ := Fin.ext hjeq
        rw [hidx]; exact heq
    have hmatch : ∀ (u : Fin (w - 2) → Bool),
        (∀ j : Fin (w - 3), j.1 < w - 4 → u ⟨j.1 + 1, by omega⟩ = u1 ⟨j.1 + 1, by omega⟩) →
        (fun j : Fin (w - 3) => u ⟨j.1 + 1, by omega⟩) =
        (fun j : Fin (w - 3) => if h : j.1 < w - 4 then u1 ⟨j.1 + 1, by omega⟩ else u ⟨w - 3, by omega⟩) := by
      intro u hag; funext ⟨j, hj⟩
      by_cases hlt : j < w - 4
      · simp only [hlt, dite_true]; exact hag ⟨j, hj⟩ hlt
      · simp only [hlt, dite_false]
        congr 1; apply Fin.ext; dsimp only; omega
    have hu1_m := hmatch u1 (fun _ _ => rfl)
    have hu2_m := hmatch u2 (fun j hlt => (htail_ag j hlt).symm)
    rw [hu1_m, hu2_m] at hQ1_ne
    cases h1 : u1 ⟨w - 3, by omega⟩ <;> cases h2 : u2 ⟨w - 3, by omega⟩
    · exact absurd (by rw [h1, h2]) hlast_ne
    · simp only [h1, h2] at hQ1_ne; exact hQ1_ne
    · simp only [h1, h2] at hQ1_ne; exact Ne.symm hQ1_ne
    · exact absurd (by rw [h1, h2]) hlast_ne

/-! ### Global `F^1`-Invariance to Finite Fiber Constancy -/

private def leftZero (a0 a1 : Bool) : Nat → Bool
  | 0 => a1
  | 1 => a0
  | n + 2 => leftZero a0 a1 (n + 1) || leftZero a0 a1 n

private theorem leftZero_step (a0 a1 : Bool) (n : Nat) :
    rule (leftZero a0 a1 (n + 2)) (leftZero a0 a1 (n + 1)) (leftZero a0 a1 n) = false := by
  change xor (leftZero a0 a1 (n + 1) || leftZero a0 a1 n) (leftZero a0 a1 (n + 1) || leftZero a0 a1 n) = false
  cases (leftZero a0 a1 (n + 1) || leftZero a0 a1 n) <;> rfl

private theorem global_f1_invariance_implies_finite_fiber_const {α : Type}
    (w : Nat) (hw : 3 ≤ w)
    (Phi : (Fin w → Bool) → α)
    (hGlob : ∀ x y : Int → Bool, stepCfg x = stepCfg y → piLocal w Phi x = piLocal w Phi y) :
    ∀ (u : Fin (w - 2) → Bool) (b1 c1 b2 c2 : Bool),
      Phi (fun j => liftWord u b1 c1 ⟨j.val, by omega⟩) =
      Phi (fun j => liftWord u b2 c2 ⟨j.val, by omega⟩) := by
  have hToZero : ∀ (u : Fin (w - 2) → Bool) (b c : Bool),
      Phi (fun j => liftWord u b c ⟨j.val, by omega⟩) =
      Phi (fun j => liftWord u false false ⟨j.val, by omega⟩) := by
    intro u b c
    let w1 : Fin w → Bool := fun j => liftWord u b c ⟨j.val, by omega⟩
    let w0 : Fin w → Bool := fun j => liftWord u false false ⟨j.val, by omega⟩
    let rTailX : Nat → Bool := fun d =>
      match b, c with
      | false, false => false
      | true, true => true
      | false, true => false
      | true, false => if d = 0 then false else true
    let rTailY : Nat → Bool := fun d =>
      match b, c with
      | false, false => false
      | true, true => false
      | false, true => true
      | true, false => if d = 0 then true else false
    let x : Int → Bool := fun p =>
      if h1 : p < 0 then leftZero (w1 ⟨0, by omega⟩) (w1 ⟨1, by omega⟩) ((-p).toNat + 1)
      else if h2 : p < (w : Int) then w1 ⟨p.toNat, by omega⟩
      else rTailX (p - (w : Int)).toNat
    let y : Int → Bool := fun p =>
      if h1 : p < 0 then leftZero (w0 ⟨0, by omega⟩) (w0 ⟨1, by omega⟩) ((-p).toNat + 1)
      else if h2 : p < (w : Int) then w0 ⟨p.toNat, by omega⟩
      else rTailY (p - (w : Int)).toNat
    have hx_left : ∀ n : Nat, x (-(n : Int) + 1) = leftZero (w1 ⟨0, by omega⟩) (w1 ⟨1, by omega⟩) n := by
      intro n
      match n with
      | 0 =>
        rw [show -((0 : Nat) : Int) + 1 = 1 by omega]
        dsimp only [x]
        simp only [show ¬ ((1 : Int) < 0) by omega, show (1 : Int) < (w : Int) by omega, dite_false, dite_true]
        rfl
      | 1 =>
        rw [show -((1 : Nat) : Int) + 1 = 0 by omega]
        dsimp only [x]
        simp only [show ¬ ((0 : Int) < 0) by omega, show (0 : Int) < (w : Int) by omega, dite_false, dite_true]
        rfl
      | n' + 2 =>
        dsimp only [x]
        simp only [show -((n' + 2 : Nat) : Int) + 1 < 0 by omega, dite_true]
        congr 1
    have hy_left : ∀ n : Nat, y (-(n : Int) + 1) = leftZero (w0 ⟨0, by omega⟩) (w0 ⟨1, by omega⟩) n := by
      intro n
      match n with
      | 0 =>
        rw [show -((0 : Nat) : Int) + 1 = 1 by omega]
        dsimp only [y]
        simp only [show ¬ ((1 : Int) < 0) by omega, show (1 : Int) < (w : Int) by omega, dite_false, dite_true]
        rfl
      | 1 =>
        rw [show -((1 : Nat) : Int) + 1 = 0 by omega]
        dsimp only [y]
        simp only [show ¬ ((0 : Int) < 0) by omega, show (0 : Int) < (w : Int) by omega, dite_false, dite_true]
        rfl
      | n' + 2 =>
        dsimp only [y]
        simp only [show -((n' + 2 : Nat) : Int) + 1 < 0 by omega, dite_true]
        congr 1
    have hx_mid : ∀ (j : Nat) (hj : j < w), x (j : Int) = w1 ⟨j, hj⟩ := by
      intro j hj; dsimp only [x]
      simp only [show ¬ ((j : Int) < 0) by omega, show (j : Int) < (w : Int) by omega, dite_false, dite_true]
      rfl
    have hy_mid : ∀ (j : Nat) (hj : j < w), y (j : Int) = w0 ⟨j, hj⟩ := by
      intro j hj; dsimp only [y]
      simp only [show ¬ ((j : Int) < 0) by omega, show (j : Int) < (w : Int) by omega, dite_false, dite_true]
      rfl
    have hx_right : ∀ d : Nat, x ((w : Int) + (d : Int)) = rTailX d := by
      intro d; dsimp only [x]
      simp only [show ¬ ((w : Int) + (d : Int) < 0) by omega,
        show ¬ ((w : Int) + (d : Int) < (w : Int)) by omega, dite_false]
      congr 1; omega
    have hy_right : ∀ d : Nat, y ((w : Int) + (d : Int)) = rTailY d := by
      intro d; dsimp only [y]
      simp only [show ¬ ((w : Int) + (d : Int) < 0) by omega,
        show ¬ ((w : Int) + (d : Int) < (w : Int)) by omega, dite_false]
      congr 1; omega
    have hw1_b : w1 ⟨w - 2, by omega⟩ = b := liftWord_b_eq u b c
    have hw1_c : w1 ⟨w - 1, by omega⟩ = c := by
      dsimp only [w1]
      have hidx : (⟨w - 1, by omega⟩ : Fin ((w - 2) + 2)) = ⟨(w - 2) + 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx]; exact liftWord_c_eq u b c
    have hw0_b : w0 ⟨w - 2, by omega⟩ = false := liftWord_b_eq u false false
    have hw0_c : w0 ⟨w - 1, by omega⟩ = false := by
      dsimp only [w0]
      have hidx : (⟨w - 1, by omega⟩ : Fin ((w - 2) + 2)) = ⟨(w - 2) + 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx]; exact liftWord_c_eq u false false
    have hstep_eq : stepCfg x = stepCfg y := by
      funext p
      by_cases hp1 : p ≤ 0
      · let n := (-p).toNat
        have hpm1 : p - 1 = -((n + 2 : Nat) : Int) + 1 := by omega
        have hp0 : p = -((n + 1 : Nat) : Int) + 1 := by omega
        have hpp1 : p + 1 = -(n : Int) + 1 := by omega
        unfold stepCfg
        rw [hpp1, hpm1, hp0, hx_left (n + 2), hx_left (n + 1), hx_left n,
            hy_left (n + 2), hy_left (n + 1), hy_left n,
            leftZero_step, leftZero_step]
      · by_cases hp2 : p < (w : Int) - 1
        · let j := (p - 1).toNat
          have hj : j < w - 2 := by omega
          unfold stepCfg
          have ha3 : p + 1 = ((j + 2 : Nat) : Int) := by omega
          have ha1 : p - 1 = (j : Int) := by omega
          have ha2 : p = ((j + 1 : Nat) : Int) := by omega
          rw [ha3, ha1, ha2,
              hx_mid j (by omega), hx_mid (j + 1) (by omega), hx_mid (j + 2) (by omega),
              hy_mid j (by omega), hy_mid (j + 1) (by omega), hy_mid (j + 2) (by omega)]
          have hs1 := congrFun (liftWord_step_eq u b c) ⟨j, hj⟩
          have hs0 := congrFun (liftWord_step_eq u false false) ⟨j, hj⟩
          exact hs1.trans hs0.symm
        · by_cases hp3 : p = (w : Int) - 1
          · subst hp3
            unfold stepCfg
            have ha3 : (w : Int) - 1 + 1 = (w : Int) + ((0 : Nat) : Int) := by omega
            have ha1 : (w : Int) - 1 - 1 = ((w - 2 : Nat) : Int) := by omega
            have ha2 : (w : Int) - 1 = ((w - 1 : Nat) : Int) := by omega
            rw [ha3, ha1, ha2,
                hx_mid (w - 2) (by omega), hx_mid (w - 1) (by omega), hx_right 0,
                hy_mid (w - 2) (by omega), hy_mid (w - 1) (by omega), hy_right 0,
                hw1_b, hw1_c, hw0_b, hw0_c]
            cases b <;> cases c <;> rfl
          · by_cases hp4 : p = (w : Int)
            · subst hp4
              unfold stepCfg
              have hxm : x ((w : Int) - 1) = w1 ⟨w - 1, by omega⟩ := by
                rw [show (w : Int) - 1 = ((w - 1 : Nat) : Int) by omega]; exact hx_mid (w - 1) (by omega)
              have hx0 : x (w : Int) = rTailX 0 := by
                rw [show (w : Int) = (w : Int) + ((0 : Nat) : Int) by omega]; exact hx_right 0
              have hx1 : x ((w : Int) + 1) = rTailX 1 := hx_right 1
              have hym : y ((w : Int) - 1) = w0 ⟨w - 1, by omega⟩ := by
                rw [show (w : Int) - 1 = ((w - 1 : Nat) : Int) by omega]; exact hy_mid (w - 1) (by omega)
              have hy0 : y (w : Int) = rTailY 0 := by
                rw [show (w : Int) = (w : Int) + ((0 : Nat) : Int) by omega]; exact hy_right 0
              have hy1 : y ((w : Int) + 1) = rTailY 1 := hy_right 1
              rw [hxm, hx0, hx1, hym, hy0, hy1, hw1_c, hw0_c]
              cases b <;> cases c <;> rfl
            · let d := (p - (w : Int) - 1).toNat
              unfold stepCfg
              have ha3 : p + 1 = (w : Int) + ((d + 2 : Nat) : Int) := by omega
              have ha1 : p - 1 = (w : Int) + (d : Int) := by omega
              have ha2 : p = (w : Int) + ((d + 1 : Nat) : Int) := by omega
              rw [ha3, ha1, ha2,
                  hx_right d, hx_right (d + 1), hx_right (d + 2),
                  hy_right d, hy_right (d + 1), hy_right (d + 2)]
              cases b <;> cases c <;> cases d <;> rfl
    have hpi := congrFun (hGlob x y hstep_eq) 0
    unfold piLocal at hpi
    have hargX : (fun j : Fin w => x (0 + (j.1 : Int))) = w1 := by
      funext ⟨j, hj⟩; rw [show (0 : Int) + (j : Int) = (j : Int) by omega]; exact hx_mid j hj
    have hargY : (fun j : Fin w => y (0 + (j.1 : Int))) = w0 := by
      funext ⟨j, hj⟩; rw [show (0 : Int) + (j : Int) = (j : Int) by omega]; exact hy_mid j hj
    rw [hargX, hargY] at hpi
    exact hpi
  intro u b1 c1 b2 c2
  exact (hToZero u b1 c1).trans (hToZero u b2 c2).symm

/-! ### `F^1`-Descent Preserves Left-Permutivity -/

/-- Left-permutivity of a width-`w` local Boolean rule `Phi`. -/
private def IsLeftPermutive (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∃ (hw : 1 ≤ w),
  ∀ v1 v2 : Fin w → Bool,
    (∀ j : Fin w, j.1 ≠ 0 → v1 j = v2 j) →
    v1 ⟨0, by omega⟩ ≠ v2 ⟨0, by omega⟩ →
    Phi v1 ≠ Phi v2

private theorem f1_descent_preserves_left_permutive
    (w : Nat) (hw : 3 ≤ w)
    (Phi : (Fin w → Bool) → Bool)
    (Psi : (Fin (w - 2) → Bool) → Bool)
    (hDesc : ∀ (x : Int → Bool) (i : Int), piLocal w Phi x i = piLocal (w - 2) Psi (stepCfg x) (i + 1))
    (hLP : IsLeftPermutive w Phi) :
    IsLeftPermutive (w - 2) Psi := by
  refine ⟨by omega, ?_⟩
  intro u1 u2 hag hne0
  let z1 : Fin w → Bool := fun j => liftWord u1 false false ⟨j.val, by omega⟩
  let z2 : Fin w → Bool := fun j => liftWord u2 false false ⟨j.val, by omega⟩
  have hgo_ag : ∀ d : Nat, d ≤ w - 2 →
      liftWord.go u1 false false d = liftWord.go u2 false false d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      match d with
      | 0 => rfl
      | 1 => rfl
      | d' + 2 =>
        unfold liftWord.go
        have hlt : (w - 2) - (d' + 1) < w - 2 := by omega
        simp only [hlt, dite_true]
        rw [ih (d' + 1) (by omega) (by omega), ih d' (by omega) (by omega)]
        rw [hag ⟨(w - 2) - (d' + 1), hlt⟩ (by dsimp only; omega)]
  have hz_ag : ∀ j : Fin w, j.1 ≠ 0 → z1 j = z2 j := by
    intro ⟨j, hj⟩ hjne
    dsimp only at hjne
    dsimp only [z1, z2]; unfold liftWord
    exact hgo_ag ((w - 2) + 1 - j) (by omega)
  have hz_ne0 : z1 ⟨0, by omega⟩ ≠ z2 ⟨0, by omega⟩ := by
    dsimp only [z1, z2]; unfold liftWord
    have hd : (w - 2) + 1 - 0 = (w - 3) + 2 := by omega
    rw [hd]; unfold liftWord.go
    have hidx : (w - 2) - ((w - 3) + 1) = 0 := by omega
    have hlt : (w - 2) - ((w - 3) + 1) < w - 2 := by omega
    simp only [hlt, dite_true]
    rw [hgo_ag (w - 3 + 1) (by omega), hgo_ag (w - 3) (by omega)]
    have hfin : (⟨(w - 2) - ((w - 3) + 1), hlt⟩ : Fin (w - 2)) = ⟨0, by omega⟩ := Fin.ext hidx
    rw [hfin]
    cases h1 : u1 ⟨0, by omega⟩ <;> cases h2 : u2 ⟨0, by omega⟩ <;>
    cases (liftWord.go u2 false false (w - 3 + 1) || liftWord.go u2 false false (w - 3)) <;>
      simp_all
  have hPhi_ne : Phi z1 ≠ Phi z2 := hLP.2 z1 z2 hz_ag hz_ne0
  let ext (z : Fin w → Bool) (p : Int) : Bool :=
    if h : 0 ≤ p ∧ p < (w : Int) then z ⟨p.toNat, by omega⟩ else false
  have hext_at : ∀ z (j : Nat) (hj : j < w), ext z (j : Int) = z ⟨j, hj⟩ := by
    intro z j hj; dsimp only [ext]
    have hcond : (0 : Int) ≤ (j : Int) ∧ (j : Int) < (w : Int) := by omega
    simp only [hcond, and_self, dite_true]
    rfl
  have hext_phi : ∀ z, piLocal w Phi (ext z) 0 = Phi z := by
    intro z; unfold piLocal; congr 1; funext ⟨j, hj⟩
    rw [show (0 : Int) + (j : Int) = (j : Int) by omega]; exact hext_at z j hj
  have hext_psi : ∀ (u : Fin (w - 2) → Bool),
      piLocal (w - 2) Psi (stepCfg (ext (fun j => liftWord u false false ⟨j.val, by omega⟩))) 1 = Psi u := by
    intro u; unfold piLocal; congr 1; funext ⟨j, hj⟩
    let zu : Fin w → Bool := fun j => liftWord u false false ⟨j.val, by omega⟩
    change stepCfg (ext zu) (1 + (j : Int)) = u ⟨j, hj⟩
    unfold stepCfg
    have ha3 : 1 + (j : Int) + 1 = ((j + 2 : Nat) : Int) := by omega
    have ha1 : 1 + (j : Int) - 1 = (j : Int) := by omega
    have ha2 : 1 + (j : Int) = ((j + 1 : Nat) : Int) := by omega
    rw [ha3, ha1, ha2,
        hext_at zu j (by omega), hext_at zu (j + 1) (by omega), hext_at zu (j + 2) (by omega)]
    exact congrFun (liftWord_step_eq u false false) ⟨j, hj⟩
  have h1 := hDesc (ext z1) 0
  have h2 := hDesc (ext z2) 0
  rw [hext_phi, show (0 : Int) + 1 = 1 by omega, hext_psi u1] at h1
  rw [hext_phi, show (0 : Int) + 1 = 1 by omega, hext_psi u2] at h2
  rw [← h1, ← h2]; exact hPhi_ne



/-! ## Section 7: Public Structural Lemmas & Flagship Classification Theorems -/

/-- Rightmost-sensitive `[-k, k]` localized normal form for `piLP w Q ∘ evol · k`. -/
def LocalizedNormalForm (w k : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool) : Prop :=
  (∀ x : Int → Bool,
    piLP w Q (evol x k) 0 =
      xor (piLP w Q x (-(k : Int)))
          (Gamma0 (fun j => piLP w Q x (-(k : Int) + 1 + (j.1 : Int))))) ∧
  (∃ u : Fin (2 * k - 1) → Bool,
    Gamma0 (fun j => if h : j.1 < 2 * k - 1 then u ⟨j.1, h⟩ else false) ≠
    Gamma0 (fun j => if h : j.1 < 2 * k - 1 then u ⟨j.1, h⟩ else true))

private theorem localizedNormalForm_iff_aux (w k : Nat) (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool) :
    LocalizedNormalForm w k Q Gamma0 ↔ LocNormalForm_aux w k Q Gamma0 := by
  unfold LocalizedNormalForm LocNormalForm_aux
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun x => ?_, h2⟩
  · rw [evolOp_eq_evol]; exact h1 x
  · rw [← evolOp_eq_evol]; exact h1 x

/-- Structural lemma: every local update `G` (`OriginLocal r G`) satisfying
`piLP w Q (evol x k) = G (piLP w Q x)` localizes to `[-k, k]`, is left-permutive at `-k`, and
depends essentially on `+k`. -/
theorem leftPermutive_window_localization
    (w k : Nat) (hk : 1 ≤ k) (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x)) :
    ∃ Gamma0 : (Fin (2 * k) → Bool) → Bool, LocalizedNormalForm w k Q Gamma0 := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  obtain ⟨Gamma0, h⟩ := lp_window_localization_aux w k hk Q hMS r r G hLoc hFac'
  exact ⟨Gamma0, (localizedNormalForm_iff_aux w k Q Gamma0).mpr h⟩

/-- Structural lemma: for `w ≥ 3` and `k ≥ 1`, any local factor `piLP w Q` satisfies
`Q v1 = Q v2` whenever `wordStep (w - 1) v1 = wordStep (w - 1) v2` and
`(v1 0 || v1 1) = (v2 0 || v2 1)`. -/
theorem leftPermutive_kernel_invariance
    (w k : Nat) (hw : 3 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x))
    (v1 v2 : Fin (w - 1) → Bool)
    (hstep : wordStep (w - 1) v1 = wordStep (w - 1) v2)
    (hor : (v1 ⟨0, by omega⟩ || v1 ⟨1, by omega⟩) = (v2 ⟨0, by omega⟩ || v2 ⟨1, by omega⟩)) :
    Q v1 = Q v2 := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  exact lp3_kernel_corollary w k hw hk Q hMS r r G hLoc hFac' v1 v2 hstep hor

/-- Structural lemma: for `w ≥ 4` and `k ≥ 1`, `DeltaZero w hw Q 0^{w-3}` propagates across
`InDomainI (w - 3)` and forces `piLP w Q` to factor through one Rule 30 step (`evol · 1`). -/
theorem leftPermutive_delta_zero_forces_f1_factor
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x))
    (hd0 : DeltaZero w hw Q (fun _ => false)) :
    (∀ u : Fin (w - 3) → Bool, InDomainI (w - 3) u → DeltaZero w hw Q u) ∧
    (∀ x y : Int → Bool, evol x 1 = evol y 1 → piLP w Q x = piLP w Q y) := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  obtain ⟨h1, h2⟩ := leftPermutive_delta_zero_forces_factor_aux w k hw hk Q hMS r r G hLoc hFac' hd0
  refine ⟨h1, fun x y hxy => h2 x y ?_⟩
  rw [stepCfg_eq_evol1, stepCfg_eq_evol1]; exact hxy

/-- Structural lemma: for `w ≥ 4` and `k ≥ 1`, any local factor `piLP w Q` not factoring through
`evol · 1` lies in Case B (`¬ DeltaZero 0^{w-3} ∧ ¬ DeltaZero 1^{w-3}`). -/
theorem leftPermutive_non_f1_forces_caseB
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x))
    (hNoF1 : ¬ (∀ x y : Int → Bool, evol x 1 = evol y 1 → piLP w Q x = piLP w Q y)) :
    ¬ DeltaZero w hw Q (fun _ => false) ∧ ¬ DeltaZero w hw Q (fun _ => true) := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  have hNoF1' : ¬ (∀ x y : Int → Bool, stepCfg x = stepCfg y → piLP w Q x = piLP w Q y) := by
    intro h; apply hNoF1; intro x y hxy
    apply h; rw [stepCfg_eq_evol1, stepCfg_eq_evol1]; exact hxy
  exact leftPermutive_mixed_delta_reduced_to_allzero_allone_aux w k hw hk Q hMS r r G hLoc hFac' hNoF1'

/-- Structural lemma: under `LocalizedNormalForm` and Case B normalization
`Q 0^{w-1} = Q 1^{w-1} = false`, determines `Gamma0 0^{2k} = false`, `Gamma0 1^{2k} = true`,
and constant-fiber half-line propagation on `[s - k + 1, s + k]`. -/
theorem leftPermutive_const_fiber_halfline_law
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (hNF : LocalizedNormalForm w k Q Gamma0)
    (hQ0 : Q (fun _ => false) = false)
    (hQ1 : Q (fun _ => true) = false) :
    Gamma0 (fun _ => false) = false ∧
    Gamma0 (fun _ => true) = true ∧
    (∀ (y : Int → Bool) (s : Int),
      (∀ i : Int, s - (k : Int) + 1 ≤ i → i ≤ s + (k : Int) → piLP w Q y i = true) →
      piLP w Q (evol y k) s = !(piLP w Q y (s - (k : Int)))) ∧
    (∀ (y : Int → Bool) (s : Int),
      (∀ i : Int, s - (k : Int) + 1 ≤ i → i ≤ s + (k : Int) → piLP w Q y i = false) →
      piLP w Q (evol y k) s = piLP w Q y (s - (k : Int))) := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    leftPermutive_const_fiber_halfline_law_aux w k hw hk Q Gamma0
      ((localizedNormalForm_iff_aux w k Q Gamma0).mp hNF) hQ0 hQ1
  refine ⟨h0, h1, fun y s hwin => ?_, fun y s hwin => ?_⟩
  · rw [← evolOp_eq_evol]; exact h2 y s hwin
  · rw [← evolOp_eq_evol]; exact h3 y s hwin

/-- For `w = 3`, all lags `k ≥ 1`, any `MinimalSpanLP 3 Q`, and any local CA `G`
(`OriginLocal r G`) satisfying `piLP 3 Q (evol x k) = G (piLP 3 Q x)`,
`piLP 3 Q` is `shift_1 ∘ evol · 1` up to complement. -/
theorem leftPermutive_width3_classification
    (Q : (Fin 2 → Bool) → Bool)
    (hMS : MinimalSpanLP 3 Q)
    (k : Nat) (hk : 1 ≤ k)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP 3 Q (evol x k) = G (piLP 3 Q x)) :
    ∃ q0 : Bool, ∀ (x : Int → Bool) (i : Int), piLP 3 Q x i = xor (evol x 1 (i + 1)) q0 := by
  have hFac' : ∀ x : Int → Bool, piLP 3 Q (evolOp k x) = G (piLP 3 Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  obtain ⟨q0, hq⟩ := leftPermutive_width3_classification_aux Q hMS k hk r r G hLoc hFac'
  refine ⟨q0, fun x i => ?_⟩
  rw [← stepCfg_eq_evol1]; exact hq x i

/-- Constructive zero-König `F^1`-descent `(w, r) → (w - 2, r)` for all `w ≥ 4` and `k ≥ 1`:
if `piLP w Q` has `MinimalSpanLP w Q`, factors through `evol · 1`, and admits a local CA `G`
(`OriginLocal r G`) at lag `k`, then finite-word lifting (`liftWord`) yields
`Q1 : (Fin (w - 3) → Bool) → Bool` and a shift-equivariant `G1` of the same radius `r`
(`OriginLocal r G1`) with `MinimalSpanLP (w - 2) Q1`,
`piLP w Q x i = piLP (w - 2) Q1 (evol x 1) (i + 1)`, and
`piLP (w - 2) Q1 (evol y k) = G1 (piLP (w - 2) Q1 y)` for all `y : Int → Bool`. -/
theorem leftPermutive_f1_descent_step
    (w : Nat) (hw : 4 ≤ w)
    (k : Nat) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x))
    (hF1 : ∀ x y : Int → Bool, evol x 1 = evol y 1 → piLP w Q x = piLP w Q y) :
    ∃ Q1 : (Fin (w - 2 - 1) → Bool) → Bool,
      let G1 : (Int → Bool) → (Int → Bool) := fun z i => G (fun j => z (j + i)) 0
      (∀ (x : Int → Bool) (i : Int), piLP w Q x i = piLP (w - 2) Q1 (evol x 1) (i + 1)) ∧
      OriginLocal r G1 ∧
      (∀ (s : Int) (z : Int → Bool), G1 (fun j => z (j + s)) = fun i => G1 z (i + s)) ∧
      (∀ y : Int → Bool, piLP (w - 2) Q1 (evol y k) = G1 (piLP (w - 2) Q1 y)) ∧
      MinimalSpanLP (w - 2) Q1 := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp k x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  have hpi_eq_w : ∀ x i, piLP w Q x i = piLocal w (phiLP w Q) x i := by
    intro x i; unfold piLP piLocal phiLP
    simp only [show 0 < w by omega, dite_true, show i + ((0 : Nat) : Int) = i by omega]
    congr 1; congr 1; funext ⟨j, hj⟩; congr 1; omega
  have hGlob : ∀ x y : Int → Bool, stepCfg x = stepCfg y →
      piLocal w (phiLP w Q) x = piLocal w (phiLP w Q) y := by
    intro x y hxy
    funext i
    rw [← hpi_eq_w x i, ← hpi_eq_w y i]
    rw [stepCfg_eq_evol1, stepCfg_eq_evol1] at hxy
    exact congrFun (hF1 x y hxy) i
  have hconst := global_f1_invariance_implies_finite_fiber_const w (by omega) (phiLP w Q) hGlob
  let Psi : (Fin (w - 2) → Bool) → Bool := fun u => phiLP w Q (fun j => liftWord u false false ⟨j.val, by omega⟩)
  have hDescPsi : ∀ (x : Int → Bool) (i : Int),
      piLocal w (phiLP w Q) x i = piLocal (w - 2) Psi (stepCfg x) (i + 1) :=
    f1_descent_of_fiber_const w (by omega) (phiLP w Q) hconst
  have hLP_phi : IsLeftPermutive w (phiLP w Q) := by
    refine ⟨by omega, ?_⟩
    intro v1 v2 hagree hdiff
    unfold phiLP
    simp only [show 0 < w by omega, dite_true]
    have htail : (fun j : Fin (w - 1) => v1 ⟨j.val + 1, by omega⟩) =
        (fun j : Fin (w - 1) => v2 ⟨j.val + 1, by omega⟩) := by
      funext ⟨j, hj⟩; exact hagree ⟨j + 1, by omega⟩ (by dsimp; omega)
    rw [htail]
    cases hv1 : v1 ⟨0, by omega⟩ <;> cases hv2 : v2 ⟨0, by omega⟩ <;>
      cases Q (fun j => v2 ⟨j.val + 1, by omega⟩) <;> simp_all
  obtain ⟨_, hLP_psi⟩ :=
    f1_descent_preserves_left_permutive w (by omega) (phiLP w Q) Psi hDescPsi hLP_phi
  let Q1 : (Fin (w - 2 - 1) → Bool) → Bool :=
    fun v => Psi (fun j => if h : j.val = 0 then false else v ⟨j.val - 1, by omega⟩)
  have hPsi_eq : ∀ u : Fin (w - 2) → Bool, Psi u = phiLP (w - 2) Q1 u := by
    intro u
    unfold phiLP Q1
    simp only [show 0 < w - 2 by omega, dite_true]
    let u0 : Fin (w - 2) → Bool :=
      fun j => if h : j.val = 0 then false else u ⟨j.val, j.isLt⟩
    have hu0_arg : (fun j : Fin (w - 2) =>
        if h : j.val = 0 then false else u ⟨j.val - 1 + 1, by omega⟩) = u0 := by
      funext ⟨j, hj⟩; dsimp only [u0]
      by_cases h0 : j = 0
      · simp [h0]
      · simp [h0, show j - 1 + 1 = j by omega]
    rw [hu0_arg]
    cases hu : u ⟨0, by omega⟩
    · have heq : u = u0 := by
        funext ⟨j, hj⟩; dsimp only [u0]
        by_cases h0 : j = 0
        · subst h0; simp [hu]
        · simp [h0]
      rw [heq]; simp
    · have hdiff : Psi u ≠ Psi u0 :=
        hLP_psi u u0 (fun j hj => by dsimp only [u0]; simp [hj]) (by dsimp only [u0]; simp [hu])
      cases h1 : Psi u <;> cases h2 : Psi u0 <;> simp_all
  have hDesc : ∀ (x : Int → Bool) (i : Int), piLP w Q x i = piLP (w - 2) Q1 (stepCfg x) (i + 1) := by
    intro x i
    rw [hpi_eq_w x i, hDescPsi x i]
    unfold piLocal piLP
    rw [hPsi_eq]
    unfold phiLP
    simp only [show 0 < w - 2 by omega, dite_true, show i + 1 + ((0 : Nat) : Int) = i + 1 by omega]
    have harg : (fun j : Fin (w - 2 - 1) => stepCfg x (i + 1 + ((j.1 + 1 : Nat) : Int))) =
        (fun j : Fin (w - 2 - 1) => stepCfg x (i + 1 + 1 + (j.1 : Int))) := by
      funext ⟨j, hj⟩; congr 1; omega
    rw [harg]
  obtain ⟨hLoc1, hSh1, hFac1, hMS1⟩ :=
    leftPermutive_liftWord_induction_step w hw k hk Q hMS Q1 hDesc r r G hLoc hFac'
  exact ⟨Q1, fun x i => by rw [← stepCfg_eq_evol1]; exact hDesc x i, hLoc1, hSh1,
    fun y => by rw [← evolOp_eq_evol]; exact hFac1 y, hMS1⟩

/-- For all `w ≥ 4`, lag `k = 1`, any `MinimalSpanLP w Q` with Case B normalization
`Q 0^{w-1} = Q 1^{w-1} = false`, and any local CA `G` (`OriginLocal r G`) of arbitrary radius
satisfying `piLP w Q (evol x 1) = G (piLP w Q x)`, `piLP w Q` commutes with Rule 30 itself:
`∀ x, piLP w Q (evol x 1) = evol (piLP w Q x) 1`. -/
theorem leftPermutive_caseB_lag1_forces_r30_comm
    (w : Nat) (hw : 4 ≤ w)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hQ0 : Q (fun _ => false) = false)
    (hQ1 : Q (fun _ => true) = false)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x 1) = G (piLP w Q x)) :
    ∀ x : Int → Bool, piLP w Q (evol x 1) = evol (piLP w Q x) 1 := by
  have hFac' : ∀ x : Int → Bool, piLP w Q (evolOp 1 x) = G (piLP w Q x) := by
    intro x; rw [evolOp_eq_evol]; exact hFac x
  obtain ⟨Gamma0, hLP2⟩ := lp_window_localization_aux w 1 (by omega) Q hMS r r G hLoc hFac'
  have hLP3 := lp3_kernel_corollary w 1 (by omega) (by omega) Q hMS r r G hLoc hFac'
  intro x
  rw [← stepCfg_eq_evol1, ← stepCfg_eq_evol1]
  exact leftPermutive_caseB_lag1_forces_r30_comm_aux w hw Q Gamma0 hLP2 hLP3 hQ0 hQ1 x

/-- Private Centralizer corollary: any minimal-span left-permutive `piLP w Q` (`w ≥ 2`) that
commutes with Rule 30 has odd width `w = 2 * t + 1` (`t ≥ 1`) and equals
`fun x i => evol x t (i + t)`. -/
private theorem leftPermutive_comm_classifies
    (w : Nat) (hw : 2 ≤ w)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hComm : ∀ x : Int → Bool, piLP w Q (evol x 1) = evol (piLP w Q x) 1) :
    ∃ t : Nat, 1 ≤ t ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int), piLP w Q x i = evol x t (i + (t : Int)) := by
  have hShift : ShiftCommutes (piLP w Q) := by
    intro d x i
    unfold piLP shiftCfg
    congr 1; congr 1; funext ⟨j, hj⟩; congr 1; omega
  have hOrig : OriginLocal (w - 1) (piLP w Q) := by
    intro x y hxy
    unfold piLP
    rw [hxy 0 (by omega) (by omega)]
    congr 1; congr 1; funext ⟨j, hj⟩
    exact hxy (0 + 1 + (j : Int)) (by omega) (by omega)
  have hCommS : ∀ x : Int → Bool, piLP w Q (stepCfg x) = stepCfg (piLP w Q x) := by
    intro x; rw [stepCfg_eq_evol1, stepCfg_eq_evol1]; exact hComm x
  rcases rule30_centralizer (w - 1) (piLP w Q) hShift hOrig hCommS with hwhite | ⟨d, t, _, hform⟩
  · exfalso
    have h0 := hwhite (fun _ => false) 0
    have h1 := hwhite (flipSite 0 (fun _ => false)) 0
    have hflip : piLP w Q (flipSite 0 (fun _ => false)) 0 = !(piLP w Q (fun _ => false) 0) := by
      unfold piLP
      have htail : (fun j : Fin (w - 1) => flipSite 0 (fun _ => false) (0 + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => (fun _ => false) (0 + 1 + (j.1 : Int))) := by
        funext ⟨j, hj⟩; simp [flipSite]; omega
      rw [htail]
      simp [flipSite]
    rw [h0, h1] at hflip
    cases hflip
  · have hEq : ∀ (x : Int → Bool) (i : Int), piLP w Q x i = evol x t (i + d) := by
      intro x i
      have h := hform x i
      unfold shiftCfg at h
      rw [evolOp_eq_evol] at h
      exact h
    -- Prove d = t via leftmost essential coordinate of both sides
    have hdt : d = (t : Int) := by
      apply Classical.byContradiction
      intro hne
      by_cases hlt : d < (t : Int)
      · let x0 : Int → Bool := fun _ => false
        let x1 : Int → Bool := flipSite (d - (t : Int)) x0
        have hpi_eq : piLP w Q x1 0 = piLP w Q x0 0 := by
          unfold piLP
          have hx_at : ∀ p : Int, 0 ≤ p → x1 p = x0 p := by
            intro p hp; dsimp only [x1]; simp [flipSite]; omega
          rw [hx_at 0 (by omega)]
          congr 1; congr 1; funext ⟨j, hj⟩; exact hx_at _ (by omega)
        have hev_ne : evol x1 t d = !(evol x0 t d) :=
          evol_flip_leftmost t d
            (fun q hq1 _ => by dsimp only [x1]; simp [flipSite]; omega)
            (by dsimp only [x1]; simp [flipSite])
        have h1 := hEq x1 0
        have h0 := hEq x0 0
        rw [Int.zero_add] at h1 h0
        rw [h1, h0, hev_ne] at hpi_eq
        cases hb : evol x0 t d <;> rw [hb] at hpi_eq <;> cases hpi_eq
      · let x0 : Int → Bool := fun _ => false
        let x1 : Int → Bool := flipSite 0 x0
        have hpi_ne : piLP w Q x1 0 = !(piLP w Q x0 0) := by
          unfold piLP
          have htail : (fun j : Fin (w - 1) => x1 (0 + 1 + (j.1 : Int))) =
              (fun j : Fin (w - 1) => x0 (0 + 1 + (j.1 : Int))) := by
            funext ⟨j, hj⟩; dsimp only [x1]; simp [flipSite]; omega
          rw [htail]; dsimp only [x1]; simp [flipSite]
        have hev_eq : evol x1 t d = evol x0 t d :=
          evol_window (fun q hq1 _ => by dsimp only [x1]; simp [flipSite]; omega)
        have h1 := hEq x1 0
        have h0 := hEq x0 0
        rw [Int.zero_add] at h1 h0
        rw [h1, h0, hev_eq] at hpi_ne
        cases hb : evol x0 t d <;> rw [hb] at hpi_ne <;> cases hpi_ne
    subst hdt
    -- Prove w - 1 = 2 * t via rightmost essential coordinate of both sides
    have hle1 : w - 1 ≤ 2 * t := by
      apply Classical.byContradiction
      intro hgt
      obtain ⟨_, u, hu⟩ := hMS
      let xF : Int → Bool := fun p =>
        if h : 1 ≤ p ∧ p < (w - 1 : Int) then u ⟨(p - 1).toNat, by omega⟩ else false
      let xT : Int → Bool := flipSite ((w - 1 : Nat) : Int) xF
      have hev_eq : evol xT t (t : Int) = evol xF t (t : Int) :=
        evol_window (fun q _ hq2 => by dsimp only [xT]; simp [flipSite]; omega)
      have hpi_eq : piLP w Q xT 0 = piLP w Q xF 0 := by
        rw [hEq xT 0, hEq xF 0, Int.zero_add, hev_eq]
      have hxT0 : xT 0 = xF 0 := by dsimp only [xT]; simp [flipSite]; omega
      have hargF : (fun j : Fin (w - 1) => xF (0 + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else false) := by
        funext ⟨j, hj⟩; dsimp only [xF]
        by_cases hlt : j < w - 2
        · have hc : 1 ≤ (0 : Int) + 1 + (j : Int) ∧ (0 : Int) + 1 + (j : Int) < (w - 1 : Int) := by omega
          simp only [hc, and_self, dite_true, hlt]
          congr 1; apply Fin.ext; dsimp only; omega
        · have hc : ¬ (1 ≤ (0 : Int) + 1 + (j : Int) ∧ (0 : Int) + 1 + (j : Int) < (w - 1 : Int)) := by omega
          simp only [hc, dite_false, hlt]
      have hargT : (fun j : Fin (w - 1) => xT (0 + 1 + (j.1 : Int))) =
          (fun j : Fin (w - 1) => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else true) := by
        funext ⟨j, hj⟩; dsimp only [xT, flipSite]
        by_cases hlt : j < w - 2
        · have hne : (0 : Int) + 1 + (j : Int) ≠ ((w - 1 : Nat) : Int) := by omega
          simp only [hne, ↓reduceIte, hlt, xF]
          have hc : 1 ≤ (0 : Int) + 1 + (j : Int) ∧ (0 : Int) + 1 + (j : Int) < (w - 1 : Int) := by omega
          simp only [hc, and_self, dite_true]
          congr 1; apply Fin.ext; dsimp only; omega
        · have heq : (0 : Int) + 1 + (j : Int) = ((w - 1 : Nat) : Int) := by omega
          simp only [heq, ↓reduceIte, hlt, xF]
          have hc : ¬ (1 ≤ ((w - 1 : Nat) : Int) ∧ ((w - 1 : Nat) : Int) < (w - 1 : Int)) := by omega
          simp only [hc, dite_false, Bool.not_false]
      unfold piLP at hpi_eq
      rw [hxT0, hargF, hargT] at hpi_eq
      apply hu
      cases xF 0 <;> cases h1 : Q (fun j => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else false) <;>
        cases h2 : Q (fun j => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else true) <;> simp_all
    have hle2 : 2 * t ≤ w - 1 := by
      apply Classical.byContradiction
      intro hgt
      let x0 : Int → Bool := fun _ => false
      let x1 : Int → Bool := flipSite ((2 * t : Nat) : Int) x0
      have hpi_eq : piLP w Q x1 0 = piLP w Q x0 0 := by
        unfold piLP
        have hx_at : ∀ p : Int, p ≤ ((w - 1 : Nat) : Int) → x1 p = x0 p := by
          intro p hp; dsimp only [x1]; simp [flipSite]; omega
        rw [hx_at 0 (by omega)]
        congr 1; congr 1; funext ⟨j, hj⟩; exact hx_at _ (by omega)
      have hL2 := lemma_L2_flip_left_diag t ((2 * t : Nat) : Int) x0
        (fun r _ => by rw [evolOp_eq_evol]; exact evol_const_false r _)
      have hev_ne : evol x1 t (t : Int) = !(evol x0 t (t : Int)) := by
        have h := hL2.1
        rw [evolOp_eq_evol, evolOp_eq_evol, show ((2 * t : Nat) : Int) - (t : Int) = (t : Int) by omega] at h
        exact h
      have h1 := hEq x1 0
      have h0 := hEq x0 0
      rw [Int.zero_add] at h1 h0
      rw [h1, h0, hev_ne] at hpi_eq
      cases hb : evol x0 t (t : Int) <;> rw [hb] at hpi_eq <;> cases hpi_eq
    exact ⟨t, by omega, by omega, hEq⟩

/-- Complete all-width (`w ≥ 2`, both even and odd) lag-1 classification of minimal-span
left-permutive Boolean local factors of Rule 30: for every `w ≥ 2`, every `MinimalSpanLP w Q`,
and every local CA `G` (`OriginLocal r G`) of arbitrary radius `r`,
if `∀ x, piLP w Q (evol x 1) = G (piLP w Q x)`, then `w` is odd (`w = 2 * t + 1` with `t ≥ 1`)
and `∃ q0 : Bool, ∀ x i, piLP w Q x i = xor (evol x t (i + t)) q0`. -/
theorem leftPermutive_lag1_classification
    (w : Nat) (hw : 2 ≤ w) :
    ∀ (Q : (Fin (w - 1) → Bool) → Bool),
      MinimalSpanLP w Q →
      ∀ (r : Nat) (G : (Int → Bool) → (Int → Bool)),
        OriginLocal r G →
        (∀ x : Int → Bool, piLP w Q (evol x 1) = G (piLP w Q x)) →
        ∃ (t : Nat) (q0 : Bool), 1 ≤ t ∧ w = 2 * t + 1 ∧
          ∀ (x : Int → Bool) (i : Int), piLP w Q x i = xor (evol x t (i + (t : Int))) q0 := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro Q hMS r G hLoc hFac
    by_cases hw2 : w = 2
    · subst hw2
      have hFac' : ∀ x : Int → Bool, piLP 2 Q (evolOp 1 x) = G (piLP 2 Q x) := by
        intro x; rw [evolOp_eq_evol]; exact hFac x
      exact False.elim (leftPermutive_width2_not_factor Q hMS 1 (by omega) G hFac')
    · by_cases hw3 : w = 3
      · subst hw3
        obtain ⟨q0, hq⟩ := leftPermutive_width3_classification Q hMS 1 (by omega) r G hLoc hFac
        exact ⟨1, q0, by omega, by omega, hq⟩
      · have hw4 : 4 ≤ w := by omega
        let q0 : Bool := Q (fun _ => false)
        let Q' : (Fin (w - 1) → Bool) → Bool := fun v => xor (Q v) q0
        let G' : (Int → Bool) → (Int → Bool) := fun z i => xor (G (fun j => xor (z j) q0) i) q0
        have hpi' : ∀ x i, piLP w Q' x i = xor (piLP w Q x i) q0 := by
          intro x i; unfold piLP Q'
          cases x i <;> cases Q (fun j => x (i + 1 + (j.1 : Int))) <;> cases q0 <;> rfl
        have hQ'0 : Q' (fun _ => false) = false := by
          dsimp only [Q', q0]; cases Q (fun _ => false) <;> rfl
        have hMS' : MinimalSpanLP w Q' := by
          obtain ⟨h2, u, hu⟩ := hMS
          refine ⟨h2, u, ?_⟩
          dsimp only [Q']
          intro heq; apply hu
          cases h1 : Q (fun j => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else false) <;>
            cases h2' : Q (fun j => if h : j.1 < w - 2 then u ⟨j.1, h⟩ else true) <;>
            cases q0 <;> simp_all
        have hLoc' : OriginLocal r G' := by
          intro z1 z2 hag
          dsimp only [G']
          congr 1
          exact hLoc _ _ (fun j hj1 hj2 => by rw [hag j hj1 hj2])
        have hFac' : ∀ x : Int → Bool, piLP w Q' (evol x 1) = G' (piLP w Q' x) := by
          intro x; funext i
          rw [hpi']
          dsimp only [G']
          have hcancel : (fun j => xor (piLP w Q' x j) q0) = piLP w Q x := by
            funext j; rw [hpi']
            cases piLP w Q x j <;> cases q0 <;> rfl
          rw [hcancel, ← congrFun (hFac x) i]
        cases hQ'1 : Q' (fun _ => true) with
        | false =>
          have hComm := leftPermutive_caseB_lag1_forces_r30_comm w hw4 Q' hMS' hQ'0 hQ'1 r G' hLoc' hFac'
          obtain ⟨t, ht1, hwt, heq⟩ := leftPermutive_comm_classifies w hw Q' hMS' hComm
          refine ⟨t, q0, ht1, hwt, fun x i => ?_⟩
          have hp := hpi' x i
          rw [heq x i] at hp
          cases ha : piLP w Q x i <;> cases hb : evol x t (i + (t : Int)) <;> cases hq : q0 <;>
            simp [ha, hb, hq] at hp ⊢
        | true =>
          have hLP3 := leftPermutive_kernel_invariance w 1 (by omega) (by omega) Q' hMS' r G' hLoc' hFac'
          have hd0 : DeltaZero w hw4 Q' (fun _ => false) := by
            intro v0 v1 hv00 hv01 hv1 hw0 hw1
            have hstep0 : wordStep (w - 1) v0 = wordStep (w - 1) (fun _ => false) := by
              funext ⟨j, hj⟩; rw [hw0 ⟨j, hj⟩]; unfold wordStep rule; rfl
            have hstep1 : wordStep (w - 1) v1 = wordStep (w - 1) (fun _ => true) := by
              funext ⟨j, hj⟩; rw [hw1 ⟨j, hj⟩]; unfold wordStep rule; rfl
            have hq_v0 : Q' v0 = false := by
              rw [hLP3 v0 (fun _ => false) hstep0 (by rw [hv00, hv01]), hQ'0]
            have hq_v1 : Q' v1 = true := by
              rw [hLP3 v1 (fun _ => true) hstep1 (by rw [hv1]; rfl), hQ'1]
            rw [hq_v0, hq_v1]; decide
          have hF1 := (leftPermutive_delta_zero_forces_f1_factor w 1 hw4 (by omega) Q' hMS' r G' hLoc' hFac' hd0).2
          obtain ⟨Q1, hDesc, hLoc1, _, hFac1, hMS1⟩ :=
            leftPermutive_f1_descent_step w hw4 1 (by omega) Q' hMS' r G' hLoc' hFac' hF1
          obtain ⟨t', q1, ht'1, hwt', heq'⟩ :=
            ih (w - 2) (by omega) (by omega) Q1 hMS1 r (fun z i => G' (fun j => z (j + i)) 0) hLoc1 hFac1
          refine ⟨t' + 1, xor q1 q0, by omega, by omega, fun x i => ?_⟩
          have hp := hpi' x i
          rw [hDesc x i, heq' (evol x 1) (i + 1)] at hp
          have hev_add : evol (evol x 1) t' (i + 1 + (t' : Int)) = evol x (t' + 1) (i + ((t' + 1 : Nat) : Int)) := by
            rw [← evolOp_eq_evol, ← evolOp_eq_evol, ← evolOp_eq_evol]
            have h1 := congrFun (evolOp_add 1 t' x) (i + 1 + (t' : Int))
            rw [show 1 + t' = t' + 1 by omega] at h1
            rw [← h1]
            congr 1; omega
          rw [hev_add] at hp
          revert hp
          cases piLP w Q x i <;> cases evol x (t' + 1) (i + ((t' + 1 : Nat) : Int)) <;>
            cases q1 <;> cases q0 <;> decide

/-- Immediate corollary of `leftPermutive_lag1_classification`: no even-width (`w = 2 * r ≥ 2`)
minimal-span left-permutive observation admits any local update `G` (`OriginLocal rad G`) at lag `k = 1`. -/
theorem leftPermutive_even_width_lag1_impossible
    (r : Nat) (hr : 1 ≤ r)
    (Q : (Fin (2 * r - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP (2 * r) Q)
    (rad : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal rad G) :
    ¬ (∀ x : Int → Bool, piLP (2 * r) Q (evol x 1) = G (piLP (2 * r) Q x)) := by
  intro hFac
  obtain ⟨t, _, _, hodd, _⟩ :=
    leftPermutive_lag1_classification (2 * r) (by omega) Q hMS rad G hLoc hFac
  omega

end Ruliology.CellularAutomata.Rule30LeftPermutiveFactors
