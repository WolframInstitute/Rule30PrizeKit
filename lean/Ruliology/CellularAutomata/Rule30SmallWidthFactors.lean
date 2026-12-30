module

public import Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
public import Ruliology.CellularAutomata.Rule30CubicFactors

/-!
# Small-width local Boolean factors of Rule 30 and composite asymmetry

Extends `Rule30QuadraticFactors`, `Rule30PermutiveFactors`, `Rule30FactorBalanceAndSurjectivity`,
and `Rule30CubicFactors` with:

1. Dihedral cubic reversible family on width `3 * s + 1` (`pattDihedralRule`, `pattDihedralInv`,
   `pattDihedral_involutive_shift`, `pattDihedral_cubic_non_iterate_factor`,
   `pattDihedral_eight_distinct`): eight distinct minimal-span ANF degree-3 reversible local
   factors of `evol · k` for every spacing `s ≥ 1` and lag `k ≥ 1`, none left-permutive and none
   equal to a shifted Rule 30 iterate.
2. Composite asymmetry with one Rule 30 step: post-composing `pattRule s q0` with a shifted
   one-step Rule 30 iterate yields a minimal-span non-reversible, non-left-permutive, non-iterate
   local factor at every lag (`pattAfterStep`, `pattAfterStep_non_reversible_non_iterate_factor`),
   whereas pre-composing gives a width-5 minimal-span cubic left-closing rule that is not a factor
   at any positive lag (`stepAfterPatt1`, `stepAfterPatt1_composite_not_factor`,
   `local_factors_not_closed_under_comp`).
3. All-lag classification for widths `1 ≤ w ≤ 4` with no degree or permutivity assumption
   (`width_le_three_all_lag_factor_classification`, `width_four_nonpermutive_exact_iff`,
   `width_four_all_lag_factor_classification`, `small_width_all_lag_factor_classification`): the
   minimal-span local Boolean factors of `evol · k` (`k ≥ 1`) are the width-1 projections, the
   width-3 shifted one-step iterates, and the eight width-4 dihedral cubic reversible rules.

These statements concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SmallWidthFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule allLists mem_allLists length_allLists)
open Ruliology.CellularAutomata.Rule30FiniteRoots (allLists_nodup length_of_mem_allLists)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg ShiftCommutes OriginLocal)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
  (Row strip place Same jump Exact Nonconstant length_strip get_strip)
open Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
  (obsWord fiberCount local_factor_uniform_cylinder_balance)
open Ruliology.CellularAutomata.Rule30PermutiveFactors
  (IsLeftPermutive IsRightPermutive permutive_all_lag_classification
   shifted_iterate_is_local_factor)
open Ruliology.CellularAutomata.Rule30QuadraticFactors
  (flipAtFin boolDeriv HasDegreeAtMostTwo flipAtFin_comm boolDeriv_comm
   quadratic_all_width_all_lag_factor_classification)
open Ruliology.CellularAutomata.Rule30CubicFactors
  (iterBoolDeriv HasDegreeAtMost reversible_is_local_factor reversible_comp_local_factor
   pattRule pattInv patt_cubic_non_iterate_factor evolRule
   boolDeriv_xor iterBoolDeriv_xor iterBoolDeriv_const iterBoolDeriv_xor_const
   iterBoolDeriv_zero_of_indep piB_one_shiftCommutes piB_one_originLocal)

/-! ## Section 1: Private local-rule and derivative helpers -/

/-- Relates `PiB 1 Phi` at site `i` to evaluating `Phi` on the strip starting at `i`. -/
theorem piB_one_eq_ruleList {w : Nat} (Phi : (Fin w → Bool) → Bool)
    (x : Row) (i : Int) :
    Phi (fun j => (strip x (i * (1 : Nat)) w).getD j.val false) = PiB 1 Phi x i := by
  unfold PiB
  congr 1; funext j
  have hlen : j.val < (strip x (i * (1 : Nat)) w).length := by
    rw [length_strip]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      get_strip x (i * (1 : Nat)) w j.val hlen]
  congr 1; omega

/-- Every shift-commuting local factor `G` of `evol · k` through `PiB 1 Phi` yields `Exact 1 w k d Phi`. -/
theorem exact_of_local_factor {w k r : Nat} (Phi : (Fin w → Bool) → Bool)
    (G : (Int → Bool) → (Int → Bool)) (_hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    Exact 1 w k 0 (fun l => Phi (fun j => l.getD j.val false)) := by
  intro x y hSame i
  have hpi : PiB 1 Phi x = PiB 1 Phi y := by
    funext q
    rw [← piB_one_eq_ruleList Phi x q, ← piB_one_eq_ruleList Phi y q]
    exact hSame q
  have hjump : ∀ z : Row, jump k 0 z = evol z k := fun z => funext fun q => by
    unfold jump; rw [Int.add_zero]
  rw [hjump x, hjump y]
  dsimp only
  rw [piB_one_eq_ruleList Phi (evol x k) i,
      piB_one_eq_ruleList Phi (evol y k) i, hFac x, hFac y, hpi]

/-! ## Section 2: Eight-rule dihedral cubic reversible family -/

/-- Dihedral cubic reversible local rule of spacing `s` on width `3 * s + 1`, indexed by reversal
`rev`, bit conjugation `conj`, and Boolean offset `q0`. At `rev = false` and `conj = false` this
coincides with `Rule30CubicFactors.pattRule s q0`. -/
def pattDihedralRule (s : Nat) (rev conj q0 : Bool) (u : Fin (3 * s + 1) → Bool) : Bool :=
  let tap := if rev then u ⟨2 * s, by omega⟩ else u ⟨s, by omega⟩
  let mid := if rev then u ⟨s, by omega⟩ else u ⟨2 * s, by omega⟩
  let gate :=
    (xor (u ⟨0, by omega⟩) conj) && !(xor mid conj) && (xor (u ⟨3 * s, by omega⟩) conj)
  xor (xor tap gate) q0

/-- Explicit two-sided local inverse of `PiB 1 (pattDihedralRule s rev conj q0)`, shifting left by
`4 * s` when `rev = true` and by `2 * s` when `rev = false`. -/
def pattDihedralInv (s : Nat) (rev conj q0 : Bool) (y : Int → Bool) (i : Int) : Bool :=
  PiB 1 (pattDihedralRule s rev conj false) (fun j => xor (y j) q0)
    (i - if rev then (4 * s : Int) else (2 * s : Int))

private theorem pattDihedral_bool_id (rev conj a b c d e f h : Bool) :
    let tap := fun x1 x2 => if rev then x2 else x1
    let mid := fun x1 x2 => if rev then x1 else x2
    let gate := fun x0 x1 x2 x3 =>
      (xor x0 conj) && !(xor (mid x1 x2) conj) && (xor x3 conj)
    let g := fun x0 x1 x2 x3 => xor (tap x1 x2) (gate x0 x1 x2 x3)
    g (g a b c d) (g b c d e) (g c d e f) (g d e f h) = if rev then e else c := by
  cases rev <;> cases conj <;> cases a <;> cases b <;> cases c <;>
    cases d <;> cases e <;> cases f <;> cases h <;> rfl

/-- For `q0 = false`, `PiB 1 (pattDihedralRule s rev conj false)` is involutive up to spatial shift
`4 * s` when `rev = true` and `2 * s` when `rev = false`. -/
theorem pattDihedral_involutive_shift (s : Nat) (rev conj : Bool) (x : Int → Bool) (i : Int) :
    PiB 1 (pattDihedralRule s rev conj false) (PiB 1 (pattDihedralRule s rev conj false) x) i =
      x (i + if rev then (4 * s : Int) else (2 * s : Int)) := by
  have hpi : ∀ (z : Int → Bool) (p : Int),
      PiB 1 (pattDihedralRule s rev conj false) z p =
        let x0 := z p
        let x1 := z (p + (s : Int))
        let x2 := z (p + (2 * s : Int))
        let x3 := z (p + (3 * s : Int))
        let tap := if rev then x2 else x1
        let mid := if rev then x1 else x2
        xor tap ((xor x0 conj) && !(xor mid conj) && (xor x3 conj)) := by
    intro z p
    unfold PiB pattDihedralRule
    dsimp only
    rw [Bool.xor_false]
    have e0 : ((1 : Nat) : Int) * p + ((0 : Nat) : Int) = p := by omega
    have e1 : ((1 : Nat) : Int) * p + ((s : Nat) : Int) = p + (s : Int) := by omega
    have e2 : ((1 : Nat) : Int) * p + ((2 * s : Nat) : Int) = p + (2 * s : Int) := by omega
    have e3 : ((1 : Nat) : Int) * p + ((3 * s : Nat) : Int) = p + (3 * s : Int) := by omega
    rw [e0, e1, e2, e3]
  rw [hpi, hpi, hpi, hpi, hpi]
  have h1 : i + (s : Int) + (s : Int) = i + (2 * s : Int) := by omega
  have h2 : i + (s : Int) + (2 * s : Int) = i + (3 * s : Int) := by omega
  have h3 : i + (s : Int) + (3 * s : Int) = i + (4 * s : Int) := by omega
  have h4 : i + (2 * s : Int) + (s : Int) = i + (3 * s : Int) := by omega
  have h5 : i + (2 * s : Int) + (2 * s : Int) = i + (4 * s : Int) := by omega
  have h6 : i + (2 * s : Int) + (3 * s : Int) = i + (5 * s : Int) := by omega
  have h7 : i + (3 * s : Int) + (s : Int) = i + (4 * s : Int) := by omega
  have h8 : i + (3 * s : Int) + (2 * s : Int) = i + (5 * s : Int) := by omega
  have h9 : i + (3 * s : Int) + (3 * s : Int) = i + (6 * s : Int) := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hid := pattDihedral_bool_id rev conj
    (x i) (x (i + (s : Int))) (x (i + (2 * s : Int)))
    (x (i + (3 * s : Int))) (x (i + (4 * s : Int)))
    (x (i + (5 * s : Int))) (x (i + (6 * s : Int)))
  cases rev <;> simpa using hid

private theorem pattDihedralInv_shiftCommutes (s : Nat) (rev conj q0 : Bool) :
    ShiftCommutes (pattDihedralInv s rev conj q0) := by
  intro d y i
  unfold pattDihedralInv shiftCfg PiB
  congr 1; funext j; dsimp only; congr 1; congr 1; cases rev <;> simp <;> omega

private theorem pattDihedralInv_originLocal (s : Nat) (rev conj q0 : Bool) :
    OriginLocal (if rev then 4 * s else 2 * s) (pattDihedralInv s rev conj q0) := by
  intro y1 y2 hag
  unfold pattDihedralInv PiB
  congr 1; funext j; dsimp only
  have hlt := j.isLt
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hag ⊢
  · rw [hag (((1 : Nat) : Int) * (0 - (2 * s : Int)) + (j.val : Int)) (by omega) (by omega)]
  · rw [hag (((1 : Nat) : Int) * (0 - (4 * s : Int)) + (j.val : Int)) (by omega) (by omega)]

private theorem pattDihedral_left_inv (s : Nat) (rev conj q0 : Bool) (x : Int → Bool) :
    pattDihedralInv s rev conj q0 (PiB 1 (pattDihedralRule s rev conj q0) x) = x := by
  funext i
  unfold pattDihedralInv
  have hcancel :
      (fun j : Int => xor (PiB 1 (pattDihedralRule s rev conj q0) x j) q0) =
        PiB 1 (pattDihedralRule s rev conj false) x := by
    funext j
    unfold PiB pattDihedralRule
    dsimp only
    rw [Bool.xor_false]
    cases q0 <;>
      cases (xor (if rev then x (((1 : Nat) : Int) * j + ((2 * s : Nat) : Int))
                  else x (((1 : Nat) : Int) * j + ((s : Nat) : Int)))
        (xor (x (((1 : Nat) : Int) * j + ((0 : Nat) : Int))) conj &&
          !xor (if rev then x (((1 : Nat) : Int) * j + ((s : Nat) : Int))
                else x (((1 : Nat) : Int) * j + ((2 * s : Nat) : Int))) conj &&
          xor (x (((1 : Nat) : Int) * j + ((3 * s : Nat) : Int))) conj)) <;> rfl
  rw [hcancel, pattDihedral_involutive_shift s rev conj x]
  cases rev <;> (congr 1; simp)

private theorem pattDihedral_right_inv (s : Nat) (rev conj q0 : Bool) (y : Int → Bool) :
    PiB 1 (pattDihedralRule s rev conj q0) (pattDihedralInv s rev conj q0 y) = y := by
  funext i
  have hq : PiB 1 (pattDihedralRule s rev conj q0) (pattDihedralInv s rev conj q0 y) i =
      xor (PiB 1 (pattDihedralRule s rev conj false) (pattDihedralInv s rev conj q0 y) i) q0 := by
    unfold PiB pattDihedralRule; dsimp only; rw [Bool.xor_false]
  rw [hq]
  let sh : Int := if rev then (4 * s : Int) else (2 * s : Int)
  have hsh : pattDihedralInv s rev conj q0 y =
      shiftCfg (-sh) (PiB 1 (pattDihedralRule s rev conj false) (fun j => xor (y j) q0)) := by
    funext j; unfold pattDihedralInv shiftCfg; dsimp only [sh]; congr 1
  rw [hsh, piB_one_shiftCommutes (pattDihedralRule s rev conj false) (-sh) _ i]
  unfold shiftCfg
  rw [pattDihedral_involutive_shift s rev conj (fun j => xor (y j) q0) (i + -sh)]
  have hidx : i + -sh + (if rev then (4 * s : Int) else (2 * s : Int)) = i := by
    dsimp only [sh]; cases rev <;> simp <;> omega
  rw [hidx]
  cases y i <;> cases q0 <;> rfl

private theorem pattDihedral_minimalSpan (s : Nat) (hs : 1 ≤ s) (rev conj q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattDihedralRule s rev conj q0) := by
  constructor
  · refine ⟨fun j => xor (decide (j.val = 3 * s)) conj,
            fun j => xor (decide (j.val = 0 ∨ j.val = 3 * s)) conj,
            fun j hj => by simp [hj], ?_⟩
    unfold pattDihedralRule
    dsimp only
    have xself : ∀ b : Bool, xor (xor b conj) conj = b := by intro b; cases b <;> cases conj <;> rfl
    simp only [xself, show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.and_true]
    cases rev <;> cases conj <;> cases q0 <;> decide
  · refine ⟨fun j => xor (decide (j.val = 0)) conj,
            fun j => xor (decide (j.val = 0 ∨ j.val = 3 * s)) conj,
            fun j hj => by
              have hne : j.val ≠ 3 * s := by omega
              simp [hne], ?_⟩
    unfold pattDihedralRule
    dsimp only
    have xself : ∀ b : Bool, xor (xor b conj) conj = b := by intro b; cases b <;> cases conj <;> rfl
    simp only [xself, show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega, show 3 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.and_true,
               Bool.and_false]
    cases rev <;> cases conj <;> cases q0 <;> decide

private theorem pattDihedral_degree_le_three (s : Nat) (rev conj q0 : Bool) :
    HasDegreeAtMost 3 (3 * s + 1) (pattDihedralRule s rev conj q0) := by
  intro coords hd hlen u
  have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  unfold pattDihedralRule
  dsimp only
  rw [iterBoolDeriv_xor_const (3 * s + 1) coords hne _ q0 u, iterBoolDeriv_xor (3 * s + 1) coords]
  let ptap : Fin (3 * s + 1) := if rev then ⟨2 * s, by omega⟩ else ⟨s, by omega⟩
  let pmid : Fin (3 * s + 1) := if rev then ⟨s, by omega⟩ else ⟨2 * s, by omega⟩
  let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
  let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
  have hlin : iterBoolDeriv (3 * s + 1) coords (fun v => v ptap) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, _⟩
      have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
      have hpick : ∃ k ∈ (a :: b :: rest), k ≠ ptap := by
        by_cases hap : a = ptap
        · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), fun hb => hab (hap.trans hb.symm)⟩
        · exact ⟨a, List.mem_cons_self .., hap⟩
      obtain ⟨k, hkmem, hkne⟩ := hpick
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: rest) _ k hkmem
        (fun v => by unfold flipAtFin; simp [Ne.symm hkne]) u
  have hcub : iterBoolDeriv (3 * s + 1) coords
      (fun v => xor (v p0) conj && !(xor (v pmid) conj) && xor (v p3) conj) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, hd3⟩
      rcases hd3 with _ | ⟨hc, _⟩
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have had : a ≠ d := fun h => ha (by simp [h])
      have hbc : b ≠ c := fun h => hb (by simp [h])
      have hbd : b ≠ d := fun h => hb (by simp [h])
      have hcd : c ≠ d := fun h => hc (by simp [h])
      have hout : ∃ k ∈ [a, b, c, d], k ≠ p0 ∧ k ≠ pmid ∧ k ≠ p3 := by
        apply Classical.byContradiction
        intro hno
        have hin : ∀ x ∈ [a, b, c, d], x = p0 ∨ x = pmid ∨ x = p3 := by
          intro x hx
          apply Classical.byContradiction
          intro hnot
          apply hno
          exact ⟨x, hx, fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
                        fun h => hnot (Or.inr (Or.inr h))⟩
        rcases hin a (by simp) with h0 | h0 | h0 <;>
        rcases hin b (by simp) with h1 | h1 | h1 <;>
        rcases hin c (by simp) with h2 | h2 | h2 <;>
        rcases hin d (by simp) with h3 | h3 | h3 <;>
        first | exact hab (h0.trans h1.symm) | exact hac (h0.trans h2.symm) |
                exact had (h0.trans h3.symm) | exact hbc (h1.trans h2.symm) |
                exact hbd (h1.trans h3.symm) | exact hcd (h2.trans h3.symm)
      obtain ⟨k, hk4, hk0, hkm, hk3⟩ := hout
      have hkmem : k ∈ a :: b :: c :: d :: rest := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk4
        rcases hk4 with rfl | rfl | rfl | rfl <;> simp
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: c :: d :: rest) _ k hkmem
        (fun v => by
          dsimp only [flipAtFin]
          rw [ite_eq_right (Ne.symm hk0), ite_eq_right (Ne.symm hkm), ite_eq_right (Ne.symm hk3)]) u
  have hlin' : iterBoolDeriv (3 * s + 1) coords
      (fun v => if rev then v ⟨2 * s, by omega⟩ else v ⟨s, by omega⟩) u = false := by
    cases rev <;> simpa [ptap] using hlin
  have hcub' : iterBoolDeriv (3 * s + 1) coords
      (fun v => xor (v ⟨0, by omega⟩) conj &&
        !xor (if rev then v ⟨s, by omega⟩ else v ⟨2 * s, by omega⟩) conj &&
        xor (v ⟨3 * s, by omega⟩) conj) u = false := by
    cases rev <;> simpa [p0, pmid, p3] using hcub
  rw [hlin', hcub']
  rfl

private theorem pattDihedral_not_degree_le_two (s : Nat) (hs : 1 ≤ s) (rev conj q0 : Bool) :
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattDihedralRule s rev conj q0) := by
  intro hDeg
  let ptap : Fin (3 * s + 1) := if rev then ⟨2 * s, by omega⟩ else ⟨s, by omega⟩
  let pmid : Fin (3 * s + 1) := if rev then ⟨s, by omega⟩ else ⟨2 * s, by omega⟩
  let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
  let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
  have hlt1 : p0.val < pmid.val := by dsimp only [p0, pmid]; cases rev <;> simp <;> omega
  have hlt2 : pmid.val < p3.val := by dsimp only [pmid, p3]; cases rev <;> simp <;> omega
  have h0 := hDeg p0 pmid p3 hlt1 hlt2 (fun _ => conj)
  change iterBoolDeriv (3 * s + 1) [p0, pmid, p3]
    (pattDihedralRule s rev conj q0) (fun _ => conj) = false at h0
  have hne0t : p0 ≠ ptap := fun h => by
    have := congrArg Fin.val h; dsimp only [p0, ptap] at this; cases rev <;> simp at this <;> omega
  have hne0m : p0 ≠ pmid := fun h => by have := congrArg Fin.val h; omega
  have hne03 : p0 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
  have hnem3 : pmid ≠ p3 := fun h => by have := congrArg Fin.val h; omega
  have hfn : pattDihedralRule s rev conj q0 =
      fun v => xor (xor (v ptap) (xor (v p0) conj && !(xor (v pmid) conj) && xor (v p3) conj)) q0 := by
    funext v; unfold pattDihedralRule; dsimp only [ptap, pmid, p0, p3]; cases rev <;> rfl
  rw [hfn, iterBoolDeriv_xor_const (3 * s + 1) [p0, pmid, p3] (by simp) _ q0,
      iterBoolDeriv_xor (3 * s + 1) [p0, pmid, p3]] at h0
  have hlin : iterBoolDeriv (3 * s + 1) [p0, pmid, p3] (fun v => v ptap) (fun _ => conj) = false :=
    iterBoolDeriv_zero_of_indep (3 * s + 1) [p0, pmid, p3] _ p0 (List.mem_cons_self ..)
      (fun v => by unfold flipAtFin; simp [Ne.symm hne0t]) (fun _ => conj)
  rw [hlin, Bool.false_xor] at h0
  change boolDeriv (3 * s + 1) p0 (boolDeriv (3 * s + 1) pmid (boolDeriv (3 * s + 1) p3
    (fun v => xor (v p0) conj && !(xor (v pmid) conj) && xor (v p3) conj)))
    (fun _ => conj) = false at h0
  unfold boolDeriv flipAtFin at h0
  simp only [hne0m, hne03, hnem3, Ne.symm hne0m, Ne.symm hne03, Ne.symm hnem3, ↓reduceIte] at h0
  cases conj <;> simp at h0

private theorem pattDihedral_not_leftPermutive (s : Nat) (hs : 1 ≤ s) (rev conj q0 : Bool) :
    ¬ IsLeftPermutive (3 * s + 1) (pattDihedralRule s rev conj q0) := by
  rintro ⟨_, hLP⟩
  let u1 : Fin (3 * s + 1) → Bool := fun _ => conj
  let u2 : Fin (3 * s + 1) → Bool := flipAtFin (3 * s + 1) ⟨0, by omega⟩ u1
  have hne := hLP u1 u2
    (fun j hj => by
      dsimp only [u2, flipAtFin]
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      rw [ite_eq_right hne0])
    (by dsimp only [u1, u2, flipAtFin]; simp)
  apply hne
  dsimp only [pattDihedralRule, u1, u2, flipAtFin]
  have hnes : (⟨s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne2 : (⟨2 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne3 : (⟨3 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  rw [ite_eq_right hnes, ite_eq_right hne2, ite_eq_right hne3]
  cases rev <;> cases conj <;> cases q0 <;> rfl

private theorem pattDihedral_not_shifted_iterate (s : Nat) (hs : 1 ≤ s) (rev conj q0 : Bool)
    (t : Nat) (c : Bool) :
    PiB 1 (pattDihedralRule s rev conj q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
  intro heq
  let x1 : Int → Bool := fun _ => conj
  let x2 : Int → Bool := fun j => if j = 0 then !conj else conj
  have h1 := congrFun (congrFun heq x1) 0
  have h2 := congrFun (congrFun heq x2) 0
  have hp_eq :
      PiB 1 (pattDihedralRule s rev conj q0) x1 0 =
        PiB 1 (pattDihedralRule s rev conj q0) x2 0 := by
    unfold PiB pattDihedralRule x1 x2
    dsimp only
    simp only [Int.mul_zero, Int.zero_add,
               show ((s : Nat) : Int) ≠ 0 by omega,
               show ((2 * s : Nat) : Int) ≠ 0 by omega,
               show ((3 * s : Nat) : Int) ≠ 0 by omega,
               ↓reduceIte]
    cases rev <;> cases conj <;> cases q0 <;> rfl
  rw [h1, h2, Int.zero_add] at hp_eq
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) :=
    evol_flip_leftmost t (t : Int)
      (fun q hq1 _ => by dsimp only [x1, x2]; simp [show q ≠ 0 by omega])
      (by dsimp only [x1, x2]; rw [show (t : Int) - (t : Int) = 0 by omega]; simp)
  rw [hflip] at hp_eq
  cases evol x1 t (t : Int) <;> cases c <;> simp at hp_eq

/-- For every spacing `s ≥ 1`, lag `k ≥ 1`, and flags `rev, conj, q0`, `pattDihedralRule s rev
conj q0` on width `3 * s + 1` has minimal span, exact ANF degree 3, is not left-permutive, has
two-sided local inverse `pattDihedralInv s rev conj q0`, admits a shift-commuting local update of
radius `(if rev then 7 * s else 5 * s) + k` at lag `k`, and equals no shifted Rule 30 iterate. -/
theorem pattDihedral_cubic_non_iterate_factor (s k : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k)
    (rev conj q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattDihedralRule s rev conj q0) ∧
    HasDegreeAtMost 3 (3 * s + 1) (pattDihedralRule s rev conj q0) ∧
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattDihedralRule s rev conj q0) ∧
    ¬ IsLeftPermutive (3 * s + 1) (pattDihedralRule s rev conj q0) ∧
    (∀ x : Int → Bool,
      pattDihedralInv s rev conj q0 (PiB 1 (pattDihedralRule s rev conj q0) x) = x) ∧
    (∀ y : Int → Bool,
      PiB 1 (pattDihedralRule s rev conj q0) (pattDihedralInv s rev conj q0 y) = y) ∧
    (∃ G : (Int → Bool) → (Int → Bool),
      ShiftCommutes G ∧ OriginLocal ((if rev then 7 * s else 5 * s) + k) G ∧
      ∀ x : Int → Bool,
        PiB 1 (pattDihedralRule s rev conj q0) (evol x k) =
          G (PiB 1 (pattDihedralRule s rev conj q0) x)) ∧
    (∀ (t : Nat) (c : Bool),
      PiB 1 (pattDihedralRule s rev conj q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  have hRev := reversible_is_local_factor (3 * s) (if rev then 4 * s else 2 * s) k
    (PiB 1 (pattDihedralRule s rev conj q0)) (pattDihedralInv s rev conj q0)
    (piB_one_shiftCommutes (pattDihedralRule s rev conj q0))
    (by simpa using piB_one_originLocal (pattDihedralRule s rev conj q0))
    (pattDihedralInv_shiftCommutes s rev conj q0)
    (pattDihedralInv_originLocal s rev conj q0)
    (pattDihedral_left_inv s rev conj q0)
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := hRev
  have hRad : 3 * s + k + (if rev then 4 * s else 2 * s) =
      (if rev then 7 * s else 5 * s) + k := by cases rev <;> simp <;> omega
  rw [hRad] at hLocG
  exact ⟨pattDihedral_minimalSpan s hs rev conj q0,
         pattDihedral_degree_le_three s rev conj q0,
         pattDihedral_not_degree_le_two s hs rev conj q0,
         pattDihedral_not_leftPermutive s hs rev conj q0,
         pattDihedral_left_inv s rev conj q0,
         pattDihedral_right_inv s rev conj q0,
         ⟨G, hSCG, hLocG, hFacG⟩,
         pattDihedral_not_shifted_iterate s hs rev conj q0⟩

/-- For every spacing `s ≥ 1`, the eight parameter triples `(rev, conj, q0)` yield pairwise
distinct rules `pattDihedralRule s rev conj q0`. -/
theorem pattDihedral_eight_distinct (s : Nat) (hs : 1 ≤ s) (r1 c1 q1 r2 c2 q2 : Bool) :
    pattDihedralRule s r1 c1 q1 = pattDihedralRule s r2 c2 q2 ↔
      r1 = r2 ∧ c1 = c2 ∧ q1 = q2 := by
  constructor
  · intro heq
    have h0 := congrFun heq (fun _ => false)
    have h4 := congrFun heq (fun _ => true)
    have h1 := congrFun heq (fun j => decide (j.val = s))
    have h2 := congrFun heq (fun j => decide (j.val = 2 * s))
    have h5 := congrFun heq (fun j => decide (j.val ≠ s))
    unfold pattDihedralRule at h0 h4 h1 h2 h5
    dsimp only at h0 h4 h1 h2 h5
    simp only [show 0 ≠ s by omega, show 2 * s ≠ s by omega, show 3 * s ≠ s by omega,
               show 0 ≠ 2 * s by omega, show s ≠ 2 * s by omega, show 3 * s ≠ 2 * s by omega,
               decide_false, decide_true, ne_eq, not_true_eq_false,
               not_false_eq_true] at h0 h4 h1 h2 h5
    cases r1 <;> cases c1 <;> cases q1 <;> cases r2 <;> cases c2 <;> cases q2 <;>
      first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; simp_all)
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-! ## Section 3: Composite asymmetry with one Rule 30 step -/

/-- Post-composition of `Rule30CubicFactors.pattRule s q0` with one Rule 30 step on width
`3 * s + 3`. -/
def pattAfterStep (s : Nat) (q0 : Bool) (u : Fin (3 * s + 3) → Bool) : Bool :=
  pattRule s q0 (fun j : Fin (3 * s + 1) =>
    rule (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩) (u ⟨j.val + 2, by omega⟩))

/-- For every spacing `s ≥ 1`, lag `k ≥ 1`, and offset `q0`, `pattAfterStep s q0` realizes the
composition of `pattRule s q0` after one shifted Rule 30 step, has minimal span, collapses the
all-white and all-black rows (hence is not reversible), is not left-permutive, equals no shifted
Rule 30 iterate, and is a shift-commuting local factor of `evol · k` with update radius
`5 * s + k`. -/
theorem pattAfterStep_non_reversible_non_iterate_factor (s k : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k)
    (q0 : Bool) :
    (∀ (x : Int → Bool) (i : Int),
      PiB 1 (pattAfterStep s q0) x i = PiB 1 (pattRule s q0) (fun p => evol x 1 (p + 1)) i) ∧
    MinimalSpan (by omega : 1 ≤ 3 * s + 3) (pattAfterStep s q0) ∧
    PiB 1 (pattAfterStep s q0) (fun _ => false) = PiB 1 (pattAfterStep s q0) (fun _ => true) ∧
    ¬ IsLeftPermutive (3 * s + 3) (pattAfterStep s q0) ∧
    (∀ (t : Nat) (c : Bool),
      PiB 1 (pattAfterStep s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) ∧
    (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (5 * s + k) G ∧
      ∀ x : Int → Bool,
        PiB 1 (pattAfterStep s q0) (evol x k) = G (PiB 1 (pattAfterStep s q0) x)) := by
  have hComp : ∀ (x : Int → Bool) (i : Int),
      PiB 1 (pattAfterStep s q0) x i = PiB 1 (pattRule s q0) (fun p => evol x 1 (p + 1)) i := by
    intro x i
    unfold PiB pattAfterStep
    congr 1; funext j
    change rule (x (((1 : Nat) : Int) * i + (j.val : Int)))
                (x (((1 : Nat) : Int) * i + ((j.val + 1 : Nat) : Int)))
                (x (((1 : Nat) : Int) * i + ((j.val + 2 : Nat) : Int))) =
           rule (x (((1 : Nat) : Int) * i + (j.val : Int) + 1 - 1))
                (x (((1 : Nat) : Int) * i + (j.val : Int) + 1))
                (x (((1 : Nat) : Int) * i + (j.val : Int) + 1 + 1))
    congr 1 <;> congr 1 <;> omega
  have hMS : MinimalSpan (by omega : 1 ≤ 3 * s + 3) (pattAfterStep s q0) := by
    constructor
    · refine ⟨fun j => decide (j.val = 3 * s + 2),
              fun j => decide (j.val = 0 ∨ j.val = 3 * s + 2),
              fun j hj => by simp [hj], ?_⟩
      unfold pattAfterStep pattRule
      dsimp only
      simp only [show 0 ≠ 3 * s + 2 by omega, show 1 ≠ 3 * s + 2 by omega,
                 show 2 ≠ 3 * s + 2 by omega, show s ≠ 3 * s + 2 by omega,
                 show s + 1 ≠ 3 * s + 2 by omega, show s + 2 ≠ 3 * s + 2 by omega,
                 show 2 * s ≠ 3 * s + 2 by omega, show 2 * s + 1 ≠ 3 * s + 2 by omega,
                 show 2 * s + 2 ≠ 3 * s + 2 by omega, show 3 * s ≠ 3 * s + 2 by omega,
                 show 3 * s + 1 ≠ 3 * s + 2 by omega,
                 show s ≠ 0 by omega, show s + 1 ≠ 0 by omega, show s + 2 ≠ 0 by omega,
                 show 2 * s ≠ 0 by omega, show 2 * s + 1 ≠ 0 by omega,
                 show 2 * s + 2 ≠ 0 by omega, show 3 * s ≠ 0 by omega,
                 show 3 * s + 1 ≠ 0 by omega, show 3 * s + 2 ≠ 0 by omega,
                 show 1 ≠ 0 by omega, show 2 ≠ 0 by omega,
                 decide_false, decide_true, or_false, or_true]
      cases q0 <;> decide
    · refine ⟨fun j => decide (j.val = 0),
              fun j => decide (j.val = 0 ∨ j.val = 3 * s + 2),
              fun j hj => by
                have hne : j.val ≠ 3 * s + 2 := by omega
                simp [hne], ?_⟩
      unfold pattAfterStep pattRule
      dsimp only
      simp only [show 0 ≠ 3 * s + 2 by omega, show 1 ≠ 3 * s + 2 by omega,
                 show 2 ≠ 3 * s + 2 by omega, show s ≠ 3 * s + 2 by omega,
                 show s + 1 ≠ 3 * s + 2 by omega, show s + 2 ≠ 3 * s + 2 by omega,
                 show 2 * s ≠ 3 * s + 2 by omega, show 2 * s + 1 ≠ 3 * s + 2 by omega,
                 show 2 * s + 2 ≠ 3 * s + 2 by omega, show 3 * s ≠ 3 * s + 2 by omega,
                 show 3 * s + 1 ≠ 3 * s + 2 by omega,
                 show s ≠ 0 by omega, show s + 1 ≠ 0 by omega, show s + 2 ≠ 0 by omega,
                 show 2 * s ≠ 0 by omega, show 2 * s + 1 ≠ 0 by omega,
                 show 2 * s + 2 ≠ 0 by omega, show 3 * s ≠ 0 by omega,
                 show 3 * s + 1 ≠ 0 by omega, show 3 * s + 2 ≠ 0 by omega,
                 show 1 ≠ 0 by omega, show 2 ≠ 0 by omega,
                 decide_false, decide_true, or_false, or_true]
      cases q0 <;> decide
  have hColl : PiB 1 (pattAfterStep s q0) (fun _ => false) =
      PiB 1 (pattAfterStep s q0) (fun _ => true) := by
    funext i
    unfold PiB pattAfterStep pattRule
    cases q0 <;> rfl
  have hNotLP : ¬ IsLeftPermutive (3 * s + 3) (pattAfterStep s q0) := by
    rintro ⟨_, hLP⟩
    let u1 : Fin (3 * s + 3) → Bool := fun _ => false
    let u2 : Fin (3 * s + 3) → Bool := flipAtFin (3 * s + 3) ⟨0, by omega⟩ u1
    have hne := hLP u1 u2
      (fun j hj => by
        dsimp only [u2, flipAtFin]
        rw [ite_eq_right (fun h => hj (congrArg Fin.val h))])
      (by dsimp only [u1, u2, flipAtFin]; simp)
    apply hne
    dsimp only [pattAfterStep, pattRule, u1, u2, flipAtFin]
    simp only [show (⟨s, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨s + 1, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨s + 2, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨2 * s, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨2 * s + 1, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨2 * s + 2, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨3 * s, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨3 * s + 1, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               show (⟨3 * s + 2, by omega⟩ : Fin (3 * s + 3)) ≠ ⟨0, by omega⟩ from
                 fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
               ↓reduceIte]
    cases q0 <;> rfl
  have hNotIter : ∀ (t : Nat) (c : Bool),
      PiB 1 (pattAfterStep s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
    intro t c heq
    let x1 : Int → Bool := fun _ => false
    let x2 : Int → Bool := fun j => decide (j = 0)
    have h1 := congrFun (congrFun heq x1) 0
    have h2 := congrFun (congrFun heq x2) 0
    have hp : PiB 1 (pattAfterStep s q0) x1 0 = PiB 1 (pattAfterStep s q0) x2 0 := by
      unfold PiB pattAfterStep pattRule x1 x2
      dsimp only
      simp only [Int.mul_zero, Int.zero_add,
                 show ((s : Nat) : Int) ≠ 0 by omega,
                 show ((s + 1 : Nat) : Int) ≠ 0 by omega,
                 show ((s + 2 : Nat) : Int) ≠ 0 by omega,
                 show ((2 * s : Nat) : Int) ≠ 0 by omega,
                 show ((2 * s + 1 : Nat) : Int) ≠ 0 by omega,
                 show ((2 * s + 2 : Nat) : Int) ≠ 0 by omega,
                 show ((3 * s : Nat) : Int) ≠ 0 by omega,
                 show ((3 * s + 1 : Nat) : Int) ≠ 0 by omega,
                 show ((3 * s + 2 : Nat) : Int) ≠ 0 by omega,
                 decide_false]
      cases q0 <;> rfl
    rw [h1, h2, Int.zero_add] at hp
    have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) :=
      evol_flip_leftmost t (t : Int)
        (fun q hq1 _ => by dsimp only [x1, x2]; simp [show q ≠ 0 by omega])
        (by dsimp only [x1, x2]; rw [show (t : Int) - (t : Int) = 0 by omega]; rfl)
    rw [hflip] at hp
    cases evol x1 t (t : Int) <;> cases c <;> simp at hp
  have hFac : ∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (5 * s + k) G ∧
      ∀ x : Int → Bool,
        PiB 1 (pattAfterStep s q0) (evol x k) = G (PiB 1 (pattAfterStep s q0) x) := by
    obtain ⟨_, _, _, _, hL, _, _, _⟩ := patt_cubic_non_iterate_factor s k hs _hk q0
    obtain ⟨G0, hLoc0, hFac0⟩ := shifted_iterate_is_local_factor 1 k false
    have hpi1 : ∀ x : Int → Bool,
        (fun i : Int => evol x 1 (i + 1)) = fun i => xor (evol x 1 (i + (1 : Int))) false := by
      intro x; funext i; rw [Bool.xor_false]
    have hSCpi : ShiftCommutes (fun x i => evol x 1 (i + 1)) := by
      intro d x i
      unfold shiftCfg
      dsimp only
      change rule (x (i + 1 - 1 + d)) (x (i + 1 + d)) (x (i + 1 + 1 + d)) =
             rule (x (i + d + 1 - 1)) (x (i + d + 1)) (x (i + d + 1 + 1))
      congr 1 <;> congr 1 <;> omega
    have hFacPi : ∀ x : Int → Bool,
        (fun i => evol (evol x k) 1 (i + 1)) = G0 (fun i => evol x 1 (i + 1)) := by
      intro x
      rw [hpi1 (evol x k), hpi1 x]
      exact hFac0 x
    obtain ⟨G, hSCG, hLocG, hFacG⟩ := reversible_comp_local_factor (3 * s) (2 * s) k k
      (PiB 1 (pattRule s q0)) (pattInv s q0) (fun x i => evol x 1 (i + 1)) G0
      (piB_one_shiftCommutes (pattRule s q0))
      (by simpa using piB_one_originLocal (pattRule s q0))
      (by
        intro d y i
        unfold pattInv shiftCfg PiB
        congr 1; funext j; dsimp only; congr 1; congr 1; omega)
      (by
        intro y1 y2 hag
        unfold pattInv PiB
        congr 1; funext j; dsimp only
        have hlt := j.isLt
        rw [hag (((1 : Nat) : Int) * (0 - (2 * s : Int)) + (j.val : Int)) (by omega) (by omega)])
      hL hSCpi hLoc0 hFacPi
    have hRad : 3 * s + k + 2 * s = 5 * s + k := by omega
    rw [hRad] at hLocG
    refine ⟨G, hSCG, hLocG, ?_⟩
    intro x
    have e1 : PiB 1 (pattAfterStep s q0) (evol x k) =
        PiB 1 (pattRule s q0) (fun p => evol (evol x k) 1 (p + 1)) := funext (hComp (evol x k))
    have e2 : PiB 1 (pattAfterStep s q0) x =
        PiB 1 (pattRule s q0) (fun p => evol x 1 (p + 1)) := funext (hComp x)
    rw [e1, e2]
    exact hFacG x
  exact ⟨hComp, hMS, hColl, hNotLP, hNotIter, hFac⟩

/-- Reduced width-5 local rule for one shifted Rule 30 step after `pattRule 1 false`. -/
def stepAfterPatt1 (u : Fin 5 → Bool) : Bool :=
  let z0 := xor (u ⟨1, by omega⟩) (u ⟨0, by omega⟩ && !(u ⟨2, by omega⟩) && u ⟨3, by omega⟩)
  let z1 := xor (u ⟨2, by omega⟩) (u ⟨1, by omega⟩ && !(u ⟨3, by omega⟩) && u ⟨4, by omega⟩)
  rule z0 z1 (u ⟨3, by omega⟩)

private theorem stepAfterPatt1_six_bit (a b c d e f : Bool) :
    let z0 := xor b (a && !c && d)
    let z1 := xor c (b && !d && e)
    let z2 := xor d (c && !e && f)
    rule z0 z1 z2 = rule z0 z1 d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-! ## Section 4: Binary packing, first-order cylinder sieve, and periodic-ring engine -/

/-- Prepends bit `b` as the least significant bit of `r`. -/
def bitCons (b : Bool) (r : Nat) : Nat := b.toNat + 2 * r

/-- Bit `0` of `bitCons b r` equals `b`. -/
theorem bitCons_testBit_zero (b : Bool) (r : Nat) :
    (bitCons b r).testBit 0 = b := by
  cases b <;> simp [bitCons, Nat.testBit_zero] <;> omega

/-- Bit `j + 1` of `bitCons b r` equals bit `j` of `r`. -/
theorem bitCons_testBit_succ (b : Bool) (r j : Nat) :
    (bitCons b r).testBit (j + 1) = r.testBit j := by
  rw [Nat.testBit_succ]
  have hdiv : bitCons b r / 2 = r := by cases b <;> simp [bitCons, Bool.toNat] <;> omega
  rw [hdiv]

/-- If `r < 2 ^ n`, then `bitCons b r < 2 ^ (n + 1)`. -/
theorem bitCons_lt {b : Bool} {r n : Nat} (hr : r < 2 ^ n) :
    bitCons b r < 2 ^ (n + 1) := by
  rw [Nat.pow_succ]; cases b <;> simp [bitCons, Bool.toNat] <;> omega

/-- Packs `n` Boolean values `f k, ..., f (k + n - 1)` into a natural number. -/
def packBitsFrom (k : Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => bitCons (f k) (packBitsFrom (k + 1) n f)

/-- Bit `j` of `packBitsFrom k n f` equals `f (k + j)` for `j < n`. -/
theorem packBitsFrom_testBit (k n : Nat) (f : Nat → Bool) (j : Nat) (hj : j < n) :
    (packBitsFrom k n f).testBit j = f (k + j) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [packBitsFrom, bitCons_testBit_zero, Nat.add_zero]
    | succ j =>
      rw [packBitsFrom, bitCons_testBit_succ, ih (k + 1) j (by omega)]
      congr 1; omega

/-- `packBitsFrom k n f` is strictly less than `2 ^ n`. -/
theorem packBitsFrom_lt (k n : Nat) (f : Nat → Bool) :
    packBitsFrom k n f < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [packBitsFrom]
  | succ n ih => exact bitCons_lt (ih (k + 1))

/-- Encodes a width-`w` Boolean rule `Phi` as a `2 ^ w`-bit truth table. -/
def packRule (w : Nat) (Phi : (Fin w → Bool) → Bool) : Nat :=
  packBitsFrom 0 (2 ^ w) (fun mask => Phi (fun j => mask.testBit j.val))

/-- Bit `mask` of `packRule w Phi` evaluates `Phi` on the bits of `mask`. -/
theorem testBit_packRule {w : Nat} (Phi : (Fin w → Bool) → Bool) (mask : Nat) :
    (packRule w Phi).testBit (mask % 2 ^ w) = Phi (fun j => mask.testBit j.val) := by
  have hlt : mask % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
  rw [packRule, packBitsFrom_testBit 0 (2 ^ w) _ (mask % 2 ^ w) hlt, Nat.zero_add]
  congr 1; funext j
  have hmod : (mask % 2 ^ w).testBit j.val = mask.testBit j.val := by
    rw [Nat.testBit_mod_two_pow]; simp [j.isLt]
  rw [hmod]

/-- `packRule w Phi` is strictly less than `2 ^ (2 ^ w)`. -/
theorem packRule_lt (w : Nat) (Phi : (Fin w → Bool) → Bool) :
    packRule w Phi < 2 ^ (2 ^ w) :=
  packBitsFrom_lt 0 (2 ^ w) _

/-- Width-`w` Boolean rules with equal packed truth tables are equal. -/
theorem eq_of_packRule_eq {w : Nat} {Phi1 Phi2 : (Fin w → Bool) → Bool}
    (h : packRule w Phi1 = packRule w Phi2) : Phi1 = Phi2 := by
  funext u
  let mask := packBitsFrom 0 w (fun j => if h : j < w then u ⟨j, h⟩ else false)
  have hlt : mask < 2 ^ w := packBitsFrom_lt 0 w _
  have harg : (fun j : Fin w => mask.testBit j.val) = u := by
    funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have e1 := testBit_packRule Phi1 mask
  have e2 := testBit_packRule Phi2 mask
  rw [Nat.mod_eq_of_lt hlt, harg] at e1 e2
  rw [← e1, ← e2, h]

/-- For `1 ≤ w`, `2 ^ w = 2 * 2 ^ (w - 1)`. -/
theorem two_pow_pred_mul (w : Nat) (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ w' => simp [Nat.pow_succ, Nat.mul_comm]

/-- Unpacks the lowest `n` bits of `u` into a Boolean list. -/
def unpackBoolList : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, u => (u % 2 == 1) :: unpackBoolList n (u / 2)

/-- `unpackBoolList n u` has length `n`. -/
theorem unpackBoolList_length (n u : Nat) : (unpackBoolList n u).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [unpackBoolList, ih]

/-- Entry `k` of `unpackBoolList n u` equals bit `k` of `u` for `k < n`, else `false`. -/
theorem unpackBoolList_getD (n u k : Nat) :
    (unpackBoolList n u).getD k false = if k < n then u.testBit k else false := by
  induction n generalizing u k with
  | zero => simp [unpackBoolList]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [unpackBoolList, List.getD_cons_zero, Nat.zero_lt_succ, ↓reduceIte,
                 Nat.testBit_zero]
      cases h : u % 2 == 1 <;> simp_all
    | succ k =>
      simp only [unpackBoolList, List.getD_cons_succ, ih (u / 2) k,
                 Nat.succ_lt_succ_iff, Nat.testBit_div_two]

/-- Counts indices `u < N` satisfying Boolean predicate `p`. -/
def cntRange (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | u + 1 => (cond (p u) 1 0) + cntRange p u

/-- `cntRange` depends only on values of `p` strictly below `N`. -/
theorem cntRange_congr {p q : Nat → Bool} {N : Nat}
    (h : ∀ u, u < N → p u = q u) : cntRange p N = cntRange q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cntRange, cntRange, h N (by omega), ih (fun u hu => h u (by omega))]

/-- `cntRange` splits additively across `[0, a)` and `[a, a + b)`. -/
theorem cntRange_add (p : Nat → Bool) (a b : Nat) :
    cntRange p (a + b) = cntRange p a + cntRange (fun u => p (a + u)) b := by
  induction b with
  | zero => simp [cntRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, cntRange, cntRange, ih]
    omega

private theorem cntRange_mul_period (p : Nat → Bool) (P q : Nat)
    (hper : ∀ u, p (P + u) = p u) : cntRange p (q * P) = q * cntRange p P := by
  induction q with
  | zero => simp [cntRange]
  | succ q ih =>
    have hshift : ∀ a u, p (a * P + u) = p u := by
      intro a; induction a with
      | zero => intro u; simp
      | succ a iha =>
        intro u
        rw [Nat.succ_mul, show a * P + P + u = P + (a * P + u) by omega, hper, iha]
    rw [Nat.succ_mul, cntRange_add, ih, cntRange_congr (fun u _ => hshift q u), Nat.succ_mul]

/-- Counts of `p` and `!p` over `[0, N)` sum to `N`. -/
theorem cntRange_not_add (p : Nat → Bool) (N : Nat) :
    cntRange (fun u => Bool.not (p u)) N + cntRange p N = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [cntRange, cntRange]
    cases h : p N
    · simp only [Bool.not_false, Bool.cond_true, Bool.cond_false]; omega
    · simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]; omega

private theorem cntRange_two_mul (p : Nat → Bool) (K : Nat) :
    cntRange p (2 * K) =
      cntRange (fun u => p (2 * u)) K + cntRange (fun u => p (1 + 2 * u)) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, cntRange, cntRange, cntRange, cntRange, ih,
        show 2 * K + 1 = 1 + 2 * K by omega]
    omega

private theorem filter_allLists_eq_cntRange (n : Nat) (q : List Bool → Bool) :
    ((allLists n).filter q).length = cntRange (fun u => q (unpackBoolList n u)) (2 ^ n) := by
  induction n generalizing q with
  | zero =>
    simp only [allLists, List.filter_cons, List.filter_nil, Nat.pow_zero, cntRange,
               unpackBoolList]
    cases q [] <;> rfl
  | succ n ih =>
    have hmap : ∀ (b : Bool) (L : List (List Bool)),
        ((L.map (b :: ·)).filter q).length = (L.filter (fun l => q (b :: l))).length := by
      intro b L; induction L with
      | nil => rfl
      | cons a L ihL =>
        simp only [List.map_cons, List.filter_cons]
        cases q (b :: a) <;> simp [ihL]
    rw [allLists, List.filter_append, List.length_append, hmap false, hmap true,
        ih (fun l => q (false :: l)), ih (fun l => q (true :: l)),
        show 2 ^ (n + 1) = 2 * 2 ^ n by rw [Nat.pow_succ, Nat.mul_comm], cntRange_two_mul]
    congr 1
    · congr 1; funext u
      have : unpackBoolList (n + 1) (2 * u) = false :: unpackBoolList n u := by
        simp [unpackBoolList, show 2 * u % 2 = 0 by omega, show 2 * u / 2 = u by omega]
      rw [this]
    · congr 1; funext u
      have : unpackBoolList (n + 1) (1 + 2 * u) = true :: unpackBoolList n u := by
        simp [unpackBoolList, show (1 + 2 * u) % 2 = 1 by omega, show (1 + 2 * u) / 2 = u by omega]
      rw [this]

/-- Checks whether `j` consecutive outputs of truth table `tt` on `u` match the bits of `v`. -/
def matchObs : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | j + 1, maskW, tt, u, v =>
      Bool.and (Bool.not (Bool.xor (tt.testBit (Nat.land u maskW)) (v.testBit 0)))
        (matchObs j maskW tt (Nat.shiftRight u 1) (Nat.shiftRight v 1))

/-- Counts input windows `u < N` whose `m`-bit output matches `v`. -/
def countPre (m maskW tt v : Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => (cond (matchObs m maskW tt u v) 1 0) + countPre m maskW tt v u

private def allV (m maskW target uMax tt : Nat) : Nat → Bool
  | 0 => true
  | v + 1 => Bool.and (Nat.beq (countPre m maskW tt v uMax) target) (allV m maskW target uMax tt v)

private theorem bool_eq_eq_not_xor (a b : Bool) : (a == b) = Bool.not (Bool.xor a b) := by
  cases a <;> cases b <;> rfl

/-- `countPre` equals `cntRange` of `matchObs`. -/
theorem countPre_eq_cntRange (m maskW tt v N : Nat) :
    countPre m maskW tt v N = cntRange (fun u => matchObs m maskW tt u v) N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [countPre, cntRange, ih]

private theorem matchObs_period_w4 (m u v : Nat) (tt : Nat) :
    matchObs m 15 tt (2 ^ (m + 3) + u) v = matchObs m 15 tt u v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    unfold matchObs
    have hland : Nat.land (2 ^ (m + 1 + 3) + u) 15 = Nat.land u 15 := by
      change (2 ^ (m + 4) + u) &&& (2 ^ 4 - 1) = u &&& (2 ^ 4 - 1)
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      have hd : 2 ^ 4 ∣ 2 ^ (m + 4) := by
        rw [show m + 4 = 4 + m by omega, Nat.pow_add]; exact Nat.dvd_mul_right _ _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
    have hshr : Nat.shiftRight (2 ^ (m + 1 + 3) + u) 1 = 2 ^ (m + 3) + Nat.shiftRight u 1 := by
      change (2 ^ (m + 4) + u) >>> 1 = 2 ^ (m + 3) + (u >>> 1)
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hp : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by
        rw [show m + 4 = (m + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hp]; omega
    rw [hland, hshr, ih]

private theorem matchObs_append_w4 (k tt u v : Nat) (b : Bool) (hv : v < 2 ^ k) :
    matchObs (k + 1) 15 tt u (v + b.toNat * 2 ^ k) =
      Bool.and (matchObs k 15 tt u v)
        (Bool.not (Bool.xor (tt.testBit ((u / 2 ^ k) % 16)) b)) := by
  induction k generalizing u v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0
    unfold matchObs
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.div_one, Bool.true_and]
    rw [show matchObs 0 15 tt (u.shiftRight 1) (b.toNat.shiftRight 1) = true by rfl, Bool.and_true]
    change Bool.not (Bool.xor (tt.testBit (u &&& (2 ^ 4 - 1))) (b.toNat.testBit 0)) =
      Bool.not (Bool.xor (tt.testBit (u % 16)) b)
    rw [Nat.and_two_pow_sub_one_eq_mod]
    cases b <;> rfl
  | succ k ih =>
    unfold matchObs
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hv' : v / 2 < 2 ^ k := by omega
    have hvb0 : (v + b.toNat * 2 ^ (k + 1)).testBit 0 = v.testBit 0 := by
      rw [hpow, Nat.testBit_zero, Nat.testBit_zero]
      cases b <;> simp [Bool.toNat] <;> omega
    have hshrV : Nat.shiftRight (v + b.toNat * 2 ^ (k + 1)) 1 =
        v / 2 + b.toNat * 2 ^ k := by
      change (v + b.toNat * 2 ^ (k + 1)) >>> 1 = v / 2 + b.toNat * 2 ^ k
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, hpow]
      cases b <;> simp [Bool.toNat] <;> omega
    have hshrU : Nat.shiftRight u 1 = u / 2 := by
      change u >>> 1 = u / 2
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hdiv : (u / 2) / 2 ^ k = u / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, hpow]
    rw [hvb0, hshrV, hshrU, ih (u / 2) (v / 2) hv', hdiv, Bool.and_assoc]
    rfl

/-- Compares a length-`r` sliding-block output word to `unpackBoolList r v` via `matchObs`. -/
theorem obsFrom_eq_matchObs (w : Nat) (Phi : (Fin w → Bool) → Bool)
    (u0 : List Bool) (k r u v : Nat)
    (hbits : ∀ j : Nat, j < r + w - 1 → u0.getD (k + j) false = u.testBit j) :
    (((List.range r).map fun i : Nat =>
        Phi (fun j => (strip (place 0 u0) ((k + i : Nat) : Int) w).getD j.val false)) ==
      unpackBoolList r v) =
    matchObs r (2 ^ w - 1) (packRule w Phi) u v := by
  induction r generalizing k u v with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, unpackBoolList, matchObs]
    have hhead : Phi (fun j => (strip (place 0 u0) ((k + 0 : Nat) : Int) w).getD j.val false) =
        (packRule w Phi).testBit (Nat.land u (2 ^ w - 1)) := by
      change _ = (packRule w Phi).testBit (u &&& (2 ^ w - 1))
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_zero, testBit_packRule Phi u]
      congr 1; funext j
      have hlen : j.val < (strip (place 0 u0) (k : Int) w).length := by
        rw [length_strip]; exact j.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
          get_strip (place 0 u0) (k : Int) w j.val hlen]
      change (if (k : Int) + (j.val : Int) < (0 : Nat) then false
              else (u0[((k : Int) + (j.val : Int) - (0 : Nat)).toNat]?).getD false) = u.testBit j.val
      have hnn : ¬ ((k : Int) + (j.val : Int) < (0 : Nat)) := by omega
      simp only [hnn, ↓reduceIte]
      rw [show ((k : Int) + (j.val : Int) - (0 : Nat)).toNat = k + j.val by omega,
          ← List.getD_eq_getElem?_getD]
      exact hbits j.val (by omega)
    have htail :
        List.map ((fun i : Nat =>
            Phi (fun j => (strip (place 0 u0) ((k + i : Nat) : Int) w).getD j.val false)) ∘ Nat.succ)
          (List.range r) =
        (List.range r).map fun i : Nat =>
            Phi (fun j => (strip (place 0 u0) ((k + 1 + i : Nat) : Int) w).getD j.val false) := by
      apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
      congr 1; funext j; congr 2; omega
    have hih := ih (k + 1) (Nat.shiftRight u 1) (Nat.shiftRight v 1) (fun j hj => by
      change u0.getD (k + 1 + j) false = (u >>> 1).testBit j
      rw [Nat.testBit_shiftRight, show k + 1 + j = k + (j + 1) by omega,
          show 1 + j = j + 1 by omega]
      exact hbits (j + 1) (by omega))
    have hv0 : (v % 2 == 1) = v.testBit 0 := by
      rw [Nat.testBit_zero]; cases h : v % 2 == 1 <;> simp_all
    have hvd : v / 2 = Nat.shiftRight v 1 := by
      change v / 2 = v >>> 1; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    simp only [List.cons_beq_cons]
    rw [hhead, htail, hv0, hvd, hih, bool_eq_eq_not_xor]

private theorem countPre_eq_fiberCount {w m : Nat} (Phi : (Fin w → Bool) → Bool) (v : Nat) :
    countPre m (2 ^ w - 1) (packRule w Phi) v (2 ^ (m + w - 1)) =
      fiberCount w m (fun l => Phi (fun j => l.getD j.val false)) (unpackBoolList m v) := by
  unfold fiberCount
  rw [filter_allLists_eq_cntRange (m + w - 1), countPre_eq_cntRange]
  congr 1; funext u
  have h := obsFrom_eq_matchObs w Phi (unpackBoolList (m + w - 1) u) 0 m u v (fun j hj => by
    rw [Nat.zero_add, unpackBoolList_getD]; simp only [hj, ↓reduceIte])
  simpa [obsWord] using h.symm

private theorem allV_of_exact {w k m : Nat} {d : Int} (Phi : (Fin w → Bool) → Bool)
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hMS : MinimalSpan hw Phi)
    (hEx : Exact 1 w k d (fun l => Phi (fun j => l.getD j.val false)))
    (hm : 1 ≤ m) (vMax : Nat) :
    allV m (2 ^ w - 1) (2 ^ (w - 1)) (2 ^ (m + w - 1)) (packRule w Phi) vMax = true := by
  let P : List Bool → Bool := fun l => Phi (fun j => l.getD j.val false)
  have hnc : Nonconstant w P := by
    obtain ⟨u1, u2, _, hne⟩ := hMS.1
    refine ⟨(List.range w).map (fun i => if h : i < w then u1 ⟨i, h⟩ else false),
            (List.range w).map (fun i => if h : i < w then u2 ⟨i, h⟩ else false),
            by simp, by simp, ?_⟩
    have hl : ∀ u : Fin w → Bool,
        P ((List.range w).map (fun i => if h : i < w then u ⟨i, h⟩ else false)) = Phi u := by
      intro u; dsimp only [P]; congr 1; funext j
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
      simp [j.isLt]
    rw [hl u1, hl u2]; exact hne
  induction vMax with
  | zero => rfl
  | succ v ih =>
    unfold allV
    simp only [Bool.and_eq_true, Nat.beq_eq]
    refine ⟨?_, ih⟩
    rw [countPre_eq_fiberCount Phi v]
    exact local_factor_uniform_cylinder_balance w k d P hw hk hnc hEx m hm
      (unpackBoolList m v) (unpackBoolList_length m v)

private theorem countPre_one_of_exact {w k : Nat} {d : Int} (Phi : (Fin w → Bool) → Bool)
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hMS : MinimalSpan hw Phi)
    (hEx : Exact 1 w k d (fun l => Phi (fun j => l.getD j.val false))) :
    countPre 1 (2 ^ w - 1) (packRule w Phi) 0 (2 ^ (1 + w - 1)) = 2 ^ (w - 1) := by
  have h := allV_of_exact Phi hw hk hMS hEx (m := 1) (by omega) 1
  unfold allV at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1

/-- Scans `n` pairs `(2*s, 1 + 2*s)` of truth table `tt` for dependence on bit `0`. -/
def checkDep0Go (tt n : Nat) : Bool :=
  Nat.rec false (fun s ih => Bool.or (Bool.xor (tt.testBit (2 * s)) (tt.testBit (1 + 2 * s))) ih) n

/-- Scans `n` pairs `(s, s + half)` of truth table `tt` for dependence on the top bit. -/
def checkDepLastGo (half tt n : Nat) : Bool :=
  Nat.rec false (fun s ih => Bool.or (Bool.xor (tt.testBit s) (tt.testBit (s + half))) ih) n

/-- Checks whether every pair `(2*s, 1 + 2*s)` of `tt` differs (left-permutivity). -/
def checkLPGo (tt n : Nat) : Bool :=
  Nat.rec true (fun s ih => Bool.and (Bool.xor (tt.testBit (2 * s)) (tt.testBit (1 + 2 * s))) ih) n

/-- Checks whether every pair `(s, s + half)` of `tt` differs (right-permutivity). -/
def checkRPGo (half tt n : Nat) : Bool :=
  Nat.rec true (fun s ih => Bool.and (Bool.xor (tt.testBit s) (tt.testBit (s + half))) ih) n

private def checkDep0 (w tt : Nat) : Bool := checkDep0Go tt (2 ^ (w - 1))
private def checkDepLast (w tt : Nat) : Bool := checkDepLastGo (2 ^ (w - 1)) tt (2 ^ (w - 1))
private def checkLP (w tt : Nat) : Bool := checkLPGo tt (2 ^ (w - 1))
private def checkRP (w tt : Nat) : Bool := checkRPGo (2 ^ (w - 1)) tt (2 ^ (w - 1))

/-- `Bool.xor a b = true` holds if and only if `a ≠ b`. -/
theorem bool_xor_eq_true {a b : Bool} : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem div_lt_two_eq {m H : Nat} (hm : m < 2 * H) :
    m / H = 0 ∨ m / H = 1 := by
  by_cases hH : H = 0
  · subst hH; simp at hm
  · have hpos : 0 < H := Nat.pos_of_ne_zero hH
    have hlt : m / H < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    cases hq : m / H with
    | zero => left; rfl
    | succ q =>
      rw [hq] at hlt
      have hq0 : q = 0 := by omega
      subst hq0; right; rfl

private theorem checkDep0_of_minimalSpan {w : Nat} (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi) : checkDep0 w (packRule w Phi) = true := by
  have hgo : ∀ (n s : Nat), s < n →
      (packRule w Phi).testBit (2 * s) ≠ (packRule w Phi).testBit (1 + 2 * s) →
      checkDep0Go (packRule w Phi) n = true := by
    intro n s hs hne
    induction n with
    | zero => omega
    | succ n ih =>
      unfold checkDep0Go
      dsimp only
      rw [Bool.or_eq_true]
      by_cases hsn : s = n
      · left; subst hsn; exact bool_xor_eq_true.mpr hne
      · right; exact ih (by omega)
  obtain ⟨u1, u2, hag, hne⟩ := hMS.1
  let m1 := packBitsFrom 0 w (fun j => if h : j < w then u1 ⟨j, h⟩ else false)
  let m2 := packBitsFrom 0 w (fun j => if h : j < w then u2 ⟨j, h⟩ else false)
  have hm1_lt : m1 < 2 ^ w := packBitsFrom_lt 0 w _
  have hm2_lt : m2 < 2 ^ w := packBitsFrom_lt 0 w _
  have ht1 : (packRule w Phi).testBit m1 = Phi u1 := by
    have e := testBit_packRule Phi m1
    rw [Nat.mod_eq_of_lt hm1_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have ht2 : (packRule w Phi).testBit m2 = Phi u2 := by
    have e := testBit_packRule Phi m2
    rw [Nat.mod_eq_of_lt hm2_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have hdiv : m1 / 2 = m2 / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two, Nat.testBit_div_two]
    by_cases hlt : j + 1 < w
    · rw [packBitsFrom_testBit 0 w _ (j + 1) hlt, packBitsFrom_testBit 0 w _ (j + 1) hlt]
      simp only [Nat.zero_add, hlt, ↓reduceDIte]
      exact hag ⟨j + 1, hlt⟩ (by dsimp only; omega)
    · have hge : 2 ^ w ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm1_lt hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm2_lt hge)]
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hs_lt : m1 / 2 < 2 ^ (w - 1) := by omega
  have hne12 : (packRule w Phi).testBit m1 ≠ (packRule w Phi).testBit m2 := by
    rw [ht1, ht2]; exact hne
  have hdm1 := Nat.div_add_mod m1 2
  have hdm2 := Nat.div_add_mod m2 2
  have hdiff : m1 ≠ m2 := fun heq => hne12 (by rw [heq])
  have hne_s : (packRule w Phi).testBit (2 * (m1 / 2)) ≠
      (packRule w Phi).testBit (1 + 2 * (m1 / 2)) := by
    by_cases hp : m1 % 2 = 0
    · have e1 : m1 = 2 * (m1 / 2) := by omega
      have e2 : m2 = 1 + 2 * (m1 / 2) := by omega
      rw [e1, e2] at hne12; exact hne12
    · have e1 : m1 = 1 + 2 * (m1 / 2) := by omega
      have e2 : m2 = 2 * (m1 / 2) := by omega
      rw [e1, e2] at hne12; exact Ne.symm hne12
  exact hgo (2 ^ (w - 1)) (m1 / 2) hs_lt hne_s

private theorem checkDepLast_of_minimalSpan {w : Nat} (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi) : checkDepLast w (packRule w Phi) = true := by
  have hgo : ∀ (n s : Nat), s < n →
      (packRule w Phi).testBit s ≠ (packRule w Phi).testBit (s + 2 ^ (w - 1)) →
      checkDepLastGo (2 ^ (w - 1)) (packRule w Phi) n = true := by
    intro n s hs hne
    induction n with
    | zero => omega
    | succ n ih =>
      unfold checkDepLastGo
      dsimp only
      rw [Bool.or_eq_true]
      by_cases hsn : s = n
      · left; subst hsn; exact bool_xor_eq_true.mpr hne
      · right; exact ih (by omega)
  obtain ⟨u1, u2, hag, hne⟩ := hMS.2
  let m1 := packBitsFrom 0 w (fun j => if h : j < w then u1 ⟨j, h⟩ else false)
  let m2 := packBitsFrom 0 w (fun j => if h : j < w then u2 ⟨j, h⟩ else false)
  have hm1_lt : m1 < 2 ^ w := packBitsFrom_lt 0 w _
  have hm2_lt : m2 < 2 ^ w := packBitsFrom_lt 0 w _
  have ht1 : (packRule w Phi).testBit m1 = Phi u1 := by
    have e := testBit_packRule Phi m1
    rw [Nat.mod_eq_of_lt hm1_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have ht2 : (packRule w Phi).testBit m2 = Phi u2 := by
    have e := testBit_packRule Phi m2
    rw [Nat.mod_eq_of_lt hm2_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have h2half : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hmod : m1 % 2 ^ (w - 1) = m2 % 2 ^ (w - 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hlt : j < w - 1
    · have hjw : j < w := by omega
      simp only [hlt, decide_true, Bool.true_and]
      rw [packBitsFrom_testBit 0 w _ j hjw, packBitsFrom_testBit 0 w _ j hjw]
      simp only [Nat.zero_add, hjw, ↓reduceDIte]
      exact hag ⟨j, hjw⟩ (by dsimp only; omega)
    · simp [hlt]
  have hs_lt : m1 % 2 ^ (w - 1) < 2 ^ (w - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hne12 : (packRule w Phi).testBit m1 ≠ (packRule w Phi).testBit m2 := by
    rw [ht1, ht2]; exact hne
  have hdiff : m1 ≠ m2 := fun heq => hne12 (by rw [heq])
  have hdm1 := Nat.div_add_mod m1 (2 ^ (w - 1))
  have hdm2 := Nat.div_add_mod m2 (2 ^ (w - 1))
  have hq1 := div_lt_two_eq (show m1 < 2 * 2 ^ (w - 1) by omega)
  have hq2 := div_lt_two_eq (show m2 < 2 * 2 ^ (w - 1) by omega)
  have hne_s : (packRule w Phi).testBit (m1 % 2 ^ (w - 1)) ≠
      (packRule w Phi).testBit (m1 % 2 ^ (w - 1) + 2 ^ (w - 1)) := by
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · rw [h1, Nat.mul_zero, Nat.zero_add] at hdm1
      rw [h2, Nat.mul_zero, Nat.zero_add, ← hmod] at hdm2
      exact False.elim (hdiff (hdm1.symm.trans hdm2))
    · rw [h1, Nat.mul_zero, Nat.zero_add] at hdm1
      rw [h2, Nat.mul_one, ← hmod] at hdm2
      have e1 : m1 = m1 % 2 ^ (w - 1) := hdm1.symm
      have e2 : m2 = m1 % 2 ^ (w - 1) + 2 ^ (w - 1) := by omega
      rw [e1, e2] at hne12; exact hne12
    · rw [h1, Nat.mul_one] at hdm1
      rw [h2, Nat.mul_zero, Nat.zero_add, ← hmod] at hdm2
      have e1 : m1 = m1 % 2 ^ (w - 1) + 2 ^ (w - 1) := by omega
      have e2 : m2 = m1 % 2 ^ (w - 1) := hdm2.symm
      rw [e1, e2] at hne12; exact Ne.symm hne12
    · rw [h1, Nat.mul_one] at hdm1
      rw [h2, Nat.mul_one, ← hmod] at hdm2
      exact False.elim (hdiff (hdm1.symm.trans hdm2))
  exact hgo (2 ^ (w - 1)) (m1 % 2 ^ (w - 1)) hs_lt hne_s

private theorem isLeftPermutive_of_checkLP {w : Nat} (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (h : checkLP w (packRule w Phi) = true) : IsLeftPermutive w Phi := by
  have hall : ∀ (n : Nat), checkLPGo (packRule w Phi) n = true →
      ∀ s : Nat, s < n →
        (packRule w Phi).testBit (2 * s) ≠ (packRule w Phi).testBit (1 + 2 * s) := by
    intro n hn s hs
    induction n with
    | zero => omega
    | succ n ih =>
      unfold checkLPGo at hn
      dsimp only at hn
      rw [Bool.and_eq_true] at hn
      by_cases hsn : s = n
      · subst hsn; exact bool_xor_eq_true.mp hn.1
      · exact ih hn.2 (by omega)
  refine ⟨hw, fun u1 u2 hag hne0 => ?_⟩
  let m1 := packBitsFrom 0 w (fun j => if h : j < w then u1 ⟨j, h⟩ else false)
  let m2 := packBitsFrom 0 w (fun j => if h : j < w then u2 ⟨j, h⟩ else false)
  have hm1_lt : m1 < 2 ^ w := packBitsFrom_lt 0 w _
  have hm2_lt : m2 < 2 ^ w := packBitsFrom_lt 0 w _
  have ht1 : (packRule w Phi).testBit m1 = Phi u1 := by
    have e := testBit_packRule Phi m1
    rw [Nat.mod_eq_of_lt hm1_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have ht2 : (packRule w Phi).testBit m2 = Phi u2 := by
    have e := testBit_packRule Phi m2
    rw [Nat.mod_eq_of_lt hm2_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have hdiv : m1 / 2 = m2 / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_div_two, Nat.testBit_div_two]
    by_cases hlt : j + 1 < w
    · rw [packBitsFrom_testBit 0 w _ (j + 1) hlt, packBitsFrom_testBit 0 w _ (j + 1) hlt]
      simp only [Nat.zero_add, hlt, ↓reduceDIte]
      exact hag ⟨j + 1, hlt⟩ (by dsimp only; omega)
    · have hge : 2 ^ w ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm1_lt hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm2_lt hge)]
  have hb0_ne : m1.testBit 0 ≠ m2.testBit 0 := by
    rw [packBitsFrom_testBit 0 w _ 0 (by omega), packBitsFrom_testBit 0 w _ 0 (by omega)]
    simp only [Nat.zero_add, show 0 < w by omega, ↓reduceDIte]
    exact hne0
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hs_lt : m1 / 2 < 2 ^ (w - 1) := by omega
  have hne_s := hall (2 ^ (w - 1)) h (m1 / 2) hs_lt
  have hdm1 := Nat.div_add_mod m1 2
  have hdm2 := Nat.div_add_mod m2 2
  rw [← ht1, ← ht2]
  have hr1 : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
  have hr2 : m2 % 2 = 0 ∨ m2 % 2 = 1 := by omega
  rw [Nat.testBit_zero, Nat.testBit_zero] at hb0_ne
  rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
  · simp [r1, r2] at hb0_ne
  · rw [show m1 = 2 * (m1 / 2) by omega, show m2 = 1 + 2 * (m1 / 2) by omega]; exact hne_s
  · rw [show m1 = 1 + 2 * (m1 / 2) by omega, show m2 = 2 * (m1 / 2) by omega]; exact Ne.symm hne_s
  · simp [r1, r2] at hb0_ne

private theorem isRightPermutive_of_checkRP {w : Nat} (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (h : checkRP w (packRule w Phi) = true) : IsRightPermutive w Phi := by
  have hall : ∀ (n : Nat), checkRPGo (2 ^ (w - 1)) (packRule w Phi) n = true →
      ∀ s : Nat, s < n →
        (packRule w Phi).testBit s ≠ (packRule w Phi).testBit (s + 2 ^ (w - 1)) := by
    intro n hn s hs
    induction n with
    | zero => omega
    | succ n ih =>
      unfold checkRPGo at hn
      dsimp only at hn
      rw [Bool.and_eq_true] at hn
      by_cases hsn : s = n
      · subst hsn; exact bool_xor_eq_true.mp hn.1
      · exact ih hn.2 (by omega)
  refine ⟨hw, fun u1 u2 hag hnel => ?_⟩
  let m1 := packBitsFrom 0 w (fun j => if h : j < w then u1 ⟨j, h⟩ else false)
  let m2 := packBitsFrom 0 w (fun j => if h : j < w then u2 ⟨j, h⟩ else false)
  have hm1_lt : m1 < 2 ^ w := packBitsFrom_lt 0 w _
  have hm2_lt : m2 < 2 ^ w := packBitsFrom_lt 0 w _
  have ht1 : (packRule w Phi).testBit m1 = Phi u1 := by
    have e := testBit_packRule Phi m1
    rw [Nat.mod_eq_of_lt hm1_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have ht2 : (packRule w Phi).testBit m2 = Phi u2 := by
    have e := testBit_packRule Phi m2
    rw [Nat.mod_eq_of_lt hm2_lt] at e
    rw [e]; congr 1; funext j
    rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
    simp only [j.isLt, ↓reduceDIte]
  have h2half : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hmod : m1 % 2 ^ (w - 1) = m2 % 2 ^ (w - 1) := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hlt : j < w - 1
    · have hjw : j < w := by omega
      simp only [hlt, decide_true, Bool.true_and]
      rw [packBitsFrom_testBit 0 w _ j hjw, packBitsFrom_testBit 0 w _ j hjw]
      simp only [Nat.zero_add, hjw, ↓reduceDIte]
      exact hag ⟨j, hjw⟩ (by dsimp only; omega)
    · simp [hlt]
  have hbl_ne : m1.testBit (w - 1) ≠ m2.testBit (w - 1) := by
    rw [packBitsFrom_testBit 0 w _ (w - 1) (by omega),
        packBitsFrom_testBit 0 w _ (w - 1) (by omega)]
    simp only [Nat.zero_add, show w - 1 < w by omega, ↓reduceDIte]
    exact hnel
  have hs_lt : m1 % 2 ^ (w - 1) < 2 ^ (w - 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hne_s := hall (2 ^ (w - 1)) h (m1 % 2 ^ (w - 1)) hs_lt
  have hq1 := div_lt_two_eq (show m1 < 2 * 2 ^ (w - 1) by omega)
  have hq2 := div_lt_two_eq (show m2 < 2 * 2 ^ (w - 1) by omega)
  have hdm1 := Nat.div_add_mod m1 (2 ^ (w - 1))
  have hdm2 := Nat.div_add_mod m2 (2 ^ (w - 1))
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hbl_ne
  rw [← ht1, ← ht2]
  rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
  · simp [h1, h2] at hbl_ne
  · rw [h1, Nat.mul_zero, Nat.zero_add] at hdm1
    rw [h2, Nat.mul_one, ← hmod] at hdm2
    rw [show m1 = m1 % 2 ^ (w - 1) from hdm1.symm,
        show m2 = m1 % 2 ^ (w - 1) + 2 ^ (w - 1) by omega]
    exact hne_s
  · rw [h1, Nat.mul_one] at hdm1
    rw [h2, Nat.mul_zero, Nat.zero_add, ← hmod] at hdm2
    rw [show m1 = m1 % 2 ^ (w - 1) + 2 ^ (w - 1) by omega,
        show m2 = m1 % 2 ^ (w - 1) from hdm2.symm]
    exact Ne.symm hne_s
  · simp [h1, h2] at hbl_ne

/-! ### 256-bit SIMD SWAR popcount and balanced-tree width-4 sieve -/

private def all256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def all128 : Nat := 0xffffffffffffffffffffffffffffffff
private def U0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
private def U1 : Nat := 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
private def U2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
private def U3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
private def U4 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
private def U5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
private def U6 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
private def U7 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000

private def m1_128 : Nat := 0x55555555555555555555555555555555
private def m2_128 : Nat := 0x33333333333333333333333333333333
private def m4_128 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def m8_128 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
private def m16_128 : Nat := 0xffff0000ffff0000ffff0000ffff
private def m32_128 : Nat := 0xffffffff00000000ffffffff
private def m64_128 : Nat := 0xffffffffffffffff

private def m1_256 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
private def m2_256 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
private def m4_256 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def m8_256 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
private def m16_256 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
private def m32_256 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
private def m64_256 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff

private def popStep (sh m x : Nat) : Nat := (x &&& m) + ((x >>> sh) &&& m)

private def pop8 (x : Nat) : Nat :=
  popStep 4 0x0f (popStep 2 0x33 (popStep 1 0x55 (x &&& 0xff)))

private def pop16 (x : Nat) : Nat :=
  popStep 8 0xff (popStep 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 (x &&& 0xffff))))

private def pop32 (x : Nat) : Nat :=
  popStep 16 0xffff (popStep 8 0x00ff00ff (popStep 4 0x0f0f0f0f
    (popStep 2 0x33333333 (popStep 1 0x55555555 (x &&& 0xffffffff)))))

private def pop64 (x : Nat) : Nat :=
  popStep 32 0xffffffff (popStep 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff
    (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333
      (popStep 1 0x5555555555555555 (x &&& 0xffffffffffffffff))))))

private def pop128 (x : Nat) : Nat :=
  popStep 64 m64_128 (popStep 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128
    (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x &&& all128)))))))

private def pop256 (x : Nat) : Nat :=
  popStep 128 all128 (popStep 64 m64_256 (popStep 32 m32_256 (popStep 16 m16_256
    (popStep 8 m8_256 (popStep 4 m4_256 (popStep 2 m2_256
      (popStep 1 m1_256 (x &&& all256))))))))

private def pack2 (W a b : Nat) : Nat := a + 2 ^ W * b

private theorem pack2_testBit (W a b : Nat) (ha : a < 2 ^ W) (j : Nat) :
    (pack2 W a b).testBit j = if j < W then a.testBit j else b.testBit (j - W) := by
  induction W generalizing a b j with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [pack2]
  | succ W ih =>
    have hpow : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 2 < 2 ^ W := by omega
    have hdecomp : pack2 (W + 1) a b = bitCons (a.testBit 0) (pack2 W (a / 2) b) := by
      unfold pack2 bitCons
      rw [hpow, Nat.testBit_zero, Nat.mul_assoc]
      have hd := Nat.div_add_mod a 2
      have hrm : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hrm with hrm | hrm <;> simp [hrm, Bool.toNat] <;> omega
    rw [hdecomp]
    cases j with
    | zero => rw [bitCons_testBit_zero]; simp
    | succ j =>
      rw [bitCons_testBit_succ, ih (a / 2) b ha' j]
      by_cases hj : j < W
      · have hjs : j + 1 < W + 1 := by omega
        simp only [hj, hjs, ↓reduceIte, Nat.testBit_succ]
      · have hns : ¬ j + 1 < W + 1 := by omega
        simp only [hj, hns, ↓reduceIte]
        congr 1; omega

private theorem pack2_and (W a b m : Nat) (ha : a < 2 ^ W) (hm : m < 2 ^ W) :
    pack2 W a b &&& pack2 W m m = pack2 W (a &&& m) (b &&& m) := by
  have ham : a &&& m < 2 ^ W := Nat.lt_of_le_of_lt Nat.and_le_right hm
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, pack2_testBit W a b ha j, pack2_testBit W m m hm j,
      pack2_testBit W (a &&& m) (b &&& m) ham j]
  by_cases hj : j < W <;> simp [hj, Nat.testBit_and]

private theorem pack2_shr_and (W sh a b m : Nat) (hsh : sh ≤ W) (ha : a < 2 ^ W)
    (hm : m < 2 ^ (W - sh)) :
    ((pack2 W a b) >>> sh) &&& pack2 W m m = pack2 W ((a >>> sh) &&& m) ((b >>> sh) &&& m) := by
  have hmW : m < 2 ^ W := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have ham : (a >>> sh) &&& m < 2 ^ W := Nat.lt_of_le_of_lt Nat.and_le_right hmW
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, pack2_testBit W a b ha (sh + j),
      pack2_testBit W m m hmW j, pack2_testBit W ((a >>> sh) &&& m) ((b >>> sh) &&& m) ham j]
  by_cases hj : j < W
  · simp only [hj, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hjm : j < W - sh
    · have hsj : sh + j < W := by omega
      simp [hsj]
    · have hge : 2 ^ (W - sh) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hge), Bool.and_false, Bool.and_false]
  · have hsj : ¬ sh + j < W := by omega
    simp only [hj, hsj, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    congr 2; omega

private theorem pack2_add (W a1 b1 a2 b2 : Nat) :
    pack2 W a1 b1 + pack2 W a2 b2 = pack2 W (a1 + a2) (b1 + b2) := by
  unfold pack2; rw [Nat.mul_add]; omega

private theorem popStep_lt (W sh m x : Nat) (hsh : 1 ≤ sh) (hshW : sh ≤ W)
    (hm : m < 2 ^ (W - sh)) : popStep sh m x < 2 ^ W := by
  unfold popStep
  have h1 : x &&& m ≤ m := Nat.and_le_right
  have h2 : (x >>> sh) &&& m ≤ m := Nat.and_le_right
  have hp : 2 * 2 ^ (W - sh) ≤ 2 ^ W := by
    rw [show 2 * 2 ^ (W - sh) = 2 ^ (W - sh + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem popStep_pack2 (W sh : Nat) {a b : Nat} (m : Nat) (hsh : sh ≤ W) (ha : a < 2 ^ W)
    (hm : m < 2 ^ (W - sh)) :
    popStep sh (pack2 W m m) (pack2 W a b) = pack2 W (popStep sh m a) (popStep sh m b) := by
  have hmW : m < 2 ^ W := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  unfold popStep
  rw [pack2_and W a b m ha hmW, pack2_shr_and W sh a b m hsh ha hm, pack2_add]

private theorem popStep_top (W a b : Nat) (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    popStep W (2 ^ W - 1) (pack2 W a b) = a + b := by
  unfold popStep
  have hlo : pack2 W a b &&& (2 ^ W - 1) = a := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; unfold pack2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hhi : ((pack2 W a b) >>> W) &&& (2 ^ W - 1) = b := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]; unfold pack2
    rw [Nat.add_mul_div_left a b (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha,
        Nat.zero_add, Nat.mod_eq_of_lt hb]
  rw [hlo, hhi]

private theorem and_split_pack2 (W x : Nat) :
    x &&& (2 ^ (2 * W) - 1) = pack2 W (x % 2 ^ W) ((x / 2 ^ W) % 2 ^ W) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; unfold pack2
  have hpos : 0 < 2 ^ W := Nat.pow_pos (by decide)
  have hmul : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [Nat.two_mul, Nat.pow_add]
  have h1 := Nat.div_add_mod x (2 ^ W)
  have h2 := Nat.div_add_mod (x / 2 ^ W) (2 ^ W)
  have hr : x % 2 ^ W < 2 ^ W := Nat.mod_lt x hpos
  have hr2 : (x / 2 ^ W) % 2 ^ W < 2 ^ W := Nat.mod_lt (x / 2 ^ W) hpos
  have hxd : x = 2 ^ (2 * W) * ((x / 2 ^ W) / 2 ^ W) + (x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W)) := by
    calc x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := h1.symm
      _ = 2 ^ W * (2 ^ W * ((x / 2 ^ W) / 2 ^ W) + (x / 2 ^ W) % 2 ^ W) + x % 2 ^ W := by rw [h2]
      _ = 2 ^ (2 * W) * ((x / 2 ^ W) / 2 ^ W) + (x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, ← hmul]; omega
  have hrem_lt : x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W) < 2 ^ (2 * W) := by
    rw [hmul]
    calc x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W)
        < 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W) := Nat.add_lt_add_right hr _
      _ = 2 ^ W * ((x / 2 ^ W) % 2 ^ W + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_left _ hr2
  calc x % 2 ^ (2 * W)
      = (2 ^ (2 * W) * ((x / 2 ^ W) / 2 ^ W) + (x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W))) % 2 ^ (2 * W) :=
          congrArg (· % 2 ^ (2 * W)) hxd
    _ = (x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W)) % 2 ^ (2 * W) := Nat.mul_add_mod _ _ _
    _ = x % 2 ^ W + 2 ^ W * ((x / 2 ^ W) % 2 ^ W) := Nat.mod_eq_of_lt hrem_lt

private theorem pop8_all_ok :
    Nat.rec true (fun b ih => Bool.and (Nat.beq (pop8 b) (cntRange b.testBit 8)) ih) 256 = true := by
  decide +kernel

private theorem pop8_eq_cntRange (b : Nat) (hb : b < 256) : pop8 b = cntRange b.testBit 8 := by
  have hall : ∀ n,
      Nat.rec true (fun i ih => Bool.and (Nat.beq (pop8 i) (cntRange i.testBit 8)) ih) n = true →
      ∀ i, i < n → pop8 i = cntRange i.testBit 8 := by
    intro n hn i hi
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hin : i = n
      · subst hin; exact Nat.beq_eq.mp hn.1
      · exact ih hn.2 (by omega)
  exact hall 256 pop8_all_ok b hb

private theorem cntRange_split_two_pow (W x : Nat) :
    cntRange x.testBit (2 * W) =
      cntRange (x % 2 ^ W).testBit W + cntRange ((x / 2 ^ W) % 2 ^ W).testBit W := by
  rw [Nat.two_mul, cntRange_add]
  congr 1
  · apply cntRange_congr; intro u hu
    rw [Nat.testBit_mod_two_pow]; simp [hu]
  · apply cntRange_congr; intro u hu
    rw [Nat.testBit_mod_two_pow]; simp only [hu, decide_true, Bool.true_and]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private theorem pop16_eq_pop8 (x : Nat) : pop16 x = pop8 (x % 256) + pop8 ((x / 256) % 256) := by
  have hp : 0 < 2 ^ 8 := by decide
  have ha : x % 256 < 2 ^ 8 := Nat.mod_lt x hp
  have hb : (x / 256) % 256 < 2 ^ 8 := Nat.mod_lt _ hp
  unfold pop16 pop8
  rw [show (0xffff : Nat) = 2 ^ (2 * 8) - 1 by decide, and_split_pack2 8 x]
  rw [show (0x5555 : Nat) = pack2 8 0x55 0x55 by decide,
      show (0x3333 : Nat) = pack2 8 0x33 0x33 by decide,
      show (0x0f0f : Nat) = pack2 8 0x0f 0x0f by decide,
      show (0xff : Nat) = 2 ^ 8 - 1 by decide]
  have s1 := popStep_pack2 8 1 0x55 (b := (x / 256) % 256) (by decide) ha (by decide)
  have l1 := popStep_lt 8 1 0x55 (x % 256) (by decide) (by decide) (by decide)
  have l1b := popStep_lt 8 1 0x55 ((x / 256) % 256) (by decide) (by decide) (by decide)
  have s2 := popStep_pack2 8 2 0x33 (a := popStep 1 0x55 (x % 256)) (b := popStep 1 0x55 ((x / 256) % 256)) (by decide) l1 (by decide)
  have l2 := popStep_lt 8 2 0x33 (popStep 1 0x55 (x % 256)) (by decide) (by decide) (by decide)
  have l2b := popStep_lt 8 2 0x33 (popStep 1 0x55 ((x / 256) % 256)) (by decide) (by decide) (by decide)
  have s3 := popStep_pack2 8 4 0x0f (a := popStep 2 0x33 (popStep 1 0x55 (x % 256))) (b := popStep 2 0x33 (popStep 1 0x55 ((x / 256) % 256))) (by decide) l2 (by decide)
  have l3 := popStep_lt 8 4 0x0f (popStep 2 0x33 (popStep 1 0x55 (x % 256))) (by decide) (by decide) (by decide)
  have l3b := popStep_lt 8 4 0x0f (popStep 2 0x33 (popStep 1 0x55 ((x / 256) % 256))) (by decide) (by decide) (by decide)
  rw [s1, s2, s3, popStep_top 8 _ _ l3 l3b]
  have ha0 : (x % 256) &&& 0xff = x % 256 := by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
  have hb0 : ((x / 256) % 256) &&& 0xff = (x / 256) % 256 := by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
  rw [ha0, hb0]

private theorem pop16_eq_cntRange (x : Nat) : pop16 x = cntRange x.testBit 16 := by
  have hp : 0 < 256 := by decide
  rw [pop16_eq_pop8, pop8_eq_cntRange _ (Nat.mod_lt x hp), pop8_eq_cntRange _ (Nat.mod_lt _ hp),
      show (16 : Nat) = 2 * 8 by decide, cntRange_split_two_pow 8 x]

private theorem pop32_eq_cntRange (x : Nat) : pop32 x = cntRange x.testBit 32 := by
  have hp : 0 < 2 ^ 16 := by decide
  have ha : x % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt x hp
  have hb : (x / 2 ^ 16) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ hp
  have heq : pop32 x = pop16 (x % 2 ^ 16) + pop16 ((x / 2 ^ 16) % 2 ^ 16) := by
    unfold pop32 pop16
    rw [show (0xffffffff : Nat) = 2 ^ (2 * 16) - 1 by decide, and_split_pack2 16 x]
    rw [show (0x55555555 : Nat) = pack2 16 0x5555 0x5555 by decide,
        show (0x33333333 : Nat) = pack2 16 0x3333 0x3333 by decide,
        show (0x0f0f0f0f : Nat) = pack2 16 0x0f0f 0x0f0f by decide,
        show (0x00ff00ff : Nat) = pack2 16 0xff 0xff by decide,
        show (0xffff : Nat) = 2 ^ 16 - 1 by decide]
    have s1 := popStep_pack2 16 1 0x5555 (a := x % 2 ^ 16) (b := (x / 2 ^ 16) % 2 ^ 16) (by decide) ha (by decide)
    have l1 := popStep_lt 16 1 0x5555 (x % 2 ^ 16) (by decide) (by decide) (by decide)
    have s2 := popStep_pack2 16 2 0x3333 (a := popStep 1 0x5555 (x % 2 ^ 16)) (b := popStep 1 0x5555 ((x / 2 ^ 16) % 2 ^ 16)) (by decide) l1 (by decide)
    have l2 := popStep_lt 16 2 0x3333 (popStep 1 0x5555 (x % 2 ^ 16)) (by decide) (by decide) (by decide)
    have s3 := popStep_pack2 16 4 0x0f0f (a := popStep 2 0x3333 (popStep 1 0x5555 (x % 2 ^ 16))) (b := popStep 2 0x3333 (popStep 1 0x5555 ((x / 2 ^ 16) % 2 ^ 16))) (by decide) l2 (by decide)
    have l3 := popStep_lt 16 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 (x % 2 ^ 16))) (by decide) (by decide) (by decide)
    have s4 := popStep_pack2 16 8 0xff (a := popStep 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 (x % 2 ^ 16)))) (b := popStep 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 ((x / 2 ^ 16) % 2 ^ 16)))) (by decide) l3 (by decide)
    have l4 := popStep_lt 16 8 0xff (popStep 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 (x % 2 ^ 16)))) (by decide) (by decide) (by decide)
    have l4b := popStep_lt 16 8 0xff (popStep 4 0x0f0f (popStep 2 0x3333 (popStep 1 0x5555 ((x / 2 ^ 16) % 2 ^ 16)))) (by decide) (by decide) (by decide)
    rw [s1, s2, s3, s4, popStep_top 16 _ _ l4 l4b]
    have ha0 : (x % 2 ^ 16) &&& (2 ^ 16 - 1) = x % 2 ^ 16 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    have hb0 : ((x / 2 ^ 16) % 2 ^ 16) &&& (2 ^ 16 - 1) = (x / 2 ^ 16) % 2 ^ 16 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    rw [ha0, hb0]
  rw [heq, pop16_eq_cntRange, pop16_eq_cntRange, show (32 : Nat) = 2 * 16 by decide, cntRange_split_two_pow 16 x]

private theorem pop64_eq_cntRange (x : Nat) : pop64 x = cntRange x.testBit 64 := by
  have hp : 0 < 2 ^ 32 := by decide
  have ha : x % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt x hp
  have hb : (x / 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ hp
  have heq : pop64 x = pop32 (x % 2 ^ 32) + pop32 ((x / 2 ^ 32) % 2 ^ 32) := by
    unfold pop64 pop32
    rw [show (0xffffffffffffffff : Nat) = 2 ^ (2 * 32) - 1 by decide, and_split_pack2 32 x]
    rw [show (0x5555555555555555 : Nat) = pack2 32 0x55555555 0x55555555 by decide,
        show (0x3333333333333333 : Nat) = pack2 32 0x33333333 0x33333333 by decide,
        show (0x0f0f0f0f0f0f0f0f : Nat) = pack2 32 0x0f0f0f0f 0x0f0f0f0f by decide,
        show (0x00ff00ff00ff00ff : Nat) = pack2 32 0x00ff00ff 0x00ff00ff by decide,
        show (0x0000ffff0000ffff : Nat) = pack2 32 0xffff 0xffff by decide,
        show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide]
    have s1 := popStep_pack2 32 1 0x55555555 (a := x % 2 ^ 32) (b := (x / 2 ^ 32) % 2 ^ 32) (by decide) ha (by decide)
    have l1 := popStep_lt 32 1 0x55555555 (x % 2 ^ 32) (by decide) (by decide) (by decide)
    have s2 := popStep_pack2 32 2 0x33333333 (a := popStep 1 0x55555555 (x % 2 ^ 32)) (b := popStep 1 0x55555555 ((x / 2 ^ 32) % 2 ^ 32)) (by decide) l1 (by decide)
    have l2 := popStep_lt 32 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32)) (by decide) (by decide) (by decide)
    have s3 := popStep_pack2 32 4 0x0f0f0f0f (a := popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32))) (b := popStep 2 0x33333333 (popStep 1 0x55555555 ((x / 2 ^ 32) % 2 ^ 32))) (by decide) l2 (by decide)
    have l3 := popStep_lt 32 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32))) (by decide) (by decide) (by decide)
    have s4 := popStep_pack2 32 8 0x00ff00ff (a := popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32)))) (b := popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 ((x / 2 ^ 32) % 2 ^ 32)))) (by decide) l3 (by decide)
    have l4 := popStep_lt 32 8 0x00ff00ff (popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32)))) (by decide) (by decide) (by decide)
    have s5 := popStep_pack2 32 16 0xffff (a := popStep 8 0x00ff00ff (popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32))))) (b := popStep 8 0x00ff00ff (popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 ((x / 2 ^ 32) % 2 ^ 32))))) (by decide) l4 (by decide)
    have l5 := popStep_lt 32 16 0xffff (popStep 8 0x00ff00ff (popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 (x % 2 ^ 32))))) (by decide) (by decide) (by decide)
    have l5b := popStep_lt 32 16 0xffff (popStep 8 0x00ff00ff (popStep 4 0x0f0f0f0f (popStep 2 0x33333333 (popStep 1 0x55555555 ((x / 2 ^ 32) % 2 ^ 32))))) (by decide) (by decide) (by decide)
    rw [s1, s2, s3, s4, s5, popStep_top 32 _ _ l5 l5b]
    have ha0 : (x % 2 ^ 32) &&& (2 ^ 32 - 1) = x % 2 ^ 32 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    have hb0 : ((x / 2 ^ 32) % 2 ^ 32) &&& (2 ^ 32 - 1) = (x / 2 ^ 32) % 2 ^ 32 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    rw [ha0, hb0]
  rw [heq, pop32_eq_cntRange, pop32_eq_cntRange, show (64 : Nat) = 2 * 32 by decide, cntRange_split_two_pow 32 x]

private theorem pop128_eq_cntRange (x : Nat) : pop128 x = cntRange x.testBit 128 := by
  have hp : 0 < 2 ^ 64 := Nat.pow_pos (by decide)
  have ha : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt x hp
  have hb : (x / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hp
  have heq : pop128 x = pop64 (x % 2 ^ 64) + pop64 ((x / 2 ^ 64) % 2 ^ 64) := by
    unfold pop128 pop64
    rw [show all128 = 2 ^ (2 * 64) - 1 by decide, and_split_pack2 64 x]
    rw [show m1_128 = pack2 64 0x5555555555555555 0x5555555555555555 by decide,
        show m2_128 = pack2 64 0x3333333333333333 0x3333333333333333 by decide,
        show m4_128 = pack2 64 0x0f0f0f0f0f0f0f0f 0x0f0f0f0f0f0f0f0f by decide,
        show m8_128 = pack2 64 0x00ff00ff00ff00ff 0x00ff00ff00ff00ff by decide,
        show m16_128 = pack2 64 0x0000ffff0000ffff 0x0000ffff0000ffff by decide,
        show m32_128 = pack2 64 0xffffffff 0xffffffff by decide,
        show m64_128 = 2 ^ 64 - 1 by decide,
        show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 by decide]
    have s1 := popStep_pack2 64 1 0x5555555555555555 (a := x % 2 ^ 64) (b := (x / 2 ^ 64) % 2 ^ 64) (by decide) ha (by decide)
    have l1 := popStep_lt 64 1 0x5555555555555555 (x % 2 ^ 64) (by decide) (by decide) (by decide)
    have s2 := popStep_pack2 64 2 0x3333333333333333 (a := popStep 1 0x5555555555555555 (x % 2 ^ 64)) (b := popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64)) (by decide) l1 (by decide)
    have l2 := popStep_lt 64 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64)) (by decide) (by decide) (by decide)
    have s3 := popStep_pack2 64 4 0x0f0f0f0f0f0f0f0f (a := popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64))) (b := popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64))) (by decide) l2 (by decide)
    have l3 := popStep_lt 64 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64))) (by decide) (by decide) (by decide)
    have s4 := popStep_pack2 64 8 0x00ff00ff00ff00ff (a := popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64)))) (b := popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64)))) (by decide) l3 (by decide)
    have l4 := popStep_lt 64 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64)))) (by decide) (by decide) (by decide)
    have s5 := popStep_pack2 64 16 0x0000ffff0000ffff (a := popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64))))) (b := popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64))))) (by decide) l4 (by decide)
    have l5 := popStep_lt 64 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64))))) (by decide) (by decide) (by decide)
    have s6 := popStep_pack2 64 32 0xffffffff (a := popStep 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64)))))) (b := popStep 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64)))))) (by decide) l5 (by decide)
    have l6 := popStep_lt 64 32 0xffffffff (popStep 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 (x % 2 ^ 64)))))) (by decide) (by decide) (by decide)
    have l6b := popStep_lt 64 32 0xffffffff (popStep 16 0x0000ffff0000ffff (popStep 8 0x00ff00ff00ff00ff (popStep 4 0x0f0f0f0f0f0f0f0f (popStep 2 0x3333333333333333 (popStep 1 0x5555555555555555 ((x / 2 ^ 64) % 2 ^ 64)))))) (by decide) (by decide) (by decide)
    rw [s1, s2, s3, s4, s5, s6, popStep_top 64 _ _ l6 l6b]
    have ha0 : (x % 2 ^ 64) &&& (2 ^ 64 - 1) = x % 2 ^ 64 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    have hb0 : ((x / 2 ^ 64) % 2 ^ 64) &&& (2 ^ 64 - 1) = (x / 2 ^ 64) % 2 ^ 64 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    rw [ha0, hb0]
  rw [heq, pop64_eq_cntRange, pop64_eq_cntRange, show (128 : Nat) = 2 * 64 by decide, cntRange_split_two_pow 64 x]

private theorem pop256_eq_cntRange (x : Nat) : pop256 x = cntRange x.testBit 256 := by
  have hp : 0 < 2 ^ 128 := Nat.pow_pos (by decide)
  have ha : x % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt x hp
  have hb : (x / 2 ^ 128) % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ hp
  have heq : pop256 x = pop128 (x % 2 ^ 128) + pop128 ((x / 2 ^ 128) % 2 ^ 128) := by
    unfold pop256 pop128
    rw [show all256 = 2 ^ (2 * 128) - 1 by decide, and_split_pack2 128 x]
    rw [show m1_256 = pack2 128 m1_128 m1_128 by decide,
        show m2_256 = pack2 128 m2_128 m2_128 by decide,
        show m4_256 = pack2 128 m4_128 m4_128 by decide,
        show m8_256 = pack2 128 m8_128 m8_128 by decide,
        show m16_256 = pack2 128 m16_128 m16_128 by decide,
        show m32_256 = pack2 128 m32_128 m32_128 by decide,
        show m64_256 = pack2 128 m64_128 m64_128 by decide,
        show all128 = 2 ^ 128 - 1 by decide]
    have s1 := popStep_pack2 128 1 m1_128 (a := x % 2 ^ 128) (b := (x / 2 ^ 128) % 2 ^ 128) (by decide) ha (by decide)
    have l1 := popStep_lt 128 1 m1_128 (x % 2 ^ 128) (by decide) (by decide) (by decide)
    have s2 := popStep_pack2 128 2 m2_128 (a := popStep 1 m1_128 (x % 2 ^ 128)) (b := popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128)) (by decide) l1 (by decide)
    have l2 := popStep_lt 128 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128)) (by decide) (by decide) (by decide)
    have s3 := popStep_pack2 128 4 m4_128 (a := popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))) (b := popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128))) (by decide) l2 (by decide)
    have l3 := popStep_lt 128 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))) (by decide) (by decide) (by decide)
    have s4 := popStep_pack2 128 8 m8_128 (a := popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128)))) (b := popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128)))) (by decide) l3 (by decide)
    have l4 := popStep_lt 128 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128)))) (by decide) (by decide) (by decide)
    have s5 := popStep_pack2 128 16 m16_128 (a := popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))))) (b := popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128))))) (by decide) l4 (by decide)
    have l5 := popStep_lt 128 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))))) (by decide) (by decide) (by decide)
    have s6 := popStep_pack2 128 32 m32_128 (a := popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128)))))) (b := popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128)))))) (by decide) l5 (by decide)
    have l6 := popStep_lt 128 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128)))))) (by decide) (by decide) (by decide)
    have s7 := popStep_pack2 128 64 m64_128 (a := popStep 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))))))) (b := popStep 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128))))))) (by decide) l6 (by decide)
    have l7 := popStep_lt 128 64 m64_128 (popStep 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 (x % 2 ^ 128))))))) (by decide) (by decide) (by decide)
    have l7b := popStep_lt 128 64 m64_128 (popStep 32 m32_128 (popStep 16 m16_128 (popStep 8 m8_128 (popStep 4 m4_128 (popStep 2 m2_128 (popStep 1 m1_128 ((x / 2 ^ 128) % 2 ^ 128))))))) (by decide) (by decide) (by decide)
    rw [s1, s2, s3, s4, s5, s6, s7, popStep_top 128 _ _ l7 l7b]
    have ha0 : (x % 2 ^ 128) &&& (2 ^ 128 - 1) = x % 2 ^ 128 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    have hb0 : ((x / 2 ^ 128) % 2 ^ 128) &&& (2 ^ 128 - 1) = (x / 2 ^ 128) % 2 ^ 128 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    rw [ha0, hb0]
  rw [heq, pop128_eq_cntRange, pop128_eq_cntRange, show (256 : Nat) = 2 * 128 by decide, cntRange_split_two_pow 128 x]

private noncomputable def bMask (tt k : Nat) : Nat :=
  Bool.rec 0 all256 (tt.testBit k)

private def mux256 (sel f t : Nat) : Nat :=
  (sel &&& t) ||| ((all256 ^^^ sel) &&& f)

private noncomputable def eval4Mask (tt a b c d : Nat) : Nat :=
  let m000 := mux256 a (bMask tt 0) (bMask tt 1)
  let m001 := mux256 a (bMask tt 2) (bMask tt 3)
  let m010 := mux256 a (bMask tt 4) (bMask tt 5)
  let m011 := mux256 a (bMask tt 6) (bMask tt 7)
  let m100 := mux256 a (bMask tt 8) (bMask tt 9)
  let m101 := mux256 a (bMask tt 10) (bMask tt 11)
  let m110 := mux256 a (bMask tt 12) (bMask tt 13)
  let m111 := mux256 a (bMask tt 14) (bMask tt 15)
  let m00 := mux256 b m000 m001
  let m01 := mux256 b m010 m011
  let m10 := mux256 b m100 m101
  let m11 := mux256 b m110 m111
  let m0 := mux256 c m00 m01
  let m1 := mux256 c m10 m11
  mux256 d m0 m1

private theorem all256_testBit {u : Nat} (hu : u < 256) : all256.testBit u = true := by
  rw [show all256 = 2 ^ 256 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [hu]

private theorem eval4Mask_testBit (tt a b c d u : Nat) (hu : u < 256) :
    (eval4Mask tt a b c d).testBit u =
      tt.testBit (bitCons (a.testBit u) (bitCons (b.testBit u)
        (bitCons (c.testBit u) (bitCons (d.testBit u) 0)))) := by
  have hmux : ∀ sel f t, (mux256 sel f t).testBit u = if sel.testBit u then t.testBit u else f.testBit u := by
    intro sel f t
    unfold mux256
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, all256_testBit hu]
    cases sel.testBit u <;> simp
  have hbm : ∀ k, (bMask tt k).testBit u = tt.testBit k := by
    intro k; unfold bMask; cases h : tt.testBit k <;> simp [all256_testBit hu]
  unfold eval4Mask
  simp only [hmux, hbm]
  cases a.testBit u <;> cases b.testBit u <;> cases c.testBit u <;> cases d.testBit u <;> rfl

private def uMask : Nat → Nat
  | 0 => U0 | 1 => U1 | 2 => U2 | 3 => U3 | 4 => U4 | 5 => U5 | 6 => U6 | _ => U7

private theorem uMasks_ok :
    Nat.rec true (fun u ih =>
      Bool.and
        (Nat.rec true (fun k ihk =>
          Bool.and (Bool.not (Bool.xor ((uMask k).testBit u) (u.testBit k))) ihk) 8)
        ih) 256 = true := by
  decide +kernel

private theorem uMask_testBit (k u : Nat) (hk : k < 8) (hu : u < 256) :
    (uMask k).testBit u = u.testBit k := by
  have houter : ∀ n,
      Nat.rec true (fun u ih =>
        Bool.and
          (Nat.rec true (fun k ihk =>
            Bool.and (Bool.not (Bool.xor ((uMask k).testBit u) (u.testBit k))) ihk) 8)
          ih) n = true →
      ∀ u, u < n → ∀ k, k < 8 → (uMask k).testBit u = u.testBit k := by
    intro n hn u hu' k hk'
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hun : u = n
      · subst hun
        have hinner : ∀ m,
            Nat.rec true (fun k ihk =>
              Bool.and (Bool.not (Bool.xor ((uMask k).testBit u) (u.testBit k))) ihk) m = true →
            ∀ k, k < m → (uMask k).testBit u = u.testBit k := by
          intro m hm k hk''
          induction m with
          | zero => omega
          | succ m ihm =>
            dsimp only at hm; rw [Bool.and_eq_true] at hm
            by_cases hkm : k = m
            · subst hkm
              cases ha : (uMask k).testBit u <;> cases hb : u.testBit k <;> simp_all
            · exact ihm hm.2 (by omega)
        exact hinner 8 hn.1 k hk'
      · exact ih hn.2 (by omega)
  exact houter 256 uMasks_ok u hu k hk

private theorem eval4Mask_uMask_testBit (tt k u : Nat) (hk : k < 5) (hu : u < 256) :
    (eval4Mask tt (uMask k) (uMask (k + 1)) (uMask (k + 2)) (uMask (k + 3))).testBit u =
      tt.testBit ((u / 2 ^ k) % 16) := by
  rw [eval4Mask_testBit _ _ _ _ _ u hu,
      uMask_testBit k u (by omega) hu, uMask_testBit (k + 1) u (by omega) hu,
      uMask_testBit (k + 2) u (by omega) hu, uMask_testBit (k + 3) u (by omega) hu]
  congr 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
  rcases j with _ | _ | _ | _ | j
  · simp only [bitCons_testBit_zero, Nat.zero_lt_succ, decide_true, Bool.true_and,
               ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_zero]
  · simp only [bitCons_testBit_succ, bitCons_testBit_zero, Nat.succ_lt_succ_iff,
               Nat.zero_lt_succ, decide_true, Bool.true_and,
               ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
               show k + 1 = 1 + k by omega]
  · simp only [bitCons_testBit_succ, bitCons_testBit_zero, Nat.succ_lt_succ_iff,
               Nat.zero_lt_succ, decide_true, Bool.true_and,
               ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
               show k + 2 = 2 + k by omega]
  · simp only [bitCons_testBit_succ, bitCons_testBit_zero, Nat.succ_lt_succ_iff,
               Nat.zero_lt_succ, decide_true, Bool.true_and,
               ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
               show k + 3 = 3 + k by omega]
  · have hns : ¬ j + 4 < 4 := by omega
    simp only [hns, decide_false, Bool.false_and]
    simp only [bitCons_testBit_succ, Nat.zero_testBit]

private noncomputable def balTree : List Nat → Nat → Nat → Bool
  | [], target, mask => Nat.beq (pop256 mask) target
  | b :: bs, target, mask =>
      let t2 := target >>> 1
      let m1 := mask &&& b
      Bool.rec false
        (let m0 := mask &&& (all256 ^^^ b)
         Bool.and (balTree bs t2 m1) (balTree bs t2 m0))
        (Nat.beq (pop256 m1) t2)

private theorem balTree_of_counts (tt : Nat)
    (hcnt : ∀ m, 1 ≤ m → m ≤ 5 → ∀ v, v < 2 ^ m → countPre m 15 tt v (2 ^ (m + 3)) = 8) :
    balTree
      [eval4Mask tt U0 U1 U2 U3,
       eval4Mask tt U1 U2 U3 U4,
       eval4Mask tt U2 U3 U4 U5,
       eval4Mask tt U3 U4 U5 U6,
       eval4Mask tt U4 U5 U6 U7] 256 all256 = true := by
  have h256_cnt : ∀ m, 1 ≤ m → m ≤ 5 → ∀ v, v < 2 ^ m →
      cntRange (fun u => matchObs m 15 tt u v) 256 = 2 ^ (8 - m) := by
    intro m hm1 hm5 v hv
    have hsplit : 256 = 2 ^ (5 - m) * 2 ^ (m + 3) := by
      rw [← Nat.pow_add, show (5 - m) + (m + 3) = 8 by omega]
    rw [hsplit, cntRange_mul_period _ _ _ (fun u => matchObs_period_w4 m u v tt),
        ← countPre_eq_cntRange, hcnt m hm1 hm5 v hv,
        show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]
    congr 1; omega
  let bAt : Nat → Nat := fun j =>
    eval4Mask tt (uMask j) (uMask (j + 1)) (uMask (j + 2)) (uMask (j + 3))
  have haux : ∀ (d k v mask : Nat), k + d = 5 → v < 2 ^ k →
      (∀ u, u < 256 → mask.testBit u = matchObs k 15 tt u v) →
      balTree ((List.range d).map (fun j => bAt (k + j))) (2 ^ (8 - k)) mask = true := by
    intro d
    induction d with
    | zero =>
      intro k v mask hd hv hmask
      have hk5 : k = 5 := by omega
      subst hk5
      simp only [List.range_zero, List.map_nil, balTree, Nat.beq_eq, pop256_eq_cntRange]
      rw [cntRange_congr hmask, h256_cnt 5 (by decide) (by decide) v hv]
    | succ d ih =>
      intro k v mask hd hv hmask
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have htail :
          List.map ((fun j => bAt (k + j)) ∘ Nat.succ) (List.range d) =
            (List.range d).map (fun j => bAt ((k + 1) + j)) := by
        apply List.map_congr_left; intro j _; dsimp only [Function.comp_apply]
        congr 1; omega
      rw [Nat.add_zero, htail]
      unfold balTree
      dsimp only
      have ht2 : (2 ^ (8 - k)) >>> 1 = 2 ^ (8 - (k + 1)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one,
            show 8 - k = (8 - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hm1_bit : ∀ u, u < 256 →
          (mask &&& bAt k).testBit u = matchObs (k + 1) 15 tt u (v + 2 ^ k) := by
        intro u hu
        rw [Nat.testBit_and, hmask u hu, eval4Mask_uMask_testBit tt k u (by omega) hu]
        have := matchObs_append_w4 k tt u v true hv
        simp only [Bool.toNat_true, Nat.one_mul] at this
        rw [this]
        have hxt : ∀ b : Bool, Bool.not (Bool.xor b true) = b := by intro b; cases b <;> decide
        rw [hxt]
      have hm0_bit : ∀ u, u < 256 →
          (mask &&& (all256 ^^^ bAt k)).testBit u = matchObs (k + 1) 15 tt u v := by
        intro u hu
        rw [Nat.testBit_and, Nat.testBit_xor, all256_testBit hu,
            hmask u hu, eval4Mask_uMask_testBit tt k u (by omega) hu]
        have := matchObs_append_w4 k tt u v false hv
        simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at this
        rw [this]
        have hxf : ∀ b : Bool, Bool.not (Bool.xor b false) = Bool.not b := by intro b; cases b <;> decide
        have htx : ∀ b : Bool, Bool.xor true b = Bool.not b := by intro b; cases b <;> decide
        rw [hxf, htx]
      have hpop1 : pop256 (mask &&& bAt k) = 2 ^ (8 - (k + 1)) := by
        rw [pop256_eq_cntRange, cntRange_congr hm1_bit,
            h256_cnt (k + 1) (by omega) (by omega) (v + 2 ^ k) (by rw [Nat.pow_succ]; omega)]
      rw [ht2, hpop1, Nat.beq_refl]
      dsimp only
      rw [Bool.and_eq_true]
      constructor
      · exact ih (k + 1) (v + 2 ^ k) (mask &&& bAt k) (by omega)
          (by rw [Nat.pow_succ]; omega) hm1_bit
      · exact ih (k + 1) v (mask &&& (all256 ^^^ bAt k)) (by omega)
          (by rw [Nat.pow_succ]; omega) hm0_bit
  have hres := haux 5 0 0 all256 (by decide) (by decide) (fun u hu => all256_testBit hu)
  have hlist : (List.range 5).map (fun j => bAt (0 + j)) =
      [eval4Mask tt U0 U1 U2 U3,
       eval4Mask tt U1 U2 U3 U4,
       eval4Mask tt U2 U3 U4 U5,
       eval4Mask tt U3 U4 U5 U6,
       eval4Mask tt U4 U5 U6 U7] := rfl
  rwa [hlist] at hres

private def wits4 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(7230, 11, 212, 7, 40), (7770, 9, 84, 5, 40), (13164, 11, 164, 3, 40),
   (13212, 9, 82, 3, 40), (13628, 5, 186, 9, 40), (14028, 87, 189, 6, 40),
   (14460, 1, 254, 2, 40), (14796, 51, 221, 1, 8), (14908, 1, 254, 2, 40),
   (15452, 1, 254, 2, 40), (15532, 5, 251, 9, 40), (15900, 1, 254, 2, 40),
   (23070, 9, 164, 3, 40), (23160, 11, 252, 2, 40), (30810, 51, 238, 1, 8),
   (31800, 11, 252, 2, 40), (37590, 9, 164, 3, 40), (38070, 85, 255, 1, 1),
   (46320, 85, 255, 1, 1), (46740, 87, 237, 6, 40), (50012, 19, 201, 1, 40),
   (50092, 51, 238, 1, 8), (50492, 85, 255, 1, 1), (51660, 1, 84, 5, 40),
   (51772, 21, 206, 5, 40), (52332, 85, 255, 1, 1), (54930, 51, 221, 1, 8),
   (61650, 1, 84, 5, 40)]

private def allowedW4List : List Nat :=
  [50892, 52380, 54000, 61620,
   7230, 7770, 13164, 13212, 13628, 14028, 14460, 14796, 14908, 15452,
   15532, 15900, 23070, 23160, 30810, 31800, 37590, 38070, 46320, 46740,
   50012, 50092, 50492, 51660, 51772, 52332, 54930, 61650]

private def inNatList (x : Nat) : List Nat → Bool
  | [] => false
  | a :: as => Bool.or (Nat.beq x a) (inNatList x as)

private def isAllowedW4 (tt : Nat) : Bool :=
  tt == 50892 || tt == 52380 || tt == 54000 || tt == 61620 || wits4.any (fun e => e.1 == tt)

private theorem isAllowedW4_of_inNatList (tt : Nat) (h : inNatList tt allowedW4List = true) :
    isAllowedW4 tt = true := by
  have hall : allowedW4List.all isAllowedW4 = true := by decide +kernel
  have hmem : ∀ (x : Nat) (l : List Nat), inNatList x l = true → x ∈ l := by
    intro x l hl; induction l with
    | nil => cases hl
    | cons a as ih =>
      unfold inNatList at hl; rw [Bool.or_eq_true] at hl
      rcases hl with he | hrest
      · exact List.mem_cons.mpr (Or.inl (Nat.beq_eq.mp he))
      · exact List.mem_cons.mpr (Or.inr (ih hrest))
  exact List.all_eq_true.mp hall tt (hmem tt allowedW4List h)

private noncomputable def checkOne3 (c : Nat) : Bool :=
  let tt := 2 * c
  Bool.rec true
    (Bool.rec true
      (Bool.rec true
        (Bool.or (checkLP 3 tt) (checkRP 3 tt))
        (Bool.and (allV 2 7 4 16 tt 4)
          (Bool.and (allV 3 7 4 32 tt 8)
            (Bool.and (allV 4 7 4 64 tt 16) (allV 5 7 4 128 tt 32)))))
      (Bool.and (checkDep0 3 tt) (checkDepLast 3 tt)))
    (allV 1 7 4 8 tt 2)

private noncomputable def checkOne4 (c : Nat) : Bool :=
  let tt := 2 * c
  Bool.rec true
    (let skip := Bool.or (Bool.not (checkDep0Go tt 8))
                   (Bool.or (Bool.not (checkDepLastGo 8 tt 8))
                     (Bool.or (checkLPGo tt 8) (checkRPGo 8 tt 8)))
     Bool.rec
       (let b0 := eval4Mask tt U0 U1 U2 U3
        let b1 := eval4Mask tt U1 U2 U3 U4
        let b2 := eval4Mask tt U2 U3 U4 U5
        let b3 := eval4Mask tt U3 U4 U5 U6
        let b4 := eval4Mask tt U4 U5 U6 U7
        Bool.rec true
          (inNatList tt allowedW4List)
          (balTree [b0, b1, b2, b3, b4] 256 all256))
       true
       skip)
    (Nat.beq (pop16 tt) 8)

private noncomputable def allPow2_w3 (k : Nat) : Nat → Bool :=
  Nat.rec (fun i => checkOne3 i)
    (fun k ih i => Bool.and (ih i) (ih (i + (1 <<< k)))) k

private noncomputable def allPow2_w4 (k : Nat) : Nat → Bool :=
  Nat.rec (fun i => checkOne4 i)
    (fun k ih i => Bool.and (ih i) (ih (i + (1 <<< k)))) k

private theorem allPow2_w3_spec (k base : Nat) (h : allPow2_w3 k base = true)
    (i : Nat) (hi : i < 2 ^ k) : checkOne3 (base + i) = true := by
  induction k generalizing base i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact h
  | succ k ih =>
    unfold allPow2_w3 at h
    dsimp only at h
    rw [Bool.and_eq_true, Nat.shiftLeft_eq, Nat.one_mul] at h
    by_cases hlt : i < 2 ^ k
    · exact ih base h.1 i hlt
    · have h2 := ih (base + 2 ^ k) h.2 (i - 2 ^ k) (by rw [Nat.pow_succ] at hi; omega)
      rwa [show base + 2 ^ k + (i - 2 ^ k) = base + i by omega] at h2

private theorem allPow2_w4_spec (k base : Nat) (h : allPow2_w4 k base = true)
    (i : Nat) (hi : i < 2 ^ k) : checkOne4 (base + i) = true := by
  induction k generalizing base i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact h
  | succ k ih =>
    unfold allPow2_w4 at h
    dsimp only at h
    rw [Bool.and_eq_true, Nat.shiftLeft_eq, Nat.one_mul] at h
    by_cases hlt : i < 2 ^ k
    · exact ih base h.1 i hlt
    · have h2 := ih (base + 2 ^ k) h.2 (i - 2 ^ k) (by rw [Nat.pow_succ] at hi; omega)
      rwa [show base + 2 ^ k + (i - 2 ^ k) = base + i by omega] at h2

private theorem checkW3_ok : allPow2_w3 7 0 = true := by decide +kernel

private theorem checkW4_lo_ok : allPow2_w4 14 0 = true := by decide +kernel
private theorem checkW4_hi_ok : allPow2_w4 14 16384 = true := by decide +kernel

private theorem checkW4_sieve_ok : allPow2_w4 15 0 = true := by
  change Bool.and (allPow2_w4 14 0) (allPow2_w4 14 (0 + (1 <<< 14))) = true
  rw [checkW4_lo_ok, show 0 + (1 <<< 14) = 16384 by decide, checkW4_hi_ok]
  rfl

/-- Periodic bi-infinite configuration obtained by repeating the lowest `L` bits of `mask`. -/
def ringCfg (L mask : Nat) (i : Int) : Bool :=
  mask.testBit (i % (L : Int)).toNat

/-- Auxiliary loop building the next length-`L` ring state from bit `k` for `n` steps. -/
def stepRingAux (L mask : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n + 1 =>
      bitCons (rule (mask.testBit ((k + L - 1) % L)) (mask.testBit k) (mask.testBit ((k + 1) % L)))
        (stepRingAux L mask (k + 1) n)

/-- One Rule 30 step on a periodic ring of length `L`. -/
def stepRing (L mask : Nat) : Nat := stepRingAux L mask 0 L

/-- Bitwise specification of `stepRingAux`. -/
theorem stepRingAux_eq (L mask k n : Nat) :
    stepRingAux L mask k n = packBitsFrom k n (fun i =>
      rule (mask.testBit ((i + L - 1) % L)) (mask.testBit i) (mask.testBit ((i + 1) % L))) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [stepRingAux, packBitsFrom, ih]

/-- Iterates `stepRing L` for `k` steps. -/
def iterStepRing (L : Nat) : Nat → Nat → Nat
  | 0, mask => mask
  | k + 1, mask => stepRing L (iterStepRing L k mask)

/-- Rule 30 evolution of `ringCfg L mask` equals `ringCfg L (iterStepRing L k mask)`. -/
theorem evol_ringCfg (L : Nat) (hL : 0 < L) (mask k : Nat) :
    evol (ringCfg L mask) k = ringCfg L (iterStepRing L k mask) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    change rule (evol (ringCfg L mask) k (i - 1))
                (evol (ringCfg L mask) k i)
                (evol (ringCfg L mask) k (i + 1)) =
           ringCfg L (stepRing L (iterStepRing L k mask)) i
    rw [ih]
    unfold ringCfg stepRing
    rw [stepRingAux_eq]
    let idx : Nat := (i % (L : Int)).toNat
    have hidx : idx < L := by
      have h1 : 0 ≤ i % (L : Int) := Int.emod_nonneg i (by omega)
      have h2 : i % (L : Int) < (L : Int) := Int.emod_lt_of_pos i (by omega)
      omega
    rw [packBitsFrom_testBit 0 L _ idx hidx, Nat.zero_add]
    have hLidx : ((i - 1) % (L : Int)).toNat = (idx + L - 1) % L := by
      have hm : (i - 1) % (L : Int) = ((idx + L - 1 : Nat) : Int) % (L : Int) := by
        have h1 : i = (L : Int) * (i / (L : Int)) + (idx : Int) := by
          have := Int.mul_ediv_add_emod i (L : Int)
          have hnn : 0 ≤ i % (L : Int) := Int.emod_nonneg i (by omega)
          omega
        rw [h1]
        have h2 : (L : Int) * (i / (L : Int)) + (idx : Int) - 1 =
            ((idx + L - 1 : Nat) : Int) + (L : Int) * (i / (L : Int) - 1) := by
          rw [Int.mul_sub, Int.mul_one]; omega
        rw [h2, Int.add_mul_emod_self_left]
      rw [hm, ← Int.natCast_emod]; omega
    have hRidx : ((i + 1) % (L : Int)).toNat = (idx + 1) % L := by
      have hm : (i + 1) % (L : Int) = ((idx + 1 : Nat) : Int) % (L : Int) := by
        have h1 : i = (L : Int) * (i / (L : Int)) + (idx : Int) := by
          have := Int.mul_ediv_add_emod i (L : Int)
          have hnn : 0 ≤ i % (L : Int) := Int.emod_nonneg i (by omega)
          omega
        rw [h1, show (L : Int) * (i / (L : Int)) + (idx : Int) + 1 =
            ((idx + 1 : Nat) : Int) + (L : Int) * (i / (L : Int)) by omega,
            Int.add_mul_emod_self_left]
      rw [hm, ← Int.natCast_emod]; omega
    rw [hLidx, hRidx]

/-- Auxiliary loop packing a cyclic `n`-bit window starting at `i`. -/
def winRingAux (L mask i : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, n + 1 => bitCons (mask.testBit ((i + j) % L)) (winRingAux L mask i (j + 1) n)

/-- Packs the cyclic width-`w` window of `mask` starting at `i`. -/
def winRing (L w mask i : Nat) : Nat := winRingAux L mask i 0 w

/-- Bitwise specification of `winRingAux`. -/
theorem winRingAux_eq (L mask i j n : Nat) :
    winRingAux L mask i j n = packBitsFrom j n (fun q => mask.testBit ((i + q) % L)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [winRingAux, packBitsFrom, ih]

/-- Auxiliary loop evaluating truth table `tt` along a ring from position `i`. -/
def obsRingAux (L w tt mask : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => bitCons (tt.testBit (winRing L w mask i)) (obsRingAux L w tt mask (i + 1) n)

/-- Evaluates width-`w` truth table `tt` at every site of a length-`L` ring. -/
def obsRing (L w tt mask : Nat) : Nat := obsRingAux L w tt mask 0 L

/-- Bitwise specification of `obsRingAux`. -/
theorem obsRingAux_eq (L w tt mask i n : Nat) :
    obsRingAux L w tt mask i n = packBitsFrom i n (fun q => tt.testBit (winRing L w mask q)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [obsRingAux, packBitsFrom, ih]

/-- Bit `i` of `obsRing L w tt mask` equals `PiB 1 Phi (ringCfg L mask) i`. -/
theorem obsRing_testBit {L w : Nat} (_hL : 0 < L) (Phi : (Fin w → Bool) → Bool)
    (mask i : Nat) (hi : i < L) :
    (obsRing L w (packRule w Phi) mask).testBit i =
      Phi (fun j => (strip (ringCfg L mask) (i : Int) w).getD j.val false) := by
  rw [obsRing, obsRingAux_eq, packBitsFrom_testBit 0 L _ i hi, Nat.zero_add]
  have hlt : winRing L w mask i < 2 ^ w := by
    rw [winRing, winRingAux_eq]; exact packBitsFrom_lt 0 w _
  have e := testBit_packRule Phi (winRing L w mask i)
  rw [Nat.mod_eq_of_lt hlt] at e
  rw [e]; congr 1; funext j
  rw [winRing, winRingAux_eq, packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
  have hlen : j.val < (strip (ringCfg L mask) (i : Int) w).length := by
    rw [length_strip]; exact j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      get_strip (ringCfg L mask) (i : Int) w j.val hlen]
  unfold ringCfg
  have hm : ((i : Int) + (j.val : Int)) % (L : Int) = (((i + j.val) % L : Nat) : Int) := by
    rw [show (i : Int) + (j.val : Int) = ((i + j.val : Nat) : Int) by omega, Int.natCast_emod]
  rw [hm]
  rfl

/-- Checks that two ring orbits share equal observations for steps `1..n`. -/
def checkOrbitSteps (L w tt : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, cx, cy =>
    let nx := stepRing L cx
    let ny := stepRing L cy
    (obsRing L w tt nx != obsRing L w tt ny) && checkOrbitSteps L w tt n nx ny

/-- Checks that two length-`L` rings agree initially and disagree after `pre` or `per` steps. -/
def checkOrbit (L w tt xMask yMask pre per : Nat) : Bool :=
  (1 ≤ pre) && (1 ≤ per) &&
  (obsRing L w tt xMask == obsRing L w tt yMask) &&
  checkOrbitSteps L w tt (pre + per - 1) xMask yMask &&
  (iterStepRing L (pre + per) xMask == iterStepRing L pre xMask) &&
  (iterStepRing L (pre + per) yMask == iterStepRing L pre yMask)

/-- Soundness of `checkOrbitSteps` on ring observation words. -/
theorem checkOrbitSteps_spec (L w tt n cx cy : Nat)
    (h : checkOrbitSteps L w tt n cx cy = true) (s : Nat) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    obsRing L w tt (iterStepRing L s cx) ≠ obsRing L w tt (iterStepRing L s cy) := by
  induction n generalizing s cx cy with
  | zero => omega
  | succ n ih =>
    unfold checkOrbitSteps at h
    simp only [Bool.and_eq_true] at h
    have hiter : ∀ (t m : Nat), iterStepRing L (t + 1) m = iterStepRing L t (stepRing L m) := by
      intro t m; induction t with
      | zero => rfl
      | succ t iht => change stepRing L (iterStepRing L (t + 1) m) = _; rw [iht]; rfl
    cases s with
    | zero => omega
    | succ s' =>
      cases s' with
      | zero => exact bne_iff_ne.mp h.1
      | succ s'' =>
        rw [hiter (s'' + 1) cx, hiter (s'' + 1) cy]
        exact ih (stepRing L cx) (stepRing L cy) h.2 (s'' + 1) (by omega) (by omega)

/-- Reduces `iterStepRing L k mask` modulo a detected orbit transient and period. -/
theorem iterStepRing_reduce (L pre per k m : Nat) (_hper : 1 ≤ per)
    (hcyc : iterStepRing L (pre + per) m = iterStepRing L pre m) :
    iterStepRing L k m = iterStepRing L (if k < pre then k else pre + (k - pre) % per) m := by
  have hadd : ∀ a b, iterStepRing L (a + b) m = iterStepRing L a (iterStepRing L b m) := by
    intro a b; induction a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih =>
      rw [Nat.succ_add]
      change stepRing L (iterStepRing L (a + b) m) = stepRing L (iterStepRing L a (iterStepRing L b m))
      rw [ih]
  have hmul : ∀ q, iterStepRing L (pre + q * per) m = iterStepRing L pre m := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show pre + (q + 1) * per = per + (pre + q * per) by rw [Nat.succ_mul]; omega,
          hadd, ih, ← hadd, show per + pre = pre + per by omega, hcyc]
  by_cases hlt : k < pre
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hdecomp : k = (k - pre) % per + (pre + ((k - pre) / per) * per) := by
      have hdm := Nat.div_add_mod (k - pre) per
      rw [Nat.mul_comm] at hdm; omega
    calc iterStepRing L k m
        = iterStepRing L ((k - pre) % per + (pre + ((k - pre) / per) * per)) m :=
            congrArg (fun t => iterStepRing L t m) hdecomp
      _ = iterStepRing L ((k - pre) % per) (iterStepRing L (pre + ((k - pre) / per) * per) m) := hadd _ _
      _ = iterStepRing L ((k - pre) % per) (iterStepRing L pre m) := by rw [hmul]
      _ = iterStepRing L ((k - pre) % per + pre) m := (hadd _ _).symm
      _ = iterStepRing L (pre + (k - pre) % per) m := by rw [Nat.add_comm]

/-- A passing `checkOrbit` witness refutes `Exact 1 w k d Phi`. -/
theorem checkOrbit_refutes_exact {L w k : Nat} {d : Int}
    (hL : 0 < L) (hk : 1 ≤ k) (Phi : (Fin w → Bool) → Bool)
    (xMask yMask pre per : Nat)
    (hChk : checkOrbit L w (packRule w Phi) xMask yMask pre per = true) :
    ¬ Exact 1 w k d (fun l => Phi (fun j => l.getD j.val false)) := by
  intro hEx
  unfold checkOrbit at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hpre, hper⟩, hobs0⟩, hsteps⟩, hcx⟩, hcy⟩
  let P : List Bool → Bool := fun l => Phi (fun j => l.getD j.val false)
  have hSame0 : Same 1 w P (ringCfg L xMask) (ringCfg L yMask) := by
    intro p
    have hperCfg : ∀ (m : Nat) (q : Int),
        strip (ringCfg L m) q w = strip (ringCfg L m) (((q % (L : Int)).toNat : Nat) : Int) w := by
      intro m q
      apply List.ext_getElem
      · rw [length_strip, length_strip]
      · intro j hj1 hj2
        rw [get_strip, get_strip]
        unfold ringCfg; congr 1
        have hm : (q + (j : Int)) % (L : Int) =
            ((((q % (L : Int)).toNat : Nat) : Int) + (j : Int)) % (L : Int) := by
          have h1 := Int.mul_ediv_add_emod q (L : Int)
          have hnn : 0 ≤ q % (L : Int) := Int.emod_nonneg q (by omega)
          have h2 : q + (j : Int) =
              ((((q % (L : Int)).toNat : Nat) : Int) + (j : Int)) + (L : Int) * (q / (L : Int)) := by omega
          rw [h2, Int.add_mul_emod_self_left]
        rw [hm]
    rw [show p * ((1 : Nat) : Int) = p by omega, hperCfg xMask p, hperCfg yMask p]
    let i : Nat := (p % (L : Int)).toNat
    have hi : i < L := by
      have h1 : 0 ≤ p % (L : Int) := Int.emod_nonneg p (by omega)
      have h2 : p % (L : Int) < (L : Int) := Int.emod_lt_of_pos p (by omega)
      omega
    have e1 := obsRing_testBit hL Phi xMask i hi
    have e2 := obsRing_testBit hL Phi yMask i hi
    dsimp only [P]
    rw [← e1, ← e2, hobs0]
  have hSameK := hEx (ringCfg L xMask) (ringCfg L yMask) hSame0
  have hObsK : obsRing L w (packRule w Phi) (iterStepRing L k xMask) =
      obsRing L w (packRule w Phi) (iterStepRing L k yMask) := by
    rw [obsRing, obsRing, obsRingAux_eq, obsRingAux_eq]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < L
    · have e1 := obsRing_testBit hL Phi (iterStepRing L k xMask) i hi
      have e2 := obsRing_testBit hL Phi (iterStepRing L k yMask) i hi
      rw [obsRing, obsRingAux_eq] at e1 e2
      rw [e1, e2]
      have hk_eq := hSameK ((i : Int) - d)
      unfold jump at hk_eq
      rw [show ((i : Int) - d) * ((1 : Nat) : Int) = (i : Int) - d by omega,
          Rule30OverlappingFactors.strip_shift, Rule30OverlappingFactors.strip_shift,
          show (i : Int) - d + d = (i : Int) by omega,
          evol_ringCfg L hL xMask k, evol_ringCfg L hL yMask k] at hk_eq
      exact hk_eq
    · have hge : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 L _) hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 L _) hge)]
  let r := if k < pre then k else pre + (k - pre) % per
  have hr1 : 1 ≤ r := by dsimp only [r]; split <;> omega
  have hr2 : r ≤ pre + per - 1 := by
    dsimp only [r]; split
    · omega
    · have := Nat.mod_lt (k - pre) hper; omega
  have hne := checkOrbitSteps_spec L w (packRule w Phi) (pre + per - 1) xMask yMask hsteps r hr1 hr2
  rw [iterStepRing_reduce L pre per k xMask hper hcx,
      iterStepRing_reduce L pre per k yMask hper hcy] at hObsK
  exact hne hObsK

private theorem wits4_ok :
    wits4.all (fun e => checkOrbit 8 4 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) = true := by
  decide +kernel

private theorem packRule_stepAfterPatt1 : packRule 5 stepAfterPatt1 = 972044604 := by
  decide +kernel

private theorem stepAfterPatt1_witness_ok : checkOrbit 7 5 972044604 5 72 1 252 = true := by
  decide +kernel

private theorem exists_outside_three {w : Nat} {a b c d : Fin w}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (p0 p1 p2 : Fin w) :
    ∃ k ∈ [a, b, c, d], k ≠ p0 ∧ k ≠ p1 ∧ k ≠ p2 := by
  apply Classical.byContradiction
  intro hno
  have hin : ∀ x ∈ [a, b, c, d], x = p0 ∨ x = p1 ∨ x = p2 := by
    intro x hx
    apply Classical.byContradiction
    intro hnot
    apply hno
    exact ⟨x, hx, fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
                  fun h => hnot (Or.inr (Or.inr h))⟩
  rcases hin a (by simp) with h0 | h0 | h0 <;>
  rcases hin b (by simp) with h1 | h1 | h1 <;>
  rcases hin c (by simp) with h2 | h2 | h2 <;>
  rcases hin d (by simp) with h3 | h3 | h3 <;>
  first | exact hab (h0.trans h1.symm) | exact hac (h0.trans h2.symm) |
          exact had (h0.trans h3.symm) | exact hbc (h1.trans h2.symm) |
          exact hbd (h1.trans h3.symm) | exact hcd (h2.trans h3.symm)

private theorem stepAfterPatt1_anf (u : Fin 5 → Bool) :
    stepAfterPatt1 u =
      xor (u ⟨1, by omega⟩)
        (xor (u ⟨2, by omega⟩)
          (xor (u ⟨3, by omega⟩)
            (xor (u ⟨2, by omega⟩ && u ⟨3, by omega⟩)
              (xor (u ⟨0, by omega⟩ && !(u ⟨2, by omega⟩) && u ⟨3, by omega⟩)
                   (u ⟨1, by omega⟩ && !(u ⟨3, by omega⟩) && u ⟨4, by omega⟩))))) := by
  unfold stepAfterPatt1 rule
  generalize u ⟨0, by omega⟩ = a
  generalize u ⟨1, by omega⟩ = b
  generalize u ⟨2, by omega⟩ = c
  generalize u ⟨3, by omega⟩ = d
  generalize u ⟨4, by omega⟩ = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem stepAfterPatt1_minimalSpan :
    MinimalSpan (by omega : 1 ≤ 5) stepAfterPatt1 := by
  constructor
  · exact ⟨fun j => decide (j.val = 3), fun j => decide (j.val = 0 ∨ j.val = 3),
           fun j hj => by simp [hj], by decide +kernel⟩
  · exact ⟨fun j => decide (j.val = 1), fun j => decide (j.val = 1 ∨ j.val = 4),
           fun j hj => by
             have hne : j.val ≠ 4 := by omega
             simp [hne], by decide +kernel⟩

private theorem stepAfterPatt1_degree_three :
    HasDegreeAtMost 3 5 stepAfterPatt1 ∧ ¬ HasDegreeAtMostTwo 5 stepAfterPatt1 := by
  constructor
  · intro coords hd hlen u
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, hd3⟩
      rcases hd3 with _ | ⟨hc, _⟩
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have had : a ≠ d := fun h => ha (by simp [h])
      have hbc : b ≠ c := fun h => hb (by simp [h])
      have hbd : b ≠ d := fun h => hb (by simp [h])
      have hcd : c ≠ d := fun h => hc (by simp [h])
      have hz3 : ∀ (p0 p1 p2 : Fin 5) (f : (Fin 5 → Bool) → Bool),
          (∀ v k, k ≠ p0 → k ≠ p1 → k ≠ p2 → f (flipAtFin 5 k v) = f v) →
          iterBoolDeriv 5 (a :: b :: c :: d :: rest) f u = false := by
        intro p0 p1 p2 f hind
        obtain ⟨k, hk4, hk0, hk1, hk2⟩ := exists_outside_three hab hac had hbc hbd hcd p0 p1 p2
        have hkmem : k ∈ a :: b :: c :: d :: rest := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk4
          rcases hk4 with rfl | rfl | rfl | rfl <;> simp
        exact iterBoolDeriv_zero_of_indep 5 (a :: b :: c :: d :: rest) f k hkmem
          (fun v => hind v k hk0 hk1 hk2) u
      have hfn : stepAfterPatt1 =
          fun v => xor (v ⟨1, by omega⟩)
            (xor (v ⟨2, by omega⟩)
              (xor (v ⟨3, by omega⟩)
                (xor (v ⟨2, by omega⟩ && v ⟨3, by omega⟩)
                  (xor (v ⟨0, by omega⟩ && !(v ⟨2, by omega⟩) && v ⟨3, by omega⟩)
                       (v ⟨1, by omega⟩ && !(v ⟨3, by omega⟩) && v ⟨4, by omega⟩))))) :=
        funext stepAfterPatt1_anf
      rw [hfn, iterBoolDeriv_xor 5, iterBoolDeriv_xor 5, iterBoolDeriv_xor 5,
          iterBoolDeriv_xor 5, iterBoolDeriv_xor 5]
      rw [hz3 ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ _
            (fun v k h1 _ _ => by dsimp only [flipAtFin]; rw [ite_eq_right (Ne.symm h1)]),
          hz3 ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ _
            (fun v k h1 _ _ => by dsimp only [flipAtFin]; rw [ite_eq_right (Ne.symm h1)]),
          hz3 ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ _
            (fun v k h1 _ _ => by dsimp only [flipAtFin]; rw [ite_eq_right (Ne.symm h1)]),
          hz3 ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ _
            (fun v k h1 h2 _ => by
              dsimp only [flipAtFin]
              rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]),
          hz3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ _
            (fun v k h1 h2 h3 => by
              dsimp only [flipAtFin]
              rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2),
                  ite_eq_right (Ne.symm h3)]),
          hz3 ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ _
            (fun v k h1 h2 h3 => by
              dsimp only [flipAtFin]
              rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2),
                  ite_eq_right (Ne.symm h3)])]
      rfl
  · intro hDeg
    have h0 := hDeg ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
      (by decide) (by decide) (fun _ => false)
    revert h0; decide +kernel

/-- Pre-composing a shifted one-step Rule 30 iterate with `pattRule 1 false` produces the width-5
minimal-span ANF degree-3 left-closing rule `stepAfterPatt1`, which fails `Exact 1 5 k d` at every
lag `k ≥ 1` and shift `d : Int`. -/
theorem stepAfterPatt1_composite_not_factor :
    (∀ (x : Int → Bool) (i : Int),
      evol (PiB 1 (pattRule 1 false) x) 1 (i + 1) = PiB 1 stepAfterPatt1 x i) ∧
    MinimalSpan (by omega : 1 ≤ 5) stepAfterPatt1 ∧
    HasDegreeAtMost 3 5 stepAfterPatt1 ∧
    ¬ HasDegreeAtMostTwo 5 stepAfterPatt1 ∧
    (∀ x y : Int → Bool, PiB 1 stepAfterPatt1 x = PiB 1 stepAfterPatt1 y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ (d : Int),
      ¬ Exact 1 5 k d (fun l => stepAfterPatt1 (fun j => l.getD j.val false))) := by
  have hComp : ∀ (x : Int → Bool) (i : Int),
      evol (PiB 1 (pattRule 1 false) x) 1 (i + 1) = PiB 1 stepAfterPatt1 x i := by
    intro x i
    change rule (PiB 1 (pattRule 1 false) x (i + 1 - 1))
                (PiB 1 (pattRule 1 false) x (i + 1))
                (PiB 1 (pattRule 1 false) x (i + 1 + 1)) = PiB 1 stepAfterPatt1 x i
    unfold PiB pattRule stepAfterPatt1
    dsimp only
    simp only [Bool.xor_false]
    have h := stepAfterPatt1_six_bit
      (x i) (x (i + 1)) (x (i + 2)) (x (i + 3)) (x (i + 4)) (x (i + 5))
    dsimp only at h
    simp only [show ((1 : Nat) : Int) = 1 by rfl, show ((0 : Nat) : Int) = 0 by rfl,
               show ((2 : Nat) : Int) = 2 by rfl, show ((3 : Nat) : Int) = 3 by rfl,
               show ((4 : Nat) : Int) = 4 by rfl, Int.one_mul, Int.add_zero]
    rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega,
        show i + 1 + 2 = i + 3 by omega, show i + 1 + 3 = i + 4 by omega,
        show i + 2 + 1 = i + 3 by omega, show i + 2 + 2 = i + 4 by omega,
        show i + 2 + 3 = i + 5 by omega]
    exact h
  have hLC : ∀ x y : Int → Bool, PiB 1 stepAfterPatt1 x = PiB 1 stepAfterPatt1 y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y := by
    intro x y hEq ⟨b, hb⟩
    let zx := PiB 1 (pattRule 1 false) x
    let zy := PiB 1 (pattRule 1 false) y
    have hzr : ∀ i : Int, b ≤ i → zx i = zy i := by
      intro i hi
      dsimp only [zx, zy, PiB, pattRule]
      rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega)]
    have hstep : ∀ i : Int, evol zx 1 (i + 1) = evol zy 1 (i + 1) := by
      intro i
      rw [hComp x i, hComp y i, hEq]
    have hback : ∀ (n : Nat) (i : Int), b - (n : Int) ≤ i → zx i = zy i := by
      intro n; induction n with
      | zero => intro i hi; exact hzr i (by omega)
      | succ n ih =>
        intro i hi
        have h1 : zx (i + 1) = zy (i + 1) := ih (i + 1) (by omega)
        have h2 : zx (i + 2) = zy (i + 2) := ih (i + 2) (by omega)
        have hs : rule (zx i) (zx (i + 1)) (zx (i + 2)) =
            rule (zy i) (zy (i + 1)) (zy (i + 2)) := by
          have hsi := hstep i
          change rule (zx (i + 1 - 1)) (zx (i + 1)) (zx (i + 1 + 1)) =
                 rule (zy (i + 1 - 1)) (zy (i + 1)) (zy (i + 1 + 1)) at hsi
          rwa [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] at hsi
        rw [h1, h2] at hs
        cases hzi : zx i <;> cases hzy : zy i <;>
          cases h1b : zy (i + 1) <;> cases h2b : zy (i + 2) <;>
          simp_all [rule]
    have hz : zx = zy := funext fun i => hback (b - i).toNat i (by omega)
    obtain ⟨_, _, _, _, hL, _, _, _⟩ := patt_cubic_non_iterate_factor 1 1 (by omega) (by omega) false
    have hx := hL x
    have hy := hL y
    rw [← hx, ← hy]
    exact congrArg (pattInv 1 false) hz
  refine ⟨hComp, stepAfterPatt1_minimalSpan, stepAfterPatt1_degree_three.1,
          stepAfterPatt1_degree_three.2, hLC, ?_⟩
  intro k hk d
  have hok : checkOrbit 7 5 (packRule 5 stepAfterPatt1) 5 72 1 252 = true := by
    rw [packRule_stepAfterPatt1]; exact stepAfterPatt1_witness_ok
  exact checkOrbit_refutes_exact (by omega) hk stepAfterPatt1 5 72 1 252 hok

/-- Local Boolean factors of Rule 30 are not closed under composition: `evolRule 1 false` and
`pattRule 1 false` are both minimal-span local factors of `evol · k` for every `k ≥ 1`, yet their
composition admits no deterministic update (even non-local) at any positive lag `k`. -/
theorem local_factors_not_closed_under_comp :
    ∃ (w1 w2 : Nat) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
      (Phi1 : (Fin w1 → Bool) → Bool) (Phi2 : (Fin w2 → Bool) → Bool),
      MinimalSpan hw1 Phi1 ∧ MinimalSpan hw2 Phi2 ∧
      (∀ k : Nat, 1 ≤ k → ∃ (r1 : Nat) (G1 : (Int → Bool) → (Int → Bool)),
        OriginLocal r1 G1 ∧ ∀ x : Int → Bool, PiB 1 Phi1 (evol x k) = G1 (PiB 1 Phi1 x)) ∧
      (∀ k : Nat, 1 ≤ k → ∃ (r2 : Nat) (G2 : (Int → Bool) → (Int → Bool)),
        OriginLocal r2 G2 ∧ ∀ x : Int → Bool, PiB 1 Phi2 (evol x k) = G2 (PiB 1 Phi2 x)) ∧
      ∀ (k : Nat), 1 ≤ k → ∀ (G : (Int → Bool) → (Int → Bool)),
        ¬ (∀ x : Int → Bool,
          PiB 1 Phi1 (PiB 1 Phi2 (evol x k)) = G (PiB 1 Phi1 (PiB 1 Phi2 x))) := by
  have h1_eq : ∀ (x : Int → Bool) (i : Int),
      PiB 1 (evolRule 1 false) x i = evol x 1 (i + 1) := by
    intro x i
    unfold PiB evolRule
    rw [Bool.xor_false]
    change rule (if h : 0 ≤ (0 : Int) ∧ (0 : Int) < 3 then x (((1 : Nat) : Int) * i + 0) else false)
                (if h : 0 ≤ (1 : Int) ∧ (1 : Int) < 3 then x (((1 : Nat) : Int) * i + 1) else false)
                (if h : 0 ≤ (2 : Int) ∧ (2 : Int) < 3 then x (((1 : Nat) : Int) * i + 2) else false) =
           rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1))
    simp only [show (0 : Int) ≤ 0 ∧ (0 : Int) < 3 by decide,
               show (0 : Int) ≤ 1 ∧ (1 : Int) < 3 by decide,
               show (0 : Int) ≤ 2 ∧ (2 : Int) < 3 by decide,
               show ((1 : Nat) : Int) = 1 by rfl, Int.one_mul, Int.add_zero,
               and_self, ↓reduceDIte]
    rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  have hMS1 : MinimalSpan (by omega : 1 ≤ 3) (evolRule 1 false) := by
    constructor
    · exact ⟨fun _ => false, fun j => decide (j.val = 0),
             fun j hj => by simp [hj], by decide +kernel⟩
    · exact ⟨fun _ => false, fun j => decide (j.val = 2),
             fun j hj => by
               have hne : j.val ≠ 2 := by omega
               simp [hne], by decide +kernel⟩
  obtain ⟨hMS2, _, _, _, _, _, _, _⟩ :=
    patt_cubic_non_iterate_factor 1 1 (by omega) (by omega) false
  refine ⟨3, 4, by omega, by omega, evolRule 1 false, pattRule 1 false, hMS1, hMS2, ?_, ?_, ?_⟩
  · intro k _
    obtain ⟨G1, hLoc1, hFac1⟩ := shifted_iterate_is_local_factor 1 k false
    refine ⟨k, G1, hLoc1, fun x => ?_⟩
    have e1 : PiB 1 (evolRule 1 false) (evol x k) =
        fun i => xor (evol (evol x k) 1 (i + (1 : Int))) false := by
      funext i; rw [h1_eq, Bool.xor_false]
    have e2 : PiB 1 (evolRule 1 false) x =
        fun i => xor (evol x 1 (i + (1 : Int))) false := by
      funext i; rw [h1_eq, Bool.xor_false]
    rw [e1, e2]; exact hFac1 x
  · intro k hk
    obtain ⟨_, _, _, _, _, _, ⟨G2, _, hLoc2, hFac2⟩, _⟩ :=
      patt_cubic_non_iterate_factor 1 k (by omega) hk false
    exact ⟨5 * 1 + k, G2, hLoc2, hFac2⟩
  · intro k hk G hFac
    obtain ⟨hComp, _, _, _, _, hNoEx⟩ := stepAfterPatt1_composite_not_factor
    apply hNoEx k hk 0
    intro x y hSame i
    have hpi : PiB 1 stepAfterPatt1 x = PiB 1 stepAfterPatt1 y := by
      funext q
      rw [← piB_one_eq_ruleList stepAfterPatt1 x q, ← piB_one_eq_ruleList stepAfterPatt1 y q]
      exact hSame q
    have hcompEq : ∀ z : Int → Bool,
        PiB 1 (evolRule 1 false) (PiB 1 (pattRule 1 false) z) = PiB 1 stepAfterPatt1 z := by
      intro z; funext q; rw [h1_eq, hComp z q]
    have hjump : ∀ z : Row, jump k 0 z = evol z k := fun z => funext fun q => by
      unfold jump; rw [Int.add_zero]
    rw [hjump x, hjump y]
    dsimp only
    rw [piB_one_eq_ruleList stepAfterPatt1 (evol x k) i,
        piB_one_eq_ruleList stepAfterPatt1 (evol y k) i,
        ← hcompEq (evol x k), ← hcompEq (evol y k), hFac x, hFac y, hcompEq x, hcompEq y, hpi]

/-! ## Section 5: Small-width all-lag classification (`1 ≤ w ≤ 4`) -/

/-- Complementing `Phi` preserves `MinimalSpan`, `Exact`, left-permutivity, and non-iterateness. -/
theorem negRule_properties {w k : Nat} {d : Int} (hw : 1 ≤ w)
    (Phi : (Fin w → Bool) → Bool) :
    let Phi' : (Fin w → Bool) → Bool := fun u => !(Phi u)
    (MinimalSpan hw Phi' ↔ MinimalSpan hw Phi) ∧
    (IsLeftPermutive w Phi' ↔ IsLeftPermutive w Phi) ∧
    (IsRightPermutive w Phi' ↔ IsRightPermutive w Phi) ∧
    (Exact 1 w k d (fun l => Phi' (fun j => l.getD j.val false)) ↔
      Exact 1 w k d (fun l => Phi (fun j => l.getD j.val false))) := by
  intro Phi'
  have hnb : ∀ a b : Bool, ((!a) ≠ (!b)) ↔ (a ≠ b) := by intro a b; cases a <;> cases b <;> decide
  have hbe : ∀ a b : Bool, ((!a) = (!b)) ↔ (a = b) := by intro a b; cases a <;> cases b <;> decide
  refine ⟨⟨fun ⟨⟨u1, u2, h1, hne⟩, ⟨v1, v2, h2, hne2⟩⟩ =>
             ⟨⟨u1, u2, h1, (hnb _ _).mp hne⟩, ⟨v1, v2, h2, (hnb _ _).mp hne2⟩⟩,
           fun ⟨⟨u1, u2, h1, hne⟩, ⟨v1, v2, h2, hne2⟩⟩ =>
             ⟨⟨u1, u2, h1, (hnb _ _).mpr hne⟩, ⟨v1, v2, h2, (hnb _ _).mpr hne2⟩⟩⟩,
          ⟨fun ⟨h, hlp⟩ => ⟨h, fun u1 u2 h1 h2 => (hnb _ _).mp (hlp u1 u2 h1 h2)⟩,
           fun ⟨h, hlp⟩ => ⟨h, fun u1 u2 h1 h2 => (hnb _ _).mpr (hlp u1 u2 h1 h2)⟩⟩,
          ⟨fun ⟨h, hrp⟩ => ⟨h, fun u1 u2 h1 h2 => (hnb _ _).mp (hrp u1 u2 h1 h2)⟩,
           fun ⟨h, hrp⟩ => ⟨h, fun u1 u2 h1 h2 => (hnb _ _).mpr (hrp u1 u2 h1 h2)⟩⟩,
          ⟨fun hEx x y hSame i => (hbe _ _).mp (hEx x y (fun q => (hbe _ _).mpr (hSame q)) i),
           fun hEx x y hSame i =>
             congrArg Bool.not (hEx x y (fun q => Bool.not_inj (hSame q)) i)⟩⟩

private theorem packRule_patt1_table (rev conj : Bool) :
    packRule 4 (pattDihedralRule 1 rev conj false) =
      match rev, conj with
      | false, false => 50892
      | false, true => 52380
      | true, false => 54000
      | true, true => 61620 := by
  cases rev <;> cases conj <;> decide +kernel

private theorem even_packRule {w : Nat} (Phi : (Fin w → Bool) → Bool)
    (h0 : Phi (fun _ => false) = false) :
    packRule w Phi = 2 * (packRule w Phi / 2) := by
  have hb0 : (packRule w Phi).testBit 0 = false := by
    have e := testBit_packRule Phi 0
    rw [Nat.zero_mod] at e
    simpa [h0] using e
  rw [Nat.testBit_zero] at hb0
  have hmod : packRule w Phi % 2 = 0 := by
    have hrm : packRule w Phi % 2 = 0 ∨ packRule w Phi % 2 = 1 := by omega
    rcases hrm with h0' | h1'
    · exact h0'
    · simp [h1'] at hb0
  omega

/-- Every minimal-span Boolean local factor of `evol · k` (`k ≥ 1`) of width `1 ≤ w ≤ 3` is
either a width-1 projection `x i ⊕ q0` or a width-3 shifted one-step iterate
`evol x 1 (i + 1) ⊕ q0`. -/
theorem width_le_three_all_lag_factor_classification
    (w k : Nat) (hw : 1 ≤ w) (hw3 : w ≤ 3) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool), t ≤ 1 ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int), PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0 := by
  by_cases h2 : w ≤ 2
  · have hDeg : HasDegreeAtMostTwo w Phi := fun i1 i2 i3 h12 h23 => by omega
    exact quadratic_all_width_all_lag_factor_classification w k hw hk Phi hMS hDeg r G hLoc hFac
  · have hw_eq : w = 3 := by omega
    subst hw_eq
    have hEx : Exact 1 3 k 0 (fun l => Phi (fun j => l.getD j.val false)) :=
      exact_of_local_factor Phi G hLoc hFac
    have hPermEven : ∀ (Psi : (Fin 3 → Bool) → Bool),
        Psi (fun _ => false) = false → MinimalSpan (by omega : 1 ≤ 3) Psi →
        Exact 1 3 k 0 (fun l => Psi (fun j => l.getD j.val false)) →
        IsLeftPermutive 3 Psi ∨ IsRightPermutive 3 Psi := by
      intro Psi h0 hMSp hExp
      let tt := packRule 3 Psi
      have hdiv : tt = 2 * (tt / 2) := even_packRule Psi h0
      have hc_lt : tt / 2 < 2 ^ 7 := by
        have hlt := packRule_lt 3 Psi
        dsimp only [tt]; omega
      have hspec := allPow2_w3_spec 7 0 checkW3_ok (tt / 2) hc_lt
      rw [Nat.zero_add] at hspec
      unfold checkOne3 at hspec
      rw [← hdiv] at hspec
      have hd0 : checkDep0 3 tt = true := checkDep0_of_minimalSpan (by omega) Psi hMSp
      have hdl : checkDepLast 3 tt = true := checkDepLast_of_minimalSpan (by omega) Psi hMSp
      have hv1 : allV 1 7 4 8 tt 2 = true := allV_of_exact Psi (by omega) hk hMSp hExp (m := 1) (by omega) 2
      have hv2 : allV 2 7 4 16 tt 4 = true := allV_of_exact Psi (by omega) hk hMSp hExp (m := 2) (by omega) 4
      have hv3 : allV 3 7 4 32 tt 8 = true := allV_of_exact Psi (by omega) hk hMSp hExp (m := 3) (by omega) 8
      have hv4 : allV 4 7 4 64 tt 16 = true := allV_of_exact Psi (by omega) hk hMSp hExp (m := 4) (by omega) 16
      have hv5 : allV 5 7 4 128 tt 32 = true := allV_of_exact Psi (by omega) hk hMSp hExp (m := 5) (by omega) 32
      simp only [hd0, hdl, hv1, hv2, hv3, hv4, hv5, Bool.and_self, Bool.or_eq_true] at hspec
      rcases hspec with hlp | hrp
      · left; exact isLeftPermutive_of_checkLP (by omega) Psi hlp
      · right; exact isRightPermutive_of_checkRP (by omega) Psi hrp
    have hPerm : IsLeftPermutive 3 Phi ∨ IsRightPermutive 3 Phi := by
      cases h0 : Phi (fun _ => false)
      · exact hPermEven Phi h0 hMS hEx
      · have ⟨hm, hl, hr, he⟩ := negRule_properties (k := k) (d := 0) (by omega) Phi
        have hp := hPermEven (fun u => !(Phi u)) (by simp [h0]) (hm.mpr hMS) (he.mpr hEx)
        rcases hp with hlp | hrp
        · exact Or.inl (hl.mp hlp)
        · exact Or.inr (hr.mp hrp)
    obtain ⟨t, q0, ht1, hw_odd, hEq⟩ :=
      permutive_all_lag_classification 3 k (by omega) hk Phi hMS hPerm r G hLoc hFac
    exact ⟨t, q0, by omega, hw_odd, hEq⟩

/-- Among minimal-span width-4 Boolean rules that are neither left-permutive nor right-permutive,
the ones satisfying `Exact 1 4 k d` for some shift `d` (at any fixed lag `k ≥ 1`) are exactly the
eight dihedral cubic reversible rules `pattDihedralRule 1 rev conj q0`. -/
theorem width_four_nonpermutive_exact_iff
    (k : Nat) (hk : 1 ≤ k) (Phi : (Fin 4 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 4) Phi)
    (hNotLP : ¬ IsLeftPermutive 4 Phi) (hNotRP : ¬ IsRightPermutive 4 Phi) :
    (∃ d : Int, Exact 1 4 k d (fun l => Phi (fun j => l.getD j.val false))) ↔
      ∃ rev conj q0 : Bool, Phi = pattDihedralRule 1 rev conj q0 := by
  constructor
  · rintro ⟨d, hEx⟩
    have hEven : ∀ (Psi : (Fin 4 → Bool) → Bool),
        Psi (fun _ => false) = false → MinimalSpan (by omega : 1 ≤ 4) Psi →
        ¬ IsLeftPermutive 4 Psi → ¬ IsRightPermutive 4 Psi →
        Exact 1 4 k d (fun l => Psi (fun j => l.getD j.val false)) →
        ∃ rev conj : Bool, Psi = pattDihedralRule 1 rev conj false := by
      intro Psi h0 hMSp hnLP hnRP hExp
      let tt := packRule 4 Psi
      have hdiv : tt = 2 * (tt / 2) := even_packRule Psi h0
      have hc_lt : tt / 2 < 2 ^ 15 := by
        have hlt := packRule_lt 4 Psi
        dsimp only [tt]; omega
      have hspec := allPow2_w4_spec 15 0 checkW4_sieve_ok (tt / 2) hc_lt
      rw [Nat.zero_add] at hspec
      unfold checkOne4 at hspec
      rw [← hdiv] at hspec
      have hc1 : countPre 1 15 tt 0 16 = 8 := countPre_one_of_exact Psi (by omega) hk hMSp hExp
      have hpop16 : pop16 tt = 8 := by
        rw [pop16_eq_cntRange]
        have hsum := cntRange_not_add tt.testBit 16
        have hnot : cntRange (fun u => Bool.not (tt.testBit u)) 16 = 8 := by
          rw [← hc1, countPre_eq_cntRange]
          apply cntRange_congr; intro u hu
          unfold matchObs
          rw [show (0 : Nat).testBit 0 = false by rfl,
              show Nat.shiftRight 0 1 = 0 by rfl,
              show matchObs 0 15 tt (Nat.shiftRight u 1) 0 = true by rfl]
          change Bool.not (tt.testBit u) =
            Bool.and (Bool.not (Bool.xor (tt.testBit (u &&& (2 ^ 4 - 1))) false)) true
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu, Bool.xor_false, Bool.and_true]
        omega
      have hd0 : checkDep0Go tt 8 = true := checkDep0_of_minimalSpan (by omega) Psi hMSp
      have hdl : checkDepLastGo 8 tt 8 = true := checkDepLast_of_minimalSpan (by omega) Psi hMSp
      have hclp : checkLPGo tt 8 = false := by
        cases h : checkLPGo tt 8
        · rfl
        · exact False.elim (hnLP (isLeftPermutive_of_checkLP (by omega) Psi h))
      have hcrp : checkRPGo 8 tt 8 = false := by
        cases h : checkRPGo 8 tt 8
        · rfl
        · exact False.elim (hnRP (isRightPermutive_of_checkRP (by omega) Psi h))
      have hcnt : ∀ m, 1 ≤ m → m ≤ 5 → ∀ v, v < 2 ^ m → countPre m 15 tt v (2 ^ (m + 3)) = 8 := by
        intro m hm1 hm5 v hvb
        have hall := allV_of_exact Psi (by omega) hk hMSp hExp hm1 (2 ^ m)
        have hget : ∀ (n w : Nat), w < n → allV m 15 8 (2 ^ (m + 3)) tt n = true →
            countPre m 15 tt w (2 ^ (m + 3)) = 8 := by
          intro n w hw hA; induction n with
          | zero => omega
          | succ n ih =>
            unfold allV at hA; rw [Bool.and_eq_true] at hA
            by_cases hwn : w = n
            · subst hwn; exact Nat.beq_eq.mp hA.1
            · exact ih (by omega) hA.2
        exact hget (2 ^ m) v hvb hall
      have hbal : balTree
          [eval4Mask tt U0 U1 U2 U3,
           eval4Mask tt U1 U2 U3 U4,
           eval4Mask tt U2 U3 U4 U5,
           eval4Mask tt U3 U4 U5 U6,
           eval4Mask tt U4 U5 U6 U7] 256 all256 = true :=
        balTree_of_counts tt hcnt
      simp only [hpop16, Nat.beq_refl, hd0, hdl, hclp, hcrp, hbal,
                 Bool.not_true, Bool.or_self] at hspec
      have hallow := isAllowedW4_of_inNatList tt hspec
      unfold isAllowedW4 at hallow
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hallow
      rcases hallow with (((h50 | h52) | h54) | h61) | ⟨e, hemem, heeq⟩
      · refine ⟨false, false, eq_of_packRule_eq ?_⟩
        rw [packRule_patt1_table false false]; exact h50
      · refine ⟨false, true, eq_of_packRule_eq ?_⟩
        rw [packRule_patt1_table false true]; exact h52
      · refine ⟨true, false, eq_of_packRule_eq ?_⟩
        rw [packRule_patt1_table true false]; exact h54
      · refine ⟨true, true, eq_of_packRule_eq ?_⟩
        rw [packRule_patt1_table true true]; exact h61
      · exfalso
        have hok := List.all_eq_true.mp wits4_ok e hemem
        have hok' : checkOrbit 8 4 tt e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 = true := by
          rw [← heeq]; exact hok
        exact checkOrbit_refutes_exact (by omega) hk Psi e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 hok' hExp
    cases h0 : Phi (fun _ => false)
    · obtain ⟨rev, conj, hEq⟩ := hEven Phi h0 hMS hNotLP hNotRP hEx
      exact ⟨rev, conj, false, hEq⟩
    · have ⟨hm, hl, hr, he⟩ := negRule_properties (k := k) (d := d) (by omega) Phi
      obtain ⟨rev, conj, hEq⟩ := hEven (fun u => !(Phi u)) (by simp [h0]) (hm.mpr hMS)
        (fun h => hNotLP (hl.mp h)) (fun h => hNotRP (hr.mp h)) (he.mpr hEx)
      refine ⟨rev, conj, true, funext fun u => ?_⟩
      have hu := congrFun hEq u
      have hneg : Phi u = !(pattDihedralRule 1 rev conj false u) := by
        rw [← hu]; cases Phi u <;> rfl
      rw [hneg]
      unfold pattDihedralRule
      dsimp only
      simp only [Bool.xor_false, Bool.xor_true]
  · rintro ⟨rev, conj, q0, rfl⟩
    obtain ⟨_, _, _, _, _, _, ⟨G, _, hLoc, hFac⟩, _⟩ :=
      pattDihedral_cubic_non_iterate_factor 1 k (by omega) hk rev conj q0
    exact ⟨0, exact_of_local_factor (pattDihedralRule 1 rev conj q0) G hLoc hFac⟩

/-- For every lag `k ≥ 1`, a minimal-span width-4 Boolean rule admits a local update on its
unit-stride sliding-block image under `evol · k` if and only if it is one of the eight dihedral
cubic reversible rules `pattDihedralRule 1 rev conj q0`. -/
theorem width_four_all_lag_factor_classification
    (k : Nat) (hk : 1 ≤ k) (Phi : (Fin 4 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 4) Phi) :
    (∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)),
      OriginLocal r G ∧ ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) ↔
      ∃ rev conj q0 : Bool, Phi = pattDihedralRule 1 rev conj q0 := by
  constructor
  · rintro ⟨r, G, hLoc, hFac⟩
    have hNotLP : ¬ IsLeftPermutive 4 Phi := by
      intro hLP
      obtain ⟨t, _, _, hw_odd, _⟩ :=
        permutive_all_lag_classification 4 k (by omega) hk Phi hMS (Or.inl hLP) r G hLoc hFac
      omega
    have hNotRP : ¬ IsRightPermutive 4 Phi := by
      intro hRP
      obtain ⟨t, _, _, hw_odd, _⟩ :=
        permutive_all_lag_classification 4 k (by omega) hk Phi hMS (Or.inr hRP) r G hLoc hFac
      omega
    exact (width_four_nonpermutive_exact_iff k hk Phi hMS hNotLP hNotRP).mp
      ⟨0, exact_of_local_factor Phi G hLoc hFac⟩
  · rintro ⟨rev, conj, q0, rfl⟩
    obtain ⟨_, _, _, _, _, _, ⟨G, _, hLoc, hFac⟩, _⟩ :=
      pattDihedral_cubic_non_iterate_factor 1 k (by omega) hk rev conj q0
    exact ⟨(if rev then 7 else 5) + k, G, hLoc, hFac⟩

/-- All-lag classification of minimal-span Boolean local factors of Rule 30 of width `1 ≤ w ≤ 4`:
every such factor is either a width-1 projection (`t = 0`), a width-3 shifted one-step iterate
(`t = 1`), or one of the eight width-4 dihedral cubic reversible rules. -/
theorem small_width_all_lag_factor_classification
    (w k : Nat) (hw : 1 ≤ w) (hw4 : w ≤ 4) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    (∃ (t : Nat) (q0 : Bool), t ≤ 1 ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int), PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0) ∨
    (∃ (heq : w = 4) (rev conj q0 : Bool),
      ∀ u : Fin w → Bool,
        Phi u = pattDihedralRule 1 rev conj q0 (fun j : Fin 4 => u ⟨j.val, heq ▸ j.isLt⟩)) := by
  by_cases h3 : w ≤ 3
  · left
    exact width_le_three_all_lag_factor_classification w k hw h3 hk Phi hMS r G hLoc hFac
  · right
    have hweq : w = 4 := by omega
    subst hweq
    refine ⟨rfl, ?_⟩
    obtain ⟨rev, conj, q0, hEq⟩ :=
      (width_four_all_lag_factor_classification k hk Phi hMS).mp ⟨r, G, hLoc, hFac⟩
    exact ⟨rev, conj, q0, fun u => congrFun hEq u⟩

end Ruliology.CellularAutomata.Rule30SmallWidthFactors
