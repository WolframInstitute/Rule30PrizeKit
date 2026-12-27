module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30HealingBound
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30LagDiscrepancy
public import Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts

/-!
# Rule 30 frontiers under biased and uniform western inputs

Two histories may differ arbitrarily at nonnegative sites of the initial row.
`frontier_healing_sound` certifies agreement strictly to the left of a moving
frontier for any sound subset automaton of width at least two.

For each fixed eastern half-line the two applications bound the expected
negative frontier position at tick `T` by a slope times `T` plus a constant.
`left_frontier_all_q_lyapunov_B2_B3` treats adaptive integer weights with
common denominator `d` and lower margin `n`. For `d > 0` and `2*n ≤ d` the
normalized margin is `q = n/d`. At `q = 1/2` the slopes are `2/5` and `17/43`.
`left_frontier_uniform_lyapunov_B4_B5` uses finite certificates to lower the
fair-input slopes to `379/1000` and `7/20`. These are bounds at a fixed time.
They do not determine an exact speed or a single-seed frequency.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BiasContractionAndLyapunov

open Ruliology.CellularAutomata

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30HealingBound (IsR30Z)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell)
open Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts
  (PTree ptGet64 ptGet32 pkKd pkT0 pkT1 pkT2 pkH
   stepWin30 wordSuccMask checkNibbleWord
   apB4I0 apB4I10 apB4I11 apB4I20 apB4I21
   apB5I0 apB5I10 apB5I11 apB5I20 apB5I21
   B4_MB0 B4_MB1 B4_MO0 B4_MO1 B5_MB0 B5_MB1 B5_MO0 B5_MO1
   LYAP_SCALE B4_N B5_N b4Tree b4MaskTree b5Tree b5MaskTree
   checkState4 checkState5 b4_nibble_tables_ok b5_nibble_tables_ok
   b4_start_mask b5_start_mask b4_start_h b5_start_h
   b4_all_states_ok b5_all_states_ok)

/-! ### Width-B Left-Frontier Healing Automaton Engine and Adaptive Expectation -/

/-- Pack `B` consecutive cells `(row p, ..., row (p + B - 1))` into a `B`-bit `Nat` LSB-first. -/
private abbrev rowWindowBits (B : Nat) (row : Int → Bool) (p : Int) : Nat :=
  Rule30LagDiscrepancy.Pack.packBits B (fun j => row (p + (j : Int)))

private theorem rowWindowBits_lt (B : Nat) (row : Int → Bool) (p : Int) :
    rowWindowBits B row p < 1 <<< B := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Rule30LagDiscrepancy.Pack.packBits_lt B (fun j => row (p + (j : Int)))

private theorem rowWindowBits_testBit (B : Nat) (row : Int → Bool) (p : Int) (j : Nat) :
    (rowWindowBits B row p).testBit j = (decide (j < B) && row (p + (j : Int))) := by
  exact Rule30LagDiscrepancy.Pack.packBits_testBit B (fun i => row (p + (i : Int))) j

private theorem rowWindowBits_add_two (B : Nat) (row : Int → Bool) (p : Int) :
    rowWindowBits (B + 2) row p =
      rowWindowBits B row p |||
      (((if row (p + (B : Int)) then 1 else 0) + 2 * (if row (p + (B : Int) + 1) then 1 else 0)) <<< B) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, rowWindowBits_testBit, rowWindowBits_testBit]
  by_cases hj : j < B
  · have hj2 : j < B + 2 := by omega
    have hnot : ¬ (B ≤ j) := by omega
    simp [hj, hj2, hnot]
  · by_cases hj0 : j = B
    · subst j
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_or, Nat.le_refl, decide_true,
        Bool.true_and, Nat.sub_self, show B < B + 2 by omega]
      cases row (p + (B : Int)) <;> cases row (p + (B : Int) + 1) <;> decide
    · by_cases hj1 : j = B + 1
      · subst j
        have hpos : p + ((B + 1 : Nat) : Int) = p + (B : Int) + 1 := by omega
        simp only [show ¬ (B + 1 < B) by omega, decide_false, Bool.false_and, Bool.false_or,
          show B ≤ B + 1 by omega, decide_true, Bool.true_and, show B + 1 - B = 1 by omega,
          show B + 1 < B + 2 by omega, hpos]
        cases row (p + (B : Int)) <;> cases row (p + (B : Int) + 1) <;> decide
      · have hgt : 2 ≤ j - B := by omega
        have hlt4 : (if row (p + (B : Int)) then 1 else 0) + 2 * (if row (p + (B : Int) + 1) then 1 else 0) < 4 := by
          cases row (p + (B : Int)) <;> cases row (p + (B : Int) + 1) <;> decide
        have hzero : ((if row (p + (B : Int)) then 1 else 0) + 2 * (if row (p + (B : Int) + 1) then 1 else 0)).testBit (j - B) = false :=
          Nat.testBit_lt_two_pow (by
            have hpow : 4 ≤ 2 ^ (j - B) := by
              have h4 : (2 : Nat) ^ 2 = 4 := rfl
              have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt
              rw [h4] at hp
              exact hp
            exact Nat.lt_of_lt_of_le hlt4 hpow)
        simp [show ¬ (j < B + 2) by omega, show ¬ (j < B) by omega, hzero]

private theorem rowWindowBits_step {E : Nat → Int → Bool} (hE : IsR30Z E) (B t : Nat) (q : Int) :
    rowWindowBits B (E (t + 1)) q = stepWin30 B (rowWindowBits (B + 2) (E t) (q - 1)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [rowWindowBits_testBit]
  unfold stepWin30 Rule30NineStepQuadruple.evolBits
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  have hmask : ((1 <<< B) - 1).testBit j = decide (j < B) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  rw [hmask]
  by_cases hj : j < B
  · simp only [hj, decide_true, Bool.true_and, Bool.and_true]
    rw [rowWindowBits_testBit, rowWindowBits_testBit, rowWindowBits_testBit]
    have h0 : j < B + 2 := by omega
    have h1 : 1 + j < B + 2 := by omega
    have h2 : 2 + j < B + 2 := by omega
    simp only [h0, h1, h2, decide_true, Bool.true_and]
    rw [hE t (q + (j : Int))]
    have e0 : q - 1 + (j : Int) = q + (j : Int) - 1 := by omega
    have e1 : q - 1 + ((1 + j : Nat) : Int) = q + (j : Int) := by omega
    have e2 : q - 1 + ((2 + j : Nat) : Int) = q + (j : Int) + 1 := by omega
    rw [e0, e1, e2]
    rfl
  · simp [hj]

/-- Soundness predicate for a width-`B` left-frontier subset automaton `(N, adjFn, maskFn)`. -/
def FrontierAutomatonSound (B N : Nat) (adjFn maskFn : Nat → Nat) : Prop :=
  0 < N ∧
  maskFn 0 = (1 <<< (1 <<< B)) - 1 ∧
  ∀ s, s < N →
    let pk := adjFn s
    let kd := pkKd pk
    let t0 := pkT0 pk
    let t1 := pkT1 pk
    let t2 := pkT2 pk
    let S := maskFn s
    if kd == 0 then
      t0 < N ∧
      (∀ w1 w2, S.testBit w1 = true → S.testBit w2 = true → (w1 &&& 1) = (w2 &&& 1)) ∧
      (∀ w1 w2, S.testBit w1 = true → S.testBit w2 = true →
        ((w1 &&& 1) ||| ((w1 >>> 1) &&& 1)) = ((w2 &&& 1) ||| ((w2 >>> 1) &&& 1))) ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 0 w).testBit v = true → (maskFn t0).testBit v = true)
    else if kd == 1 then
      t0 < N ∧ t1 < N ∧
      (∀ w1 w2, S.testBit w1 = true → S.testBit w2 = true → (w1 &&& 1) = (w2 &&& 1)) ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 1 w).testBit v = true → (maskFn t0).testBit v = true) ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 2 w).testBit v = true → (maskFn t1).testBit v = true)
    else
      t0 < N ∧ t1 < N ∧ t2 < N ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 2 w).testBit v = true → (maskFn t0).testBit v = true) ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 3 w).testBit v = true → (maskFn t1).testBit v = true) ∧
      (∀ w, w < 1 <<< B → S.testBit w = true →
        ∀ v, (wordSuccMask B 4 w).testBit v = true → (maskFn t2).testBit v = true)

/-- One deterministic step of the left-frontier automaton `(adjFn)` on background `E`. -/
def frontierStep (adjFn : Nat → Nat) (E : Nat → Int → Bool) (t : Nat) (p : Int) (s : Nat) : Int × Nat :=
  let pk := adjFn s
  let kd := pkKd pk
  if kd == 0 then
    (p + 1, pkT0 pk)
  else if kd == 1 then
    if E t (p - 1) then (p, pkT1 pk) else (p, pkT0 pk)
  else
    if E t (p - 1) then (p, pkT0 pk)
    else if E t (p - 2) then (p - 1, pkT2 pk) else (p - 1, pkT1 pk)

/-- Run the left-frontier automaton for `m` ticks starting from `(t, p, s)`. -/
def frontierRunFrom (adjFn : Nat → Nat) (E : Nat → Int → Bool) : Nat → Int → Nat → Nat → Int × Nat
  | _, p, s, 0 => (p, s)
  | t, p, s, m + 1 =>
    let (p', s') := frontierStep adjFn E t p s
    frontierRunFrom adjFn E (t + 1) p' s' m

/-- Spatial left-frontier position at tick `T` starting from `(0, 0)`. -/
def frontierPos (adjFn : Nat → Nat) (E : Nat → Int → Bool) (T : Nat) : Int :=
  (frontierRunFrom adjFn E 0 0 0 T).1

private theorem testBit_ite01_gt (b : Bool) (n : Nat) (hn : 0 < n) :
    (if b then (1 : Nat) else 0).testBit n = false := by
  cases n with
  | zero => omega
  | succ k => cases b <;> simp [Nat.testBit_succ]

private theorem testBit_rowWindowBits_bit0 {B : Nat} (hB : 2 ≤ B) (row : Int → Bool) (p : Int) :
    ((rowWindowBits B row p) &&& 1) = (if row p then 1 else 0) := by
  have hb := rowWindowBits_testBit B row p 0
  simp only [show 0 < B by omega, decide_true, Bool.true_and, Int.ofNat_zero, Int.add_zero] at hb
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
    rw [Nat.testBit_and, hb, show (1 : Nat).testBit 0 = true by rfl, Bool.and_true]
    cases row p <;> rfl
  | succ j =>
    rw [Nat.testBit_and, show (1 : Nat).testBit (j + 1) = false by rw [Nat.testBit_succ]; simp, Bool.and_false]
    cases row p <;> simp [Nat.testBit_succ]

private theorem testBit_rowWindowBits_bit1 {B : Nat} (hB : 2 ≤ B) (row : Int → Bool) (p : Int) :
    (((rowWindowBits B row p) >>> 1) &&& 1) = (if row (p + 1) then 1 else 0) := by
  have hb := rowWindowBits_testBit B row p 1
  simp only [show 1 < B by omega, decide_true, Bool.true_and] at hb
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show 1 + 0 = 1 by omega, hb,
        show (1 : Nat).testBit 0 = true by rfl, Bool.and_true]
    cases row (p + 1) <;> rfl
  | succ j =>
    rw [Nat.testBit_and, show (1 : Nat).testBit (j + 1) = false by rw [Nat.testBit_succ]; simp, Bool.and_false]
    cases row (p + 1) <;> simp [Nat.testBit_succ]

private theorem frontierRunFrom_inv {B N : Nat} (hB : 2 ≤ B) {adjFn maskFn : Nat → Nat}
    (hsound : FrontierAutomatonSound B N adjFn maskFn)
    {E G : Nat → Int → Bool} (hE : IsR30Z E) (hG : IsR30Z G) :
    ∀ m t p s, s < N →
      (∀ x : Int, x < p → G t x = E t x) →
      (maskFn s).testBit (rowWindowBits B (E t) p) = true →
      (maskFn s).testBit (rowWindowBits B (G t) p) = true →
      let (p', s') := frontierRunFrom adjFn E t p s m
      s' < N ∧
      (∀ x : Int, x < p' → G (t + m) x = E (t + m) x) ∧
      (maskFn s').testBit (rowWindowBits B (E (t + m)) p') = true ∧
      (maskFn s').testBit (rowWindowBits B (G (t + m)) p') = true := by
  intro m
  induction m with
  | zero =>
    intro t p s hs hagr hME hMG
    simpa [frontierRunFrom] using ⟨hs, hagr, hME, hMG⟩
  | succ m ih =>
    intro t p s hs hagr hME hMG
    have hst := hsound.2.2 s hs
    have hwE_lt : rowWindowBits B (E t) p < 1 <<< B := rowWindowBits_lt B (E t) p
    have hwG_lt : rowWindowBits B (G t) p < 1 <<< B := rowWindowBits_lt B (G t) p
    have hstep_inv :
        let (p1, s1) := frontierStep adjFn E t p s
        s1 < N ∧
        (∀ x : Int, x < p1 → G (t + 1) x = E (t + 1) x) ∧
        (maskFn s1).testBit (rowWindowBits B (E (t + 1)) p1) = true ∧
        (maskFn s1).testBit (rowWindowBits B (G (t + 1)) p1) = true := by
      dsimp only [frontierStep]
      dsimp only at hst
      by_cases hkd0 : pkKd (adjFn s) == 0
      · simp only [hkd0, ↓reduceIte] at hst ⊢
        obtain ⟨ht0, hcb0, hcor, htr0⟩ := hst
        have hEq0 : G t p = E t p := by
          have hc := hcb0 _ _ hMG hME
          rw [testBit_rowWindowBits_bit0 hB, testBit_rowWindowBits_bit0 hB] at hc
          cases hG0 : G t p <;> cases hE0 : E t p <;> simp [hG0, hE0] at hc ⊢
        have hEqOr : (G t p || G t (p + 1)) = (E t p || E t (p + 1)) := by
          have hc := hcor _ _ hMG hME
          rw [testBit_rowWindowBits_bit0 hB, testBit_rowWindowBits_bit1 hB,
              testBit_rowWindowBits_bit0 hB, testBit_rowWindowBits_bit1 hB] at hc
          cases hG0 : G t p <;> cases hG1 : G t (p + 1) <;> cases hE0 : E t p <;> cases hE1 : E t (p + 1) <;>
            simp [hG0, hG1, hE0, hE1] at hc ⊢
        have hagr1 : ∀ x : Int, x < p + 1 → G (t + 1) x = E (t + 1) x := by
          intro x hx
          rw [hG t x, hE t x]
          by_cases hxp : x < p - 1
          · rw [hagr (x - 1) (by omega), hagr x (by omega), hagr (x + 1) (by omega)]
          · by_cases hxp1 : x = p - 1
            · subst x
              rw [hagr (p - 1 - 1) (by omega), hagr (p - 1) (by omega),
                  show p - 1 + 1 = p by omega, hEq0]
            · have hxp2 : x = p := by omega
              subst x
              simp only [rule, hagr (p - 1) (by omega), hEqOr]
        have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H →
            (maskFn s).testBit (rowWindowBits B (H t) p) = true →
            (maskFn (pkT0 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) (p + 1)) = true := by
          intro H hH hMH
          rw [rowWindowBits_step hH B t (p + 1), show p + 1 - 1 = p by omega,
              rowWindowBits_add_two B (H t) p]
          apply htr0 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
          unfold wordSuccMask
          cases H t (p + (B : Int)) <;> cases H t (p + (B : Int) + 1) <;>
            simp [Nat.testBit_or]
        exact ⟨ht0, hagr1, hmem hE hME, hmem hG hMG⟩
      · simp only [hkd0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
        by_cases hkd1 : pkKd (adjFn s) == 1
        · simp only [hkd1, ↓reduceIte] at hst ⊢
          obtain ⟨ht0, ht1, hcb0, htr10, htr11⟩ := hst
          have hEq0 : G t p = E t p := by
            have hc := hcb0 _ _ hMG hME
            rw [testBit_rowWindowBits_bit0 hB, testBit_rowWindowBits_bit0 hB] at hc
            cases hG0 : G t p <;> cases hE0 : E t p <;> simp [hG0, hE0] at hc ⊢
          have hagr1 : ∀ x : Int, x < p → G (t + 1) x = E (t + 1) x := by
            intro x hx
            rw [hG t x, hE t x]
            by_cases hxp : x < p - 1
            · rw [hagr (x - 1) (by omega), hagr x (by omega), hagr (x + 1) (by omega)]
            · have hxp1 : x = p - 1 := by omega
              subst x
              rw [hagr (p - 1 - 1) (by omega), hagr (p - 1) (by omega),
                  show p - 1 + 1 = p by omega, hEq0]
          have hshift1 : ∀ (H : Nat → Int → Bool),
              rowWindowBits (B + 2) (H t) (p - 1) =
                (if H t (p - 1) then 1 else 0) |||
                (rowWindowBits B (H t) p <<< 1) |||
                ((if H t (p + (B : Int)) then 1 else 0) <<< (B + 1)) := by
            intro H
            apply Nat.eq_of_testBit_eq
            intro j
            rw [rowWindowBits_testBit, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
            cases j with
            | zero =>
              simp only [show 0 < B + 2 by omega, decide_true, Bool.true_and, Int.ofNat_zero, Int.add_zero,
                show ¬ (1 ≤ 0) by omega, decide_false, Bool.false_and, Bool.or_false,
                show ¬ (B + 1 ≤ 0) by omega]
              cases H t (p - 1) <;> rfl
            | succ j =>
              have h0 : (if H t (p - 1) then (1 : Nat) else 0).testBit (j + 1) = false := by
                cases H t (p - 1) <;> simp [Nat.testBit_succ]
              rw [h0, Bool.false_or]
              by_cases hj : j < B
              · simp only [show j + 1 < B + 2 by omega, decide_true, Bool.true_and,
                  show 1 ≤ j + 1 by omega, Nat.add_sub_cancel, show ¬ (B + 1 ≤ j + 1) by omega,
                  decide_false, Bool.false_and, Bool.or_false, rowWindowBits_testBit, hj,
                  show p - 1 + ((j + 1 : Nat) : Int) = p + (j : Int) by omega]
              · by_cases hjeq : j = B
                · subst j
                  simp only [show B + 1 < B + 2 by omega, decide_true, Bool.true_and,
                    show 1 ≤ B + 1 by omega, Nat.add_sub_cancel, show B + 1 ≤ B + 1 by omega,
                    Nat.sub_self, rowWindowBits_testBit, Nat.lt_irrefl, decide_false, Bool.false_and,
                    Bool.false_or, show p - 1 + ((B + 1 : Nat) : Int) = p + (B : Int) by omega]
                  cases H t (p + (B : Int)) <;> rfl
                · have hge : 0 < j + 1 - (B + 1) := by omega
                  rw [testBit_ite01_gt (H t (p + (B : Int))) (j + 1 - (B + 1)) hge]
                  simp [show ¬ (j + 1 < B + 2) by omega, rowWindowBits_testBit, hj]
          have hEp1 : G t (p - 1) = E t (p - 1) := hagr (p - 1) (by omega)
          cases hb1 : E t (p - 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H → H t (p - 1) = false →
                (maskFn s).testBit (rowWindowBits B (H t) p) = true →
                (maskFn (pkT0 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) p) = true := by
              intro H hH hHb hMH
              rw [rowWindowBits_step hH B t p, hshift1 H, hHb]
              apply htr10 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
              unfold wordSuccMask
              cases H t (p + (B : Int)) <;> simp [Nat.testBit_or]
            exact ⟨ht0, hagr1, hmem hE hb1 hME, hmem hG (hEp1.trans hb1) hMG⟩
          · simp only [↓reduceIte]
            have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H → H t (p - 1) = true →
                (maskFn s).testBit (rowWindowBits B (H t) p) = true →
                (maskFn (pkT1 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) p) = true := by
              intro H hH hHb hMH
              rw [rowWindowBits_step hH B t p, hshift1 H, hHb]
              apply htr11 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
              unfold wordSuccMask
              cases H t (p + (B : Int)) <;> simp [Nat.testBit_or]
            exact ⟨ht1, hagr1, hmem hE hb1 hME, hmem hG (hEp1.trans hb1) hMG⟩
        · simp only [hkd1, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          obtain ⟨ht0, ht1, ht2, htr20, htr21, htr22⟩ := hst
          have hEp1 : G t (p - 1) = E t (p - 1) := hagr (p - 1) (by omega)
          have hEp2 : G t (p - 2) = E t (p - 2) := hagr (p - 2) (by omega)
          cases hb1 : E t (p - 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hagr1 : ∀ x : Int, x < p - 1 → G (t + 1) x = E (t + 1) x := by
              intro x hx
              rw [hG t x, hE t x, hagr (x - 1) (by omega), hagr x (by omega), hagr (x + 1) (by omega)]
            have hshift2 : ∀ (H : Nat → Int → Bool), H t (p - 1) = false →
                rowWindowBits (B + 2) (H t) (p - 2) =
                  (if H t (p - 2) then 1 else 0) ||| (rowWindowBits B (H t) p <<< 2) := by
              intro H hHb1
              apply Nat.eq_of_testBit_eq
              intro j
              rw [rowWindowBits_testBit, Nat.testBit_or, Nat.testBit_shiftLeft]
              cases j with
              | zero =>
                simp only [show 0 < B + 2 by omega, decide_true, Bool.true_and, Int.ofNat_zero, Int.add_zero,
                  show ¬ (2 ≤ 0) by omega, decide_false, Bool.false_and, Bool.or_false]
                cases H t (p - 2) <;> rfl
              | succ j =>
                cases j with
                | zero =>
                  have h0 : (if H t (p - 2) then (1 : Nat) else 0).testBit 1 = false := by
                    cases H t (p - 2) <;> rfl
                  simp only [show 1 < B + 2 by omega, decide_true, Bool.true_and,
                    show p - 2 + ((1 : Nat) : Int) = p - 1 by omega, hHb1, h0,
                    show ¬ (2 ≤ 1) by omega, decide_false, Bool.false_and, Bool.or_false]
                | succ j =>
                  have h0 : (if H t (p - 2) then (1 : Nat) else 0).testBit (j + 2) = false := by
                    cases H t (p - 2) <;> simp [Nat.testBit_succ]
                  rw [h0, Bool.false_or]
                  simp only [show 2 ≤ j + 2 by omega, decide_true, Bool.true_and,
                    rowWindowBits_testBit, show p - 2 + ((j + 2 : Nat) : Int) = p + (j : Int) by omega]
                  by_cases hj : j < B
                  · simp [hj, show j + 2 < B + 2 by omega]
                  · simp [hj, show ¬ (j + 2 < B + 2) by omega]
            cases hb2 : E t (p - 2)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H → H t (p - 1) = false → H t (p - 2) = false →
                  (maskFn s).testBit (rowWindowBits B (H t) p) = true →
                  (maskFn (pkT1 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) (p - 1)) = true := by
                intro H hH hHb1 hHb2 hMH
                rw [rowWindowBits_step hH B t (p - 1), show p - 1 - 1 = p - 2 by omega, hshift2 H hHb1, hHb2]
                apply htr21 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
                simp [wordSuccMask]
              exact ⟨ht1, hagr1, hmem hE hb1 hb2 hME, hmem hG (hEp1.trans hb1) (hEp2.trans hb2) hMG⟩
            · simp only [↓reduceIte]
              have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H → H t (p - 1) = false → H t (p - 2) = true →
                  (maskFn s).testBit (rowWindowBits B (H t) p) = true →
                  (maskFn (pkT2 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) (p - 1)) = true := by
                intro H hH hHb1 hHb2 hMH
                rw [rowWindowBits_step hH B t (p - 1), show p - 1 - 1 = p - 2 by omega, hshift2 H hHb1, hHb2]
                apply htr22 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
                simp [wordSuccMask]
              exact ⟨ht2, hagr1, hmem hE hb1 hb2 hME, hmem hG (hEp1.trans hb1) (hEp2.trans hb2) hMG⟩
          · simp only [↓reduceIte]
            have hagr1 : ∀ x : Int, x < p → G (t + 1) x = E (t + 1) x := by
              intro x hx
              rw [hG t x, hE t x]
              by_cases hxp : x < p - 1
              · rw [hagr (x - 1) (by omega), hagr x (by omega), hagr (x + 1) (by omega)]
              · have hxp1 : x = p - 1 := by omega
                subst x
                rw [hagr (p - 1 - 1) (by omega), hEp1, hb1]
                simp [rule]
            have hshift1 : ∀ (H : Nat → Int → Bool), H t (p - 1) = true →
                rowWindowBits (B + 2) (H t) (p - 1) =
                  1 ||| (rowWindowBits B (H t) p <<< 1) |||
                  ((if H t (p + (B : Int)) then 1 else 0) <<< (B + 1)) := by
              intro H hHb1
              apply Nat.eq_of_testBit_eq
              intro j
              rw [rowWindowBits_testBit, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
              cases j with
              | zero =>
                simp [show 0 < B + 2 by omega, hHb1]
              | succ j =>
                rw [show (1 : Nat).testBit (j + 1) = false by rw [Nat.testBit_succ]; simp, Bool.false_or]
                by_cases hj : j < B
                · simp only [show j + 1 < B + 2 by omega, decide_true, Bool.true_and,
                    show 1 ≤ j + 1 by omega, Nat.add_sub_cancel, show ¬ (B + 1 ≤ j + 1) by omega,
                    decide_false, Bool.false_and, Bool.or_false, rowWindowBits_testBit, hj,
                    show p - 1 + ((j + 1 : Nat) : Int) = p + (j : Int) by omega]
                · by_cases hjeq : j = B
                  · subst j
                    simp only [show B + 1 < B + 2 by omega, decide_true, Bool.true_and,
                      show 1 ≤ B + 1 by omega, Nat.add_sub_cancel, show B + 1 ≤ B + 1 by omega,
                      Nat.sub_self, rowWindowBits_testBit, Nat.lt_irrefl, decide_false, Bool.false_and,
                      Bool.false_or, show p - 1 + ((B + 1 : Nat) : Int) = p + (B : Int) by omega]
                    cases H t (p + (B : Int)) <;> rfl
                  · have hge : 0 < j + 1 - (B + 1) := by omega
                    rw [testBit_ite01_gt (H t (p + (B : Int))) (j + 1 - (B + 1)) hge]
                    simp [show ¬ (j + 1 < B + 2) by omega, rowWindowBits_testBit, hj]
            have hmem : ∀ {H : Nat → Int → Bool}, IsR30Z H → H t (p - 1) = true →
                (maskFn s).testBit (rowWindowBits B (H t) p) = true →
                (maskFn (pkT0 (adjFn s))).testBit (rowWindowBits B (H (t + 1)) p) = true := by
              intro H hH hHb1 hMH
              rw [rowWindowBits_step hH B t p, hshift1 H hHb1]
              apply htr20 (rowWindowBits B (H t) p) (rowWindowBits_lt B (H t) p) hMH
              unfold wordSuccMask
              cases H t (p + (B : Int)) <;> simp [Nat.testBit_or]
            exact ⟨ht0, hagr1, hmem hE hb1 hME, hmem hG (hEp1.trans hb1) hMG⟩
    rcases hsp : frontierStep adjFn E t p s with ⟨p1, s1⟩
    rw [hsp] at hstep_inv
    obtain ⟨hs1, hagr1, hME1, hMG1⟩ := hstep_inv
    simp only [frontierRunFrom, hsp]
    have hres := ih (t + 1) p1 s1 hs1 hagr1 hME1 hMG1
    rw [show t + 1 + m = t + (m + 1) by omega] at hres
    exact hres

/-- Universal width-`B` left-frontier healing soundness: for any `B ≥ 2` and any
    automaton `(N, adjFn, maskFn)` satisfying `FrontierAutomatonSound B N adjFn maskFn`,
    any two `Rule30HealingBound.IsR30Z` evolutions `E, G` agreeing at time `0` on all
    sites `x ≤ -1` agree at every tick `t` and every site `x < frontierPos adjFn E t`. -/
theorem frontier_healing_sound {B N : Nat} (hB : 2 ≤ B) {adjFn maskFn : Nat → Nat}
    (hsound : FrontierAutomatonSound B N adjFn maskFn)
    {E G : Nat → Int → Bool} (hE : IsR30Z E) (hG : IsR30Z G)
    (h0 : ∀ x : Int, x ≤ -1 → G 0 x = E 0 x) :
    ∀ t : Nat, ∀ x : Int, x < frontierPos adjFn E t → G t x = E t x := by
  intro t
  have hstart : ∀ row : Int → Bool, (maskFn 0).testBit (rowWindowBits B row 0) = true := by
    intro row
    rw [hsound.2.1, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (rowWindowBits_lt B row 0)
  have hrun := frontierRunFrom_inv hB hsound hE hG t 0 0 0 hsound.1
    (fun x hx => h0 x (by omega)) (hstart (E 0)) (hstart (G 0))
  unfold frontierPos
  rcases hfr : frontierRunFrom adjFn E 0 0 0 t with ⟨p', s'⟩
  rw [hfr, Nat.zero_add] at hrun
  exact hrun.2.1

/-- Weighted sum over the `m` western sites `-(k + 1), ..., -(k + m)` under an adaptive
    conditional weight family `wProb` (`wProb j x b` gives the weight of bit `b` at site
    `-(j + 1)` given the configuration `x` on sites `> -(j + 1)`). -/
def westWeightedSum (wProb : Nat → (Int → Bool) → Bool → Int) :
    Nat → Nat → (Int → Bool) → ((Int → Bool) → Int) → Int
  | _, 0, x, f => f x
  | k, m + 1, x, f =>
    wProb k x false * westWeightedSum wProb (k + 1) m (setCell x (-((k + 1 : Nat) : Int)) false) f +
    wProb k x true  * westWeightedSum wProb (k + 1) m (setCell x (-((k + 1 : Nat) : Int)) true) f

/-- Adaptive conditional-`≥ n / d` western weight family: at every western site `-(k + 1)`,
    the weights depend only on sites `≥ -k`, sum to `d`, and are each at least `n`. -/
def AdaptiveMarginLaw (wProb : Nat → (Int → Bool) → Bool → Int) (n d : Int) : Prop :=
  (∀ (k : Nat) x y, (∀ q : Int, -(k : Int) ≤ q → x q = y q) → wProb k x = wProb k y) ∧
  (∀ (k : Nat) x, wProb k x false + wProb k x true = d) ∧
  (∀ (k : Nat) x b, n ≤ wProb k x b)

private theorem westWeightedSum_congr {wProb : Nat → (Int → Bool) → Bool → Int}
    (k m : Nat) (x : Int → Bool) (f g : (Int → Bool) → Int)
    (h : ∀ y, (∀ q : Int, -(k : Int) ≤ q → y q = x q) → f y = g y) :
    westWeightedSum wProb k m x f = westWeightedSum wProb k m x g := by
  induction m generalizing k x with
  | zero => exact h x (fun _ _ => rfl)
  | succ m ih =>
    simp only [westWeightedSum]
    rw [ih (k + 1) (setCell x (-((k + 1 : Nat) : Int)) false) (fun y hy =>
          h y (fun q hq => by
            have := hy q (by omega)
            rw [setCell, ite_eq_right (by omega)] at this; exact this)),
        ih (k + 1) (setCell x (-((k + 1 : Nat) : Int)) true) (fun y hy =>
          h y (fun q hq => by
            have := hy q (by omega)
            rw [setCell, ite_eq_right (by omega)] at this; exact this))]

private theorem westWeightedSum_const {wProb : Nat → (Int → Bool) → Bool → Int} {d : Int}
    (hsum : ∀ k x, wProb k x false + wProb k x true = d) :
    ∀ m k x (c : Int), westWeightedSum wProb k m x (fun _ => c) = c * d ^ m
  | 0, k, x, c => by simp [westWeightedSum]
  | m + 1, k, x, c => by
    simp only [westWeightedSum, westWeightedSum_const hsum m]
    have hs := hsum k x
    rw [Int.pow_succ]
    grind

private theorem westWeightedSum_const_fn {wProb : Nat → (Int → Bool) → Bool → Int} {d : Int}
    (hsum : ∀ k x, wProb k x false + wProb k x true = d)
    (k m : Nat) (x : Int → Bool) (f : (Int → Bool) → Int)
    (hind : ∀ y, (∀ q : Int, -(k : Int) ≤ q → y q = x q) → f y = f x) :
    westWeightedSum wProb k m x f = f x * d ^ m := by
  rw [westWeightedSum_congr k m x f (fun _ => f x) hind, westWeightedSum_const hsum]

private theorem westWeightedSum_le {wProb : Nat → (Int → Bool) → Bool → Int}
    (hnn : ∀ k x b, 0 ≤ wProb k x b) :
    ∀ (m k : Nat) (x : Int → Bool) (f g : (Int → Bool) → Int),
      (∀ y, (∀ q : Int, -(k : Int) ≤ q → y q = x q) → f y ≤ g y) →
      westWeightedSum wProb k m x f ≤ westWeightedSum wProb k m x g
  | 0, k, x, f, g, h => h x (fun _ _ => rfl)
  | m + 1, k, x, f, g, h => by
    simp only [westWeightedSum]
    have h0 := westWeightedSum_le hnn m (k + 1) (setCell x (-((k + 1 : Nat) : Int)) false) f g (fun y hy =>
      h y (fun q hq => by
        have := hy q (by omega)
        rw [setCell, ite_eq_right (by omega)] at this; exact this))
    have h1 := westWeightedSum_le hnn m (k + 1) (setCell x (-((k + 1 : Nat) : Int)) true) f g (fun y hy =>
      h y (fun q hq => by
        have := hy q (by omega)
        rw [setCell, ite_eq_right (by omega)] at this; exact this))
    have hm0 := Int.mul_le_mul_of_nonneg_left h0 (hnn k x false)
    have hm1 := Int.mul_le_mul_of_nonneg_left h1 (hnn k x true)
    omega

private theorem westWeightedSum_split {wProb : Nat → (Int → Bool) → Bool → Int} :
    ∀ a b k x (f : (Int → Bool) → Int),
      westWeightedSum wProb k (a + b) x f =
      westWeightedSum wProb k a x (fun y => westWeightedSum wProb (k + a) b y f)
  | 0, b, k, x, f => by simp [westWeightedSum]
  | a + 1, b, k, x, f => by
    have hadd : a + 1 + b = (a + b) + 1 := by omega
    rw [hadd]
    simp only [westWeightedSum, westWeightedSum_split a b]
    have hka : k + 1 + a = k + (a + 1) := by omega
    rw [hka]

private theorem westWeightedSum_mul_right {wProb : Nat → (Int → Bool) → Bool → Int}
    (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (a : Int) :
    westWeightedSum wProb k len x0 (fun y => f y * a) = a * westWeightedSum wProb k len x0 f := by
  induction len generalizing k x0 with
  | zero => simp [westWeightedSum, Int.mul_comm]
  | succ len ih => simp only [westWeightedSum, ih]; grind

private theorem westWeightedSum_mul_left {wProb : Nat → (Int → Bool) → Bool → Int}
    (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (a : Int) :
    westWeightedSum wProb k len x0 (fun y => a * f y) = a * westWeightedSum wProb k len x0 f := by
  induction len generalizing k x0 with
  | zero => simp [westWeightedSum]
  | succ len ih => simp only [westWeightedSum, ih]; grind

private theorem westWeightedSum_add_const {wProb : Nat → (Int → Bool) → Bool → Int} {d : Int}
    (hsum : ∀ k x, wProb k x false + wProb k x true = d)
    (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (c : Int) :
    westWeightedSum wProb k len x0 (fun y => f y + c) =
    westWeightedSum wProb k len x0 f + c * d ^ len := by
  induction len generalizing k x0 with
  | zero => simp [westWeightedSum]
  | succ len ih =>
    simp only [westWeightedSum, ih]
    have hs := hsum k x0
    rw [Int.pow_succ]; grind

private theorem westWeightedSum_sub_const {wProb : Nat → (Int → Bool) → Bool → Int} {d : Int}
    (hsum : ∀ k x, wProb k x false + wProb k x true = d)
    (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (c : Int) :
    westWeightedSum wProb k len x0 (fun y => f y - c) =
    westWeightedSum wProb k len x0 f - c * d ^ len := by
  induction len generalizing k x0 with
  | zero => simp [westWeightedSum]
  | succ len ih =>
    simp only [westWeightedSum, ih]
    have hs := hsum k x0
    rw [Int.pow_succ]; grind

private theorem westWeightedSum_lin_add {wProb : Nat → (Int → Bool) → Bool → Int} {d : Int}
    (hsum : ∀ k x, wProb k x false + wProb k x true = d)
    (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (a c : Int) :
    westWeightedSum wProb k len x0 (fun y => a * f y + c) =
    a * westWeightedSum wProb k len x0 f + c * d ^ len := by
  rw [westWeightedSum_add_const hsum, westWeightedSum_mul_left]

private theorem evol_left_congr (x y : Int → Bool) (t : Nat) (q : Int)
    (h : ∀ r : Int, q - (t : Int) ≤ r → x r = y r) : evol x t q = evol y t q :=
  Rule30LightCone.evol_window (fun r hr _ => h r hr)

private theorem evol_left_peel (x : Int → Bool) (t : Nat) (q : Int) (v : Bool) :
    evol (setCell x (q - (t : Int)) v) t q =
      (v ^^ evol (setCell x (q - (t : Int)) false) t q) := by
  cases v with
  | false => simp
  | true =>
    rw [Bool.true_xor]
    apply Rule30LightCone.evol_flip_leftmost
    · intro r hr _
      simp [setCell, Int.ne_of_gt hr]
    · simp [setCell]

private theorem frontierRunFrom_congr (adjFn : Nat → Nat) :
    ∀ (m t : Nat) (p : Int) (s c : Nat) (x y : Int → Bool),
      (p - (t : Int) = -(c : Int)) →
      (∀ q : Int, -((c + 2 * m : Nat) : Int) ≤ q → x q = y q) →
      frontierRunFrom adjFn (evol x) t p s m = frontierRunFrom adjFn (evol y) t p s m
  | 0, _, _, _, _, _, _, _, _ => rfl
  | m + 1, t, p, s, c, x, y, hpc, hxy => by
    have hb1 : evol x t (p - 1) = evol y t (p - 1) :=
      evol_left_congr x y t (p - 1) (fun r hr => hxy r (by omega))
    have hb2 : evol x t (p - 2) = evol y t (p - 2) :=
      evol_left_congr x y t (p - 2) (fun r hr => hxy r (by omega))
    simp only [frontierRunFrom, frontierStep, hb1, hb2]
    by_cases h0 : pkKd (adjFn s) == 0
    · simp only [h0, ↓reduceIte]
      exact frontierRunFrom_congr adjFn m (t + 1) (p + 1) (pkT0 (adjFn s)) c x y (by omega)
        (fun q hq => hxy q (by omega))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : pkKd (adjFn s) == 1
      · simp only [h1, ↓reduceIte]
        cases evol y t (p - 1) <;>
          exact frontierRunFrom_congr adjFn m (t + 1) p _ (c + 1) x y (by omega)
            (fun q hq => hxy q (by omega))
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases evol y t (p - 1)
        · cases evol y t (p - 2) <;>
            exact frontierRunFrom_congr adjFn m (t + 1) (p - 1) _ (c + 2) x y (by omega)
              (fun q hq => hxy q (by omega))
        · exact frontierRunFrom_congr adjFn m (t + 1) p _ (c + 1) x y (by omega)
            (fun q hq => hxy q (by omega))

private theorem int_mul_sub_add_cancel (Q p r : Int) : Q * (p - r) = Q * ((p + 1) - r) - Q := by grind
private theorem int_mul_sub_add_cancel_neg (Q p r : Int) : Q * (p - r) = Q * ((p - 1) - r) + Q := by grind

private theorem int_kd0_step {L D m p0 Q ps d p2 : Int}
    (hd0 : 0 ≤ d) (hp2 : 0 ≤ p2)
    (hih : L ≤ (D * m + p0) * p2) (hst : p0 - Q ≤ D + ps) :
    (L - Q * p2) * d ^ 2 ≤ (D * (m + 1) + ps) * (p2 * d ^ 2) := by
  have hd2 : 0 ≤ d ^ 2 := Int.pow_nonneg hd0
  have h1 : L - Q * p2 ≤ (D * (m + 1) + ps) * p2 := by
    have := Int.mul_le_mul_of_nonneg_right hst hp2; grind
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hd2
  grind

private theorem int_kd0_step_left {L D m p0 Q ps d p2 : Int}
    (hd0 : 0 ≤ d) (hp2 : 0 ≤ p2)
    (hih : L ≤ (D * m + p0) * p2) (hst : p0 - Q ≤ D + ps) :
    d ^ 2 * (L - Q * p2) ≤ (D * (m + 1) + ps) * (p2 * d ^ 2) := by
  rw [Int.mul_comm]; exact int_kd0_step hd0 hp2 hih hst

private theorem int_add_mul_swap (a b c p : Int) : (a + b) * p + c * p = (a + c + b) * p := by grind

private theorem int_weighted_two_le {w0 w1 d n a b : Int}
    (hsum : w0 + w1 = d) (hw : n ≤ w1) (hab : a ≤ b) :
    w0 * b + w1 * a ≤ (d - n) * b + n * a := by
  have hnn : 0 ≤ (w1 - n) * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have heq : (d - n) * b + n * a - (w0 * b + w1 * a) = (w1 - n) * (b - a) := by grind
  omega

private theorem int_weighted_two_le_swap {w0 w1 d n a b : Int}
    (hsum : w0 + w1 = d) (hw : n ≤ w0) (hab : a ≤ b) :
    w0 * a + w1 * b ≤ (d - n) * b + n * a := by
  have hnn : 0 ≤ (w0 - n) * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have heq : (d - n) * b + n * a - (w0 * a + w1 * b) = (w0 - n) * (b - a) := by grind
  omega

private theorem int_kd1_comb {w0 w1 L0 L1 d D m a b ps p2 : Int}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = d) (hd0 : 0 ≤ d) (hp2 : 0 ≤ p2)
    (h0 : L0 ≤ d * ((D * m + a) * p2)) (h1 : L1 ≤ d * ((D * m + b) * p2))
    (hb : w0 * a + w1 * b ≤ d * (D + ps)) :
    w0 * L0 + w1 * L1 ≤ (D * (m + 1) + ps) * (d * d * p2) := by
  have hadd := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h0 hw0) (Int.mul_le_mul_of_nonneg_left h1 hw1)
  have h2 := Int.mul_le_mul_of_nonneg_right hb (Int.mul_nonneg hd0 hp2)
  have heq1 : w0 * (d * ((D * m + a) * p2)) + w1 * (d * ((D * m + b) * p2)) =
      d * (D * m) * (d * p2) + (w0 * a + w1 * b) * (d * p2) := by grind
  have heq2 : d * (D * m) * (d * p2) + d * (D + ps) * (d * p2) =
      (D * (m + 1) + ps) * (d * d * p2) := by grind
  omega

private theorem int_kd2_inner {w0 w1 L0 L1 d D m Q a b C p2 : Int}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = d) (hp2 : 0 ≤ p2)
    (h0 : L0 ≤ (D * m + Q + a) * p2) (h1 : L1 ≤ (D * m + Q + b) * p2)
    (hb : w0 * a + w1 * b ≤ C) :
    w0 * L0 + w1 * L1 ≤ (d * (D * m + Q) + C) * p2 := by
  have hadd := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h0 hw0) (Int.mul_le_mul_of_nonneg_left h1 hw1)
  have h2 := Int.mul_le_mul_of_nonneg_right hb hp2
  have heq1 : w0 * ((D * m + Q + a) * p2) + w1 * ((D * m + Q + b) * p2) =
      d * (D * m + Q) * p2 + (w0 * a + w1 * b) * p2 := by grind
  have heq2 : d * (D * m + Q) * p2 + C * p2 = (d * (D * m + Q) + C) * p2 := by grind
  omega

private theorem int_kd2_outer {w0 w1 L0 L1 d D m A B ps p2 : Int}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hsum : w0 + w1 = d) (hp2 : 0 ≤ p2)
    (h0 : L0 ≤ (d * (D * m) + A) * p2) (h1 : L1 ≤ (d * (D * m) + B) * p2)
    (hb : w0 * A + w1 * B ≤ d * d * (D + ps)) :
    w0 * L0 + w1 * L1 ≤ (D * (m + 1) + ps) * (d * d * p2) := by
  have hadd := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h0 hw0) (Int.mul_le_mul_of_nonneg_left h1 hw1)
  have h2 := Int.mul_le_mul_of_nonneg_right hb hp2
  have heq1 : w0 * ((d * (D * m) + A) * p2) + w1 * ((d * (D * m) + B) * p2) =
      d * d * (D * m) * p2 + (w0 * A + w1 * B) * p2 := by grind
  have heq2 : d * d * (D * m) * p2 + d * d * (D + ps) * p2 =
      (D * (m + 1) + ps) * (d * d * p2) := by grind
  omega

private theorem int_kd2_outer_shift {d D m Q C : Int} :
    d * (D * m + Q) + C = d * (D * m) + (d * Q + C) := by grind

private theorem int_kd2_outer_shift0 {d D m p0 : Int} :
    d * (D * m + p0) = d * (D * m) + d * p0 := by grind

private theorem int_kd2_gap {d n Q p0 p1 p2 : Int}
    (hd0 : 0 ≤ d) (hnd : n ≤ d) (h12 : p2 ≤ p1) (h02 : p0 ≤ Q + p2) :
    d * p0 ≤ d * Q + (d - n) * p1 + n * p2 := by
  have h1' : (d - n) * p2 ≤ (d - n) * p1 := Int.mul_le_mul_of_nonneg_left h12 (by omega)
  have h2' : d * p0 ≤ d * (Q + p2) := Int.mul_le_mul_of_nonneg_left h02 hd0
  grind

private theorem int_pow_split_1_2m1 (d : Int) (m : Nat) :
    d ^ (1 + (2 * m + 1)) = d * d * d ^ (2 * m) := by
  have h : 1 + (2 * m + 1) = 2 * m + 2 := by omega
  rw [h, Int.pow_succ, Int.pow_succ]; grind

private theorem int_pow_split_1_1_2m (d : Int) (m : Nat) :
    d ^ (1 + (1 + 2 * m)) = d * d * d ^ (2 * m) := by
  have h : 1 + (1 + 2 * m) = 2 * m + 2 := by omega
  rw [h, Int.pow_succ, Int.pow_succ]; grind

private theorem int_pow_split_2m_2 (d : Int) (m : Nat) :
    d ^ (2 * m + 2) = d ^ (2 * m) * d ^ 2 := by
  rw [Int.pow_add]

/-- General adaptive left-cone supermartingale drift theorem for Rule 30 width-`B`
    frontiers: if `pot : Nat → Int` satisfies `hMin ≤ pot s` for all `s < N`,
    the adversarial monotonicity inequalities at every state, and the scaled one-step
    drift inequality with nonnegative scale `Q` and drift numerator `drift`, then for every
    `0 ≤ n ≤ d`, every adaptive conditional-`≥ n / d` western law `wProb`, every fixed
    eastern initial row `xR`, and every horizon `T : Nat`,
    `Q * westWeightedSum wProb 0 (2 * T) xR (fun x => -frontierPos adjFn (evol x) T) ≤ (drift * T + (pot 0 - hMin)) * d ^ (2 * T)`. -/
private theorem frontier_supermartingale_drift
    {N : Nat} {adjFn : Nat → Nat} {pot : Nat → Int} {Q drift hMin n d : Int}
    (hn0 : 0 ≤ n) (hnd : n ≤ d) (_hQ0 : 0 ≤ Q) (hN0 : 0 < N)
    {wProb : Nat → (Int → Bool) → Bool → Int} (hlaw : AdaptiveMarginLaw wProb n d)
    (hmin : ∀ s, s < N → hMin ≤ pot s)
    (hclosed : ∀ s, s < N →
      let pk := adjFn s
      let kd := pkKd pk
      if kd == 0 then pkT0 pk < N
      else if kd == 1 then pkT0 pk < N ∧ pkT1 pk < N
      else pkT0 pk < N ∧ pkT1 pk < N ∧ pkT2 pk < N)
    (hstep : ∀ s, s < N →
      let pk := adjFn s
      let kd := pkKd pk
      let t0 := pkT0 pk
      let t1 := pkT1 pk
      let t2 := pkT2 pk
      if kd == 0 then
        pot t0 - Q ≤ drift + pot s
      else if kd == 1 then
        pot t1 ≤ pot t0 ∧
        (d - n) * pot t0 + n * pot t1 ≤ d * (drift + pot s)
      else
        pot t2 ≤ pot t1 ∧
        pot t0 ≤ Q + pot t2 ∧
        n * d * pot t0 + (d - n) * (d * Q + (d - n) * pot t1 + n * pot t2) ≤ d * d * (drift + pot s)) :
    ∀ T : Nat, ∀ xR : Int → Bool,
      Q * westWeightedSum wProb 0 (2 * T) xR (fun x => -frontierPos adjFn (evol x) T) ≤
        (drift * (T : Int) + (pot 0 - hMin)) * d ^ (2 * T) := by
  have hd0 : 0 ≤ d := by omega
  have hwnn : ∀ k x b, 0 ≤ wProb k x b := fun k x b => Int.le_trans hn0 (hlaw.2.2 k x b)
  have hmain : ∀ (m t : Nat) (p : Int) (s c : Nat) (x : Int → Bool),
      s < N → p - (t : Int) = -(c : Int) →
      westWeightedSum wProb c (2 * m) x
        (fun y =>
          let r := frontierRunFrom adjFn (evol y) t p s m
          Q * (p - r.1) + pot r.2) ≤
      (drift * (m : Int) + pot s) * d ^ (2 * m) := by
    intro m
    induction m with
    | zero =>
      intro t p s c x _ _
      simp [westWeightedSum, frontierRunFrom]
    | succ m ih =>
      intro t p s c x hs hpc
      have hcl := hclosed s hs
      have hst := hstep s hs
      dsimp only at hcl hst
      let t0 := pkT0 (adjFn s)
      let t1 := pkT1 (adjFn s)
      let t2 := pkT2 (adjFn s)
      have hdp2 : 0 ≤ d ^ (2 * m) := Int.pow_nonneg hd0
      by_cases h0 : pkKd (adjFn s) == 0
      · simp only [h0, ↓reduceIte] at hcl hst
        have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2m, westWeightedSum_split (2 * m) 2]
        have hinner : ∀ y, (∀ q : Int, -((c + 2 * m : Nat) : Int) ≤ q → y q = y q) →
            westWeightedSum wProb (c + 2 * m) 2 y
              (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
            (let r := frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m;
             (Q * ((p + 1) - r.1) + pot r.2) - Q) * d ^ 2 := by
          intro y _
          have heq : westWeightedSum wProb (c + 2 * m) 2 y
              (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
              westWeightedSum wProb (c + 2 * m) 2 y
                (fun _ => let r := frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m;
                          (Q * ((p + 1) - r.1) + pot r.2) - Q) := by
            apply westWeightedSum_congr
            intro z hz
            have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m := by
              simp only [frontierRunFrom, frontierStep, h0, ↓reduceIte]
              exact frontierRunFrom_congr adjFn m (t + 1) (p + 1) t0 c z y (by omega)
                (fun q hq => hz q (by omega))
            rw [hfr]; dsimp only; rw [int_mul_sub_add_cancel Q p]; omega
          rw [heq, westWeightedSum_const hlaw.2.1]
        rw [westWeightedSum_congr c (2 * m) x _ _ (fun y _ => hinner y (fun _ _ => rfl)),
            westWeightedSum_mul_right, westWeightedSum_sub_const hlaw.2.1,
            int_pow_split_2m_2, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
        exact int_kd0_step_left hd0 hdp2 (ih (t + 1) (p + 1) t0 c x hcl (by omega)) hst
      · have h0f : (pkKd (adjFn s) == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcl hst
        by_cases h1 : pkKd (adjFn s) == 1
        · simp only [h1, ↓reduceIte] at hcl hst
          obtain ⟨ht0, ht1⟩ := hcl
          obtain ⟨hmono, hdrift⟩ := hst
          have h2m : 2 * (m + 1) = 1 + (2 * m + 1) := by omega
          rw [h2m, westWeightedSum_split 1 (2 * m + 1)]
          simp only [westWeightedSum]
          have hbranch : ∀ b : Bool,
              westWeightedSum wProb (c + 1) (2 * m + 1) (setCell x (-((c + 1 : Nat) : Int)) b)
                (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
              d * ((drift * (m : Int) + pot (if (b ^^ evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)) then t1 else t0)) * d ^ (2 * m)) := by
            intro b
            let xb := setCell x (-((c + 1 : Nat) : Int)) b
            let det := evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)
            let b1 := b ^^ det
            let snxt := if b1 then t1 else t0
            have hsnxt_lt : snxt < N := by dsimp only [snxt]; split; exact ht1; exact ht0
            rw [westWeightedSum_split (2 * m) 1]
            have hcongr_in : ∀ y, (∀ q : Int, -((c + 1 : Nat) : Int) ≤ q → y q = xb q) →
                westWeightedSum wProb (c + 1 + 2 * m) 1 y
                  (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                (let r := frontierRunFrom adjFn (evol y) (t + 1) p snxt m; Q * (p - r.1) + pot r.2) * d := by
              intro y hy
              have hval_z : ∀ z, (∀ q : Int, -((c + 1 + 2 * m : Nat) : Int) ≤ q → z q = y q) →
                  (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                  (let r := frontierRunFrom adjFn (evol y) (t + 1) p snxt m; Q * (p - r.1) + pot r.2) := by
                intro z hz
                have hev : evol z t (p - 1) = b1 := by
                  have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                    evol_left_congr z xb t (p - 1) (fun r hr => (hz r (by omega)).trans (hy r (by omega)))
                  rw [h1']
                  have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                  have hpeel := evol_left_peel x t (p - 1) b
                  rw [hp1] at hpeel; exact hpeel
                have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                    frontierRunFrom adjFn (evol y) (t + 1) p snxt m := by
                  simp only [frontierRunFrom, frontierStep, h0f, h1, Bool.false_eq_true, ↓reduceIte, hev]
                  cases hb1' : b1 <;>
                    simp only [snxt, hb1', Bool.false_eq_true, ↓reduceIte] <;>
                    exact frontierRunFrom_congr adjFn m (t + 1) p _ (c + 1) z y (by omega)
                      (fun q hq => hz q (by omega))
                rw [hfr]
              rw [westWeightedSum_congr (c + 1 + 2 * m) 1 y _ _ hval_z, westWeightedSum_const hlaw.2.1]
              simp [Int.pow_one]
            rw [westWeightedSum_congr (c + 1) (2 * m) xb _ _ hcongr_in, westWeightedSum_mul_right]
            exact Int.mul_le_mul_of_nonneg_left (ih (t + 1) p snxt (c + 1) xb hsnxt_lt (by omega)) hd0
          have hbF := hbranch false
          have hbT := hbranch true
          rw [int_pow_split_1_2m1, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
          cases hdet : evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)
          · simp only [hdet, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at hbF hbT
            exact int_kd1_comb (hwnn c x false) (hwnn c x true) (hlaw.2.1 c x) hd0 hdp2 hbF hbT
              (Int.le_trans (int_weighted_two_le (hlaw.2.1 c x) (hlaw.2.2 c x true) hmono) hdrift)
          · simp only [hdet, Bool.false_xor, Bool.true_xor, ↓reduceIte] at hbF hbT
            exact int_kd1_comb (hwnn c x false) (hwnn c x true) (hlaw.2.1 c x) hd0 hdp2 hbF hbT
              (Int.le_trans (int_weighted_two_le_swap (hlaw.2.1 c x) (hlaw.2.2 c x false) hmono) hdrift)
        · have h1f : (pkKd (adjFn s) == 1) = false := Bool.eq_false_iff.mpr h1
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcl hst
          obtain ⟨ht0, ht1, ht2⟩ := hcl
          obtain ⟨hmono12, hmono02, hdrift⟩ := hst
          have h2m : 2 * (m + 1) = 1 + (1 + 2 * m) := by omega
          rw [h2m, westWeightedSum_split 1 (1 + 2 * m)]
          simp only [westWeightedSum]
          let det1 := evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)
          have hbranch : ∀ b : Bool,
              westWeightedSum wProb (c + 1) (1 + 2 * m) (setCell x (-((c + 1 : Nat) : Int)) b)
                (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
              (if (b ^^ det1) then
                d * (drift * (m : Int) + pot t0)
               else
                d * (drift * (m : Int) + Q) + (d - n) * pot t1 + n * pot t2) * d ^ (2 * m) := by
            intro b
            let xb := setCell x (-((c + 1 : Nat) : Int)) b
            cases hb1 : (b ^^ det1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [westWeightedSum_split 1 (2 * m)]
              simp only [westWeightedSum]
              let det2 := evol (setCell xb (-((c + 2 : Nat) : Int)) false) t (p - 2)
              have hsub2 : ∀ b2raw : Bool,
                  westWeightedSum wProb (c + 2) (2 * m) (setCell xb (-((c + 2 : Nat) : Int)) b2raw)
                    (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
                  (drift * (m : Int) + Q + pot (if (b2raw ^^ det2) then t2 else t1)) * d ^ (2 * m) := by
                intro b2raw
                let xbb := setCell xb (-((c + 2 : Nat) : Int)) b2raw
                let b2 := b2raw ^^ det2
                let snxt := if b2 then t2 else t1
                have hsnxt_lt : snxt < N := by dsimp only [snxt]; split; exact ht2; exact ht1
                have hrew_z : ∀ z, (∀ q : Int, -((c + 2 : Nat) : Int) ≤ q → z q = xbb q) →
                    (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                    (let r := frontierRunFrom adjFn (evol z) (t + 1) (p - 1) snxt m;
                     Q * ((p - 1) - r.1) + pot r.2) + Q := by
                  intro z hz
                  have hev1 : evol z t (p - 1) = false := by
                    have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                      evol_left_congr z xb t (p - 1) (fun r hr => by
                        have hz' := hz r (by omega)
                        dsimp only [xbb] at hz'
                        rw [setCell, ite_eq_right (by omega)] at hz'; exact hz')
                    rw [h1']
                    have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel x t (p - 1) b
                    rw [hp1] at hpeel; exact hpeel.trans hb1
                  have hev2 : evol z t (p - 2) = b2 := by
                    have h2' : evol z t (p - 2) = evol xbb t (p - 2) :=
                      evol_left_congr z xbb t (p - 2) (fun r hr => hz r (by omega))
                    rw [h2']
                    have hp2 : p - 2 - (t : Int) = -((c + 2 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel xb t (p - 2) b2raw
                    rw [hp2] at hpeel; exact hpeel
                  have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                      frontierRunFrom adjFn (evol z) (t + 1) (p - 1) snxt m := by
                    simp only [frontierRunFrom, frontierStep, h0f, h1f, Bool.false_eq_true, ↓reduceIte, hev1, hev2]
                    cases hb2' : b2 <;> simp only [snxt, hb2', Bool.false_eq_true, ↓reduceIte] <;> rfl
                  rw [hfr]; dsimp only; rw [int_mul_sub_add_cancel_neg Q p]; omega
                rw [westWeightedSum_congr (c + 2) (2 * m) xbb _ _ hrew_z,
                    westWeightedSum_add_const hlaw.2.1]
                have hih := ih (t + 1) (p - 1) snxt (c + 2) xbb hsnxt_lt (by omega)
                exact Int.le_trans (Int.add_le_add_right hih (Q * d ^ (2 * m)))
                  (Int.le_of_eq (int_add_mul_swap _ _ _ _))
              have h2F := hsub2 false
              have h2T := hsub2 true
              cases hdet2 : det2
              · simp only [hdet2, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at h2F h2T
                rw [Int.add_assoc (d * (drift * (m : Int) + Q))]
                exact int_kd2_inner (hwnn (c + 1) xb false) (hwnn (c + 1) xb true) (hlaw.2.1 (c + 1) xb) hdp2 h2F h2T
                  (int_weighted_two_le (hlaw.2.1 (c + 1) xb) (hlaw.2.2 (c + 1) xb true) hmono12)
              · simp only [hdet2, Bool.false_xor, Bool.true_xor, ↓reduceIte] at h2F h2T
                rw [Int.add_assoc (d * (drift * (m : Int) + Q))]
                exact int_kd2_inner (hwnn (c + 1) xb false) (hwnn (c + 1) xb true) (hlaw.2.1 (c + 1) xb) hdp2 h2F h2T
                  (int_weighted_two_le_swap (hlaw.2.1 (c + 1) xb) (hlaw.2.2 (c + 1) xb false) hmono12)
            · simp only [↓reduceIte]
              have hcomm : 1 + 2 * m = 2 * m + 1 := by omega
              rw [hcomm, westWeightedSum_split (2 * m) 1]
              have hcongr_in : ∀ y, (∀ q : Int, -((c + 1 : Nat) : Int) ≤ q → y q = xb q) →
                  westWeightedSum wProb (c + 1 + 2 * m) 1 y
                    (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                  (let r := frontierRunFrom adjFn (evol y) (t + 1) p t0 m; Q * (p - r.1) + pot r.2) * d := by
                intro y hy
                have hval_z : ∀ z, (∀ q : Int, -((c + 1 + 2 * m : Nat) : Int) ≤ q → z q = y q) →
                    (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                    (let r := frontierRunFrom adjFn (evol y) (t + 1) p t0 m; Q * (p - r.1) + pot r.2) := by
                  intro z hz
                  have hev1 : evol z t (p - 1) = true := by
                    have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                      evol_left_congr z xb t (p - 1) (fun r hr => (hz r (by omega)).trans (hy r (by omega)))
                    rw [h1']
                    have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel x t (p - 1) b
                    rw [hp1] at hpeel; exact hpeel.trans hb1
                  have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                      frontierRunFrom adjFn (evol y) (t + 1) p t0 m := by
                    simp only [frontierRunFrom, frontierStep, h0f, h1f, Bool.false_eq_true, ↓reduceIte, hev1]
                    exact frontierRunFrom_congr adjFn m (t + 1) p t0 (c + 1) z y (by omega)
                      (fun q hq => hz q (by omega))
                  rw [hfr]
                rw [westWeightedSum_congr (c + 1 + 2 * m) 1 y _ _ hval_z, westWeightedSum_const hlaw.2.1]
                simp [Int.pow_one]
              rw [westWeightedSum_congr (c + 1) (2 * m) xb _ _ hcongr_in, westWeightedSum_mul_right,
                  Int.mul_assoc]
              exact Int.mul_le_mul_of_nonneg_left (ih (t + 1) p t0 (c + 1) xb ht0 (by omega)) hd0
          have hbF := hbranch false
          have hbT := hbranch true
          rw [int_pow_split_1_1_2m, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
          have hgap : d * pot t0 ≤ d * Q + ((d - n) * pot t1 + n * pot t2) := by
            rw [← Int.add_assoc]; exact int_kd2_gap hd0 hnd hmono12 hmono02
          have hdrift' : (d - n) * (d * Q + ((d - n) * pot t1 + n * pot t2)) + n * (d * pot t0) ≤
              d * d * (drift + pot s) := by
            rw [← Int.add_assoc (d * Q), Int.add_comm, ← Int.mul_assoc]; exact hdrift
          cases hdet1 : det1
          · simp only [hdet1, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at hbF hbT
            rw [Int.add_assoc (d * (drift * (m : Int) + Q)), int_kd2_outer_shift] at hbF
            rw [int_kd2_outer_shift0] at hbT
            exact int_kd2_outer (hwnn c x false) (hwnn c x true) (hlaw.2.1 c x) hdp2 hbF hbT
              (Int.le_trans (int_weighted_two_le (hlaw.2.1 c x) (hlaw.2.2 c x true) hgap) hdrift')
          · simp only [hdet1, Bool.false_xor, Bool.true_xor, ↓reduceIte] at hbF hbT
            rw [int_kd2_outer_shift0] at hbF
            rw [Int.add_assoc (d * (drift * (m : Int) + Q)), int_kd2_outer_shift] at hbT
            exact int_kd2_outer (hwnn c x false) (hwnn c x true) (hlaw.2.1 c x) hdp2 hbF hbT
              (Int.le_trans (int_weighted_two_le_swap (hlaw.2.1 c x) (hlaw.2.2 c x false) hgap) hdrift')
  intro T xR
  have h0 := hmain T 0 0 0 0 xR hN0 (by omega)
  have hstate_lt : ∀ y : Int → Bool, (frontierRunFrom adjFn (evol y) 0 0 0 T).2 < N := by
    intro y
    suffices ∀ m t p s, s < N → (frontierRunFrom adjFn (evol y) t p s m).2 < N from this T 0 0 0 hN0
    intro m
    induction m with
    | zero => intro _ _ s hs; exact hs
    | succ m ih =>
      intro t p s hs
      have hcl := hclosed s hs
      dsimp only at hcl
      simp only [frontierRunFrom, frontierStep]
      by_cases h0' : pkKd (adjFn s) == 0
      · simp only [h0', ↓reduceIte] at hcl ⊢; exact ih _ _ _ hcl
      · simp only [h0', Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        by_cases h1' : pkKd (adjFn s) == 1
        · simp only [h1', ↓reduceIte] at hcl ⊢
          cases evol y t (p - 1)
          · exact ih _ _ _ hcl.1
          · exact ih _ _ _ hcl.2
        · simp only [h1', Bool.false_eq_true, ↓reduceIte] at hcl ⊢
          cases evol y t (p - 1)
          · cases evol y t (p - 2)
            · exact ih _ _ _ hcl.2.1
            · exact ih _ _ _ hcl.2.2
          · exact ih _ _ _ hcl.1
  have hlow : westWeightedSum wProb 0 (2 * T) xR (fun y => Q * (-frontierPos adjFn (evol y) T) + hMin) ≤
      westWeightedSum wProb 0 (2 * T) xR
        (fun y => let r := frontierRunFrom adjFn (evol y) 0 0 0 T; Q * (0 - r.1) + pot r.2) := by
    apply westWeightedSum_le hwnn
    intro y _
    have hm := hmin _ (hstate_lt y)
    unfold frontierPos
    grind
  have hlin_add : ∀ (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int) (a c : Int),
      westWeightedSum wProb k len x0 (fun y => a * f y + c) =
      a * westWeightedSum wProb k len x0 f + c * d ^ len := by
    intro k len
    induction len generalizing k with
    | zero => intro x0 f a c; simp [westWeightedSum]
    | succ len ihL =>
      intro x0 f a c
      simp only [westWeightedSum, ihL]
      have hs' := hlaw.2.1 k x0
      rw [Int.pow_succ]; grind
  rw [hlin_add] at hlow
  have hcomb := Int.le_trans hlow h0
  grind

/-! ### Symbolic Z[q] Bernstein Positivity and Certified Width-2 / Width-3 All-q Bounds -/

/-- Elementwise integer list addition (used by Bernstein basis conversion). -/
def pAddAux : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: pAddAux as bs

private def bernEval (k : Nat) (bs : List Int) (n m : Int) : Int :=
  match bs with
  | [] => 0
  | b :: rest => b * (m ^ k) + n * bernEval (k - 1) rest n m

/-- Degree-raise a Bernstein vector by one (`(1 - q) + q = 1`). -/
def bernRaise (bs : List Int) : List Int :=
  pAddAux bs (0 :: bs)

/-- Iterate Bernstein degree elevation `k` times. -/
def bernRaiseN : Nat → List Int → List Int
  | 0, bs => bs
  | k + 1, bs => bernRaise (bernRaiseN k bs)

/-- Convert monomial polynomial `[c_0, ..., c_r]` into its degree-`r` Bernstein vector. -/
def polyToBernstein : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest => pAddAux (bernRaiseN rest.length [c]) (0 :: polyToBernstein rest)

/-- Check that every integer coefficient in a list is nonnegative. -/
def listAllNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && listAllNonneg xs

/-- Homogeneous evaluation `d ^ deg * P(n / d)` for `P(q) = ∑ c_i q ^ i`. -/
def pEvalHom (p : List Int) (n d : Int) : Int :=
  match p with
  | [] => 0
  | [c] => c
  | c :: rest => c * (d ^ rest.length) + n * pEvalHom rest n d

private def pEvalAt (D : Nat) (p : List Int) (n d : Int) : Int :=
  match p with
  | [] => 0
  | c :: rest => c * d ^ D + n * pEvalAt (D - 1) rest n d

private theorem bernEval_nonneg {n m : Int} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    ∀ (k : Nat) (bs : List Int), listAllNonneg bs = true → 0 ≤ bernEval k bs n m
  | _, [], _ => by dsimp [bernEval]; omega
  | k, b :: rest, h => by
    simp only [listAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp [bernEval]
    have h1 : 0 ≤ b * (m ^ k) := Int.mul_nonneg h.1 (Int.pow_nonneg hm)
    have h2 : 0 ≤ n * bernEval (k - 1) rest n m := Int.mul_nonneg hn (bernEval_nonneg hn hm (k - 1) rest h.2)
    omega

private theorem bernEval_add (n m : Int) :
    ∀ (k : Nat) (a b : List Int),
      bernEval k (pAddAux a b) n m = bernEval k a n m + bernEval k b n m
  | _, [], b => by dsimp [pAddAux, bernEval]; omega
  | _, a :: as, [] => by dsimp [pAddAux, bernEval]; omega
  | k, a :: as, b :: bs => by
    dsimp [pAddAux, bernEval]
    rw [bernEval_add n m (k - 1) as bs]
    grind

private theorem bernEval_shift (n m : Int) (k : Nat) (bs : List Int) :
    bernEval (k + 1) (0 :: bs) n m = n * bernEval k bs n m := by
  dsimp [bernEval]; omega

private theorem bernEval_raise_aux (n m : Int) :
    ∀ (k : Nat) (bs : List Int), bs.length ≤ k + 1 →
      bernEval (k + 1) bs n m = m * bernEval k bs n m
  | _, [], _ => by dsimp [bernEval]; omega
  | 0, [b], _ => by
    dsimp [bernEval]
    rw [Int.pow_one, Int.pow_zero]; grind
  | k + 1, b :: rest, hlen => by
    dsimp [bernEval]
    have ih := bernEval_raise_aux n m k rest (by dsimp [List.length] at hlen; omega)
    rw [Int.pow_succ, ih]; grind

private theorem bernEval_bernRaise (n m : Int) (k : Nat) (bs : List Int) (hlen : bs.length ≤ k + 1) :
    bernEval (k + 1) (bernRaise bs) n m = (m + n) * bernEval k bs n m := by
  dsimp [bernRaise]
  rw [bernEval_add, bernEval_raise_aux n m k bs hlen, bernEval_shift]
  grind

private theorem bernRaiseN_len (k : Nat) : ∀ (bs : List Int), (bernRaiseN k bs).length = bs.length + k := by
  induction k with
  | zero => intro bs; rfl
  | succ k ih =>
    intro bs
    dsimp [bernRaiseN, bernRaise]
    have hadd : ∀ (a b : List Int), (pAddAux a b).length = max a.length b.length := by
      intro a
      induction a with
      | nil => intro b; dsimp [pAddAux]; omega
      | cons x xs iha =>
        intro b
        cases b with
        | nil => dsimp [pAddAux]; omega
        | cons y ys => dsimp [pAddAux, List.length]; rw [iha ys]; omega
    rw [hadd, List.length_cons, ih bs]
    omega

private theorem bernEval_bernRaiseN (n m c : Int) :
    ∀ k : Nat, bernEval k (bernRaiseN k [c]) n m = c * (m + n) ^ k
  | 0 => by dsimp [bernRaiseN, bernEval]; rw [Int.pow_zero, Int.pow_zero]; omega
  | k + 1 => by
    dsimp [bernRaiseN]
    have hlen : (bernRaiseN k [c]).length ≤ k + 1 := by rw [bernRaiseN_len]; dsimp [List.length]; omega
    rw [bernEval_bernRaise n m k (bernRaiseN k [c]) hlen, bernEval_bernRaiseN n m c k, Int.pow_succ]
    grind

private theorem bernEval_polyToBernstein (n m : Int) :
    ∀ p : List Int, bernEval (p.length - 1) (polyToBernstein p) n m = pEvalHom p n (m + n)
  | [] => rfl
  | [c] => by dsimp [polyToBernstein, bernEval, pEvalHom]; rw [Int.pow_zero]; omega
  | c :: d :: rest => by
    dsimp [polyToBernstein, List.length, pEvalHom]
    rw [bernEval_add, bernEval_bernRaiseN]
    have hsh := bernEval_shift n m rest.length (polyToBernstein (d :: rest))
    have ih := bernEval_polyToBernstein n m (d :: rest)
    dsimp [List.length] at ih
    rw [hsh, ih]

private theorem bernstein_nonneg_sound (p : List Int) (h : listAllNonneg (polyToBernstein p) = true) :
    ∀ n d : Int, 0 ≤ n → n ≤ d → 0 ≤ pEvalHom p n d := by
  intro n d hn hnd
  have hm : 0 ≤ d - n := by omega
  have h1 := bernEval_nonneg hn hm (p.length - 1) (polyToBernstein p) h
  rw [bernEval_polyToBernstein] at h1
  have hdn : (d - n) + n = d := by omega
  rw [hdn] at h1
  exact h1

/-- Packed adjacency function for the minimized width-2 (`3`-state) Rule 30 frontier automaton. -/
def b2Adj (s : Nat) : Nat :=
  match s with
  | 0 => 2 ||| (0 <<< 2) ||| (0 <<< 14) ||| (1 <<< 26)
  | 1 => 2 ||| (2 <<< 2) ||| (1 <<< 14) ||| (1 <<< 26)
  | _ => 1 ||| (0 <<< 2) ||| (1 <<< 14)

/-- Subset bitmask function for the minimized width-2 (`3`-state) Rule 30 frontier automaton. -/
private def b2Mask (s : Nat) : Nat :=
  match s with | 0 => 15 | 1 => 14 | _ => 5

/-- Packed adjacency function for the minimized width-3 (`9`-state) Rule 30 frontier automaton. -/
def b3Adj (s : Nat) : Nat :=
  match s with
  | 0 => 2 ||| (0 <<< 2) ||| (0 <<< 14) ||| (1 <<< 26)
  | 1 => 2 ||| (2 <<< 2) ||| (1 <<< 14) ||| (3 <<< 26)
  | 2 => 1 ||| (0 <<< 2) ||| (1 <<< 14)
  | 3 => 2 ||| (4 <<< 2) ||| (1 <<< 14) ||| (3 <<< 26)
  | 4 => 1 ||| (5 <<< 2) ||| (6 <<< 14)
  | 5 => 2 ||| (7 <<< 2) ||| (5 <<< 14) ||| (6 <<< 26)
  | 6 => 2 ||| (8 <<< 2) ||| (1 <<< 14) ||| (3 <<< 26)
  | 7 => 2 ||| (0 <<< 2) ||| (5 <<< 14) ||| (6 <<< 26)
  | _ => 1 ||| (1 <<< 2) ||| (3 <<< 14)

/-- Subset bitmask function for the minimized width-3 (`9`-state) Rule 30 frontier automaton. -/
private def b3Mask (s : Nat) : Nat :=
  match s with
  | 0 => 255 | 1 => 238 | 2 => 85 | 3 => 196 | 4 => 69
  | 5 => 153 | 6 => 102 | 7 => 179 | _ => 84

private abbrev allUpto (m : Nat) (f : Nat → Bool) : Bool :=
  Rule30StripCertificates.allBelow f m

private def checkSmallAutomaton (B N : Nat) (adjFn maskFn : Nat → Nat) : Bool :=
  let nW := 1 <<< B
  (0 < N) &&
  (maskFn 0 == (1 <<< nW) - 1) &&
  allUpto N (fun s =>
    let pk := adjFn s
    let kd := pkKd pk
    let t0 := pkT0 pk
    let t1 := pkT1 pk
    let t2 := pkT2 pk
    let S := maskFn s
    let constB0 := allUpto nW (fun w1 => allUpto nW (fun w2 =>
      if S.testBit w1 && S.testBit w2 then (w1 &&& 1) == (w2 &&& 1) else true))
    let constO01 := allUpto nW (fun w1 => allUpto nW (fun w2 =>
      if S.testBit w1 && S.testBit w2 then
        ((w1 &&& 1) ||| ((w1 >>> 1) &&& 1)) == ((w2 &&& 1) ||| ((w2 >>> 1) &&& 1))
      else true))
    let imgSub (mode tgt : Nat) : Bool :=
      allUpto nW (fun w => if S.testBit w then (wordSuccMask B mode w ||| maskFn tgt) == maskFn tgt else true)
    if kd == 0 then t0 < N && constB0 && constO01 && imgSub 0 t0
    else if kd == 1 then t0 < N && t1 < N && constB0 && imgSub 1 t0 && imgSub 2 t1
    else t0 < N && t1 < N && t2 < N && imgSub 2 t0 && imgSub 3 t1 && imgSub 4 t2)

private theorem b2_sound_check : checkSmallAutomaton 2 3 b2Adj b2Mask = true := by decide
private theorem b3_sound_check : checkSmallAutomaton 3 9 b3Adj b3Mask = true := by decide

private theorem testBit_of_or_eq {a b v : Nat} (h : (a ||| b) = b) (ha : a.testBit v = true) :
    b.testBit v = true := by
  have hv := congrArg (fun x => x.testBit v) h
  rw [Nat.testBit_or, ha, Bool.true_or] at hv
  exact hv.symm

private theorem smallAutomaton_sound {B N : Nat} {adjFn maskFn : Nat → Nat}
    (hmask_lt : ∀ s, s < N → maskFn s < 1 <<< (1 <<< B))
    (hchk : checkSmallAutomaton B N adjFn maskFn = true) :
    FrontierAutomatonSound B N adjFn maskFn := by
  unfold checkSmallAutomaton at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  refine ⟨hchk.1.1, hchk.1.2, ?_⟩
  intro s hs
  have hs_ok := Rule30StripCertificates.allBelow_spec hchk.2 s hs
  dsimp only at hs_ok ⊢
  have hbit_lt : ∀ w, (maskFn s).testBit w = true → w < 1 <<< B := by
    intro w hw
    match Nat.lt_or_ge w (1 <<< B) with
    | .inl hlt => exact hlt
    | .inr hge =>
      have hlt := hmask_lt s hs
      have hpow : 2 ^ (1 <<< B) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hge
      have hlt' : maskFn s < 2 ^ w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; omega
      have hfalse := Nat.testBit_lt_two_pow hlt'
      rw [hfalse] at hw; cases hw
  by_cases h0 : pkKd (adjFn s) = 0
  · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs_ok ⊢
    refine ⟨hs_ok.1.1.1, ?_, ?_, ?_⟩
    · intro w1 w2 h1 h2
      have hc := Rule30StripCertificates.allBelow_spec (Rule30StripCertificates.allBelow_spec hs_ok.1.1.2 w1 (hbit_lt w1 h1)) w2 (hbit_lt w2 h2)
      simp only [h1, h2, and_self, ↓reduceIte, beq_iff_eq] at hc; exact hc
    · intro w1 w2 h1 h2
      have hc := Rule30StripCertificates.allBelow_spec (Rule30StripCertificates.allBelow_spec hs_ok.1.2 w1 (hbit_lt w1 h1)) w2 (hbit_lt w2 h2)
      simp only [h1, h2, and_self, ↓reduceIte, beq_iff_eq] at hc; exact hc
    · intro w hw hSw v hv
      have hc := Rule30StripCertificates.allBelow_spec hs_ok.2 w hw
      simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
      exact testBit_of_or_eq hc hv
  · have h0b : (pkKd (adjFn s) == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte] at hs_ok ⊢
    by_cases h1 : pkKd (adjFn s) = 1
    · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs_ok ⊢
      refine ⟨hs_ok.1.1.1.1, hs_ok.1.1.1.2, ?_, ?_, ?_⟩
      · intro w1 w2 hw1 hw2
        have hc := Rule30StripCertificates.allBelow_spec (Rule30StripCertificates.allBelow_spec hs_ok.1.1.2 w1 (hbit_lt w1 hw1)) w2 (hbit_lt w2 hw2)
        simp only [hw1, hw2, and_self, ↓reduceIte, beq_iff_eq] at hc; exact hc
      · intro w hw hSw v hv
        have hc := Rule30StripCertificates.allBelow_spec hs_ok.1.2 w hw
        simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
        exact testBit_of_or_eq hc hv
      · intro w hw hSw v hv
        have hc := Rule30StripCertificates.allBelow_spec hs_ok.2 w hw
        simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
        exact testBit_of_or_eq hc hv
    · have h1b : (pkKd (adjFn s) == 1) = false := beq_false_of_ne h1
      simp only [h1, h1b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs_ok ⊢
      refine ⟨hs_ok.1.1.1.1.1, hs_ok.1.1.1.1.2, hs_ok.1.1.1.2, ?_, ?_, ?_⟩
      · intro w hw hSw v hv
        have hc := Rule30StripCertificates.allBelow_spec hs_ok.1.1.2 w hw
        simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
        exact testBit_of_or_eq hc hv
      · intro w hw hSw v hv
        have hc := Rule30StripCertificates.allBelow_spec hs_ok.1.2 w hw
        simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
        exact testBit_of_or_eq hc hv
      · intro w hw hSw v hv
        have hc := Rule30StripCertificates.allBelow_spec hs_ok.2 w hw
        simp only [hSw, ↓reduceIte, beq_iff_eq] at hc
        exact testBit_of_or_eq hc hv

private theorem b2_frontier_sound : FrontierAutomatonSound 2 3 b2Adj b2Mask :=
  smallAutomaton_sound (fun s hs => by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> decide) b2_sound_check

private theorem b3_frontier_sound : FrontierAutomatonSound 3 9 b3Adj b3Mask :=
  smallAutomaton_sound (fun s hs => by
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) b3_sound_check

private def potB2 (n d : Int) (s : Nat) : Int :=
  match s with
  | 0 => 0
  | 1 => -d
  | _ => -2 * d + n

private def potB3 (n d : Int) (s : Nat) : Int :=
  match s with
  | 0 => 0
  | 1 => -d ^ 3 - 2 * d ^ 2 * n - d * n ^ 2
  | 2 => -2 * d ^ 3 - 3 * d ^ 2 * n + d * n ^ 2
  | 3 => -d ^ 3 - 2 * d ^ 2 * n - 2 * d * n ^ 2
  | 4 => -2 * d ^ 3 - 4 * d ^ 2 * n + d * n ^ 2
  | 5 => -d ^ 2 * n + n ^ 3
  | 6 => -d ^ 3 - 3 * d ^ 2 * n - 2 * d * n ^ 2 + n ^ 3
  | 7 => -d ^ 2 * n + d * n ^ 2
  | _ => -3 * d ^ 3 - 4 * d ^ 2 * n + 2 * d * n ^ 2

private theorem potB3_poisson (n d : Int) :
    let Q := 2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3
    let dr := (d - n) * (2 * d ^ 2 + 4 * d * n + n ^ 2)
    (n * d * potB3 n d 0 + (d - n) * (d * Q + (d - n) * potB3 n d 0 + n * potB3 n d 1) = d * d * (dr + potB3 n d 0)) ∧
    (n * d * potB3 n d 2 + (d - n) * (d * Q + (d - n) * potB3 n d 1 + n * potB3 n d 3) = d * d * (dr + potB3 n d 1)) ∧
    ((d - n) * potB3 n d 0 + n * potB3 n d 1 = d * (dr + potB3 n d 2)) ∧
    (n * d * potB3 n d 4 + (d - n) * (d * Q + (d - n) * potB3 n d 1 + n * potB3 n d 3) = d * d * (dr + potB3 n d 3)) ∧
    ((d - n) * potB3 n d 5 + n * potB3 n d 6 = d * (dr + potB3 n d 4)) ∧
    (n * d * potB3 n d 7 + (d - n) * (d * Q + (d - n) * potB3 n d 5 + n * potB3 n d 6) = d * d * (dr + potB3 n d 5)) ∧
    (n * d * potB3 n d 8 + (d - n) * (d * Q + (d - n) * potB3 n d 1 + n * potB3 n d 3) = d * d * (dr + potB3 n d 6)) ∧
    (n * d * potB3 n d 0 + (d - n) * (d * Q + (d - n) * potB3 n d 5 + n * potB3 n d 6) = d * d * (dr + potB3 n d 7)) ∧
    ((d - n) * potB3 n d 1 + n * potB3 n d 3 = d * (dr + potB3 n d 8)) := by
  dsimp only [potB3]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

-- Bernstein positivity certificates for all width-3 adversary-monotonicity polynomials
private theorem b3_bern_certs :
    listAllNonneg (polyToBernstein [1, 2, 1]) = true ∧
    listAllNonneg (polyToBernstein [1, 3, 2, 1]) = true ∧
    listAllNonneg (polyToBernstein [0, 0, 1]) = true ∧
    listAllNonneg (polyToBernstein [3, 6, 0, 1]) = true ∧
    listAllNonneg (polyToBernstein [3, 7, 0, 1]) = true ∧
    listAllNonneg (polyToBernstein [1, 2, 2]) = true ∧
    listAllNonneg (polyToBernstein [1, 3, 0, 2]) = true ∧
    listAllNonneg (polyToBernstein [4, 7, -1, 1]) = true ∧
    listAllNonneg (polyToBernstein [1, 2, 1, 2]) = true := by
  decide

/-- End-to-end physical left-frontier healing and non-stationary all-`q` Lyapunov bounds
    for Rule 30 at widths `B = 2` (`3` states) and `B = 3` (`9` states):
    (1) universal Bernstein positivity soundness on `[0, 1]`;
    (2) physical healing soundness of both `b2Adj` and `b3Adj` on `Rule30HealingBound.IsR30Z`;
    (3) for every `0 ≤ n ≤ d`, every adaptive western law `wProb` satisfying
        `AdaptiveMarginLaw wProb n d`, every fixed eastern initial row `xR`, and every `T : Nat`,
        cleared-denominator drift bounds (corresponding for `d > 0` to slopes
        `2 * (d - n) / (2 * d + n)` for width 2 and
        `(d - n) * (2 * d ^ 2 + 4 * d * n + n ^ 2) / (2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3)`
        for width 3), plus the exact numerator gap `n ^ 3 * (d - n)`. -/
theorem left_frontier_all_q_lyapunov_B2_B3 :
    (∀ p, listAllNonneg (polyToBernstein p) = true → ∀ n d : Int, 0 ≤ n → n ≤ d → 0 ≤ pEvalHom p n d) ∧
    (∀ E G, IsR30Z E → IsR30Z G → (∀ x : Int, x ≤ -1 → G 0 x = E 0 x) →
      ∀ t x, x < frontierPos b2Adj E t → G t x = E t x) ∧
    (∀ E G, IsR30Z E → IsR30Z G → (∀ x : Int, x ≤ -1 → G 0 x = E 0 x) →
      ∀ t x, x < frontierPos b3Adj E t → G t x = E t x) ∧
    (∀ (n d : Int), 0 ≤ n → n ≤ d →
      ∀ wProb, AdaptiveMarginLaw wProb n d →
      ∀ (T : Nat) (xR : Int → Bool),
        (2 * d + n) * westWeightedSum wProb 0 (2 * T) xR (fun x => -frontierPos b2Adj (evol x) T) ≤
          (2 * (d - n) * (T : Int) + 2 * d) * d ^ (2 * T)) ∧
    (∀ (n d : Int), 0 ≤ n → n ≤ d →
      ∀ wProb, AdaptiveMarginLaw wProb n d →
      ∀ (T : Nat) (xR : Int → Bool),
        (2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3) *
            westWeightedSum wProb 0 (2 * T) xR (fun x => -frontierPos b3Adj (evol x) T) ≤
          ((d - n) * (2 * d ^ 2 + 4 * d * n + n ^ 2) * (T : Int) + 6 * d ^ 3) * d ^ (2 * T)) ∧
    (∀ n d : Int,
      2 * (d - n) * (2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3) -
      (d - n) * (2 * d ^ 2 + 4 * d * n + n ^ 2) * (2 * d + n) = n ^ 3 * (d - n)) := by
  refine ⟨bernstein_nonneg_sound,
          fun E G hE hG h0 => frontier_healing_sound (by omega) b2_frontier_sound hE hG h0,
          fun E G hE hG h0 => frontier_healing_sound (by omega) b3_frontier_sound hE hG h0,
          ?_, ?_, ?_⟩
  · intro n d hn0 hnd wProb hlaw T xR
    have h := frontier_supermartingale_drift
      (N := 3) (adjFn := b2Adj) (pot := potB2 n d)
      (Q := 2 * d + n) (drift := 2 * (d - n)) (hMin := -2 * d)
      hn0 hnd (by omega) (by omega) hlaw
      (fun s hs => by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> simp only [potB2] <;> omega)
      (fun s hs => by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl <;> decide)
      (fun s hs => by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
        · change potB2 n d 1 ≤ potB2 n d 0 ∧ potB2 n d 0 ≤ (2 * d + n) + potB2 n d 1 ∧
            n * d * potB2 n d 0 + (d - n) * (d * (2 * d + n) + (d - n) * potB2 n d 0 + n * potB2 n d 1) ≤
            d * d * (2 * (d - n) + potB2 n d 0)
          simp only [potB2]; refine ⟨by omega, by omega, by grind⟩
        · change potB2 n d 1 ≤ potB2 n d 1 ∧ potB2 n d 2 ≤ (2 * d + n) + potB2 n d 1 ∧
            n * d * potB2 n d 2 + (d - n) * (d * (2 * d + n) + (d - n) * potB2 n d 1 + n * potB2 n d 1) ≤
            d * d * (2 * (d - n) + potB2 n d 1)
          simp only [potB2]; refine ⟨by omega, by omega, by grind⟩
        · change potB2 n d 1 ≤ potB2 n d 0 ∧
            (d - n) * potB2 n d 0 + n * potB2 n d 1 ≤ d * (2 * (d - n) + potB2 n d 2)
          simp only [potB2]; refine ⟨by omega, by grind⟩)
      T xR
    have h0 : potB2 n d 0 - -2 * d = 2 * d := by simp only [potB2]; omega
    rw [h0] at h
    exact h
  · intro n d hn0 hnd wProb hlaw T xR
    have hd0 : 0 ≤ d := by omega
    have hnn_d2 : 0 ≤ d ^ 2 := Int.pow_nonneg hd0
    have hnn_d3 : 0 ≤ d ^ 3 := Int.pow_nonneg hd0
    have hnn_n2 : 0 ≤ n ^ 2 := Int.pow_nonneg hn0
    have hnn_n3 : 0 ≤ n ^ 3 := Int.pow_nonneg hn0
    have hn_le_d2 : n ^ 2 ≤ d ^ 2 := by
      have := Int.mul_le_mul hnd hnd hn0 hd0
      grind
    have hn_le_d3 : n ^ 3 ≤ d ^ 3 := by
      have := Int.mul_le_mul hn_le_d2 hnd hn0 hnn_d2
      grind
    have hdn2 : d * n ^ 2 ≤ d ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left hn_le_d2 hd0
      grind
    have hd2n : d ^ 2 * n ≤ d ^ 3 := by
      have := Int.mul_le_mul_of_nonneg_left hnd hnn_d2
      grind
    have hdn_nn : 0 ≤ d ^ 2 * n := Int.mul_nonneg hnn_d2 hn0
    have hdn2_nn : 0 ≤ d * n ^ 2 := Int.mul_nonneg hd0 hnn_n2
    have hQnn : 0 ≤ 2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3 := by grind
    -- Instantiate the Bernstein positivity certificates on (n, d)
    have hb_121 := bernstein_nonneg_sound _ b3_bern_certs.1 n d hn0 hnd
    have hb_1321 := bernstein_nonneg_sound _ b3_bern_certs.2.1 n d hn0 hnd
    have hb_001 := bernstein_nonneg_sound _ b3_bern_certs.2.2.1 n d hn0 hnd
    have hb_3601 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.1 n d hn0 hnd
    have hb_3701 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.2.1 n d hn0 hnd
    have hb_122 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.2.2.1 n d hn0 hnd
    have hb_1302 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.2.2.2.1 n d hn0 hnd
    have hb_47m11 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.2.2.2.2.1 n d hn0 hnd
    have hb_1212 := bernstein_nonneg_sound _ b3_bern_certs.2.2.2.2.2.2.2.2 n d hn0 hnd
    simp only [pEvalHom, List.length, Int.pow_succ, Int.pow_zero] at hb_121 hb_1321 hb_001 hb_3601 hb_3701 hb_122 hb_1302 hb_47m11 hb_1212
    have h := frontier_supermartingale_drift
      (N := 9) (adjFn := b3Adj) (pot := potB3 n d)
      (Q := 2 * d ^ 3 + 5 * d ^ 2 * n + 3 * d * n ^ 2 + n ^ 3)
      (drift := (d - n) * (2 * d ^ 2 + 4 * d * n + n ^ 2))
      (hMin := -6 * d ^ 3)
      hn0 hnd hQnn (by omega) hlaw
      (fun s hs => by
        have hsq : 0 ≤ d * (d - n) ^ 2 := Int.mul_nonneg hd0 (Int.pow_nonneg (by omega))
        simp only [Int.pow_succ, Int.pow_zero] at hnn_d2 hnn_d3 hnn_n2 hnn_n3 hn_le_d2 hn_le_d3 hdn2 hd2n hsq
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [potB3, Int.pow_succ, Int.pow_zero] <;> grind)
      (fun s hs => by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun s hs => by
        rcases potB3_poisson n d with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 by omega)
          with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change potB3 n d 1 ≤ potB3 n d 0 ∧ potB3 n d 0 ≤ _ + potB3 n d 1 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_121; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_1321; grind, Int.le_of_eq p0⟩
        · change potB3 n d 3 ≤ potB3 n d 1 ∧ potB3 n d 2 ≤ _ + potB3 n d 3 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_001; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_3601; grind, Int.le_of_eq p1⟩
        · change potB3 n d 1 ≤ potB3 n d 0 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_121; grind, Int.le_of_eq p2⟩
        · change potB3 n d 3 ≤ potB3 n d 1 ∧ potB3 n d 4 ≤ _ + potB3 n d 3 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_001; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_3701; grind, Int.le_of_eq p3⟩
        · change potB3 n d 6 ≤ potB3 n d 5 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_122; grind, Int.le_of_eq p4⟩
        · change potB3 n d 6 ≤ potB3 n d 5 ∧ potB3 n d 7 ≤ _ + potB3 n d 6 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_122; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_1302; grind, Int.le_of_eq p5⟩
        · change potB3 n d 3 ≤ potB3 n d 1 ∧ potB3 n d 8 ≤ _ + potB3 n d 3 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_001; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_47m11; grind, Int.le_of_eq p6⟩
        · change potB3 n d 6 ≤ potB3 n d 5 ∧ potB3 n d 0 ≤ _ + potB3 n d 6 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_122; grind,
                  by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := hb_1212; grind, Int.le_of_eq p7⟩
        · change potB3 n d 3 ≤ potB3 n d 1 ∧ _
          refine ⟨by simp only [potB3, Int.pow_succ, Int.pow_zero]; have := Int.mul_nonneg hd0 hb_001; grind, Int.le_of_eq p8⟩)
      T xR
    have h0 : potB3 n d 0 - -6 * d ^ 3 = 6 * d ^ 3 := by simp only [potB3]; omega
    rw [h0] at h
    exact h
  · intro n d; grind

/-! ### Certified Uniform-Measure Width-4 (`379 / 1000`) and Width-5 (`7 / 20`) Bounds -/

/-- Uniform fair-coin western weight family (`w = 1` for both `false` and `true`, `d = 2`). -/
def unifProb : Nat → (Int → Bool) → Bool → Int := fun _ _ _ => 1

private theorem unifProb_law : AdaptiveMarginLaw unifProb 1 2 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => by dsimp [unifProb]; omega⟩

private theorem checkNibbleWord_sound {B mode k eshift emask tbl : Nat}
    (_hemask : emask = (1 <<< (1 <<< eshift)) - 1)
    (hchk : checkNibbleWord B mode k eshift emask tbl = true)
    (n j : Nat) (hn : n < 16) (hj : j < 4) (hbit : n.testBit j = true) :
    ∀ v, (wordSuccMask B mode (4 * k + j)).testBit v = true →
      (((tbl >>> (n <<< eshift)) &&& emask)).testBit v = true := by
  have h1 := Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.allRangeAux_sound
    4 0 _ hchk n (Nat.zero_le _) hn
  simp only [Bool.and_eq_true] at h1
  intro v hv
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · have hnz : (n &&& 1 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have : (n &&& 1).testBit 0 = true := by rw [Nat.testBit_and, hbit]; rfl
      simp only [beq_iff_eq] at h; rw [h] at this; cases this
    have hc := h1.1.1.1; simp only [hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
    exact testBit_of_or_eq hc hv
  · have hnz : (n &&& 2 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have : (n &&& 2).testBit 1 = true := by rw [Nat.testBit_and, hbit]; rfl
      simp only [beq_iff_eq] at h; rw [h] at this; cases this
    have hc := h1.1.1.2; simp only [hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
    exact testBit_of_or_eq hc hv
  · have hnz : (n &&& 4 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have : (n &&& 4).testBit 2 = true := by rw [Nat.testBit_and, hbit]; rfl
      simp only [beq_iff_eq] at h; rw [h] at this; cases this
    have hc := h1.1.2; simp only [hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
    exact testBit_of_or_eq hc hv
  · have hnz : (n &&& 8 == 0) = false := Bool.eq_false_iff.mpr fun h => by
      have : (n &&& 8).testBit 3 = true := by rw [Nat.testBit_and, hbit]; rfl
      simp only [beq_iff_eq] at h; rw [h] at this; cases this
    have hc := h1.2; simp only [hnz, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
    exact testBit_of_or_eq hc hv

private theorem nibble_testBit_eq (S k j : Nat) (hj : j < 4) :
    (((S >>> (4 * k)) &&& 15)).testBit j = S.testBit (4 * k + j) := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (15 : Nat).testBit j = true by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl,
    Bool.and_true]

private theorem nibble_lt_16 (S k : Nat) : ((S >>> (4 * k)) &&& 15) < 16 := by
  have h : ((S >>> (4 * k)) &&& 15) ≤ 15 := Nat.and_le_right
  omega

private theorem b4_ap_sound_one (mode k S T : Nat) (tbl : Nat)
    (hchk : checkNibbleWord 4 mode k 4 0xFFFF tbl = true)
    (hor : (((tbl >>> (((S >>> (4 * k)) &&& 15) <<< 4)) &&& 0xFFFF) ||| T) = T)
    (w : Nat) (hk : w / 4 = k) (hSw : S.testBit w = true)
    (v : Nat) (hv : (wordSuccMask 4 mode w).testBit v = true) :
    T.testBit v = true := by
  have hj : w % 4 < 4 := by omega
  have hw_eq : 4 * k + w % 4 = w := by omega
  have hbit : (((S >>> (4 * k)) &&& 15)).testBit (w % 4) = true := by
    rw [nibble_testBit_eq S k (w % 4) hj, hw_eq]; exact hSw
  rw [← hw_eq] at hv
  exact testBit_of_or_eq hor (checkNibbleWord_sound rfl hchk _ (w % 4) (nibble_lt_16 S k) hj hbit v hv)

private theorem b5_ap_sound_one (mode k S T : Nat) (tbl : Nat)
    (hchk : checkNibbleWord 5 mode k 5 0xFFFFFFFF tbl = true)
    (hor : (((tbl >>> (((S >>> (4 * k)) &&& 15) <<< 5)) &&& 0xFFFFFFFF) ||| T) = T)
    (w : Nat) (hk : w / 4 = k) (hSw : S.testBit w = true)
    (v : Nat) (hv : (wordSuccMask 5 mode w).testBit v = true) :
    T.testBit v = true := by
  have hj : w % 4 < 4 := by omega
  have hw_eq : 4 * k + w % 4 = w := by omega
  have hbit : (((S >>> (4 * k)) &&& 15)).testBit (w % 4) = true := by
    rw [nibble_testBit_eq S k (w % 4) hj, hw_eq]; exact hSw
  rw [← hw_eq] at hv
  exact testBit_of_or_eq hor (checkNibbleWord_sound rfl hchk _ (w % 4) (nibble_lt_16 S k) hj hbit v hv)

private theorem or_sub_left {a b T : Nat} (h : ((a ||| b) ||| T) = T) : (a ||| T) = T := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_or] at hi ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hT : T.testBit i <;> simp [ha, hb, hT] at hi ⊢

private theorem or_sub_right {a b T : Nat} (h : ((a ||| b) ||| T) = T) : (b ||| T) = T := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_or] at hi ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hT : T.testBit i <;> simp [ha, hb, hT] at hi ⊢

private theorem b4_ap_sound (mode : Nat) (S T : Nat)
    (ht : ∀ k, k < 4 →
      match mode with
      | 0 => checkNibbleWord 4 0 k 4 0xFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I0_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I0_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I0_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I0_3) = true
      | 1 => checkNibbleWord 4 1 k 4 0xFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I10_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I10_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I10_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I10_3) = true
      | 2 => checkNibbleWord 4 2 k 4 0xFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I11_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I11_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I11_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I11_3) = true
      | 3 => checkNibbleWord 4 3 k 4 0xFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I20_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I20_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I20_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I20_3) = true
      | _ => checkNibbleWord 4 4 k 4 0xFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I21_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I21_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I21_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB4I21_3) = true)
    (hsub : ((match mode with | 0 => apB4I0 S | 1 => apB4I10 S | 2 => apB4I11 S | 3 => apB4I20 S | _ => apB4I21 S) ||| T) = T)
    (w : Nat) (hw : w < 1 <<< 4) (hSw : S.testBit w = true)
    (v : Nat) (hv : (wordSuccMask 4 mode w).testBit v = true) :
    T.testBit v = true := by
  have hk_lt : w / 4 < 4 := by omega
  rcases (show mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ (mode ≠ 0 ∧ mode ≠ 1 ∧ mode ≠ 2 ∧ mode ≠ 3) by omega)
    with rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
  · unfold apB4I0 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 by omega) with hk | hk | hk | hk
    · exact b4_ap_sound_one 0 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 0 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 0 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b4_ap_sound_one 0 3 S T _ (ht 3 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB4I10 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 by omega) with hk | hk | hk | hk
    · exact b4_ap_sound_one 1 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 1 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 1 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b4_ap_sound_one 1 3 S T _ (ht 3 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB4I11 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 by omega) with hk | hk | hk | hk
    · exact b4_ap_sound_one 2 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 2 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 2 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b4_ap_sound_one 2 3 S T _ (ht 3 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB4I20 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 by omega) with hk | hk | hk | hk
    · exact b4_ap_sound_one 3 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 3 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b4_ap_sound_one 3 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b4_ap_sound_one 3 3 S T _ (ht 3 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · cases mode with
    | zero => exact absurd rfl h0
    | succ m1 => cases m1 with
      | zero => exact absurd rfl h1
      | succ m2 => cases m2 with
        | zero => exact absurd rfl h2
        | succ m3 => cases m3 with
          | zero => exact absurd rfl h3
          | succ m4 =>
            have hws_eq : wordSuccMask 4 (m4 + 4) w = wordSuccMask 4 4 w := rfl
            rw [hws_eq] at hv
            unfold apB4I21 at hsub
            rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 by omega) with hk | hk | hk | hk
            · exact b4_ap_sound_one 4 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left hsub))) w hk hSw v hv
            · exact b4_ap_sound_one 4 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
            · exact b4_ap_sound_one 4 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
            · exact b4_ap_sound_one 4 3 S T _ (ht 3 (by omega)) (or_sub_right hsub) w hk hSw v hv

private theorem b5_ap_sound (mode : Nat) (S T : Nat)
    (ht : ∀ k, k < 8 →
      match mode with
      | 0 => checkNibbleWord 5 0 k 5 0xFFFFFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_2 | 3 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_3 | 4 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_4 | 5 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_5 | 6 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_6 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I0_7) = true
      | 1 => checkNibbleWord 5 1 k 5 0xFFFFFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_2 | 3 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_3 | 4 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_4 | 5 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_5 | 6 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_6 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I10_7) = true
      | 2 => checkNibbleWord 5 2 k 5 0xFFFFFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_2 | 3 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_3 | 4 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_4 | 5 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_5 | 6 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_6 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I11_7) = true
      | 3 => checkNibbleWord 5 3 k 5 0xFFFFFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_2 | 3 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_3 | 4 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_4 | 5 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_3 | 6 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I20_3) = true
      | _ => checkNibbleWord 5 4 k 5 0xFFFFFFFF (match k with | 0 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_0 | 1 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_1 | 2 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_2 | 3 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_3 | 4 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_4 | 5 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_3 | 6 => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_2 | _ => Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.nibB5I21_3) = true)
    (hsub : ((match mode with | 0 => apB5I0 S | 1 => apB5I10 S | 2 => apB5I11 S | 3 => apB5I20 S | _ => apB5I21 S) ||| T) = T)
    (w : Nat) (hw : w < 1 <<< 5) (hSw : S.testBit w = true)
    (v : Nat) (hv : (wordSuccMask 5 mode w).testBit v = true) :
    T.testBit v = true := by
  have hk_lt : w / 4 < 8 := by omega
  rcases (show mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 ∨ (mode ≠ 0 ∧ mode ≠ 1 ∧ mode ≠ 2 ∧ mode ≠ 3) by omega)
    with rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3⟩
  · unfold apB5I0 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 ∨ w / 4 = 4 ∨ w / 4 = 5 ∨ w / 4 = 6 ∨ w / 4 = 7 by omega)
      with hk | hk | hk | hk | hk | hk | hk | hk
    · exact b5_ap_sound_one 0 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 0 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 0 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub)))))) w hk hSw v hv
    · exact b5_ap_sound_one 0 3 S T _ (ht 3 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))) w hk hSw v hv
    · exact b5_ap_sound_one 0 4 S T _ (ht 4 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left hsub)))) w hk hSw v hv
    · exact b5_ap_sound_one 0 5 S T _ (ht 5 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b5_ap_sound_one 0 6 S T _ (ht 6 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b5_ap_sound_one 0 7 S T _ (ht 7 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB5I10 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 ∨ w / 4 = 4 ∨ w / 4 = 5 ∨ w / 4 = 6 ∨ w / 4 = 7 by omega)
      with hk | hk | hk | hk | hk | hk | hk | hk
    · exact b5_ap_sound_one 1 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 1 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 1 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub)))))) w hk hSw v hv
    · exact b5_ap_sound_one 1 3 S T _ (ht 3 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))) w hk hSw v hv
    · exact b5_ap_sound_one 1 4 S T _ (ht 4 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left hsub)))) w hk hSw v hv
    · exact b5_ap_sound_one 1 5 S T _ (ht 5 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b5_ap_sound_one 1 6 S T _ (ht 6 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b5_ap_sound_one 1 7 S T _ (ht 7 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB5I11 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 ∨ w / 4 = 4 ∨ w / 4 = 5 ∨ w / 4 = 6 ∨ w / 4 = 7 by omega)
      with hk | hk | hk | hk | hk | hk | hk | hk
    · exact b5_ap_sound_one 2 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 2 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 2 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub)))))) w hk hSw v hv
    · exact b5_ap_sound_one 2 3 S T _ (ht 3 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))) w hk hSw v hv
    · exact b5_ap_sound_one 2 4 S T _ (ht 4 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left hsub)))) w hk hSw v hv
    · exact b5_ap_sound_one 2 5 S T _ (ht 5 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b5_ap_sound_one 2 6 S T _ (ht 6 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b5_ap_sound_one 2 7 S T _ (ht 7 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · unfold apB5I20 at hsub
    rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 ∨ w / 4 = 4 ∨ w / 4 = 5 ∨ w / 4 = 6 ∨ w / 4 = 7 by omega)
      with hk | hk | hk | hk | hk | hk | hk | hk
    · exact b5_ap_sound_one 3 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 3 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
    · exact b5_ap_sound_one 3 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub)))))) w hk hSw v hv
    · exact b5_ap_sound_one 3 3 S T _ (ht 3 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))) w hk hSw v hv
    · exact b5_ap_sound_one 3 4 S T _ (ht 4 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left hsub)))) w hk hSw v hv
    · exact b5_ap_sound_one 3 5 S T _ (ht 5 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
    · exact b5_ap_sound_one 3 6 S T _ (ht 6 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
    · exact b5_ap_sound_one 3 7 S T _ (ht 7 (by omega)) (or_sub_right hsub) w hk hSw v hv
  · cases mode with
    | zero => exact absurd rfl h0
    | succ m1 => cases m1 with
      | zero => exact absurd rfl h1
      | succ m2 => cases m2 with
        | zero => exact absurd rfl h2
        | succ m3 => cases m3 with
          | zero => exact absurd rfl h3
          | succ m4 =>
            have hws_eq : wordSuccMask 5 (m4 + 4) w = wordSuccMask 5 4 w := rfl
            rw [hws_eq] at hv
            unfold apB5I21 at hsub
            rcases (show w / 4 = 0 ∨ w / 4 = 1 ∨ w / 4 = 2 ∨ w / 4 = 3 ∨ w / 4 = 4 ∨ w / 4 = 5 ∨ w / 4 = 6 ∨ w / 4 = 7 by omega)
              with hk | hk | hk | hk | hk | hk | hk | hk
            · exact b5_ap_sound_one 4 0 S T _ (ht 0 (by omega)) (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
            · exact b5_ap_sound_one 4 1 S T _ (ht 1 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))))) w hk hSw v hv
            · exact b5_ap_sound_one 4 2 S T _ (ht 2 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub)))))) w hk hSw v hv
            · exact b5_ap_sound_one 4 3 S T _ (ht 3 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left (or_sub_left hsub))))) w hk hSw v hv
            · exact b5_ap_sound_one 4 4 S T _ (ht 4 (by omega)) (or_sub_right (or_sub_left (or_sub_left (or_sub_left hsub)))) w hk hSw v hv
            · exact b5_ap_sound_one 4 5 S T _ (ht 5 (by omega)) (or_sub_right (or_sub_left (or_sub_left hsub))) w hk hSw v hv
            · exact b5_ap_sound_one 4 6 S T _ (ht 6 (by omega)) (or_sub_right (or_sub_left hsub)) w hk hSw v hv
            · exact b5_ap_sound_one 4 7 S T _ (ht 7 (by omega)) (or_sub_right hsub) w hk hSw v hv

private theorem b4_mb_bit (w : Nat) (hw : w < 16) :
    B4_MB0.testBit w = decide ((w &&& 1) == 0) ∧
    B4_MB1.testBit w = decide ((w &&& 1) == 1) ∧
    B4_MO0.testBit w = decide (((w &&& 1) ||| ((w >>> 1) &&& 1)) == 0) ∧
    B4_MO1.testBit w = decide (((w &&& 1) ||| ((w >>> 1) &&& 1)) == 1) := by
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨
               w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem b5_mb_bit (w : Nat) (hw : w < 32) :
    B5_MB0.testBit w = decide ((w &&& 1) == 0) ∧
    B5_MB1.testBit w = decide ((w &&& 1) == 1) ∧
    B5_MO0.testBit w = decide (((w &&& 1) ||| ((w >>> 1) &&& 1)) == 0) ∧
    B5_MO1.testBit w = decide (((w &&& 1) ||| ((w >>> 1) &&& 1)) == 1) := by
  have hall : Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.allRangeAux 5 0 (fun u =>
      (B5_MB0.testBit u == decide ((u &&& 1) == 0)) &&
      (B5_MB1.testBit u == decide ((u &&& 1) == 1)) &&
      (B5_MO0.testBit u == decide (((u &&& 1) ||| ((u >>> 1) &&& 1)) == 0)) &&
      (B5_MO1.testBit u == decide (((u &&& 1) ||| ((u >>> 1) &&& 1)) == 1))) = true := by decide
  have h1 := Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.allRangeAux_sound
    5 0 _ hall w (Nat.zero_le _) hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

private theorem mask_zero_bit_false {S M w : Nat} (h : (S &&& M) = 0) (hS : S.testBit w = true) :
    M.testBit w = false := by
  have hv := congrArg (fun x => x.testBit w) h
  rw [Nat.testBit_and, hS, Bool.true_and, Nat.zero_testBit] at hv
  exact hv

private theorem b4_mask_lt (s : Nat) (hs : s < B4_N) : ptGet32 b4MaskTree s < 1 <<< 16 := by
  have hall : Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.allRangeAux 7 0
      (fun i => decide (i ≥ B4_N ∨ ptGet32 b4MaskTree i < 1 <<< 16)) = true := by decide +kernel
  have h1 := Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.allRangeAux_sound
    7 0 _ hall s (Nat.zero_le _) (by unfold B4_N at hs; omega)
  simp only [decide_eq_true_eq] at h1
  omega

private theorem b5_mask_lt (s : Nat) : ptGet32 b5MaskTree s < 1 <<< 32 := by
  unfold ptGet32
  have h : ((Ruliology.CellularAutomata.Rule30Certificates.BiasLyapunovCerts.ptLeaf b5MaskTree (s >>> 6) >>>
      ((s &&& 63) <<< 5)) &&& 0xFFFFFFFF) ≤ 0xFFFFFFFF := Nat.and_le_right
  omega

private theorem b4_frontier_sound : FrontierAutomatonSound 4 B4_N (ptGet64 b4Tree) (ptGet32 b4MaskTree) := by
  refine ⟨by decide, b4_start_mask, ?_⟩
  intro s hs
  have hst := b4_all_states_ok s hs
  unfold checkState4 at hst
  have hnot : ¬ (s ≥ B4_N) := by omega
  simp only [hnot, ↓reduceIte] at hst
  dsimp only at hst ⊢
  have hbit_lt : ∀ w, (ptGet32 b4MaskTree s).testBit w = true → w < 16 := by
    intro w hw
    match Nat.lt_or_ge w 16 with
    | .inl hlt => exact hlt
    | .inr hge =>
      have hlt := b4_mask_lt s hs
      have hpow : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hge
      have hlt' : ptGet32 b4MaskTree s < 2 ^ w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; omega
      have hf := Nat.testBit_lt_two_pow hlt'
      rw [hf] at hw; cases hw
  have hconstB0 : ((ptGet32 b4MaskTree s &&& B4_MB0) == 0 || (ptGet32 b4MaskTree s &&& B4_MB1) == 0) = true →
      ∀ w1 w2, (ptGet32 b4MaskTree s).testBit w1 = true → (ptGet32 b4MaskTree s).testBit w2 = true →
      (w1 &&& 1) = (w2 &&& 1) := by
    intro hor w1 w2 hw1 hw2
    have hb1 := b4_mb_bit w1 (hbit_lt w1 hw1)
    have hb2 := b4_mb_bit w2 (hbit_lt w2 hw2)
    simp only [Bool.or_eq_true, beq_iff_eq] at hor
    rcases hor with hz | hz
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.1] at f2
      have l1 : (w1 &&& 1) ≤ 1 := Nat.and_le_right
      have l2 : (w2 &&& 1) ≤ 1 := Nat.and_le_right
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.1] at f2
      have l1 : (w1 &&& 1) ≤ 1 := Nat.and_le_right
      have l2 : (w2 &&& 1) ≤ 1 := Nat.and_le_right
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
  have hconstO01 : ((ptGet32 b4MaskTree s &&& B4_MO0) == 0 || (ptGet32 b4MaskTree s &&& B4_MO1) == 0) = true →
      ∀ w1 w2, (ptGet32 b4MaskTree s).testBit w1 = true → (ptGet32 b4MaskTree s).testBit w2 = true →
      ((w1 &&& 1) ||| ((w1 >>> 1) &&& 1)) = ((w2 &&& 1) ||| ((w2 >>> 1) &&& 1)) := by
    intro hor w1 w2 hw1 hw2
    have hb1 := b4_mb_bit w1 (hbit_lt w1 hw1)
    have hb2 := b4_mb_bit w2 (hbit_lt w2 hw2)
    have or_le1 : ∀ u, ((u &&& 1) ||| ((u >>> 1) &&& 1)) ≤ 1 := fun u => by
      have a : (u &&& 1) ≤ 1 := Nat.and_le_right
      have b : ((u >>> 1) &&& 1) ≤ 1 := Nat.and_le_right
      rcases (show (u &&& 1) = 0 ∨ (u &&& 1) = 1 by omega) with h | h <;>
      rcases (show ((u >>> 1) &&& 1) = 0 ∨ ((u >>> 1) &&& 1) = 1 by omega) with h' | h' <;>
      simp [h, h']
    have l1 := or_le1 w1; have l2 := or_le1 w2
    simp only [Bool.or_eq_true, beq_iff_eq] at hor
    rcases hor with hz | hz
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.2.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.2.1] at f2
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.2.2] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.2.2] at f2
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
  have ht := b4_nibble_tables_ok
  by_cases h0 : pkKd (ptGet64 b4Tree s) == 0
  · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
    refine ⟨hst.1.1.1.1, hconstB0 (by simpa using hst.1.1.1.2), hconstO01 (by simpa using hst.1.1.2), ?_⟩
    exact b4_ap_sound 0 _ _ (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      · exact ht.2.2.2.1) hst.1.2
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    by_cases h1 : pkKd (ptGet64 b4Tree s) == 1
    · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
      refine ⟨hst.1.1.1.1.1, hst.1.1.1.1.2, hconstB0 (by simpa using hst.1.1.1.2), ?_, ?_⟩
      · exact b4_ap_sound 1 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ht.2.2.2.2.1
          · exact ht.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.1) hst.1.1.2
      · exact b4_ap_sound 2 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ht.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.1) hst.1.2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
      refine ⟨hst.1.1.1.1.1.1, hst.1.1.1.1.1.2, hst.1.1.1.1.2, ?_, ?_, ?_⟩
      · exact b4_ap_sound 2 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ht.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.1) hst.1.1.1.2
      · exact b4_ap_sound 3 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hst.1.1.2
      · exact b4_ap_sound 4 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hst.1.2

private theorem b5_frontier_sound : FrontierAutomatonSound 5 B5_N (ptGet64 b5Tree) (ptGet32 b5MaskTree) := by
  refine ⟨by decide, b5_start_mask, ?_⟩
  intro s hs
  have hst := b5_all_states_ok s hs
  unfold checkState5 at hst
  have hnot : ¬ (s ≥ B5_N) := by omega
  simp only [hnot, ↓reduceIte] at hst
  dsimp only at hst ⊢
  have hbit_lt : ∀ w, (ptGet32 b5MaskTree s).testBit w = true → w < 32 := by
    intro w hw
    match Nat.lt_or_ge w 32 with
    | .inl hlt => exact hlt
    | .inr hge =>
      have hlt := b5_mask_lt s
      have hpow : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hge
      have hlt' : ptGet32 b5MaskTree s < 2 ^ w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt; omega
      have hf := Nat.testBit_lt_two_pow hlt'
      rw [hf] at hw; cases hw
  have hconstB0 : ((ptGet32 b5MaskTree s &&& B5_MB0) == 0 || (ptGet32 b5MaskTree s &&& B5_MB1) == 0) = true →
      ∀ w1 w2, (ptGet32 b5MaskTree s).testBit w1 = true → (ptGet32 b5MaskTree s).testBit w2 = true →
      (w1 &&& 1) = (w2 &&& 1) := by
    intro hor w1 w2 hw1 hw2
    have hb1 := b5_mb_bit w1 (hbit_lt w1 hw1)
    have hb2 := b5_mb_bit w2 (hbit_lt w2 hw2)
    simp only [Bool.or_eq_true, beq_iff_eq] at hor
    rcases hor with hz | hz
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.1] at f2
      have l1 : (w1 &&& 1) ≤ 1 := Nat.and_le_right
      have l2 : (w2 &&& 1) ≤ 1 := Nat.and_le_right
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.1] at f2
      have l1 : (w1 &&& 1) ≤ 1 := Nat.and_le_right
      have l2 : (w2 &&& 1) ≤ 1 := Nat.and_le_right
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
  have hconstO01 : ((ptGet32 b5MaskTree s &&& B5_MO0) == 0 || (ptGet32 b5MaskTree s &&& B5_MO1) == 0) = true →
      ∀ w1 w2, (ptGet32 b5MaskTree s).testBit w1 = true → (ptGet32 b5MaskTree s).testBit w2 = true →
      ((w1 &&& 1) ||| ((w1 >>> 1) &&& 1)) = ((w2 &&& 1) ||| ((w2 >>> 1) &&& 1)) := by
    intro hor w1 w2 hw1 hw2
    have hb1 := b5_mb_bit w1 (hbit_lt w1 hw1)
    have hb2 := b5_mb_bit w2 (hbit_lt w2 hw2)
    have or_le1 : ∀ u, ((u &&& 1) ||| ((u >>> 1) &&& 1)) ≤ 1 := fun u => by
      have a : (u &&& 1) ≤ 1 := Nat.and_le_right
      have b : ((u >>> 1) &&& 1) ≤ 1 := Nat.and_le_right
      rcases (show (u &&& 1) = 0 ∨ (u &&& 1) = 1 by omega) with h | h <;>
      rcases (show ((u >>> 1) &&& 1) = 0 ∨ ((u >>> 1) &&& 1) = 1 by omega) with h' | h' <;>
      simp [h, h']
    have l1 := or_le1 w1; have l2 := or_le1 w2
    simp only [Bool.or_eq_true, beq_iff_eq] at hor
    rcases hor with hz | hz
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.2.1] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.2.1] at f2
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
    · have f1 := mask_zero_bit_false hz hw1; rw [hb1.2.2.2] at f1
      have f2 := mask_zero_bit_false hz hw2; rw [hb2.2.2.2] at f2
      simp only [decide_eq_false_iff_not, beq_iff_eq] at f1 f2; omega
  rcases b5_nibble_tables_ok with
    ⟨t00, t01, t02, t03, t04, t05, t06, t07,
     t10, t11, t12, t13, t14, t15, t16, t17,
     t20, t21, t22, t23, t24, t25, t26, t27,
     t30, t31, t32, t33, t34, t35, t36, t37,
     t40, t41, t42, t43, t44, t45, t46, t47⟩
  by_cases h0 : pkKd (ptGet64 b5Tree s) == 0
  · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
    refine ⟨hst.1.1.1.1, hconstB0 (by simpa using hst.1.1.1.2), hconstO01 (by simpa using hst.1.1.2), ?_⟩
    exact b5_ap_sound 0 _ _ (fun k hk => by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact t00
      · exact t01
      · exact t02
      · exact t03
      · exact t04
      · exact t05
      · exact t06
      · exact t07) hst.1.2
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    by_cases h1 : pkKd (ptGet64 b5Tree s) == 1
    · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
      refine ⟨hst.1.1.1.1.1, hst.1.1.1.1.2, hconstB0 (by simpa using hst.1.1.1.2), ?_, ?_⟩
      · exact b5_ap_sound 1 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact t10
          · exact t11
          · exact t12
          · exact t13
          · exact t14
          · exact t15
          · exact t16
          · exact t17) hst.1.1.2
      · exact b5_ap_sound 2 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact t20
          · exact t21
          · exact t22
          · exact t23
          · exact t24
          · exact t25
          · exact t26
          · exact t27) hst.1.2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst ⊢
      refine ⟨hst.1.1.1.1.1.1, hst.1.1.1.1.1.2, hst.1.1.1.1.2, ?_, ?_, ?_⟩
      · exact b5_ap_sound 2 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact t20
          · exact t21
          · exact t22
          · exact t23
          · exact t24
          · exact t25
          · exact t26
          · exact t27) hst.1.1.1.2
      · exact b5_ap_sound 3 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact t30
          · exact t31
          · exact t32
          · exact t33
          · exact t34
          · exact t35
          · exact t36
          · exact t37) hst.1.1.2
      · exact b5_ap_sound 4 _ _ (fun k hk => by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact t40
          · exact t41
          · exact t42
          · exact t43
          · exact t44
          · exact t45
          · exact t46
          · exact t47) hst.1.2

private theorem uniform_supermartingale_drift
    {N num den : Nat} {adjFn hFn : Nat → Nat}
    (hN0 : 0 < N)
    (hclosed : ∀ s, s < N →
      let pk := adjFn s
      let kd := pkKd pk
      if kd == 0 then pkT0 pk < N
      else if kd == 1 then pkT0 pk < N ∧ pkT1 pk < N
      else pkT0 pk < N ∧ pkT1 pk < N ∧ pkT2 pk < N)
    (hlyap : ∀ s, s < N →
      let pk := adjFn s
      let kd := pkKd pk
      let t0 := pkT0 pk
      let t1 := pkT1 pk
      let t2 := pkT2 pk
      let hs := hFn s
      let rhs := 4 * (den + num) * LYAP_SCALE + 4 * den * hs
      if kd == 0 then
        den * (4 * hFn t0) ≤ rhs
      else if kd == 1 then
        den * (2 * (LYAP_SCALE + hFn t0) + 2 * (LYAP_SCALE + hFn t1)) ≤ rhs
      else
        den * (2 * (LYAP_SCALE + hFn t0) + (2 * LYAP_SCALE + hFn t1) + (2 * LYAP_SCALE + hFn t2)) ≤ rhs) :
    ∀ T : Nat, ∀ xR : Int → Bool,
      ((den : Int) * (LYAP_SCALE : Int)) *
          westWeightedSum unifProb 0 (2 * T) xR (fun x => -frontierPos adjFn (evol x) T) ≤
        ((num : Int) * (LYAP_SCALE : Int) * (T : Int) + (den : Int) * (hFn 0 : Int)) * 2 ^ (2 * T) := by
  let Q : Int := (den : Int) * (LYAP_SCALE : Int)
  let drift : Int := (num : Int) * (LYAP_SCALE : Int)
  let pot (s : Nat) : Int := (den : Int) * (hFn s : Int)
  -- Uniform fair coins need no adversary monotonicity since wProb false = wProb true = 1
  have hmain : ∀ (m t : Nat) (p : Int) (s c : Nat) (x : Int → Bool),
      s < N → p - (t : Int) = -(c : Int) →
      westWeightedSum unifProb c (2 * m) x
        (fun y =>
          let r := frontierRunFrom adjFn (evol y) t p s m
          Q * (p - r.1) + pot r.2) ≤
      (drift * (m : Int) + pot s) * 2 ^ (2 * m) := by
    intro m
    induction m with
    | zero =>
      intro t p s c x _ _; simp [westWeightedSum, frontierRunFrom]
    | succ m ih =>
      intro t p s c x hs hpc
      have hcl := hclosed s hs
      have hly := hlyap s hs
      dsimp only at hcl hly
      let t0 := pkT0 (adjFn s)
      let t1 := pkT1 (adjFn s)
      let t2 := pkT2 (adjFn s)
      have hdp : (0 : Int) ≤ 2 ^ (2 * m) := Int.pow_nonneg (by omega)
      by_cases h0 : pkKd (adjFn s) == 0
      · simp only [h0, ↓reduceIte] at hcl hly
        have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2m, westWeightedSum_split (2 * m) 2]
        have hinner : ∀ y, (∀ q : Int, -((c + 2 * m : Nat) : Int) ≤ q → y q = y q) →
            westWeightedSum unifProb (c + 2 * m) 2 y
              (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
            ((let r := frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m; Q * ((p + 1) - r.1) + pot r.2) - Q) * (2 : Int) ^ 2 := by
          intro y _
          have heq : westWeightedSum unifProb (c + 2 * m) 2 y
              (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
              westWeightedSum unifProb (c + 2 * m) 2 y
                (fun _ => (let r := frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m;
                           Q * ((p + 1) - r.1) + pot r.2) - Q) := by
            apply westWeightedSum_congr
            intro z hz
            have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                frontierRunFrom adjFn (evol y) (t + 1) (p + 1) t0 m := by
              simp only [frontierRunFrom, frontierStep, h0, ↓reduceIte]
              exact frontierRunFrom_congr adjFn m (t + 1) (p + 1) t0 c z y (by omega)
                (fun q hq => hz q (by omega))
            rw [hfr]; dsimp only; rw [int_mul_sub_add_cancel Q p]; omega
          rw [heq, westWeightedSum_const unifProb_law.2.1]
        rw [westWeightedSum_congr c (2 * m) x _ _ (fun y _ => hinner y (fun _ _ => rfl)),
            westWeightedSum_mul_right, westWeightedSum_sub_const unifProb_law.2.1,
            int_pow_split_2m_2, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
        have hcast : pot t0 - Q ≤ drift + pot s := by
          have : (den : Int) * (4 * (hFn t0 : Int)) ≤
              4 * ((den : Int) + (num : Int)) * (LYAP_SCALE : Int) + 4 * (den : Int) * (hFn s : Int) := by
            exact_mod_cast hly
          dsimp only [pot, Q, drift]
          have haux : ∀ (a b d0 s0 hs0 : Int),
              a * (4 * b) ≤ 4 * (a + d0) * s0 + 4 * a * hs0 → a * b - a * s0 ≤ d0 * s0 + a * hs0 := by
            intro _ _ _ _ _ h; grind
          exact haux _ _ _ _ _ this
        exact int_kd0_step_left (by omega) hdp (ih (t + 1) (p + 1) t0 c x hcl (by omega)) hcast
      · have h0f : (pkKd (adjFn s) == 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcl hly
        by_cases h1 : pkKd (adjFn s) == 1
        · simp only [h1, ↓reduceIte] at hcl hly
          obtain ⟨ht0, ht1⟩ := hcl
          have h2m : 2 * (m + 1) = 1 + (2 * m + 1) := by omega
          rw [h2m, westWeightedSum_split 1 (2 * m + 1)]
          simp only [westWeightedSum]
          let det := evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)
          have hbranch : ∀ b : Bool,
              westWeightedSum unifProb (c + 1) (2 * m + 1) (setCell x (-((c + 1 : Nat) : Int)) b)
                (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
              2 * ((drift * (m : Int) + pot (if (b ^^ det) then t1 else t0)) * 2 ^ (2 * m)) := by
            intro b
            let xb := setCell x (-((c + 1 : Nat) : Int)) b
            let b1 := b ^^ det
            let snxt := if b1 then t1 else t0
            have hsnxt_lt : snxt < N := by dsimp only [snxt]; split; exact ht1; exact ht0
            rw [westWeightedSum_split (2 * m) 1]
            have hcongr_in : ∀ y, (∀ q : Int, -((c + 1 : Nat) : Int) ≤ q → y q = xb q) →
                westWeightedSum unifProb (c + 1 + 2 * m) 1 y
                  (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                (let r := frontierRunFrom adjFn (evol y) (t + 1) p snxt m; Q * (p - r.1) + pot r.2) * 2 := by
              intro y hy
              have hval_z : ∀ z, (∀ q : Int, -((c + 1 + 2 * m : Nat) : Int) ≤ q → z q = y q) →
                  (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                  (let r := frontierRunFrom adjFn (evol y) (t + 1) p snxt m; Q * (p - r.1) + pot r.2) := by
                intro z hz
                have hev : evol z t (p - 1) = b1 := by
                  have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                    evol_left_congr z xb t (p - 1) (fun r hr => (hz r (by omega)).trans (hy r (by omega)))
                  rw [h1']
                  have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                  have hpeel := evol_left_peel x t (p - 1) b
                  rw [hp1] at hpeel; exact hpeel
                have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                    frontierRunFrom adjFn (evol y) (t + 1) p snxt m := by
                  simp only [frontierRunFrom, frontierStep, h0f, h1, Bool.false_eq_true, ↓reduceIte, hev]
                  cases hb1' : b1 <;>
                    simp only [snxt, hb1', Bool.false_eq_true, ↓reduceIte] <;>
                    exact frontierRunFrom_congr adjFn m (t + 1) p _ (c + 1) z y (by omega)
                      (fun q hq => hz q (by omega))
                rw [hfr]
              rw [westWeightedSum_congr (c + 1 + 2 * m) 1 y _ _ hval_z, westWeightedSum_const unifProb_law.2.1]; simp [Int.pow_one]
            rw [westWeightedSum_congr (c + 1) (2 * m) xb _ _ hcongr_in, westWeightedSum_mul_right]
            exact Int.mul_le_mul_of_nonneg_left (ih (t + 1) p snxt (c + 1) xb hsnxt_lt (by omega)) (by omega)
          have hbF := hbranch false
          have hbT := hbranch true
          have hcast : pot t0 + pot t1 ≤ 2 * (drift + pot s) := by
            have : (den : Int) * (2 * ((LYAP_SCALE : Int) + (hFn t0 : Int)) + 2 * ((LYAP_SCALE : Int) + (hFn t1 : Int))) ≤
                4 * ((den : Int) + (num : Int)) * (LYAP_SCALE : Int) + 4 * (den : Int) * (hFn s : Int) := by
              exact_mod_cast hly
            dsimp only [pot, drift]
            have haux : ∀ (a b c d0 s0 hs0 : Int),
                a * (2 * (s0 + b) + 2 * (s0 + c)) ≤ 4 * (a + d0) * s0 + 4 * a * hs0 →
                a * b + a * c ≤ 2 * (d0 * s0 + a * hs0) := by intro _ _ _ _ _ _ h; grind
            exact haux _ _ _ _ _ _ this
          rw [int_pow_split_1_2m1, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
          cases hdet : det
          · simp only [hdet, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at hbF hbT
            exact int_kd1_comb (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 c x)
              (by omega) hdp hbF hbT (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul]; exact hcast)
          · simp only [hdet, Bool.false_xor, Bool.true_xor, ↓reduceIte] at hbF hbT
            exact int_kd1_comb (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 c x)
              (by omega) hdp hbF hbT (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul, Int.add_comm]; exact hcast)
        · have h1f : (pkKd (adjFn s) == 1) = false := Bool.eq_false_iff.mpr h1
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcl hly
          obtain ⟨ht0, ht1, ht2⟩ := hcl
          have h2m : 2 * (m + 1) = 1 + (1 + 2 * m) := by omega
          rw [h2m, westWeightedSum_split 1 (1 + 2 * m)]
          simp only [westWeightedSum]
          let det1 := evol (setCell x (-((c + 1 : Nat) : Int)) false) t (p - 1)
          have hbranch : ∀ b : Bool,
              westWeightedSum unifProb (c + 1) (1 + 2 * m) (setCell x (-((c + 1 : Nat) : Int)) b)
                (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
              (if (b ^^ det1) then
                2 * (drift * (m : Int) + pot t0)
               else
                2 * (drift * (m : Int) + Q) + pot t1 + pot t2) * 2 ^ (2 * m) := by
            intro b
            let xb := setCell x (-((c + 1 : Nat) : Int)) b
            cases hb1 : (b ^^ det1)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [westWeightedSum_split 1 (2 * m)]
              simp only [westWeightedSum]
              let det2 := evol (setCell xb (-((c + 2 : Nat) : Int)) false) t (p - 2)
              have hsub2 : ∀ b2raw : Bool,
                  westWeightedSum unifProb (c + 2) (2 * m) (setCell xb (-((c + 2 : Nat) : Int)) b2raw)
                    (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) ≤
                  (drift * (m : Int) + Q + pot (if (b2raw ^^ det2) then t2 else t1)) * 2 ^ (2 * m) := by
                intro b2raw
                let xbb := setCell xb (-((c + 2 : Nat) : Int)) b2raw
                let b2 := b2raw ^^ det2
                let snxt := if b2 then t2 else t1
                have hsnxt_lt : snxt < N := by dsimp only [snxt]; split; exact ht2; exact ht1
                have hrew_z : ∀ z, (∀ q : Int, -((c + 2 : Nat) : Int) ≤ q → z q = xbb q) →
                    (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                    (let r := frontierRunFrom adjFn (evol z) (t + 1) (p - 1) snxt m;
                     Q * ((p - 1) - r.1) + pot r.2) + Q := by
                  intro z hz
                  have hev1 : evol z t (p - 1) = false := by
                    have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                      evol_left_congr z xb t (p - 1) (fun r hr => by
                        have hz' := hz r (by omega)
                        dsimp only [xbb] at hz'
                        rw [setCell, ite_eq_right (by omega)] at hz'; exact hz')
                    rw [h1']
                    have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel x t (p - 1) b
                    rw [hp1] at hpeel; exact hpeel.trans hb1
                  have hev2 : evol z t (p - 2) = b2 := by
                    have h2' : evol z t (p - 2) = evol xbb t (p - 2) :=
                      evol_left_congr z xbb t (p - 2) (fun r hr => hz r (by omega))
                    rw [h2']
                    have hp2 : p - 2 - (t : Int) = -((c + 2 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel xb t (p - 2) b2raw
                    rw [hp2] at hpeel; exact hpeel
                  have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                      frontierRunFrom adjFn (evol z) (t + 1) (p - 1) snxt m := by
                    simp only [frontierRunFrom, frontierStep, h0f, h1f, Bool.false_eq_true, ↓reduceIte, hev1, hev2]
                    cases hb2' : b2 <;> simp only [snxt, hb2', Bool.false_eq_true, ↓reduceIte] <;> rfl
                  rw [hfr]; dsimp only; rw [int_mul_sub_add_cancel_neg Q p]; omega
                rw [westWeightedSum_congr (c + 2) (2 * m) xbb _ _ hrew_z,
                    westWeightedSum_add_const unifProb_law.2.1]
                have hih := ih (t + 1) (p - 1) snxt (c + 2) xbb hsnxt_lt (by omega)
                exact Int.le_trans (Int.add_le_add_right hih (Q * 2 ^ (2 * m)))
                  (Int.le_of_eq (int_add_mul_swap _ _ _ _))
              have h2F := hsub2 false
              have h2T := hsub2 true
              cases hdet2 : det2
              · simp only [hdet2, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at h2F h2T
                rw [Int.add_assoc (2 * (drift * (m : Int) + Q))]
                exact int_kd2_inner (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 (c + 1) xb) hdp h2F h2T
                  (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul]; exact Int.le_refl _)
              · simp only [hdet2, Bool.false_xor, Bool.true_xor, ↓reduceIte] at h2F h2T
                rw [Int.add_assoc (2 * (drift * (m : Int) + Q))]
                exact int_kd2_inner (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 (c + 1) xb) hdp h2F h2T
                  (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul, Int.add_comm]; exact Int.le_refl _)
            · simp only [↓reduceIte]
              have hcomm : 1 + 2 * m = 2 * m + 1 := by omega
              rw [hcomm, westWeightedSum_split (2 * m) 1]
              have hcongr_in : ∀ y, (∀ q : Int, -((c + 1 : Nat) : Int) ≤ q → y q = xb q) →
                  westWeightedSum unifProb (c + 1 + 2 * m) 1 y
                    (fun z => let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                  (let r := frontierRunFrom adjFn (evol y) (t + 1) p t0 m; Q * (p - r.1) + pot r.2) * 2 := by
                intro y hy
                have hval_z : ∀ z, (∀ q : Int, -((c + 1 + 2 * m : Nat) : Int) ≤ q → z q = y q) →
                    (let r := frontierRunFrom adjFn (evol z) t p s (m + 1); Q * (p - r.1) + pot r.2) =
                    (let r := frontierRunFrom adjFn (evol y) (t + 1) p t0 m; Q * (p - r.1) + pot r.2) := by
                  intro z hz
                  have hev1 : evol z t (p - 1) = true := by
                    have h1' : evol z t (p - 1) = evol xb t (p - 1) :=
                      evol_left_congr z xb t (p - 1) (fun r hr => (hz r (by omega)).trans (hy r (by omega)))
                    rw [h1']
                    have hp1 : p - 1 - (t : Int) = -((c + 1 : Nat) : Int) := by omega
                    have hpeel := evol_left_peel x t (p - 1) b
                    rw [hp1] at hpeel; exact hpeel.trans hb1
                  have hfr : frontierRunFrom adjFn (evol z) t p s (m + 1) =
                      frontierRunFrom adjFn (evol y) (t + 1) p t0 m := by
                    simp only [frontierRunFrom, frontierStep, h0f, h1f, Bool.false_eq_true, ↓reduceIte, hev1]
                    exact frontierRunFrom_congr adjFn m (t + 1) p t0 (c + 1) z y (by omega)
                      (fun q hq => hz q (by omega))
                  rw [hfr]
                rw [westWeightedSum_congr (c + 1 + 2 * m) 1 y _ _ hval_z, westWeightedSum_const unifProb_law.2.1]; simp [Int.pow_one]
              rw [westWeightedSum_congr (c + 1) (2 * m) xb _ _ hcongr_in, westWeightedSum_mul_right,
                  Int.mul_assoc]
              exact Int.mul_le_mul_of_nonneg_left (ih (t + 1) p t0 (c + 1) xb ht0 (by omega)) (by omega)
          have hbF := hbranch false
          have hbT := hbranch true
          have hcast : 2 * Q + (pot t1 + pot t2) + 2 * pot t0 ≤ 2 * 2 * (drift + pot s) := by
            have : (den : Int) * (2 * ((LYAP_SCALE : Int) + (hFn t0 : Int)) +
                (2 * (LYAP_SCALE : Int) + (hFn t1 : Int)) + (2 * (LYAP_SCALE : Int) + (hFn t2 : Int))) ≤
                4 * ((den : Int) + (num : Int)) * (LYAP_SCALE : Int) + 4 * (den : Int) * (hFn s : Int) := by
              exact_mod_cast hly
            dsimp only [pot, Q, drift]
            have haux : ∀ (a b c e d0 s0 hs0 : Int),
                a * (2 * (s0 + b) + (2 * s0 + c) + (2 * s0 + e)) ≤ 4 * (a + d0) * s0 + 4 * a * hs0 →
                2 * (a * s0) + (a * c + a * e) + 2 * (a * b) ≤ 2 * 2 * (d0 * s0 + a * hs0) := by
              intro _ _ _ _ _ _ _ h; grind
            exact haux _ _ _ _ _ _ _ this
          rw [int_pow_split_1_1_2m, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega]
          cases hdet1 : det1
          · simp only [hdet1, Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte] at hbF hbT
            rw [Int.add_assoc (2 * (drift * (m : Int) + Q)), int_kd2_outer_shift] at hbF
            rw [int_kd2_outer_shift0] at hbT
            exact int_kd2_outer (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 c x) hdp hbF hbT
              (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul]; exact hcast)
          · simp only [hdet1, Bool.false_xor, Bool.true_xor, ↓reduceIte] at hbF hbT
            rw [int_kd2_outer_shift0] at hbF
            rw [Int.add_assoc (2 * (drift * (m : Int) + Q)), int_kd2_outer_shift] at hbT
            exact int_kd2_outer (by dsimp [unifProb]; omega) (by dsimp [unifProb]; omega) (unifProb_law.2.1 c x) hdp hbF hbT
              (by dsimp [unifProb]; rw [Int.one_mul, Int.one_mul, Int.add_comm]; exact hcast)
  intro T xR
  have h0 := hmain T 0 0 0 0 xR hN0 (by omega)
  have hlow : westWeightedSum unifProb 0 (2 * T) xR (fun y => Q * (-frontierPos adjFn (evol y) T)) ≤
      westWeightedSum unifProb 0 (2 * T) xR
        (fun y => let r := frontierRunFrom adjFn (evol y) 0 0 0 T; Q * (0 - r.1) + pot r.2) := by
    apply westWeightedSum_le (fun _ _ _ => by dsimp [unifProb]; omega)
    intro y _
    have hpot_nn : 0 ≤ pot (frontierRunFrom adjFn (evol y) 0 0 0 T).2 :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    unfold frontierPos; grind
  have hmul : ∀ (k len : Nat) (x0 : Int → Bool) (f : (Int → Bool) → Int),
      westWeightedSum unifProb k len x0 (fun y => Q * f y) = Q * westWeightedSum unifProb k len x0 f := by
    intro k len
    induction len generalizing k with
    | zero => intro x0 f; simp [westWeightedSum]
    | succ len ihM => intro x0 f; simp only [westWeightedSum, ihM, unifProb]; grind
  rw [hmul] at hlow
  exact Int.le_trans hlow h0

/-- End-to-end physical left-frontier healing and uniform-measure Lyapunov drift bounds for
    Rule 30 instantiated on `Rule30Certificates.BiasLyapunovCerts`:
    (1) physical healing soundness of the width-4 (`125`-state) and width-5 (`2869`-state)
        automata on `Rule30HealingBound.IsR30Z`;
    (2) for every horizon `T : Nat` and every fixed eastern initial row `xR`, cleared-denominator
        uniform-measure drift bounds with slopes `379 / 1000` (width 4) and `7 / 20` (width 5),
        with additive constants `324349 / 100000` and `409089 / 100000` respectively. -/
theorem left_frontier_uniform_lyapunov_B4_B5 :
    (∀ E G, IsR30Z E → IsR30Z G → (∀ x : Int, x ≤ -1 → G 0 x = E 0 x) →
      ∀ t x, x < frontierPos (ptGet64 b4Tree) E t → G t x = E t x) ∧
    (∀ E G, IsR30Z E → IsR30Z G → (∀ x : Int, x ≤ -1 → G 0 x = E 0 x) →
      ∀ t x, x < frontierPos (ptGet64 b5Tree) E t → G t x = E t x) ∧
    (∀ (T : Nat) (xR : Int → Bool),
      (1000 * (LYAP_SCALE : Int)) *
          westWeightedSum unifProb 0 (2 * T) xR (fun x => -frontierPos (ptGet64 b4Tree) (evol x) T) ≤
        (379 * (LYAP_SCALE : Int) * (T : Int) + 1000 * 324349) * 2 ^ (2 * T)) ∧
    (∀ (T : Nat) (xR : Int → Bool),
      (20 * (LYAP_SCALE : Int)) *
          westWeightedSum unifProb 0 (2 * T) xR (fun x => -frontierPos (ptGet64 b5Tree) (evol x) T) ≤
        (7 * (LYAP_SCALE : Int) * (T : Int) + 20 * 409089) * 2 ^ (2 * T)) ∧
    7 * 2 < 1 * 20 := by
  refine ⟨fun E G hE hG h0 => frontier_healing_sound (by omega) b4_frontier_sound hE hG h0,
          fun E G hE hG h0 => frontier_healing_sound (by omega) b5_frontier_sound hE hG h0,
          ?_, ?_, by decide⟩
  · intro T xR
    have h := uniform_supermartingale_drift (N := B4_N) (num := 379) (den := 1000)
      (adjFn := ptGet64 b4Tree) (hFn := fun s => pkH (ptGet64 b4Tree s))
      (by decide)
      (fun s hs => by
        have hst := b4_all_states_ok s hs
        unfold checkState4 at hst
        simp only [show ¬ (s ≥ B4_N) by omega, ↓reduceIte] at hst
        dsimp only at hst ⊢
        by_cases h0 : pkKd (ptGet64 b4Tree s) == 0
        · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.1.1.1.1
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          by_cases h1 : pkKd (ptGet64 b4Tree s) == 1
          · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢
            exact ⟨hst.1.1.1.1.1, hst.1.1.1.1.2⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢
            exact ⟨hst.1.1.1.1.1.1, hst.1.1.1.1.1.2, hst.1.1.1.1.2⟩)
      (fun s hs => by
        have hst := b4_all_states_ok s hs
        unfold checkState4 at hst
        simp only [show ¬ (s ≥ B4_N) by omega, ↓reduceIte] at hst
        dsimp only at hst ⊢
        by_cases h0 : pkKd (ptGet64 b4Tree s) == 0
        · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          by_cases h1 : pkKd (ptGet64 b4Tree s) == 1
          · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2)
      T xR
    rw [b4_start_h] at h
    exact h
  · intro T xR
    have h := uniform_supermartingale_drift (N := B5_N) (num := 7) (den := 20)
      (adjFn := ptGet64 b5Tree) (hFn := fun s => pkH (ptGet64 b5Tree s))
      (by decide)
      (fun s hs => by
        have hst := b5_all_states_ok s hs
        unfold checkState5 at hst
        simp only [show ¬ (s ≥ B5_N) by omega, ↓reduceIte] at hst
        dsimp only at hst ⊢
        by_cases h0 : pkKd (ptGet64 b5Tree s) == 0
        · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.1.1.1.1
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          by_cases h1 : pkKd (ptGet64 b5Tree s) == 1
          · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢
            exact ⟨hst.1.1.1.1.1, hst.1.1.1.1.2⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢
            exact ⟨hst.1.1.1.1.1.1, hst.1.1.1.1.1.2, hst.1.1.1.1.2⟩)
      (fun s hs => by
        have hst := b5_all_states_ok s hs
        unfold checkState5 at hst
        simp only [show ¬ (s ≥ B5_N) by omega, ↓reduceIte] at hst
        dsimp only at hst ⊢
        by_cases h0 : pkKd (ptGet64 b5Tree s) == 0
        · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          by_cases h1 : pkKd (ptGet64 b5Tree s) == 1
          · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢; exact hst.2)
      T xR
    rw [b5_start_h] at h
    exact h

end Ruliology.CellularAutomata.Rule30BiasContractionAndLyapunov
