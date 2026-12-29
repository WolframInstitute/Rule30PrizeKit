module

public import Ruliology.CellularAutomata.Rule30SidewaysOrSensitization
public import Ruliology.CellularAutomata.Rule30DrivenLeftWeightEscape

/-!
# Semi-Infinite Right-Half Reduction for Whole-Line `GenuineEasternObs`

This module upgrades the right-half characterization
`Rule30EasternChannelAndEntropy.genuineEasternObs_iff_rh` (which realizes a center word `c` via the
unbounded west half `Rule30Realization.conf`) to a finite left seed via
`Rule30DrivenLeftWeightEscape.seedOfSeq` (`tr_seedOfSeq`, `seedOfSeq_lt`), yielding compactly
supported full-line witnesses on `[-c.length, c.length]`, an executable `2 ^ c.length` list
enumerator `genuineEasternObsList`, the cardinality of `genuineEasternObsList` on white runs `0^N`,
and the sharp `n = 5` onset separating whole-line `GenuineEasternObs (altWord n)` from
`EasternStripObs K (altWord n)` (`1 ≤ K ≤ 3`).

1. Semi-infinite right half, compact support, and finite `2 ^ c.length`-seed equivalence:
   - Defines `rightEvol cExt r₀ t j` (where `j : Nat` indexes column `j + 1 ≥ 1`) and proves
     causal light-cone congruence (`rightEvol_congr`) and agreement with full-line
     `Rule30Realization.evol` (`evol_eq_rightEvol`).
   - Constructs `westGlueConfig c r₀ : Int → Bool`, placing `c.getD 0 false` at column `0`, `r₀ j`
     at column `1 + j`, and the finite `seedOfSeq` left seed `< 2 ^ c.length` on `p < 0`
     (`westGlueConfig_west_seed`), proving `evol_westGlueConfig` via
     `Rule30DrivenLeftWeightEscape.tr_seedOfSeq` and `Rule30Realization.xor_xor_cancel`.
   - Deduces `genuineEasternObs_iff_rightEvol`, `genuineEasternObs_iff_natSeed`
     (`X < 2 ^ c.length`), the two-sided compact-support characterization
     `genuineEasternObs_iff_compactSupport` (vanishing outside `[-c.length, c.length]`), the word
     map `rightObsWord` (`rightObsWord_length`, `genuineEasternObs_iff_exists_rightObsWord`), and
     the duplicate-free enumerator `genuineEasternObsList c` (`genuineEasternObsList_nodup`,
     `mem_genuineEasternObsList_iff`).

2. Cardinality of `genuineEasternObsList` on all-white center runs (`0^N`):
   - Reuses `Rule30EasternChannelAndEntropy.genuineEasternObs_replicate_false`, `zeroRunWords_nodup`,
     and `zeroRunWords_length` to prove `(genuineEasternObsList (List.replicate N false)).length = N + 1`
     (`genuineEasternObsList_replicate_false_length`), complementing the upstream all-`K ≥ 1`
     collapse `Rule30EasternChannelAndEntropy.easternStripObs_hierarchy_collapse_replicate_false`.

3. Sharp `n = 5` onset and strict strip separation on `altWord n = (01)^n`:
   - Proves `altWord n ∈ altFibWords n` (`altWord_mem_altFibWords`) and
     `EasternStripObs K (altWord n) (altWord n)` for all `1 ≤ K ≤ 3` and all `n : Nat`
     (`easternStripObs_altWord_self`).
   - Verifies eight explicit witness seeds at `n = 4` (`[14, 4, 2, 0, 32, 1, 15, 9]`) and splits
     prefixes via `Rule30EasternChannelAndEntropy.genuineEasternObs_append_split` to prove
     `(genuineEasternObsList (altWord n)).length = fib (n + 2)` for every `n ≤ 4`
     (`genuineEasternObsList_altWord_length_eq_fib_of_le_four`).
   - Combines `genuineEasternObsList` with the width-4 six-mask invariant of
     `Rule30SidewaysOrSensitization` (`genuineEasternObs_altWord_mem_altGap5Words`,
     `altGap5Words_no_five_even_false`) to exclude `altWord n` from `GenuineEasternObs (altWord n)`
     for every `n ≥ 5` (`altWord_not_genuineEasternObs_of_ge_five`), giving
     `(genuineEasternObsList (altWord n)).length < fib (n + 2)`
     (`genuineEasternObsList_altWord_length_lt_fib`) and the strict separation against
     `EasternStripObs K` for `1 ≤ K ≤ 3` (`genuineEasternObs_altWord_strict_strip_separation`),
     complementing `Rule30SidewaysOrSensitization.genuineEasternObs_altWord_exponential_separation`.

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GenuineEasternRightHalf

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (altWord altWord_length)
open Ruliology.CellularAutomata.Rule30PeriodTwoLadder (fib startOf)
open Ruliology.CellularAutomata.Rule30DrivenLeftWeightEscape
  (seedOfSeq seedOfSeq_lt tr_seedOfSeq tr_eq_L_col_m1)
open Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
open Ruliology.CellularAutomata.Rule30SidewaysOrSensitization

/-! ## Section 1: Semi-Infinite Right-Half, Compact Support, and Finite `2 ^ c.length`-Seed Equivalence

Upgrades `Rule30EasternChannelAndEntropy.genuineEasternObs_iff_rh` (unbounded west half via
`Rule30Realization.conf`) to an explicit finite `seedOfSeq` left seed `< 2 ^ c.length` on `p < 0`,
two-sided compact support on `[-c.length, c.length]`, and a duplicate-free list enumerator
`genuineEasternObsList c`. -/

/-- Deterministic semi-infinite right-half evolution driven on the west (column `0`) by `cExt`
from initial right-half row `r₀ : Nat → Bool`, where index `j : Nat` represents column `j + 1`. -/
def rightEvol (cExt r₀ : Nat → Bool) : Nat → Nat → Bool
  | 0, j => r₀ j
  | t + 1, j =>
    rule
      (if j = 0 then cExt t else rightEvol cExt r₀ t (j - 1))
      (rightEvol cExt r₀ t j)
      (rightEvol cExt r₀ t (j + 1))

/-- Causal light-cone congruence for `rightEvol`: state `(t, j)` depends only on `cExt 0 .. t - 1`
and `r₀ 0 .. j + t`. -/
theorem rightEvol_congr {c₁ c₂ r₁ r₂ : Nat → Bool} :
    ∀ (t j : Nat),
      (∀ s, s < t → c₁ s = c₂ s) →
      (∀ k, k ≤ j + t → r₁ k = r₂ k) →
      rightEvol c₁ r₁ t j = rightEvol c₂ r₂ t j
  | 0, j, _, hr => hr j (by omega)
  | t + 1, j, hc, hr => by
    simp only [rightEvol]
    have hc' : ∀ s, s < t → c₁ s = c₂ s := fun s hs => hc s (by omega)
    have hL : (if j = 0 then c₁ t else rightEvol c₁ r₁ t (j - 1)) =
        (if j = 0 then c₂ t else rightEvol c₂ r₂ t (j - 1)) := by
      split
      · exact hc t (by omega)
      · exact rightEvol_congr t (j - 1) hc' (fun k hk => hr k (by omega))
    have hM := rightEvol_congr t j hc' (fun k hk => hr k (by omega))
    have hR := rightEvol_congr t (j + 1) hc' (fun k hk => hr k (by omega))
    rw [hL, hM, hR]

/-- In any full-line Rule 30 evolution `evol x`, column `1 + j` equals `rightEvol` driven by
column `0` from the initial right-half row `k ↦ x (1 + k)`. -/
theorem evol_eq_rightEvol (x : Int → Bool) :
    ∀ (t j : Nat),
      evol x t (1 + (j : Int)) =
        rightEvol (fun s => evol x s 0) (fun k => x (1 + (k : Int))) t j
  | 0, _ => rfl
  | t + 1, j => by
    change rule (evol x t (1 + (j : Int) - 1)) (evol x t (1 + (j : Int)))
      (evol x t (1 + (j : Int) + 1)) = _
    simp only [rightEvol]
    have hL : evol x t (1 + (j : Int) - 1) =
        if j = 0 then evol x t 0
        else rightEvol (fun s => evol x s 0) (fun k => x (1 + (k : Int))) t (j - 1) := by
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ite_eq_right hj,
          show (1 : Int) + (j : Int) - 1 = 1 + ((j - 1 : Nat) : Int) by omega]
        exact evol_eq_rightEvol x t (j - 1)
    have hM := evol_eq_rightEvol x t j
    have hR : evol x t (1 + (j : Int) + 1) =
        rightEvol (fun s => evol x s 0) (fun k => x (1 + (k : Int))) t (j + 1) := by
      rw [show (1 : Int) + (j : Int) + 1 = 1 + ((j + 1 : Nat) : Int) by omega]
      exact evol_eq_rightEvol x t (j + 1)
    rw [hL, hM, hR]

/-- Full-line initial configuration obtained by gluing right-half seed `r₀` (on `p ≥ 1`), initial
center bit `c.getD 0 false` (at `p = 0`), and the finite `seedOfSeq` left seed `< 2 ^ c.length`
(on `p < 0`) that drives column `0` through `c` over ticks `0 .. c.length - 1`. -/
def westGlueConfig (c : List Bool) (r₀ : Nat → Bool) : Int → Bool :=
  let cExt : Nat → Bool := fun t => c.getD t false
  let target : Nat → Bool := fun t => xor (cExt (t + 1)) (cExt t || rightEvol cExt r₀ t 0)
  let X : Nat := seedOfSeq cExt c.length target
  fun p =>
    if p < 0 then startOf X p
    else if p = 0 then cExt 0
    else r₀ (p - 1).toNat

/-- On `p < 0`, `westGlueConfig c r₀` is generated by a single finite natural-number left seed
`X < 2 ^ c.length` via `Rule30PeriodTwoLadder.startOf`. -/
theorem westGlueConfig_west_seed (c : List Bool) (r₀ : Nat → Bool) :
    ∃ X < 2 ^ c.length, ∀ p : Int, p < 0 → westGlueConfig c r₀ p = startOf X p := by
  let cExt : Nat → Bool := fun t => c.getD t false
  let target : Nat → Bool := fun t => xor (cExt (t + 1)) (cExt t || rightEvol cExt r₀ t 0)
  exact ⟨seedOfSeq cExt c.length target, seedOfSeq_lt cExt c.length target,
    fun p hp => by simp [westGlueConfig, hp, cExt, target]⟩

private theorem evol_westGlueConfig_aux (c : List Bool) (r₀ : Nat → Bool) :
    let cExt : Nat → Bool := fun t => c.getD t false
    let target : Nat → Bool := fun t => xor (cExt (t + 1)) (cExt t || rightEvol cExt r₀ t 0)
    let X : Nat := seedOfSeq cExt c.length target
    ∀ t, t < c.length →
      (∀ p : Int, p < 0 → evol (westGlueConfig c r₀) t p = Rule30DrivenLeft.L cExt (startOf X) t p) ∧
      evol (westGlueConfig c r₀) t 0 = cExt t ∧
      ∀ j : Nat, evol (westGlueConfig c r₀) t (1 + (j : Int)) = rightEvol cExt r₀ t j := by
  intro cExt target X t
  induction t with
  | zero =>
    intro _
    refine ⟨fun p hp => ?_, ?_, fun j => ?_⟩
    · simp [evol, westGlueConfig, Rule30DrivenLeft.L, hp, X, target, cExt]
    · simp [evol, westGlueConfig, cExt]
    · simp only [evol, westGlueConfig, rightEvol, show ¬ (1 + (j : Int) < 0) by omega,
        show (1 + (j : Int)) ≠ 0 by omega, ↓reduceIte]
      congr 1
      omega
  | succ t ih =>
    intro ht
    obtain ⟨hleft, hcol0, hright⟩ := ih (by omega)
    refine ⟨fun p hp => ?_, ?_, fun j => ?_⟩
    · rw [Rule30DrivenLeft.L_succ hp]
      change rule (evol (westGlueConfig c r₀) t (p - 1))
        (evol (westGlueConfig c r₀) t p)
        (evol (westGlueConfig c r₀) t (p + 1)) = _
      rw [hleft (p - 1) (by omega), hleft p hp]
      by_cases hp1 : p = -1
      · subst hp1
        rw [show (-1 : Int) + 1 = 0 by omega, hcol0, Rule30DrivenLeft.L_col0]
      · rw [hleft (p + 1) (by omega)]
    · change rule (evol (westGlueConfig c r₀) t (0 - 1))
        (evol (westGlueConfig c r₀) t 0)
        (evol (westGlueConfig c r₀) t (0 + 1)) = cExt (t + 1)
      have hm1 : evol (westGlueConfig c r₀) t (-1) = target t := by
        rw [hleft (-1) (by omega), ← tr_eq_L_col_m1]
        exact tr_seedOfSeq cExt c.length target t (by omega)
      rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 + ((0 : Nat) : Int) by omega,
        hm1, hcol0, hright 0]
      exact xor_xor_cancel (cExt (t + 1)) (cExt t || rightEvol cExt r₀ t 0)
    · change rule (evol (westGlueConfig c r₀) t (1 + (j : Int) - 1))
        (evol (westGlueConfig c r₀) t (1 + (j : Int)))
        (evol (westGlueConfig c r₀) t (1 + (j : Int) + 1)) = _
      simp only [rightEvol]
      have hL : evol (westGlueConfig c r₀) t (1 + (j : Int) - 1) =
          if j = 0 then cExt t else rightEvol cExt r₀ t (j - 1) := by
        by_cases hj : j = 0
        · subst hj; simpa using hcol0
        · rw [ite_eq_right hj,
            show (1 : Int) + (j : Int) - 1 = 1 + ((j - 1 : Nat) : Int) by omega]
          exact hright (j - 1)
      have hM := hright j
      have hR : evol (westGlueConfig c r₀) t (1 + (j : Int) + 1) = rightEvol cExt r₀ t (j + 1) := by
        rw [show (1 : Int) + (j : Int) + 1 = 1 + ((j + 1 : Nat) : Int) by omega]
        exact hright (j + 1)
      rw [hL, hM, hR]

/-- West-gluing exactness: for every center word `c` (including `[]`) and every right-half seed
`r₀`, `westGlueConfig c r₀` realizes `c` on column `0` and `rightEvol` on columns `p ≥ 1` for all
ticks `t < c.length`. -/
theorem evol_westGlueConfig (c : List Bool) (r₀ : Nat → Bool) :
    ∀ t, t < c.length →
      evol (westGlueConfig c r₀) t 0 = c.getD t false ∧
      ∀ j : Nat, evol (westGlueConfig c r₀) t (1 + (j : Int)) =
        rightEvol (fun i => c.getD i false) r₀ t j :=
  fun t ht => (evol_westGlueConfig_aux c r₀ t ht).2

private theorem seg7_eq_getElem_iff (f : Nat → Bool) (l : List Bool) :
    Rule30SevenCellChannel.segment f 0 l.length = l ↔
      ∀ t (ht : t < l.length), f t = l[t] := by
  have haux : ∀ (s : Nat) (w : List Bool),
      Rule30SevenCellChannel.segment f s w.length = w ↔
        ∀ t (ht : t < w.length), f (s + t) = w[t] := by
    intro s w
    induction w generalizing s with
    | nil => simp [Rule30SevenCellChannel.segment]
    | cons b bs ih =>
      constructor
      · intro h t ht
        have hinj := List.cons.inj h
        cases t with
        | zero => simpa using hinj.1
        | succ t =>
          have := (ih (s + 1)).mp hinj.2 t (by simpa using ht)
          simpa [show s + (t + 1) = s + 1 + t by omega] using this
      · intro h
        simp only [List.length_cons, Rule30SevenCellChannel.segment, List.cons.injEq]
        refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), (ih (s + 1)).mpr ?_⟩
        intro t ht
        have := h (t + 1) (Nat.succ_lt_succ ht)
        simpa [show s + (t + 1) = s + 1 + t by omega] using this
  simpa only [Nat.zero_add] using haux 0 l

/-- Exact semi-infinite right-half characterization of `GenuineEasternObs c`. -/
theorem genuineEasternObs_iff_rightEvol (c m : List Bool) :
    GenuineEasternObs c m ↔
      ∃ hlen : m.length = c.length,
      ∃ r₀ : Nat → Bool, ∀ t (ht : t < c.length),
        m[t]'(hlen.symm ▸ ht) = (c[t] || rightEvol (fun i => c.getD i false) r₀ t 0) := by
  constructor
  · rintro ⟨hlen, x, hc, hm⟩
    have hc' := (seg7_eq_getElem_iff (fun t => evol x t 0) c).mp hc
    have hm' := (seg7_eq_getElem_iff (fun t => evol x t 0 || evol x t 1) m).mp (by rwa [← hlen] at hm)
    refine ⟨hlen, fun k => x (1 + (k : Int)), fun t ht => ?_⟩
    have hct : evol x t 0 = c[t] := hc' t ht
    have hrt : evol x t 1 = rightEvol (fun i => c.getD i false) (fun k => x (1 + (k : Int))) t 0 := by
      rw [show (1 : Int) = 1 + ((0 : Nat) : Int) by omega, evol_eq_rightEvol x t 0]
      exact rightEvol_congr t 0 (fun s hs => by
        rw [hc' s (by omega)]; simp [List.getD_eq_getElem?_getD, show s < c.length by omega])
        (fun _ _ => rfl)
    have hmt : m[t]'(hlen.symm ▸ ht) = (evol x t 0 || evol x t 1) :=
      (hm' t (hlen.symm ▸ ht)).symm
    rw [hct, hrt] at hmt
    exact hmt
  · rintro ⟨hlen, r₀, hr⟩
    refine ⟨hlen, westGlueConfig c r₀, ?_, ?_⟩
    · refine (seg7_eq_getElem_iff (fun t => evol (westGlueConfig c r₀) t 0) c).mpr fun t ht => ?_
      have h0 := (evol_westGlueConfig c r₀ t ht).1
      simpa [List.getD_eq_getElem?_getD, ht] using h0
    · rw [← hlen]
      refine (seg7_eq_getElem_iff
        (fun t => evol (westGlueConfig c r₀) t 0 || evol (westGlueConfig c r₀) t 1) m).mpr
        fun t ht => ?_
      have ht' : t < c.length := hlen ▸ ht
      obtain ⟨h0, h1⟩ := evol_westGlueConfig c r₀ t ht'
      have h0' : evol (westGlueConfig c r₀) t 0 = c[t] := by
        simpa [List.getD_eq_getElem?_getD, ht'] using h0
      have h1' : evol (westGlueConfig c r₀) t 1 =
          rightEvol (fun i => c.getD i false) r₀ t 0 :=
        h1 0
      rw [h0', h1', ← hr t ht']

private def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => packBits f n ||| if f n then 1 <<< n else 0

private theorem packBits_lt (f : Nat → Bool) : ∀ n, packBits f n < 2 ^ n
  | 0 => by show 0 < 1; omega
  | n + 1 => by
    have ih := packBits_lt f n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h2 : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    simp only [packBits]
    cases f n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]; omega
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_lt_two_pow (by omega) h2

private theorem testBit_packBits (f : Nat → Bool) :
    ∀ n k, k < n → (packBits f n).testBit k = f k
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [packBits, Nat.testBit_or]
    cases hf : f n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases hkn : k < n
      · exact testBit_packBits f n k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        rw [hf, Nat.testBit_lt_two_pow (packBits_lt f k)]
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases hkn : k < n
      · simp only [show n ≠ k by omega, decide_false, Bool.or_false]
        exact testBit_packBits f n k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        simp [hf]

/-- Exact finite `2 ^ c.length`-seed characterization of `GenuineEasternObs c`. -/
theorem genuineEasternObs_iff_natSeed (c m : List Bool) :
    GenuineEasternObs c m ↔
      ∃ hlen : m.length = c.length,
      ∃ X < 2 ^ c.length, ∀ t (ht : t < c.length),
        m[t]'(hlen.symm ▸ ht) =
          (c[t] || rightEvol (fun i => c.getD i false) (fun j => X.testBit j) t 0) := by
  rw [genuineEasternObs_iff_rightEvol]
  constructor
  · rintro ⟨hlen, r₀, hr⟩
    refine ⟨hlen, packBits r₀ c.length, packBits_lt r₀ c.length, fun t ht => ?_⟩
    have hcongr : rightEvol (fun i => c.getD i false) (fun j => (packBits r₀ c.length).testBit j) t 0 =
        rightEvol (fun i => c.getD i false) r₀ t 0 :=
      rightEvol_congr t 0 (fun _ _ => rfl) (fun k hk => testBit_packBits r₀ c.length k (by omega))
    rw [hcongr]
    exact hr t ht
  · rintro ⟨hlen, X, _, hX⟩
    exact ⟨hlen, fun j => X.testBit j, hX⟩

private theorem testBit_eq_false_of_lt_pow {X n k : Nat} (hX : X < 2 ^ n) (hk : n ≤ k) :
    X.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) hk))

/-- Two-sided compact-support characterization of `GenuineEasternObs c`: every genuine eastern
observation on `c` is realized by a full-line initial configuration `x : Int → Bool` vanishing
strictly outside `[-c.length, c.length]`. -/
theorem genuineEasternObs_iff_compactSupport (c m : List Bool) :
    GenuineEasternObs c m ↔
      ∃ x : Int → Bool,
        (∀ p : Int, p < -(c.length : Int) ∨ (c.length : Int) < p → x p = false) ∧
        (∀ t (ht : t < c.length), evol x t 0 = c[t]) ∧
        ∃ hlen : m.length = c.length,
          ∀ t (ht : t < c.length), m[t]'(hlen.symm ▸ ht) = (c[t] || evol x t 1) := by
  constructor
  · intro hgen
    obtain ⟨hlen, X_R, hXR_lt, hXR⟩ := (genuineEasternObs_iff_natSeed c m).mp hgen
    let r₀ : Nat → Bool := fun j => X_R.testBit j
    obtain ⟨X_L, hXL_lt, hXL⟩ := westGlueConfig_west_seed c r₀
    refine ⟨westGlueConfig c r₀, fun p hp => ?_, fun t ht => ?_, hlen, fun t ht => ?_⟩
    · rcases hp with hpL | hpR
      · rw [hXL p (by omega)]
        simp only [startOf, show p < 0 by omega, ↓reduceIte]
        exact testBit_eq_false_of_lt_pow hXL_lt (by omega)
      · simp only [westGlueConfig, show ¬ (p < 0) by omega, show p ≠ 0 by omega, ↓reduceIte, r₀]
        exact testBit_eq_false_of_lt_pow hXR_lt (by omega)
    · simpa [List.getD_eq_getElem?_getD, ht] using (evol_westGlueConfig c r₀ t ht).1
    · have h1 : evol (westGlueConfig c r₀) t 1 = rightEvol (fun i => c.getD i false) r₀ t 0 :=
        (evol_westGlueConfig c r₀ t ht).2 0
      rw [h1]
      exact hXR t ht
  · rintro ⟨x, _, hc, hlen, hm⟩
    refine ⟨hlen, x, ?_, ?_⟩
    · exact (seg7_eq_getElem_iff (fun t => evol x t 0) c).mpr hc
    · rw [← hlen]
      exact (seg7_eq_getElem_iff (fun t => evol x t 0 || evol x t 1) m).mpr fun t ht => by
        have ht' : t < c.length := hlen ▸ ht
        rw [hc t ht', ← hm t ht']

/-- Masked eastern observation word produced from right-half natural-number seed `X` over `c`. -/
def rightObsWord (c : List Bool) (X : Nat) : List Bool :=
  (List.range c.length).map fun t =>
    c.getD t false || rightEvol (fun i => c.getD i false) (fun j => X.testBit j) t 0

/-- Length of `rightObsWord c X` equals `c.length`. -/
theorem rightObsWord_length (c : List Bool) (X : Nat) :
    (rightObsWord c X).length = c.length := by
  simp [rightObsWord]

/-- Exact image characterization of `GenuineEasternObs c` via `rightObsWord c` on `X < 2 ^ c.length`. -/
theorem genuineEasternObs_iff_exists_rightObsWord (c m : List Bool) :
    GenuineEasternObs c m ↔ ∃ X < 2 ^ c.length, rightObsWord c X = m := by
  rw [genuineEasternObs_iff_natSeed]
  constructor
  · rintro ⟨hlen, X, hlt, hX⟩
    refine ⟨X, hlt, ?_⟩
    apply List.ext_getElem (by rw [rightObsWord_length, hlen])
    intro t ht1 ht2
    have ht : t < c.length := hlen ▸ ht2
    simp only [rightObsWord, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht, Option.getD_some]
    exact (hX t ht).symm
  · rintro ⟨X, hlt, rfl⟩
    refine ⟨rightObsWord_length c X, X, hlt, fun t ht => ?_⟩
    simp [rightObsWord, List.getD_eq_getElem?_getD, ht]

private theorem eraseDups_nodup_aux {α : Type} [BEq α] [LawfulBEq α] (n : Nat) :
    ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup := by
  induction n with
  | zero =>
    intro l hl
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst this; simp [List.eraseDups]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp [List.eraseDups]
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      have hfilt : (xs.filter (fun b => !(b == x))).length ≤ n := by
        have := List.length_filter_le (fun b => !(b == x)) xs
        simp at hl; omega
      refine ⟨fun hmem => ?_, ih _ hfilt⟩
      have hmem' := List.mem_eraseDups.mp hmem
      have hne := (List.mem_filter.mp hmem').2
      simp at hne

/-- Constructive duplicate-free enumerator of the exact finite set `GenuineEasternObs c`. -/
def genuineEasternObsList (c : List Bool) : List (List Bool) :=
  ((List.range (2 ^ c.length)).map (rightObsWord c)).eraseDups

/-- All words in `genuineEasternObsList c` are pairwise distinct. -/
theorem genuineEasternObsList_nodup (c : List Bool) : (genuineEasternObsList c).Nodup :=
  eraseDups_nodup_aux _ _ (Nat.le_refl _)

/-- Exact membership equivalence: `genuineEasternObsList c` enumerates `GenuineEasternObs c`. -/
theorem mem_genuineEasternObsList_iff (c m : List Bool) :
    m ∈ genuineEasternObsList c ↔ GenuineEasternObs c m := by
  rw [genuineEasternObsList, List.mem_eraseDups, List.mem_map,
    genuineEasternObs_iff_exists_rightObsWord]
  exact ⟨fun ⟨X, hX, heq⟩ => ⟨X, List.mem_range.mp hX, heq⟩,
    fun ⟨X, hlt, heq⟩ => ⟨X, List.mem_range.mpr hlt, heq⟩⟩

/-! ## Section 2: Cardinality of `genuineEasternObsList` on All-White Center Runs

Reuses `Rule30EasternChannelAndEntropy.genuineEasternObs_replicate_false`, `zeroRunWords_nodup`,
and `zeroRunWords_length` (the all-`K ≥ 1` collapse `easternStripObs_hierarchy_collapse_replicate_false`
is proved there). -/

/-- Exact cardinality of `genuineEasternObsList` on `List.replicate N false`: `N + 1`. -/
theorem genuineEasternObsList_replicate_false_length (N : Nat) :
    (genuineEasternObsList (List.replicate N false)).length = N + 1 := by
  have hsub1 : ∀ m, m ∈ genuineEasternObsList (List.replicate N false) → m ∈ zeroRunWords N :=
    fun m hm => (genuineEasternObs_replicate_false N m).mp
      ((mem_genuineEasternObsList_iff _ _).mp hm)
  have hsub2 : ∀ m, m ∈ zeroRunWords N → m ∈ genuineEasternObsList (List.replicate N false) :=
    fun m hm => (mem_genuineEasternObsList_iff _ _).mpr
      ((genuineEasternObs_replicate_false N m).mpr hm)
  rw [← zeroRunWords_length N]
  exact Nat.le_antisymm
    (Rule30Jen.length_le_of_subset (genuineEasternObsList_nodup _) hsub1)
    (Rule30Jen.length_le_of_subset (zeroRunWords_nodup N) hsub2)

/-! ## Section 3: Sharp `n = 5` Onset and Strict Strip Separation on `altWord n` (`(01)^n`)

Combines `genuineEasternObsList` with `Rule30EasternChannelAndEntropy.genuineEasternObs_append_split`
(eight explicit witness seeds at `n = 4` giving exact equality `= fib (n + 2)` for all `n ≤ 4`)
and the width-4 six-mask invariant of `Rule30SidewaysOrSensitization`
(`genuineEasternObs_altWord_mem_altGap5Words`, `altGap5Words_no_five_even_false`) giving strict
inequality `< fib (n + 2)` for all `n ≥ 5`. -/

private theorem altWord_getElem_even (n k : Nat) (hk : 2 * k < (altWord n).length) :
    (altWord n)[2 * k]'hk = false := by
  induction n generalizing k with
  | zero => simp [altWord] at hk
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa [altWord, show 2 * (k + 1) = 2 * k + 2 by omega] using
        ih k (by simp [altWord] at hk; omega)

private theorem altWord_getElem_odd (n k : Nat) (hk : 2 * k + 1 < (altWord n).length) :
    (altWord n)[2 * k + 1]'hk = true := by
  induction n generalizing k with
  | zero => simp [altWord] at hk
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa [altWord, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using
        ih k (by simp [altWord] at hk; omega)

private theorem altWord_add (a b : Nat) : altWord a ++ altWord b = altWord (a + b) := by
  induction a with
  | zero => simp [altWord]
  | succ a ih =>
    simp only [altWord, Nat.succ_add, List.cons_append, List.cons.injEq, true_and]
    exact ih

/-- For every `n : Nat`, `altWord n = (01)^n` belongs to the `K = 1, 2, 3` Fibonacci plateau
`altFibWords n`. -/
theorem altWord_mem_altFibWords (n : Nat) : altWord n ∈ altFibWords n :=
  (mem_altFibWords_iff n (altWord n)).mpr
    ⟨altWord_length n,
     fun k hk => altWord_getElem_odd n k hk,
     fun k hk1 _ h => by rw [altWord_getElem_even n k hk1] at h; cases h⟩

/-- For every observer width `1 ≤ K ≤ 3` and every `n : Nat`, `altWord n` is admitted by
`EasternStripObs K (altWord n)`. -/
theorem easternStripObs_altWord_self {K : Nat} (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (n : Nat) :
    EasternStripObs K (altWord n) (altWord n) :=
  (easternStripObs_altWord_iff_mem_altFibWords hK1 hK3 n (altWord n)).mpr
    (altWord_mem_altFibWords n)

private theorem append_altWord_mem_altFibWords {n d : Nat} {m : List Bool}
    (hm : m ∈ altFibWords n) : m ++ altWord d ∈ altFibWords (n + d) := by
  obtain ⟨hlen, hodd, hno⟩ := (mem_altFibWords_iff n m).mp hm
  refine (mem_altFibWords_iff (n + d) (m ++ altWord d)).mpr
    ⟨by simp [hlen, altWord_length]; omega, fun k hk => ?_, fun k hk1 hk2 htk => ?_⟩
  · by_cases hkn : 2 * k + 1 < m.length
    · rw [List.getElem_append_left hkn]; exact hodd k hkn
    · rw [List.getElem_append_right (by omega)]
      have hidx : 2 * k + 1 - m.length = 2 * (k - n) + 1 := by omega
      have hbound : 2 * (k - n) + 1 < (altWord d).length := by
        simp only [List.length_append, hlen, altWord_length] at hk ⊢; omega
      simpa [hidx] using altWord_getElem_odd d (k - n) hbound
  · by_cases hk2m : 2 * (k + 1) < m.length
    · rw [List.getElem_append_left (by omega)] at htk
      rw [List.getElem_append_left hk2m]
      exact hno k (by omega) hk2m htk
    · rw [List.getElem_append_right (by omega)]
      have hidx : 2 * (k + 1) - m.length = 2 * (k + 1 - n) := by omega
      have hbound : 2 * (k + 1 - n) < (altWord d).length := by
        simp only [List.length_append, hlen, altWord_length] at hk2 ⊢; omega
      simpa [hidx] using altWord_getElem_even d (k + 1 - n) hbound

private theorem altFibWords_four_subset_genuine :
    ∀ m, m ∈ altFibWords 4 → GenuineEasternObs (altWord 4) m := by
  have hw : ∀ m ∈ altFibWords 4,
      ∃ X ∈ ([14, 4, 2, 0, 32, 1, 15, 9] : List Nat), rightObsWord (altWord 4) X = m := by
    decide
  have hbound : ∀ X ∈ ([14, 4, 2, 0, 32, 1, 15, 9] : List Nat), X < 2 ^ (2 * 4) := by decide
  intro m hm
  obtain ⟨X, hXmem, hXeq⟩ := hw m hm
  exact (genuineEasternObs_iff_exists_rightObsWord (altWord 4) m).mpr
    ⟨X, by rw [altWord_length]; exact hbound X hXmem, hXeq⟩

/-- Exact Fibonacci count for `n ≤ 4`: `(genuineEasternObsList (altWord n)).length = fib (n + 2)`
(`1, 2, 3, 5, 8`), establishing `n = 5` as the sharp onset of the strict whole-line vs strip gap. -/
theorem genuineEasternObsList_altWord_length_eq_fib_of_le_four {n : Nat} (hn : n ≤ 4) :
    (genuineEasternObsList (altWord n)).length = fib (n + 2) := by
  have hsub1 : ∀ m, m ∈ genuineEasternObsList (altWord n) → m ∈ altFibWords n :=
    fun m hm => altGap5Words_subset_altFibWords n m
      (genuineEasternObs_altWord_mem_altGap5Words n m
        ((mem_genuineEasternObsList_iff (altWord n) m).mp hm))
  have hsub2 : ∀ m, m ∈ altFibWords n → m ∈ genuineEasternObsList (altWord n) := by
    intro m hm
    obtain ⟨hlen, _, _⟩ := (mem_altFibWords_iff n m).mp hm
    have h4mem : m ++ altWord (4 - n) ∈ altFibWords 4 := by
      have := append_altWord_mem_altFibWords (d := 4 - n) hm
      rwa [show n + (4 - n) = 4 by omega] at this
    have h4gen : GenuineEasternObs (altWord n ++ altWord (4 - n)) (m ++ altWord (4 - n)) := by
      rw [altWord_add, show n + (4 - n) = 4 by omega]
      exact altFibWords_four_subset_genuine _ h4mem
    exact (mem_genuineEasternObsList_iff (altWord n) m).mpr
      (genuineEasternObs_append_split (by rw [altWord_length, hlen]) h4gen).1
  rw [← altFibWords_length n]
  exact Nat.le_antisymm
    (Rule30Jen.length_le_of_subset (genuineEasternObsList_nodup (altWord n)) hsub1)
    (Rule30Jen.length_le_of_subset (altFibWords_nodup n) hsub2)

/-- Whole-line five-white obstruction for all `n ≥ 5`: `altWord n` is never a genuine full-line
eastern observation on `altWord n` (via the width-4 six-mask invariant of
`Rule30SidewaysOrSensitization`). -/
theorem altWord_not_genuineEasternObs_of_ge_five {n : Nat} (hn : 5 ≤ n) :
    ¬ GenuineEasternObs (altWord n) (altWord n) := by
  intro hgen
  have hmem := genuineEasternObs_altWord_mem_altGap5Words n (altWord n) hgen
  have hlen := altWord_length n
  exact altGap5Words_no_five_even_false n (altWord n) hmem 0 (by omega)
    ⟨altWord_getElem_even n 0 (by omega),
     altWord_getElem_even n 1 (by omega),
     altWord_getElem_even n 2 (by omega),
     altWord_getElem_even n 3 (by omega),
     altWord_getElem_even n 4 (by omega)⟩

private theorem length_lt_of_subset_missing {α : Type} [DecidableEq α]
    {L S : List α} (hL : L.Nodup) (hsub : ∀ x, x ∈ L → x ∈ S)
    {w : α} (hwS : w ∈ S) (hwL : w ∉ L) :
    L.length < S.length := by
  have hle : (w :: L).length ≤ S.length :=
    Rule30Jen.length_le_of_subset (List.nodup_cons.mpr ⟨hwL, hL⟩)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxL
        · exact hwS
        · exact hsub x hxL)
  exact Nat.lt_of_succ_le (by simpa using hle)

/-- Strict Fibonacci upper bound on `genuineEasternObsList (altWord n)` for every `n ≥ 5`:
`(genuineEasternObsList (altWord n)).length < fib (n + 2)`. -/
theorem genuineEasternObsList_altWord_length_lt_fib {n : Nat} (hn : 5 ≤ n) :
    (genuineEasternObsList (altWord n)).length < fib (n + 2) := by
  rw [← altFibWords_length n]
  exact length_lt_of_subset_missing
    (genuineEasternObsList_nodup (altWord n))
    (fun m hm => altGap5Words_subset_altFibWords n m
      (genuineEasternObs_altWord_mem_altGap5Words n m
        ((mem_genuineEasternObsList_iff (altWord n) m).mp hm)))
    (altWord_mem_altFibWords n)
    (fun h => altWord_not_genuineEasternObs_of_ge_five hn
      ((mem_genuineEasternObsList_iff (altWord n) (altWord n)).mp h))

/-- Strict separation between whole-line `GenuineEasternObs` and `EasternStripObs K` on `altWord n`
for every `1 ≤ K ≤ 3` and every `n ≥ 5`. -/
theorem genuineEasternObs_altWord_strict_strip_separation {K n : Nat}
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hn : 5 ≤ n) :
    ∃ S : List (List Bool),
      S.Nodup ∧
      (∀ m, m ∈ S ↔ EasternStripObs K (altWord n) m) ∧
      (genuineEasternObsList (altWord n)).length < S.length :=
  ⟨altFibWords n,
   altFibWords_nodup n,
   fun m => (easternStripObs_altWord_iff_mem_altFibWords hK1 hK3 n m).symm,
   by rw [altFibWords_length n]; exact genuineEasternObsList_altWord_length_lt_fib hn⟩

end Ruliology.CellularAutomata.Rule30GenuineEasternRightHalf
