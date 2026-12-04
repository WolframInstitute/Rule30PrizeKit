module

public import Ruliology.CellularAutomata.Rule30PeriodTwoQuintupleExclusions
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

/-!
# Rule 30: Width-20 Alternating-Center Condensation (`GE6Exact`), Forbidden Words up to Length 6, and `NoSeed` / `ConjS4` Reductions

Under an alternating center column `Rule30PeriodTwoWidth13.AltFrom T`, the eastern width-20 strip
`stripX20 T k = encOddW 20 (drv altCol (cellRight T) (2 * k + 1))` evolves under the exact
odd-to-odd double step `oddDstepW 20 u x1 x2`, where `(true, false)` and `(true, true)` coincide
so every state has at most three distinct successors.

Checked by the kernel across all `2^20 = 1,048,576` width-20 odd-step states (`262,144` aligned
4-state blocks in `Rule30Certificates.PeriodTwoWidth20` with `decide +kernel`):

1. `1,036,424` states (`98.84%`) are transient (condensation rank at most `125`) and `12,152`
   states (`1.16%`) lie in six nontrivial strongly connected components:
   - three periodic SCCs: pure gap `2` (`88` states), pure gap `4` (`9` states), and pure gap `5`
     (`12` states), all three ruled out simultaneously under `AltFrom T` by
     `Rule30Jen.not_adjacent (-1)` (`not_periodic_mode20`);
   - three aperiodic SCCs (`5,221`, `3,716`, and `3,106` states) whose kick traces are accepted by
     the minimized 59-history `GE6Exact` gap automaton (`delta6 1`, `300` states).
2. Universal eventual `GE6Exact` trace membership (`eventually_GE6Exact_of_altFrom`): under
   `AltFrom T`, from some `K` onward, every left trace read from a white cell of column `-1` at
   `T + 2 * k0 + 1` (`k0 ≥ K`) belongs to `GE6Exact` for every prefix length `m`.
3. Exact `k ≤ 6` forbidden-word avoidance (`GE6Exact_avoids_ge6ForbiddenWords`): every `GE6Exact`
   trace avoids the 7 `GE2` pairs and all 40 minimal forbidden gap words of length `3..6`:
   - 4 triples: `[2, 2, 5]`, `[2, 5, 5]`, `[3, 5, 2]`, `[4, 5, 5]`;
   - 4 quadruples: `[4, 5, 2, 4]`, `[4, 5, 3, 3]`, `[5, 5, 2, 2]`, `[5, 5, 2, 4]`;
   - 7 quintuples: `[2, 5, 2, 2, 4]`, `[3, 3, 5, 5, 2]`, `[3, 5, 3, 3, 5]`, `[3, 5, 5, 3, 5]`,
     `[3, 5, 5, 5, 2]`, `[4, 5, 3, 5, 3]`, `[5, 2, 4, 5, 3]` (including the pure-`{3, 5}` word
     `[3, 5, 5, 3, 5]`);
   - 25 sextuples (including 9 pure-`{3, 5}` sextuples).
4. Strict containment over `GE2TwentyThreeWords` (`GE6Exact_imp_GE2`,
   `GE6Exact_imp_GE2TwentyThreeWords`, `strict_refinement_GE6Exact_lt_GE2TwentyThreeWords`): every
   `GE6Exact` trace lies in `GE2TwentyThreeWords`, while the 42-periodic pure-`{3, 5}` trace
   `sepTrace35535` (repeating gaps `[3, 5, 5, 3, 5]`) lies in `GE2TwentyThreeWords` for every
   horizon `m` and fails `GE6Exact` at `m = 22`.
5. Universal `NoSeed`, linear mass-floor, and slope-4 reductions (`NoSeedGE6Exact`,
   `MassFloorGE6Exact`, `ConjS4GE6Exact`, `not_eventually_period_two_of_noSeed_GE6Exact`,
   `not_eventually_period_two_of_massFloor_GE6Exact`,
   `not_eventually_period_two_of_conjS4_GE6Exact`, `not_eventually_period_two_of_GE6Exact`,
   `not_eventually_period_two_of_GE6Exact_fun`).

`NoSeedGE6Exact`, `ConjS4GE6Exact`, `Q01`, and period 2 remain open.
-/

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoGE6

open Rule30Jen Rule30Prize Rule30PeriodTwo
open Rule30Ether (drv drv_col0)
open Rule30PeriodTwoCoupled (altCol)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoWidth13 (tr GValid GE2 E2Run run run_succ run_congr delta pairOK gapOK
  AltFrom PrefixDet MassBoundP MassBoundFunP NoSeedGE2 lang_G lang_GE2 prefixDet_GE2
  not_eventually_period_two_of_lang not_eventually_period_two_of_lang_fun
  rowNat tr_rowNat alt_guard alt_guard0 not_eventually_const exists_half noSeed_GE2_of_Q01)
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol encOddW oddDstepW kickOfLeft
  AvoidsWordBefore)
open Rule30PeriodTwoQuintupleExclusions (twentyThreeExcludedGapWords GE2TwentyThreeWords
  NoSeedGE2TwentyThreeWords)
open Rule30Certificates.PeriodTwoWidth20

/-! ### Section 1: Exact `GE6Exact` Language Definition and Forbidden-Word Avoidance -/

/-- The width-20 forced left-trace language `GE6Exact b m`: `GValid b m` together with acceptance
of the kick stream `kickOfLeft b 1, ..., kickOfLeft b (m - 1)` by the minimized 59-history
`GE6Exact` automaton `delta6 1` starting from the post-kick state `5`. -/
def GE6Exact (b : Nat → Bool) (m : Nat) : Prop :=
  GValid b m ∧ ∀ j, j < m → (run6 1 (fun i => kickOfLeft b (i + 1)) 5 j).isSome = true

/-- `GE6Exact` depends only on `b t` for `t < 2 * m`. -/
theorem prefixDet_GE6Exact : PrefixDet GE6Exact := by
  intro b b' m heq ⟨hg, hr⟩
  refine ⟨Rule30PeriodTwoWidth13.prefixDet_G b b' m heq hg, fun j hj => ?_⟩
  have hc := run6_congr 1 (fun i => kickOfLeft b (i + 1)) (fun i => kickOfLeft b' (i + 1)) 5 j
    (fun i hi => by
      dsimp only [kickOfLeft]
      rw [heq (2 * (i + 1)) (by omega)])
  rw [← hc]
  exact hr j hj

/-- Run the 59-state `GE6Exact` gap-history transition function `nextHist6Fast` on a list of gaps. -/
def runHist6 : Nat → List Nat → Option Nat
  | h, [] => some h
  | h, g :: gs => (nextHist6Fast h g).bind (fun h' => runHist6 h' gs)

/-- All 40 minimal forbidden gap words of length `3..6` in `GE6Exact` (beyond the 7 forbidden pairs
of `GE2`): 4 triples, 4 quadruples, 7 quintuples, and 25 sextuples. -/
def ge6ForbiddenWords : List (List Nat) := [
  -- 4 triples
  [2, 2, 5], [2, 5, 5], [3, 5, 2], [4, 5, 5],
  -- 4 quadruples
  [4, 5, 2, 4], [4, 5, 3, 3], [5, 5, 2, 2], [5, 5, 2, 4],
  -- 7 quintuples
  [2, 5, 2, 2, 4], [3, 3, 5, 5, 2], [3, 5, 3, 3, 5], [3, 5, 5, 3, 5],
  [3, 5, 5, 5, 2], [4, 5, 3, 5, 3], [5, 2, 4, 5, 3],
  -- 25 sextuples
  [2, 5, 2, 2, 2, 2], [2, 5, 2, 5, 2, 2], [2, 5, 2, 5, 2, 4], [2, 5, 2, 5, 3, 5],
  [2, 5, 3, 3, 3, 5], [2, 5, 3, 3, 5, 5], [2, 5, 3, 5, 3, 5], [2, 5, 3, 5, 5, 3],
  [2, 5, 3, 5, 5, 5], [3, 3, 3, 5, 3, 5], [3, 3, 5, 3, 5, 3], [3, 3, 5, 5, 5, 3],
  [3, 5, 3, 5, 3, 3], [3, 5, 3, 5, 5, 2], [3, 5, 5, 5, 3, 3], [4, 5, 2, 5, 2, 5],
  [4, 5, 2, 5, 3, 3], [4, 5, 3, 5, 5, 3], [4, 5, 3, 5, 5, 5], [5, 2, 4, 5, 2, 5],
  [5, 3, 3, 3, 5, 3], [5, 3, 3, 5, 5, 5], [5, 5, 3, 3, 5, 3], [5, 5, 3, 5, 3, 3],
  [5, 5, 3, 5, 5, 2]
]

private def gapSumList : List Nat → Nat
  | [] => 0
  | g :: gs => g + gapSumList gs

private theorem gapWord_len_eq : ∀ (gs : List Nat),
    gs.all (fun g => decide (2 ≤ g)) = true → (gapWord gs).length = gapSumList gs + 1
  | [], _ => rfl
  | g :: gs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ih := gapWord_len_eq gs hall.2
    simp only [gapWord, List.length_cons, List.length_append, List.length_replicate, gapSumList]
    omega

private theorem delta6_true_postkick {q q' : Nat} (hd : delta6 1 q true = some q') :
    ∃ h, h < 59 ∧ q' = 5 + 5 * h := by
  unfold delta6 at hd
  simp only [beq_self_eq_true, ↓reduceIte] at hd
  split at hd
  · simp only [Option.some.injEq] at hd; exact ⟨0, by decide, by omega⟩
  · split at hd
    · split at hd
      · cases hnh : nextHist6Fast ((q - 5) / 5) ((q - 5) % 5 + 1) with
        | none => rw [hnh] at hd; simp at hd
        | some h' =>
          rw [hnh] at hd; simp only [Option.some.injEq] at hd
          unfold nextHist6Fast at hnh
          split at hnh
          · dsimp only at hnh; split at hnh
            · simp only [Option.some.injEq] at hnh; exact ⟨h', by omega, hd.symm⟩
            · simp at hnh
          · simp at hnh
      · simp at hd
    · simp at hd

private theorem run6_false_steps (k : Nat → Bool) (h : Nat) (hh : h < 59) :
    ∀ (s j : Nat), s ≤ 4 →
      run6 1 k 5 j = some (5 + 5 * h) →
      (∀ r, r < s → k (j + r) = false) →
      run6 1 k 5 (j + s) = some (5 + 5 * h + s)
  | 0, j, _, hj, _ => by simpa using hj
  | s + 1, j, hs, hj, hf => by
    have ih := run6_false_steps k h hh s j (by omega) hj (fun r hr => hf r (by omega))
    rw [show j + (s + 1) = (j + s) + 1 by omega, run6_succ, ih, Option.bind_some, hf s (by omega)]
    unfold delta6
    have hge5 : ¬ (5 + 5 * h + s < 5) := by omega
    have hlt300 : 5 + 5 * h + s < 300 := by omega
    have hmod : (5 + 5 * h + s - 5) % 5 = s := by omega
    simp only [beq_self_eq_true, ↓reduceIte, hge5, hlt300, Bool.false_eq_true, hmod, show s < 4 by omega]
    rfl

private theorem run6_one_gap (k : Nat → Bool) {h g j : Nat}
    (hh : h < 59) (hg2 : 2 ≤ g) (hg5 : g ≤ 5)
    (hj : run6 1 k 5 j = some (5 + 5 * h))
    (hfalse : ∀ r, r < g - 1 → k (j + r) = false)
    (htrue : k (j + (g - 1)) = true) :
    run6 1 k 5 (j + g) = (nextHist6Fast h g).map (fun h' => 5 + 5 * h') := by
  have hpre := run6_false_steps k h hh (g - 1) j (by omega) hj hfalse
  rw [show j + g = (j + (g - 1)) + 1 by omega, run6_succ, hpre, Option.bind_some, htrue]
  unfold delta6
  have hge5 : ¬ (5 + 5 * h + (g - 1) < 5) := by omega
  have hlt300 : 5 + 5 * h + (g - 1) < 300 := by omega
  have hdiv : (5 + 5 * h + (g - 1) - 5) / 5 = h := by omega
  have hmod : (5 + 5 * h + (g - 1) - 5) % 5 = g - 1 := by omega
  simp only [beq_self_eq_true, ↓reduceIte, hge5, hlt300, hdiv, hmod,
    show 1 ≤ g - 1 by omega, show g - 1 + 1 = g by omega]
  cases nextHist6Fast h g <;> rfl

private theorem gapWord_getD_zero (gs : List Nat) : (gapWord gs).getD 0 false = true := by
  cases gs <;> rfl

private theorem gapWord_cons_getD (g : Nat) (gs : List Nat) (hg : 2 ≤ g) :
    (∀ r, r < g - 1 → (gapWord (g :: gs)).getD (r + 1) false = false) ∧
    (gapWord (g :: gs)).getD g false = true ∧
    (∀ i, i < (gapWord gs).length → (gapWord (g :: gs)).getD (g + i) false = (gapWord gs).getD i false) := by
  have hcons : gapWord (g :: gs) = (true :: List.replicate (g - 1) false) ++ gapWord gs := rfl
  rw [hcons]
  simp only [List.getD_eq_getElem?_getD]
  have hl : (true :: List.replicate (g - 1) false).length = g := by simp; omega
  refine ⟨fun r hr => ?_, ?_, fun i _ => ?_⟩
  · rw [List.getElem?_append_left (by omega)]
    simp [hr]
  · rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
    exact gapWord_getD_zero gs
  · rw [List.getElem?_append_right (by omega), hl, show g + i - g = i by omega]

private theorem nextHist6Fast_lt {h g h' : Nat} (heq : nextHist6Fast h g = some h') : h' < 59 := by
  unfold nextHist6Fast at heq
  split at heq
  · dsimp only at heq; split at heq
    · simp only [Option.some.injEq] at heq; omega
    · simp at heq
  · simp at heq

private theorem run6_gapWord_list (b : Nat → Bool) :
    ∀ (gs : List Nat) (h j : Nat),
      h < 59 →
      gs.all (fun g => decide (2 ≤ g) && decide (g ≤ 5)) = true →
      run6 1 (fun i => kickOfLeft b (i + 1)) 5 j = some (5 + 5 * h) →
      Reads (kickOfLeft b) j (gapWord gs) →
      run6 1 (fun i => kickOfLeft b (i + 1)) 5 (j + gapSumList gs) =
        (runHist6 h gs).map (fun h' => 5 + 5 * h')
  | [], h, j, _, _, hj, _ => by simpa [gapSumList, runHist6] using hj
  | g :: gs, h, j, hh, hall, hj, hreads => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨hg2, hg5⟩, hall_gs⟩ := hall
    have hlen_gs := gapWord_len_eq gs (List.all_eq_true.mpr fun x hx => by
      have := List.all_eq_true.mp hall_gs x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact decide_eq_true this.1)
    have hlen_all := gapWord_len_eq (g :: gs) (List.all_eq_true.mpr fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact decide_eq_true hg2
      · have := List.all_eq_true.mp hall_gs x hx'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact decide_eq_true this.1)
    obtain ⟨hget_f, hget_t, hget_tail⟩ := gapWord_cons_getD g gs hg2
    have hstep := run6_one_gap (fun i => kickOfLeft b (i + 1)) hh hg2 hg5 hj
      (fun r hr => by
        have := hreads (r + 1) (by simp only [hlen_all, gapSumList]; omega)
        rw [show j + r + 1 = j + (r + 1) by omega]
        exact this.trans (hget_f r hr))
      (by
        have := hreads g (by simp only [hlen_all, gapSumList]; omega)
        rw [show j + (g - 1) + 1 = j + g by omega]
        exact this.trans hget_t)
    simp only [gapSumList, runHist6]
    rw [show j + (g + gapSumList gs) = (j + g) + gapSumList gs by omega]
    cases hnh : nextHist6Fast h g with
    | none =>
      rw [hnh, Option.map_none] at hstep
      simp only [Option.bind_none, Option.map_none]
      have hnone : ∀ d, run6 1 (fun i => kickOfLeft b (i + 1)) 5 (j + g + d) = none := by
        intro d
        induction d with
        | zero => simpa using hstep
        | succ d ih =>
          rw [show j + g + (d + 1) = (j + g + d) + 1 by omega, run6_succ, ih]
          rfl
      exact hnone (gapSumList gs)
    | some h1 =>
      rw [hnh, Option.map_some] at hstep
      simp only [Option.bind_some]
      have hreads_gs : Reads (kickOfLeft b) (j + g) (gapWord gs) := by
        intro i hi
        have := hreads (g + i) (by simp only [hlen_all, gapSumList] at *; omega)
        rw [show j + g + i = j + (g + i) by omega]
        exact this.trans (hget_tail i hi)
      exact run6_gapWord_list b gs h1 (j + g) (nextHist6Fast_lt hnh) hall_gs hstep hreads_gs

/-- General forbidden-word avoidance for `GE6Exact`: any gap word `gs` over `{2, 3, 4, 5}` rejected
by `runHist6` from every `h < 59` is avoided by every `GE6Exact` trace. -/
theorem GE6Exact_avoids_gapWord {gs : List Nat}
    (hall : gs.all (fun g => decide (2 ≤ g) && decide (g ≤ 5)) = true)
    (hforb : allBelow20 (fun h => (runHist6 h gs).isNone) 59 = true)
    {b : Nat → Bool} {m : Nat} (hge : GE6Exact b m) :
    AvoidsWordBefore b m (gapWord gs) := by
  intro j hj hreads
  have hlen := gapWord_len_eq gs (List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp hall x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact decide_eq_true this.1)
  have hj_lt : j < m := by omega
  have his_j := hge.2 j hj_lt
  have hpk : ∃ h, h < 59 ∧ run6 1 (fun i => kickOfLeft b (i + 1)) 5 j = some (5 + 5 * h) := by
    cases j with
    | zero => exact ⟨0, by decide, rfl⟩
    | succ j' =>
      have hk0 : kickOfLeft b (j' + 1) = true := by
        have h0 := hreads 0 (by omega)
        rw [Nat.add_zero, gapWord_getD_zero] at h0
        exact h0
      cases hr : run6 1 (fun i => kickOfLeft b (i + 1)) 5 (j' + 1) with
      | none => rw [hr] at his_j; simp at his_j
      | some q =>
        have hr' := hr
        rw [run6_succ] at hr'
        cases hrp : run6 1 (fun i => kickOfLeft b (i + 1)) 5 j' with
        | none => rw [hrp] at hr'; simp at hr'
        | some q0 =>
          rw [hrp, Option.bind_some, hk0] at hr'
          obtain ⟨h, hh, rfl⟩ := delta6_true_postkick hr'
          exact ⟨h, hh, rfl⟩
  obtain ⟨h, hh, hrun_j⟩ := hpk
  have hend := run6_gapWord_list b gs h j hh hall hrun_j hreads
  have hnone := allBelow20_at hforb hh
  cases hrh : runHist6 h gs with
  | some _ => rw [hrh] at hnone; simp at hnone
  | none =>
    rw [hrh, Option.map_none] at hend
    have his_end := hge.2 (j + gapSumList gs) (by omega)
    rw [hend] at his_end
    simp at his_end

private theorem ge6ForbiddenWords_all_check :
    ge6ForbiddenWords.all (fun gs =>
      gs.all (fun g => decide (2 ≤ g) && decide (g ≤ 5)) &&
      allBelow20 (fun h => (runHist6 h gs).isNone) 59) = true := by
  decide +kernel

/-- Every `GE6Exact` trace avoids all 40 minimal forbidden gap words of length `3..6`
(`4` triples, `4` quadruples, `7` quintuples, `25` sextuples). -/
theorem GE6Exact_avoids_ge6ForbiddenWords {b : Nat → Bool} {m : Nat} (hge : GE6Exact b m) :
    ∀ gs ∈ ge6ForbiddenWords, AvoidsWordBefore b m (gapWord gs) := by
  intro gs hmem
  have hc := List.all_eq_true.mp ge6ForbiddenWords_all_check gs hmem
  simp only [Bool.and_eq_true] at hc
  exact GE6Exact_avoids_gapWord hc.1 hc.2 hge

/-! ### Section 2: Exact Inclusion `GE6Exact ⊆ GE2TwentyThreeWords ⊆ GE2` and Strictness Witness -/

/-- Packed last-gap index (`0` for empty history, `g - 1 ∈ 1..4` for last gap `g ∈ 2..5`) for each
of the `59` states of `nextHist6Fast`. -/
def lastGapIdx6Packed : Nat := 0x44412142444242211242444424242442412123214242214214424143210

def lastGapIdx6 (h : Nat) : Nat := (lastGapIdx6Packed >>> (4 * h)) % 16

private theorem lastGapIdx6_sim_raw :
    allBelow20 (fun h =>
      let lg := lastGapIdx6 h
      decide (lg ≤ 4) &&
      ([2, 3, 4, 5] : List Nat).all (fun g =>
        match nextHist6Fast h g with
        | none => true
        | some h' => (lastGapIdx6 h' == g - 1) && (lg == 0 || pairOK 1 (lg + 1) g))) 59 = true := by
  decide +kernel

private theorem run6_to_E2_state (b : Nat → Bool) :
    ∀ j h s, h < 59 → s < 5 →
      run6 1 (fun i => kickOfLeft b (i + 1)) 5 j = some (5 + 5 * h + s) →
      run 1 (fun t => t % 2 == 0 && !b t) 10 (2 * j) = some (10 + 10 * lastGapIdx6 h + 2 * s)
  | 0, h, s, _, _, hr => by
    simp only [run6, Option.some.injEq] at hr
    have hh : h = 0 := by omega
    have hs : s = 0 := by omega
    subst hh; subst hs
    have h0 : lastGapIdx6 0 = 0 := rfl
    simp [run, h0]
  | j + 1, h', s', hh', hs', hr => by
    rw [run6_succ] at hr
    cases hrj : run6 1 (fun i => kickOfLeft b (i + 1)) 5 j with
    | none => rw [hrj] at hr; simp at hr
    | some q =>
      rw [hrj, Option.bind_some] at hr
      -- Note q >= 5 and q < 300 because run6 starts at 5 and never drops below 5
      have hq_ge5 : 5 ≤ q ∧ q < 300 := by
        have hstep5 : ∀ n q0, run6 1 (fun i => kickOfLeft b (i + 1)) 5 n = some q0 → 5 ≤ q0 ∧ q0 < 300 := by
          intro n
          induction n with
          | zero => intro q0 h0; simp only [run6, Option.some.injEq] at h0; omega
          | succ n ih =>
            intro q1 h1
            rw [run6_succ] at h1
            cases hp : run6 1 (fun i => kickOfLeft b (i + 1)) 5 n with
            | none => rw [hp] at h1; simp at h1
            | some qp =>
              rw [hp, Option.bind_some] at h1
              obtain ⟨hge, hlt⟩ := ih qp hp
              refine ⟨?_, delta6_lt_300 h1⟩
              unfold delta6 at h1
              simp only [beq_self_eq_true, ↓reduceIte, show ¬ (qp < 5) by omega, hlt] at h1
              cases hk : kickOfLeft b (n + 1) <;> rw [hk] at h1
              · simp only [Bool.false_eq_true, ↓reduceIte] at h1
                split at h1
                · simp only [Option.some.injEq] at h1; omega
                · simp at h1
              · simp only [↓reduceIte] at h1
                split at h1
                · cases hnh : nextHist6Fast ((qp - 5) / 5) ((qp - 5) % 5 + 1) with
                  | none => rw [hnh] at h1; simp at h1
                  | some hn => rw [hnh] at h1; simp only [Option.some.injEq] at h1; omega
                · simp at h1
        exact hstep5 j q hrj
      let h := (q - 5) / 5
      let s := (q - 5) % 5
      have hh : h < 59 := by dsimp [h]; omega
      have hs : s < 5 := by dsimp [s]; omega
      have hq_eq : q = 5 + 5 * h + s := by dsimp [h, s]; omega
      rw [hq_eq] at hrj
      have ih := run6_to_E2_state b j h s hh hs hrj
      have hlg_row := allBelow20_at lastGapIdx6_sim_raw hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlg_row
      have hlg_le : lastGapIdx6 h ≤ 4 := hlg_row.1
      -- Advance E2 by odd tick 2*j + 1 (always k = false)
      have hodd : run 1 (fun t => t % 2 == 0 && !b t) 10 (2 * j + 1) =
          some (10 + 10 * lastGapIdx6 h + 2 * s + 1) := by
        rw [run_succ, ih, Option.bind_some]
        have hmod2 : ((2 * j + 1) % 2 == 0) = false := by
          have : (2 * j + 1) % 2 = 1 := by omega
          rw [this]; rfl
        simp only [hmod2, Bool.false_and]
        unfold delta
        simp only [show ¬ (10 + 10 * lastGapIdx6 h + 2 * s < 10) by omega,
          show 10 + 10 * lastGapIdx6 h + 2 * s < 60 by omega,
          Bool.false_eq_true, ↓reduceIte,
          show (10 + 10 * lastGapIdx6 h + 2 * s - 10) % 10 = 2 * s by omega,
          show 2 * s < 9 by omega]
      -- Now advance E2 by even tick 2*(j + 1)
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, run_succ, hodd, Option.bind_some]
      have hev2 : ((2 * j + 1 + 1) % 2 == 0) = true := by
        have : (2 * j + 1 + 1) % 2 = 0 := by omega
        rw [this]; rfl
      simp only [hev2, Bool.true_and]
      have hkick_eq : (!b (2 * j + 1 + 1)) = kickOfLeft b (j + 1) := by
        unfold kickOfLeft
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      rw [hkick_eq]
      unfold delta6 at hr
      simp only [beq_self_eq_true, ↓reduceIte, show ¬ (q < 5) by omega, hq_ge5.2] at hr
      cases hk : kickOfLeft b (j + 1)
      · rw [hk] at hr
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        split at hr
        · rename_i hs_lt4
          simp only [Option.some.injEq] at hr
          have hh_eq : h' = h := by dsimp [h, s] at hr ⊢; omega
          have hs_eq : s' = s + 1 := by dsimp [h, s] at hr ⊢; omega
          subst hh_eq; subst hs_eq
          unfold delta
          simp only [show ¬ (10 + 10 * lastGapIdx6 h + 2 * s + 1 < 10) by omega,
            show 10 + 10 * lastGapIdx6 h + 2 * s + 1 < 60 by omega,
            Bool.false_eq_true, ↓reduceIte,
            show (10 + 10 * lastGapIdx6 h + 2 * s + 1 - 10) % 10 = 2 * s + 1 by omega,
            show 2 * s + 1 < 9 by omega]
          rfl
        · simp at hr
      · rw [hk] at hr
        simp only [↓reduceIte] at hr
        split at hr
        · rename_i hs_ge1
          cases hnh : nextHist6Fast h (s + 1) with
          | none => rw [hnh] at hr; simp at hr
          | some h2 =>
            rw [hnh] at hr
            simp only [Option.some.injEq] at hr
            have hh_eq : h' = h2 := by omega
            have hs_eq : s' = 0 := by omega
            subst hh_eq; subst hs_eq
            have hg_mem : s + 1 ∈ ([2, 3, 4, 5] : List Nat) := by
              have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
              rcases this with hs1 | hs1 | hs1 | hs1 <;> rw [hs1] <;> simp
            have hchk := List.all_eq_true.mp hlg_row.2 (s + 1) hg_mem
            rw [hnh] at hchk
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            have hgap_ok : gapOK 1 (s + 1) = true := by
              have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
              rcases this with hs1 | hs1 | hs1 | hs1 <;> rw [hs1] <;> rfl
            unfold delta
            have hrem : (10 + 10 * lastGapIdx6 h + 2 * s + 1 - 10) % 10 = 2 * s + 1 := by omega
            have hdiv : (10 + 10 * lastGapIdx6 h + 2 * s + 1 - 10) / 10 = lastGapIdx6 h := by omega
            have hg_calc : (2 * s + 1 + 1) / 2 = s + 1 := by omega
            have hodd_s : ((2 * s + 1) % 2 == 1) = true := by
              have hm : (2 * s + 1) % 2 = 1 := by omega
              rw [hm]; rfl
            simp only [show ¬ (10 + 10 * lastGapIdx6 h + 2 * s + 1 < 10) by omega,
              show 10 + 10 * lastGapIdx6 h + 2 * s + 1 < 60 by omega,
              ↓reduceIte, hrem, hdiv, hg_calc, hodd_s,
              show decide (3 ≤ 2 * s + 1) = true from decide_eq_true (by omega),
              Bool.and_self, hgap_ok, hchk.2]
            congr 1; rw [hchk.1]; omega
        · simp at hr

/-- `GE6Exact` implies `GE2`. -/
theorem GE6Exact_imp_GE2 {b : Nat → Bool} {m : Nat} (h : GE6Exact b m) : GE2 b m := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hq : ∃ q, run6 1 (fun i => kickOfLeft b (i + 1)) 5 (j / 2) = some q ∧ 5 ≤ q ∧ q < 300 := by
    have his := h.2 (j / 2) (by omega)
    cases hr : run6 1 (fun i => kickOfLeft b (i + 1)) 5 (j / 2) with
    | none => rw [hr] at his; simp at his
    | some q =>
      have hge5 : ∀ n q0, run6 1 (fun i => kickOfLeft b (i + 1)) 5 n = some q0 → 5 ≤ q0 ∧ q0 < 300 := by
        intro n
        induction n with
        | zero => intro q0 h0; simp only [run6, Option.some.injEq] at h0; omega
        | succ n ih =>
          intro q1 h1
          rw [run6_succ] at h1
          cases hp : run6 1 (fun i => kickOfLeft b (i + 1)) 5 n with
          | none => rw [hp] at h1; simp at h1
          | some qp =>
            rw [hp, Option.bind_some] at h1
            obtain ⟨hlo, hhi⟩ := ih qp hp
            refine ⟨?_, delta6_lt_300 h1⟩
            unfold delta6 at h1
            simp only [beq_self_eq_true, ↓reduceIte, show ¬ (qp < 5) by omega, hhi] at h1
            cases hk : kickOfLeft b (n + 1) <;> rw [hk] at h1
            · simp only [Bool.false_eq_true, ↓reduceIte] at h1
              split at h1
              · simp only [Option.some.injEq] at h1; omega
              · simp at h1
            · simp only [↓reduceIte] at h1
              split at h1
              · cases hnh : nextHist6Fast ((qp - 5) / 5) ((qp - 5) % 5 + 1) with
                | none => rw [hnh] at h1; simp at h1
                | some hn => rw [hnh] at h1; simp only [Option.some.injEq] at h1; omega
              · simp at h1
      exact ⟨q, rfl, hge5 (j / 2) q hr⟩
  obtain ⟨q, hrq, hq5, hq300⟩ := hq
  let h0 := (q - 5) / 5
  let s0 := (q - 5) % 5
  have hrun_ev := run6_to_E2_state b (j / 2) h0 s0 (by dsimp [h0]; omega) (by dsimp [s0]; omega)
    (by rw [show 5 + 5 * h0 + s0 = q by dsimp [h0, s0]; omega]; exact hrq)
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · rw [show j = 2 * (j / 2) by omega, hrun_ev]; rfl
  · have hlg_row := allBelow20_at lastGapIdx6_sim_raw (show h0 < 59 by dsimp [h0]; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlg_row
    rw [show j = 2 * (j / 2) + 1 by omega, run_succ, hrun_ev, Option.bind_some]
    have hmod2 : ((2 * (j / 2) + 1) % 2 == 0) = false := by
      have : (2 * (j / 2) + 1) % 2 = 1 := by omega
      rw [this]; rfl
    simp only [hmod2, Bool.false_and]
    unfold delta
    simp only [show ¬ (10 + 10 * lastGapIdx6 h0 + 2 * s0 < 10) by omega,
      show 10 + 10 * lastGapIdx6 h0 + 2 * s0 < 60 by dsimp [s0]; omega,
      Bool.false_eq_true, ↓reduceIte,
      show (10 + 10 * lastGapIdx6 h0 + 2 * s0 - 10) % 10 = 2 * s0 by dsimp [s0]; omega,
      show 2 * s0 < 9 by dsimp [s0]; omega]
    rfl

private def twentyThreeGapLists : List (List Nat) := [
  [2, 2, 5], [3, 5, 2], [2, 5, 5, 2], [4, 5, 2, 4], [2, 5, 5, 3],
  [2, 5, 2, 5, 5], [5, 5, 5, 2, 4], [3, 3, 5, 5, 2], [2, 5, 5, 5, 2], [2, 5, 5, 3, 3],
  [2, 2, 4, 5, 5], [2, 4, 5, 5, 3], [2, 4, 5, 5, 5], [4, 5, 5, 3, 5],
  [2, 5, 2, 5, 2, 2], [2, 5, 2, 5, 2, 4], [2, 5, 2, 5, 3, 5], [3, 5, 3, 5, 5, 2],
  [5, 5, 2, 4, 5, 3], [3, 3, 5, 5, 5, 2], [4, 5, 5, 2, 5, 5], [2, 5, 5, 5, 5, 2],
  [2, 5, 5, 5, 5, 3]
]

private theorem twentyThreeGapLists_eq :
    twentyThreeGapLists.map gapWord = twentyThreeExcludedGapWords := rfl

private theorem twentyThreeGapLists_forb_check :
    twentyThreeGapLists.all (fun gs =>
      gs.all (fun g => decide (2 ≤ g) && decide (g ≤ 5)) &&
      allBelow20 (fun h => (runHist6 h gs).isNone) 59) = true := by
  decide +kernel

/-- `GE6Exact` subsumes `Rule30PeriodTwoQuintupleExclusions.GE2TwentyThreeWords`. -/
theorem GE6Exact_imp_GE2TwentyThreeWords {b : Nat → Bool} {m : Nat} (h : GE6Exact b m) :
    GE2TwentyThreeWords b m := by
  refine ⟨GE6Exact_imp_GE2 h, fun w hw => ?_⟩
  rw [← twentyThreeGapLists_eq] at hw
  obtain ⟨gs, hmem, rfl⟩ := List.mem_map.mp hw
  have hc := List.all_eq_true.mp twentyThreeGapLists_forb_check gs hmem
  simp only [Bool.and_eq_true] at hc
  exact GE6Exact_avoids_gapWord hc.1 hc.2 h

/-- Explicit 42-periodic pure-`{3, 5}` left trace realizing repeating gaps `[3, 5, 5, 3, 5]`:
white at even ticks `2 * j` with `j % 21 ∈ {0, 3, 8, 13, 16}`, black at all other ticks. -/
def sepTrace35535 (t : Nat) : Bool :=
  if t % 2 == 1 then true
  else
    let r := (t / 2) % 21
    !(r == 0 || r == 3 || r == 8 || r == 13 || r == 16)

private theorem sepTrace35535_periodic (t : Nat) : sepTrace35535 (t + 42) = sepTrace35535 t := by
  unfold sepTrace35535
  have h1 : (t + 42) % 2 = t % 2 := by omega
  have h2 : ((t + 42) / 2) % 21 = (t / 2) % 21 := by
    have : (t + 42) / 2 = t / 2 + 21 := by omega
    rw [this, Nat.add_mod_right]
  rw [h1, h2]

private theorem sepTrace35535_kick_periodic (j : Nat) :
    kickOfLeft sepTrace35535 (j + 21) = kickOfLeft sepTrace35535 j := by
  unfold kickOfLeft
  rw [show 2 * (j + 21) = 2 * j + 42 by omega, sepTrace35535_periodic]

private theorem sepTrace35535_kick_mod (j : Nat) :
    kickOfLeft sepTrace35535 j = kickOfLeft sepTrace35535 (j % 21) := by
  have hd := Nat.div_add_mod j 21
  have hmul : ∀ q r, kickOfLeft sepTrace35535 (21 * q + r) = kickOfLeft sepTrace35535 r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show 21 * (q + 1) + r = (21 * q + r) + 21 by omega, sepTrace35535_kick_periodic, ih]
  conv => lhs; rw [← hd]
  exact hmul (j / 21) (j % 21)

private theorem sepTrace35535_gvalid_check :
    (!sepTrace35535 0) &&
    allBelow20 (fun j => sepTrace35535 (2 * j + 1)) 21 &&
    allBelow20 (fun j => sepTrace35535 (2 * j) || sepTrace35535 (2 * j + 2)) 21 = true := by
  decide +kernel

private theorem sepTrace35535_e2_period_check :
    allBelow20 (fun j => (run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 j).isSome) 52 &&
    (run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 52 ==
      run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 10) = true := by
  decide +kernel

private theorem sepTrace35535_avoids23_check :
    twentyThreeExcludedGapWords.all (fun w =>
      allBelow20 (fun r =>
        (List.range w.length).any (fun i => kickOfLeft sepTrace35535 (r + i) != w.getD i false)) 21) = true := by
  decide +kernel

private theorem sepTrace35535_fails_GE6Exact_21 :
    (run6 1 (fun i => kickOfLeft sepTrace35535 (i + 1)) 5 21).isSome = false := by
  decide +kernel

private theorem run_add_42_sepTrace (n : Nat) :
    run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 (10 + n + 42) =
    run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 (10 + n) := by
  induction n with
  | zero =>
    have hc := sepTrace35535_e2_period_check
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simpa using hc.2
  | succ n ih =>
    have h1 : 10 + (n + 1) + 42 = (10 + n + 42) + 1 := by omega
    have h2 : 10 + (n + 1) = (10 + n) + 1 := by omega
    conv => lhs; rw [h1, run_succ]
    conv => rhs; rw [h2, run_succ]
    rw [ih]
    have hstep : ((10 + n + 42 + 1) % 2 == 0 && !sepTrace35535 (10 + n + 42 + 1)) =
        ((10 + n + 1) % 2 == 0 && !sepTrace35535 (10 + n + 1)) := by
      have hm : (10 + n + 42 + 1) % 2 = (10 + n + 1) % 2 := by omega
      rw [hm, show 10 + n + 42 + 1 = (10 + n + 1) + 42 by omega, sepTrace35535_periodic]
    rw [hstep]

/-- Strict containment `GE6Exact ⊊ GE2TwentyThreeWords`: the 42-periodic pure-`{3, 5}` trace
`sepTrace35535` (repeating `[3, 5, 5, 3, 5]`) lies in `GE2TwentyThreeWords` at every horizon `m`,
yet fails `GE6Exact` at horizon `m = 22`. -/
theorem strict_refinement_GE6Exact_lt_GE2TwentyThreeWords :
    (∀ m, GE2TwentyThreeWords sepTrace35535 m) ∧ ¬ GE6Exact sepTrace35535 22 := by
  constructor
  · intro m
    have hg_chk := sepTrace35535_gvalid_check
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg_chk
    have he2_chk := sepTrace35535_e2_period_check
    simp only [Bool.and_eq_true] at he2_chk
    have he2_all : ∀ j, (run 1 (fun t => t % 2 == 0 && !sepTrace35535 t) 10 j).isSome = true := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases hlt : j < 52
        · exact allBelow20_at he2_chk.1 hlt
        · have heq := run_add_42_sepTrace (j - 52)
          rw [show 10 + (j - 52) + 42 = j by omega] at heq
          rw [heq]
          exact ih (10 + (j - 52)) (by omega)
    refine ⟨⟨⟨fun _ => hg_chk.1.1, fun j _ => ?_, fun j _ => ?_⟩, fun j _ => he2_all j⟩, ?_⟩
    · have hmod := allBelow20_at hg_chk.1.2 (Nat.mod_lt j (by decide : 0 < 21))
      have hp : sepTrace35535 (2 * j + 1) = sepTrace35535 (2 * (j % 21) + 1) := by
        unfold sepTrace35535; simp [show (2 * j + 1) % 2 = 1 by omega, show (2 * (j % 21) + 1) % 2 = 1 by omega]
      rw [hp]; exact hmod
    · have hmod := allBelow20_at hg_chk.2 (Nat.mod_lt j (by decide : 0 < 21))
      have hp1 : sepTrace35535 (2 * j) = sepTrace35535 (2 * (j % 21)) := by
        have hk := sepTrace35535_kick_mod j
        unfold kickOfLeft at hk
        cases ha : sepTrace35535 (2 * j) <;> cases hb : sepTrace35535 (2 * (j % 21)) <;>
          rw [ha, hb] at hk <;> cases hk <;> rfl
      have hp2 : sepTrace35535 (2 * j + 2) = sepTrace35535 (2 * (j % 21) + 2) := by
        have hk1 := sepTrace35535_kick_mod (j + 1)
        have hk2 := sepTrace35535_kick_mod (j % 21 + 1)
        have hmod_eq : (j + 1) % 21 = (j % 21 + 1) % 21 := by omega
        rw [hmod_eq, ← hk2] at hk1
        unfold kickOfLeft at hk1
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, show 2 * (j % 21 + 1) = 2 * (j % 21) + 2 by omega] at hk1
        cases ha : sepTrace35535 (2 * j + 2) <;> cases hb : sepTrace35535 (2 * (j % 21) + 2) <;>
          rw [ha, hb] at hk1 <;> cases hk1 <;> rfl
      rw [hp1, hp2]; exact hmod
    · intro w hw j _ hr
      have hw_chk := List.all_eq_true.mp sepTrace35535_avoids23_check w hw
      have hr_chk := allBelow20_at hw_chk (Nat.mod_lt j (by decide : 0 < 21))
      obtain ⟨i, hi_mem, hne⟩ := List.any_eq_true.mp hr_chk
      have hi_lt : i < w.length := List.mem_range.mp hi_mem
      have h1 := hr i hi_lt
      have h2 : kickOfLeft sepTrace35535 (j + i) = kickOfLeft sepTrace35535 (j % 21 + i) := by
        rw [sepTrace35535_kick_mod (j + i), sepTrace35535_kick_mod (j % 21 + i)]
        congr 1; omega
      rw [h2] at h1
      rw [h1] at hne
      simp at hne
  · intro ⟨_, hr⟩
    have h21 := hr 21 (by decide)
    rw [sepTrace35535_fails_GE6Exact_21] at h21
    exact Bool.noConfusion h21

/-! ### Section 3: Exact Bridge from `AltFrom T` to Width-20 `stepRel20` -/

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_succ_eq (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem shift1_eq_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem shiftL1_eq_mul2 (a : Nat) : (a <<< 1) = a * 2 := by
  rw [Nat.shiftLeft_eq]

private theorem shiftR1_eq_div2 (a : Nat) : (a >>> 1) = a / 2 := by
  rw [Nat.shiftRight_eq_div_pow]

private theorem encOddW_lt : ∀ (w : Nat) (row : Nat → Bool), encOddW w row < 2 ^ w
  | 0, _ => Nat.zero_lt_one
  | w + 1, row => by
    dsimp [encOddW]
    have ih := encOddW_lt w (fun p => row (p + 1))
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ']
    cases row 1 <;> simp <;> omega

private theorem testBit_encOddW : ∀ (w : Nat) (row : Nat → Bool) (i : Nat),
    (encOddW w row).testBit i = (decide (i < w) && row (i + 1))
  | 0, _, _ => by simp [encOddW]
  | w + 1, row, 0 => by dsimp [encOddW]; rw [testBit_zero_eq]; cases row 1 <;> simp
  | w + 1, row, i + 1 => by
    dsimp [encOddW]
    rw [testBit_succ_eq]
    have hdiv : ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) / 2 =
        encOddW w (fun p => row (p + 1)) := by
      cases row 1 with
      | false => simp
      | true => simp; omega
    rw [hdiv, testBit_encOddW w]
    by_cases h : i < w <;> simp [h, show (i + 1 < w + 1) ↔ i < w by omega]

private theorem encOddW_succ_right : ∀ (w : Nat) (row : Nat → Bool),
    encOddW (w + 1) row = encOddW w row + (if row (w + 1) then 2 ^ w else 0)
  | 0, row => by simp [encOddW]
  | w + 1, row => by
    change (if row 1 then 1 else 0) + 2 * encOddW (w + 1) (fun p => row (p + 1)) =
      ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) +
        (if row (w + 1 + 1) then 2 ^ (w + 1) else 0)
    rw [encOddW_succ_right w (fun p => row (p + 1)), Nat.pow_succ']
    cases row 1 <;> cases row (w + 1 + 1) <;> simp <;> omega

private theorem testBit_zero_of_lt_pow2 {a w i : Nat} (ha : a < 2 ^ w) (hi : w ≤ i) :
    a.testBit i = false := by
  have hm : a % 2 ^ w = a := Nat.mod_eq_of_lt ha
  rw [← hm, Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr hi]

private theorem encOddW_drv_step2_20 (R : Nat → Bool) (t : Nat) (ht : t % 2 = 1) :
    encOddW 20 (drv altCol R (t + 2)) =
      oddDstepW 20 (encOddW 20 (drv altCol R t))
        (drv altCol R t 21) (drv altCol R t 22) := by
  let u := encOddW 20 (drv altCol R t)
  let x1 := drv altCol R t 21
  let x2 := drv altCol R t 22
  let full := u + (if x1 then 1 <<< 20 else 0) + (if x2 then 1 <<< 21 else 0)
  have hfull_eq : full = encOddW 22 (drv altCol R t) := by
    dsimp only [full, u, x1, x2]
    rw [shift1_eq_pow, shift1_eq_pow,
        encOddW_succ_right 21 (drv altCol R t),
        encOddW_succ_right 20 (drv altCol R t)]
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< 21)
  have hev_eq : ev = encOddW 21 (drv altCol R (t + 1)) := by
    have he1 : ev < 2 ^ 21 := by dsimp only [ev]; rw [shift1_eq_pow]; exact Nat.mod_lt _ (by decide)
    have he2 : encOddW 21 (drv altCol R (t + 1)) < 2 ^ 21 := encOddW_lt 21 _
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 21
    · dsimp only [ev]
      rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hfull_eq,
          Nat.testBit_mod_two_pow, testBit_encOddW]
      simp only [hi, decide_true, Bool.true_and]
      change (Nat.xor _ _).testBit i = bne (drv altCol R t i) (drv altCol R t (i + 1) || drv altCol R t (i + 2))
      rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
      congr 1
      · cases i with
        | zero =>
          rw [testBit_zero_eq, drv_col0]
          have ha : altCol t = false := by unfold altCol; simp [ht]
          rw [ha]; simp
        | succ j =>
          rw [testBit_succ_eq, show (encOddW 22 (drv altCol R t) * 2) / 2 =
              encOddW 22 (drv altCol R t) by omega]
          have he := testBit_encOddW 22 (drv altCol R t) j
          simp only [show j < 22 by omega, decide_true, Bool.true_and] at he
          exact he
      · congr 1
        · have he := testBit_encOddW 22 (drv altCol R t) i
          simp only [show i < 22 by omega, decide_true, Bool.true_and] at he
          exact he
        · have he := testBit_encOddW 22 (drv altCol R t) (i + 1)
          simp only [show i + 1 < 22 by omega, decide_true, Bool.true_and] at he
          exact he
    · rw [testBit_zero_of_lt_pow2 he1 (by omega), testBit_zero_of_lt_pow2 he2 (by omega)]
  have h1 : encOddW 20 (drv altCol R (t + 2)) < 2 ^ 20 := encOddW_lt 20 _
  have h2 : oddDstepW 20 u x1 x2 < 2 ^ 20 := by
    unfold oddDstepW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 20
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    rw [show t + 2 = (t + 1) + 1 by omega]
    change bne (drv altCol R (t + 1) i) (drv altCol R (t + 1) (i + 1) || drv altCol R (t + 1) (i + 2)) =
      ((Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< 20)).testBit i
    rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hev_eq, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    congr 1
    · cases i with
      | zero =>
        rw [testBit_zero_eq, drv_col0]
        have ha : altCol (t + 1) = true := by unfold altCol; simp; omega
        rw [ha]; simp
      | succ j =>
        rw [testBit_succ_eq, show (encOddW 21 (drv altCol R (t + 1)) * 2 + 1) / 2 =
            encOddW 21 (drv altCol R (t + 1)) by omega]
        have he := testBit_encOddW 21 (drv altCol R (t + 1)) j
        simp only [show j < 21 by omega, decide_true, Bool.true_and] at he
        exact he.symm
    · congr 1
      · have he := testBit_encOddW 21 (drv altCol R (t + 1)) i
        simp only [show i < 21 by omega, decide_true, Bool.true_and] at he
        exact he.symm
      · have he := testBit_encOddW 21 (drv altCol R (t + 1)) (i + 1)
        simp only [show i + 1 < 21 by omega, decide_true, Bool.true_and] at he
        exact he.symm
  · rw [testBit_zero_of_lt_pow2 h1 (by omega), testBit_zero_of_lt_pow2 h2 (by omega)]

private theorem top4Lut20_sound (em2 em1 um2 um1 x1 x2 : Bool) :
    let ew1 := bne um2 (um1 || x1)
    let ew  := bne um1 (x1 || x2)
    let om2 := bne em2 (em1 || ew1)
    let om1 := bne em1 (ew1 || ew)
    let idx := (if em2 then 1 else 0) + 2 * (if em1 then 1 else 0) +
               4 * (if um2 then 1 else 0) + 8 * (if um1 then 1 else 0)
    let bit := (if om2 then 1 else 0) + 2 * (if om1 then 1 else 0)
    (Nat.land (Nat.shiftRight top4Lut20 (Nat.shiftLeft idx 2)) 15).testBit bit = true := by
  cases em2 <;> cases em1 <;> cases um2 <;> cases um1 <;> cases x1 <;> cases x2 <;> decide

private theorem two_bits_mod4 (n k : Nat) :
    (n >>> k) % 4 = (if n.testBit k then 1 else 0) + 2 * (if n.testBit (k + 1) then 1 else 0) := by
  rw [Nat.shiftRight_eq_div_pow, testBit_of_div_pow, testBit_of_div_pow, Nat.pow_succ,
      ← Nat.div_div_eq_div_mul]
  have hq4 : n / 2 ^ k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hr0 : n / 2 ^ k % 2 = (n / 2 ^ k % 4) % 2 := by omega
  have hr1 : n / 2 ^ k / 2 % 2 = (n / 2 ^ k % 4) / 2 % 2 := by omega
  rw [hr0, hr1]
  rcases (by omega : n / 2 ^ k % 4 = 0 ∨ n / 2 ^ k % 4 = 1 ∨ n / 2 ^ k % 4 = 2 ∨ n / 2 ^ k % 4 = 3) with
    h | h | h | h <;> rw [h] <;> decide

/-- Exact 3-branch soundness: for every width-20 state `u < 2^20` and outer odd-tick cells `x1, x2`,
`oddDstepW 20 u x1 x2` satisfies `stepRel20 u (oddDstepW 20 u x1 x2)`. -/
theorem oddDstepW20_stepRel20 {u : Nat} (hu : u < 1048576) (x1 x2 : Bool) :
    stepRel20 u (oddDstepW 20 u x1 x2) := by
  let full := u + (if x1 then 1 <<< 20 else 0) + (if x2 then 1 <<< 21 else 0)
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< 21)
  let v := oddDstepW 20 u x1 x2
  have hv_eq : v = (Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< 20) := rfl
  let ev0 := (Nat.xor (u <<< 1) (Nat.lor u (u >>> 1))) % (1 <<< 19)
  let v_lo := (Nat.xor ((ev0 <<< 1) + 1) (Nat.lor ev0 (ev0 >>> 1))) % (1 <<< 18)
  have hv_lt : v < 1048576 := by
    rw [hv_eq, shift1_eq_pow]; exact Nat.mod_lt _ (by decide)
  have hfull_bit : ∀ i, i < 22 →
      full.testBit i = if i < 20 then u.testBit i else if i = 20 then x1 else x2 := by
    intro i hi
    dsimp only [full]
    by_cases hlt : i < 20
    · simp only [hlt, ↓reduceIte]
      have hm1 := Nat.testBit_mod_two_pow (u + (if x1 then 2 ^ 20 else 0) + (if x2 then 2 ^ 21 else 0)) 20 i
      have hm2 := Nat.testBit_mod_two_pow u 20 i
      simp only [hlt, decide_true, Bool.true_and] at hm1 hm2
      rw [shift1_eq_pow, shift1_eq_pow, ← hm1, ← hm2]
      congr 1
      cases x1 <;> cases x2 <;> simp <;> omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq20 : i = 20
      · rw [heq20]; simp only [↓reduceIte]
        rw [testBit_of_div_pow, shift1_eq_pow, shift1_eq_pow]
        have hd : (u + (if x1 then 2 ^ 20 else 0) + (if x2 then 2 ^ 21 else 0)) / 2 ^ 20 =
            (if x1 then 1 else 0) + 2 * (if x2 then 1 else 0) := by
          cases x1 <;> cases x2 <;> simp <;> omega
        rw [hd]; cases x1 <;> cases x2 <;> decide
      · have hi21 : i = 21 := by omega
        rw [hi21]; simp only [show (21 : Nat) ≠ 20 by decide, ↓reduceIte]
        rw [testBit_of_div_pow, shift1_eq_pow, shift1_eq_pow]
        have hd : (u + (if x1 then 2 ^ 20 else 0) + (if x2 then 2 ^ 21 else 0)) / 2 ^ 21 =
            if x2 then 1 else 0 := by
          cases x1 <;> cases x2 <;> simp <;> omega
        rw [hd]; cases x2 <;> decide
  have hev_eq_ev0 : ∀ i, i < 19 → ev.testBit i = ev0.testBit i := by
    intro i hi
    dsimp only [ev, ev0]
    rw [shift1_eq_pow, shift1_eq_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [show i < 21 by omega, hi, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, shiftL1_eq_mul2, shiftR1_eq_div2,
        testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
        ← testBit_succ_eq, ← testBit_succ_eq]
    rw [hfull_bit i (by omega), hfull_bit (i + 1) (by omega)]
    simp only [show i < 20 by omega, show i + 1 < 20 by omega, ↓reduceIte]
    cases i with
    | zero => rw [testBit_zero_eq, testBit_zero_eq]; simp
    | succ j =>
      rw [testBit_succ_eq (full * 2) j, testBit_succ_eq (u * 2) j,
          show (full * 2) / 2 = full by omega, show (u * 2) / 2 = u by omega,
          hfull_bit j (by omega)]
      simp [show j < 20 by omega]
  have hv_lo_eq : v % (1 <<< 18) = v_lo := by
    rw [shift1_eq_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    dsimp only [v_lo]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 18
    · simp only [hi, decide_true, Bool.true_and]
      rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
      simp only [show i < 20 by omega, decide_true, Bool.true_and]
      rw [shiftL1_eq_mul2, shiftR1_eq_div2, shiftL1_eq_mul2, shiftR1_eq_div2,
          testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
          ← testBit_succ_eq, ← testBit_succ_eq,
          hev_eq_ev0 i (by omega), hev_eq_ev0 (i + 1) (by omega)]
      cases i with
      | zero => rw [testBit_zero_eq, testBit_zero_eq]; simp [show ∀ z, (z * 2 + 1) % 2 = 1 from fun _ => by omega]
      | succ j =>
        rw [testBit_succ_eq (ev * 2 + 1) j, testBit_succ_eq (ev0 * 2 + 1) j,
            show (ev * 2 + 1) / 2 = ev by omega, show (ev0 * 2 + 1) / 2 = ev0 by omega,
            hev_eq_ev0 j (by omega)]
    · simp [hi]
  have hev_19 : ev.testBit 19 = bne (u.testBit 18) (u.testBit 19 || x1) := by
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show (19 : Nat) < 21 by decide, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (full * 2).testBit 19 = full.testBit 18 := by
      rw [show (19 : Nat) = 18 + 1 from rfl, testBit_succ_eq, show (full * 2) / 2 = full by omega]
    rw [hmul, hfull_bit 18 (by decide), hfull_bit 19 (by decide), hfull_bit 20 (by decide)]
    simp
  have hev_20 : ev.testBit 20 = bne (u.testBit 19) (x1 || x2) := by
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show (20 : Nat) < 21 by decide, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (full * 2).testBit 20 = full.testBit 19 := by
      rw [show (20 : Nat) = 19 + 1 from rfl, testBit_succ_eq, show (full * 2) / 2 = full by omega]
    rw [hmul, hfull_bit 19 (by decide), hfull_bit 20 (by decide), hfull_bit 21 (by decide)]
    simp
  have hv_18 : v.testBit 18 =
      bne (ev0.testBit 17) (ev0.testBit 18 || bne (u.testBit 18) (u.testBit 19 || x1)) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show (18 : Nat) < 20 by decide, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit 18 = ev.testBit 17 := by
      rw [show (18 : Nat) = 17 + 1 from rfl, testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 17 (by decide), hev_eq_ev0 18 (by decide), hev_19]
  have hv_19 : v.testBit 19 =
      bne (ev0.testBit 18) (bne (u.testBit 18) (u.testBit 19 || x1) ||
        bne (u.testBit 19) (x1 || x2)) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show (19 : Nat) < 20 by decide, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit 19 = ev.testBit 18 := by
      rw [show (19 : Nat) = 18 + 1 from rfl, testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 18 (by decide), hev_19, hev_20]
  have hu_hi : u >>> 18 = (if u.testBit 18 then 1 else 0) + 2 * (if u.testBit 19 then 1 else 0) := by
    have hlt4 : u >>> 18 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [← Nat.mod_eq_of_lt hlt4, two_bits_mod4 u 18]
  have hv_hi : v >>> 18 = (if v.testBit 18 then 1 else 0) + 2 * (if v.testBit 19 then 1 else 0) := by
    have hlt4 : v >>> 18 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [← Nat.mod_eq_of_lt hlt4, two_bits_mod4 v 18]
  have hev0_hi : (ev0 >>> 17) % 4 =
      (if ev0.testBit 17 then 1 else 0) + 2 * (if ev0.testBit 18 then 1 else 0) :=
    two_bits_mod4 ev0 17
  have hev0_land : Nat.land (Nat.xor (Nat.shiftLeft u 1) (Nat.lor u (Nat.shiftRight u 1))) 0x7ffff = ev0 := by
    change (Nat.xor (u <<< 1) (Nat.lor u (u >>> 1))) &&& (2 ^ 19 - 1) = ev0
    rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hvlo_land : Nat.land (Nat.xor (Nat.shiftLeft ev0 1 + 1) (Nat.lor ev0 (Nat.shiftRight ev0 1))) 0x3ffff = v_lo := by
    change (Nat.xor ((ev0 <<< 1) + 1) (Nat.lor ev0 (ev0 >>> 1))) &&& (2 ^ 18 - 1) = v_lo
    rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
  unfold stepRel20
  dsimp only
  rw [hev0_land, hvlo_land]
  refine ⟨hv_lt, ?_, ?_⟩
  · rw [show (0x3ffff : Nat) = 2 ^ 18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact hv_lo_eq
  · have hidx : Nat.shiftLeft (u >>> 18) 2 + Nat.land (Nat.shiftRight ev0 17) 3 =
        (if ev0.testBit 17 then 1 else 0) + 2 * (if ev0.testBit 18 then 1 else 0) +
        4 * (if u.testBit 18 then 1 else 0) + 8 * (if u.testBit 19 then 1 else 0) := by
      have h3 : Nat.land (Nat.shiftRight ev0 17) 3 = (ev0 >>> 17) % 4 := by
        change (ev0 >>> 17) &&& (2 ^ 2 - 1) = (ev0 >>> 17) % 4
        exact Nat.and_two_pow_sub_one_eq_mod _ 2
      rw [h3]
      change ((u >>> 18) <<< 2) + (ev0 >>> 17) % 4 = _
      rw [Nat.shiftLeft_eq, hu_hi, hev0_hi]; omega
    rw [hidx, hv_hi, hv_18, hv_19]
    exact top4Lut20_sound (ev0.testBit 17) (ev0.testBit 18) (u.testBit 18) (u.testBit 19) x1 x2

/-- Columns `1..20` of the driven eastern half at odd offset `2 * k + 1` after `T`. -/
def stripX20 (T k : Nat) : Nat := encOddW 20 (drv altCol (cellRight T) (2 * k + 1))

theorem stripX20_lt (T k : Nat) : stripX20 T k < 1048576 := encOddW_lt 20 _

theorem kick20_stripX20 {T : Nat} (hT : AltFrom T) (k : Nat) :
    kick20 (stripX20 T k) = !cell (T + 2 * k + 1) (-1) := by
  unfold kick20 stripX20
  rw [← testBit_zero_eq, testBit_encOddW 20 _ 0]
  simp only [show (0 : Nat) < 20 by decide, decide_true, Bool.true_and]
  have h1 := cell_eq_drv_altCol hT (2 * k + 1) 1
  rw [show T + (2 * k + 1) = T + 2 * k + 1 by omega] at h1
  rw [← h1]
  exact p1_odd hT k

theorem strip20_double_step (T k : Nat) :
    stepRel20 (stripX20 T k) (stripX20 T (k + 1)) := by
  unfold stripX20
  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      encOddW_drv_step2_20 (cellRight T) (2 * k + 1) (by omega)]
  exact oddDstepW20_stepRel20 (encOddW_lt 20 _) _ _

/-! ### Section 4: Unified Periodic-Mode Elimination and Universal Eventual `GE6Exact` Theorem -/

/-- Unified elimination of all three periodic modes (`2` = pure gap 2, `3` = pure gap 4,
`4` = pure gap 5) under `AltFrom T` via `Rule30Jen.not_adjacent (-1)`. -/
theorem not_periodic_mode20 {T k_start m : Nat} (hT : AltFrom T)
    (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (hrun : ∀ j, (run6 m (fun i => kick20 (stripX20 T (k_start + i + 1))) 0 j).isSome = true) :
    False := by
  obtain ⟨hp_pos, j0, hper⟩ := periodic_of_mode20 hm (fun i => kick20 (stripX20 T (k_start + i + 1))) hrun
  let p := if m == 2 then 2 else if m == 3 then 4 else 5
  refine Rule30Jen.not_adjacent (-1)
    ⟨T + 2 * (k_start + j0 + 1), 2 * p, by omega, fun t ht => ?_⟩
    ⟨T, 2, by decide, fun t ht => ?_⟩
  · change cell (t + 2 * p) (-1) = cell t (-1)
    rcases Nat.mod_two_eq_zero_or_one (t - T) with he | ho
    · obtain ⟨r, hr⟩ : ∃ r, t = T + 2 * r := ⟨(t - T) / 2, by omega⟩
      rw [show t + 2 * p = T + 2 * (r + p) by omega, hr, m1_even hT (r + p), m1_even hT r]
    · obtain ⟨r, hr⟩ : ∃ r, t = T + 2 * r + 1 := ⟨(t - T) / 2, by omega⟩
      have hj : j0 ≤ r - (k_start + 1) := by omega
      have hkp := hper (r - (k_start + 1)) hj
      rw [kick20_stripX20 hT, kick20_stripX20 hT] at hkp
      rw [show k_start + (r - (k_start + 1) + p) + 1 = r + p by omega,
          show k_start + (r - (k_start + 1)) + 1 = r by omega] at hkp
      rw [show t + 2 * p = T + 2 * (r + p) + 1 by omega, hr]
      cases c1 : cell (T + 2 * (r + p) + 1) (-1) <;> cases c2 : cell (T + 2 * r + 1) (-1) <;>
        simp_all
  · change cell (t + 2) 0 = cell t 0
    rcases Nat.mod_two_eq_zero_or_one (t - T) with he | ho
    · obtain ⟨r, hr⟩ : ∃ r, t = T + 2 * r := ⟨(t - T) / 2, by omega⟩
      rw [show t + 2 = T + 2 * (r + 1) by omega, hr, (hT (r + 1)).1, (hT r).1]
    · obtain ⟨r, hr⟩ : ∃ r, t = T + 2 * r + 1 := ⟨(t - T) / 2, by omega⟩
      rw [show t + 2 = T + 2 * (r + 1) + 1 by omega, hr, (hT (r + 1)).2, (hT r).2]

/-- Universal eventual `GE6Exact` trace membership under `AltFrom T`: from some `K` onward,
every left trace read from a white time `T + 2 * k0 + 1` of column `-1` (`k0 ≥ K`) belongs to
`GE6Exact` for every prefix length `m`. -/
theorem eventually_GE6Exact_of_altFrom (T : Nat) (hT : AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE6Exact (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K0, hG⟩ := lang_G T hT
  obtain ⟨k_start, mm, hmm, hrun⟩ := path_run20 (stripX20 T) (stripX20_lt T) (strip20_double_step T)
  have hm1 : mm = 1 := by
    rcases hmm with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (not_periodic_mode20 hT (Or.inl rfl) hrun)
    · exact False.elim (not_periodic_mode20 hT (Or.inr (Or.inl rfl)) hrun)
    · exact False.elim (not_periodic_mode20 hT (Or.inr (Or.inr rfl)) hrun)
  subst hm1
  obtain ⟨qs, _, hqs⟩ := choose_states300 hrun
  have hstep : ∀ j, delta6 1 (qs j) (kick20 (stripX20 T (k_start + j + 1))) = some (qs (j + 1)) := by
    intro j
    have h1 := (hqs (j + 1)).1
    rw [run6_succ, (hqs j).1, Option.bind_some] at h1
    exact h1
  refine ⟨K0 + k_start + 1, fun k0 hk0 hw m => ⟨hG k0 (by omega) hw m, ?_⟩⟩
  let js := k0 - k_start
  have hjs1 : 1 ≤ js := by dsimp [js]; omega
  have hkick_js : kick20 (stripX20 T (k_start + (js - 1) + 1)) = true := by
    rw [kick20_stripX20 hT, show k_start + (js - 1) + 1 = k0 by dsimp [js]; omega, hw]
    rfl
  have hsim0 : simRel6 5 (qs js) = true := by
    have hs := hstep (js - 1)
    rw [hkick_js, show js - 1 + 1 = js by omega] at hs
    exact kick_result6 (hqs (js - 1)).2 hs
  have hinp : ∀ i, kickOfLeft (fun s => cell (T + 2 * k0 + 1 + s) (-1)) (i + 1) =
      kick20 (stripX20 T (k_start + (js + i) + 1)) := by
    intro i
    unfold kickOfLeft
    dsimp only
    rw [kick20_stripX20 hT,
        show k_start + (js + i) + 1 = k0 + (i + 1) by dsimp [js]; omega,
        show T + 2 * k0 + 1 + 2 * (i + 1) = T + 2 * (k0 + (i + 1)) + 1 by omega]
  have sim : ∀ i, ∃ p, p < 300 ∧
      run6 1 (fun u => kick20 (stripX20 T (k_start + (js + u) + 1))) 5 i = some p ∧
      simRel6 p (qs (js + i)) = true := by
    intro i
    induction i with
    | zero => exact ⟨5, by decide, rfl, by simpa using hsim0⟩
    | succ i ih =>
      obtain ⟨p, hp300, hp, hs⟩ := ih
      have e := hstep (js + i)
      obtain ⟨p', hp'300, hd', hs'⟩ := sim6_step hp300 (hqs (js + i)).2 hs _ e
      refine ⟨p', hp'300, ?_, by simpa [Nat.add_assoc] using hs'⟩
      rw [run6_succ, hp, Option.bind_some]
      exact hd'
  intro j _
  rw [run6_congr 1 (fun i => kickOfLeft (fun s => cell (T + 2 * k0 + 1 + s) (-1)) (i + 1))
        (fun i => kick20 (stripX20 T (k_start + (js + i) + 1))) 5 j (fun i _ => hinp i)]
  obtain ⟨p, _, hp, _⟩ := sim j
  rw [hp]; rfl

/-- Eventual avoidance of all 40 minimal `k ≤ 6` forbidden gap words (including `[2, 5, 5]`,
`[4, 5, 5]`, `[4, 5, 3, 3]`, `[5, 5, 2, 2]`, `[3, 5, 5, 3, 5]`, `[5, 2, 4, 5, 3]`) under
`AltFrom T`. -/
theorem eventually_avoids_ge6ForbiddenWords_of_altFrom (T : Nat) (hT : AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, ∀ gs ∈ ge6ForbiddenWords,
        AvoidsWordBefore (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m (gapWord gs) := by
  obtain ⟨K, hK⟩ := eventually_GE6Exact_of_altFrom T hT
  exact ⟨K, fun k0 hk0 hw m => GE6Exact_avoids_ge6ForbiddenWords (hK k0 hk0 hw m)⟩

/-! ### Section 5: Universal `NoSeed`, `MassFloor`, and `ConjS4` Period-2 Reductions -/

/-- Open hypothesis `NoSeedGE6Exact`: no finite integer left seed `X` keeps all of its trace
prefixes in `GE6Exact`. -/
def NoSeedGE6Exact : Prop := ∀ X : Nat, ¬ ∀ m, GE6Exact (tr X) m

/-- Linear seed-weight floor on finite `GE6Exact` traces at even horizons `2 * m`. -/
def MassFloorGE6Exact (q d : Nat) : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE6Exact (tr Y) m →
    2 * m ≤ q * Rule30PeriodTwoMass.wt (2 * m) Y + d

/-- Open slope-4 mass hypothesis on `GE6Exact` (`ConjS4GE6Exact`): weaker than
`ConjS4GE2TwentyThreeWords` and `ConjS4GE2`, yet sufficient to exclude eventual period `2`. -/
def ConjS4GE6Exact : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE6Exact (tr Y) m →
    2 * m + 2 ≤ 4 * Rule30PeriodTwoMass.wt (2 * m) Y

theorem noSeed_GE6Exact_of_noSeed_GE2TwentyThreeWords (h : NoSeedGE2TwentyThreeWords) :
    NoSeedGE6Exact :=
  fun X hX => h X (fun m => GE6Exact_imp_GE2TwentyThreeWords (hX m))

theorem noSeed_GE6Exact_of_noSeed_GE2 (h : NoSeedGE2) : NoSeedGE6Exact :=
  fun X hX => h X (fun m => GE6Exact_imp_GE2 (hX m))

theorem noSeed_GE6Exact_of_Q01 (hQ : Rule30PeriodTwo.Q01) : NoSeedGE6Exact :=
  noSeed_GE6Exact_of_noSeed_GE2 (noSeed_GE2_of_Q01 hQ)

/-- `NoSeedGE6Exact` excludes eventual period `2` of the center column for every transient. -/
theorem not_eventually_period_two_of_noSeed_GE6Exact (h : NoSeedGE6Exact) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := normalize hp
  obtain ⟨K, hK⟩ := eventually_GE6Exact_of_altFrom T hT
  have hwhite : ∃ k0, K ≤ k0 ∧ cell (T + 2 * k0 + 1) (-1) = false := by
    refine Classical.byContradiction fun hno' => ?_
    have hno : ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) ≠ false :=
      fun k0 hk hc => hno' ⟨k0, hk, hc⟩
    apply not_eventually_const (rowNat T) (T + 2 * K)
    intro t ht
    rw [tr_rowNat T (alt_guard0 hT) t]
    rcases exists_half t with ⟨j, rfl | rfl⟩
    · exact m1_even hT j
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
      cases hc : cell (T + 2 * j + 1) (-1)
      · exact absurd hc (hno j (by omega))
      · rfl
  obtain ⟨k0, hk0, hw⟩ := hwhite
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

/-- A positive linear mass floor on `GE6Exact` implies `NoSeedGE6Exact`. -/
theorem noSeed_GE6Exact_of_massFloor_GE6Exact {q d : Nat} (_hq : 0 < q)
    (h : MassFloorGE6Exact q d) : NoSeedGE6Exact := by
  intro X hX
  let m := q * Rule30PeriodTwoMass.wt X X + d + 1
  let Y := X % 2 ^ (2 * m)
  have hY : Y < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hge6 : GE6Exact (tr Y) m :=
    prefixDet_GE6Exact (tr X) (tr Y) m
      (fun t ht => (Rule30PeriodTwoMass.tr_mod X (2 * m) t ht).symm) (hX m)
  have hfloor := h m Y (by omega) hY hge6
  have hwt : Rule30PeriodTwoMass.wt (2 * m) Y ≤ Rule30PeriodTwoMass.wt X X := by
    dsimp only [Y]
    rw [Rule30PeriodTwoMass.wt_mod]
    exact Rule30PeriodTwoMass.wt_le_total X (2 * m)
  have hmul : q * Rule30PeriodTwoMass.wt (2 * m) Y ≤ q * Rule30PeriodTwoMass.wt X X :=
    Nat.mul_le_mul_left q hwt
  omega

/-- A positive linear mass floor on `GE6Exact` excludes eventual period `2` of column `0`. -/
theorem not_eventually_period_two_of_massFloor_GE6Exact {q d : Nat} (hq : 0 < q)
    (h : MassFloorGE6Exact q d) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_noSeed_GE6Exact (noSeed_GE6Exact_of_massFloor_GE6Exact hq h)

/-- `ConjS4GE6Exact` excludes eventual period `2` of column `0` for every transient. -/
theorem not_eventually_period_two_of_conjS4_GE6Exact (h : ConjS4GE6Exact) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_massFloor_GE6Exact (q := 4) (d := 0) (by decide)
    (fun m Y hm hY hg => by have := h m Y hm hY hg; omega)

/-- A linear even-zero mass bound on `GE6Exact` excludes eventual period `2`. -/
theorem not_eventually_period_two_of_GE6Exact (c d : Nat) (hyp : MassBoundP GE6Exact c d) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_lang GE6Exact prefixDet_GE6Exact (fun _ _ h => h.1) c d hyp
    eventually_GE6Exact_of_altFrom

/-- An arbitrary-function even-zero mass bound on `GE6Exact` excludes eventual period `2`. -/
theorem not_eventually_period_two_of_GE6Exact_fun (g : Nat → Nat) (hyp : MassBoundFunP GE6Exact g) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_lang_fun GE6Exact prefixDet_GE6Exact (fun _ _ h => h.1) g hyp
    eventually_GE6Exact_of_altFrom

end Rule30PeriodTwoGE6
end Ruliology.CellularAutomata
