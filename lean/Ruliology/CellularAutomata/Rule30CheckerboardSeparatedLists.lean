module

public import Ruliology.CellularAutomata.Rule30CheckerboardPerturbationCones

/-!
# Rule 30 on the checkerboard: sharp 13- and 16-gap 10/11-step lock entry

This module extends `Rule30CheckerboardPerturbationCones` and `Rule30CheckerboardLock`.
`Rule30CheckerboardPerturbationCones` proved arbitrary-cell-count lock entry for `WellSeparated`
lists whose consecutive gaps are at least 33 after even positions and at least 36 after odd
positions, using the `3 * t + 2` backward screening buffer (`32` cells for `t = 10`, `35` cells
for `t = 11`) that screens against arbitrary infinite right tails.

For pure multi-cell checkerboard perturbations `flipList ps` (where all cells to the right of `ps`
lie on the checkerboard `cb`), the gap requirement drops to 13 after even positions and 16 after
odd positions (`tightGap`, `TightSeparated`), for any number of cells and any total width, and
both thresholds 13 and 16 are sharp for 10- and 11-step lock entry.

Here we establish:

1. Single-cell left-clean front trajectory (`frontOff`, `single_cell_front_clean`,
   `single_cell_right_clean`): for `0 ≤ s ≤ 11`, the `s`-step backward predecessor
   `iterPred (flip1 a) a s` agrees with `cb` strictly left of `a + frontOff (a % 2).toNat s`
   (offsets `[0, -2, -6, -5, -6, -10, -14, -13, -14, -18, -22, -26]` for even `a` and
   `[0, -1, -3, -7, -6, -7, -11, -15, -14, -15, -19, -23]` for odd `a`), verified on the two
   single-cell reference evolutions `flip1 0` and `flip1 1` by the kernel and lifted to all
   positions by even-shift equivariance.
2. Right-to-left front-trajectory induction (`tightGap`, `TightSeparated`,
   `tightSeparated_of_wellSeparated`, `tightSeparated_front_and_lock`): by induction on `rest`,
   every nonempty `TightSeparated (a :: rest)` list preserves both the single-cell clean left
   front for `0 ≤ s ≤ 11` and the single-cell lock (`Lock ... (a - 22)` at `s = 10` for even
   `a`; `Lock ... (a - 23)` at `s = 11` for odd `a`). In the two tight parity cases (`a, b` both
   even with `b - a = 14` at `s = 10`, and `a` odd, `b` even with `b - a = 17` at `s = 11`), a
   single odd-index black checkerboard cell shields the final backward scan step via
   `pre_agree_left_of_black`.
3. All-`t` uniqueness, lock entry, exact front propagation, and screened infinite-tail transfer
   (`tightSeparated_even_preimage_locked_ge_10`, `tightSeparated_odd_preimage_locked_ge_11`,
   `tightSeparated_preimage_locked_ge_11`, `tightSeparated_perturbation_enters_lock`,
   `tightSeparated_preimage_front_exact`, `screened_tightSeparated_even_locked`,
   `screened_tightSeparated_odd_locked`, `screened_tightSeparated_locked`): every `t`-step preimage
   (`t ≥ 10` for even `a`, `t ≥ 11` for odd `a`) of `flipList (a :: rest)` is locked at
   `a - 22 - 4 * (t - 10)` or `a - 23 - 4 * (t - 11)` with exact four-cells-per-step front
   propagation on all earlier predecessors, and lock entry transfers across a 32-cell (`a` even) or
   35-cell (`a` odd) checkerboard buffer right of the last perturbed cell to whole-line
   configurations with arbitrary infinite right tails.
4. Sharpness of both thresholds 13 and 16 for 10- and 11-step lock entry
   (`even_gap12_pair_not_locked_at_10`, `even_gap12_pair_not_locked_at_11`,
   `even_gap12_five_not_locked_at_10`, `odd_gap15_pair_not_locked_at_11`,
   `odd_gap15_five_not_locked_at_11`): checked by the kernel via `singleLane_notLocked_sound` on
   `[0, 12]` (not locked at `t = 10` or `t = 11`), `[0, 12, 24, 36, 48]` (not locked at `t = 10`),
   `[1, 16]` (not locked at `t = 11`), and `[1, 16, 29, 44, 57]` (not locked at `t = 11`).

Whether every finite perturbation of arbitrary width enters `Lock`, and Rule 30 Prize Problems 1
to 3, remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30CheckerboardSeparatedLists

open Rule30Jen Rule30Realization Rule30CheckerboardLock Rule30CheckerboardPerturbationCones

/-! ### Section 1: `tightGap`, `TightSeparated`, and list order properties -/

/-- Minimum consecutive gap after position `a` for pure multi-cell checkerboard lists: `13` after
an even position, `16` after an odd position. -/
def tightGap (a : Int) : Int := if a % 2 = 0 then 13 else 16

/-- A strictly increasing list of perturbed positions whose consecutive gaps are at least
`tightGap a` (`13` after an even cell, `16` after an odd cell). -/
inductive TightSeparated : List Int → Prop
  | nil : TightSeparated []
  | singleton (a : Int) : TightSeparated [a]
  | cons (a b : Int) (rest : List Int) :
      a + tightGap a ≤ b → TightSeparated (b :: rest) → TightSeparated (a :: b :: rest)

private theorem tightGap_ge_13 (a : Int) : 13 ≤ tightGap a := by
  unfold tightGap; split <;> omega

/-- Every tail element of a `TightSeparated (a :: rest)` list lies at distance at least
`tightGap a` to the right of `a`. -/
theorem tightSeparated_tail_ge : ∀ {a : Int} {rest : List Int},
    TightSeparated (a :: rest) → ∀ b, b ∈ rest → a + tightGap a ≤ b
  | _, [], _, _, hb => by simp at hb
  | a, c :: rs, hts, b, hb => by
    cases hts with
    | cons _ _ _ hstep hrest =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact hstep
      · have hge := tightSeparated_tail_ge hrest b hmem
        have hpos := tightGap_ge_13 c
        omega

/-- Every `TightSeparated` list is strictly increasing. -/
theorem tightSeparated_pairwise_lt : ∀ {ps : List Int}, TightSeparated ps → ps.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, hts => by
    cases hts with
    | cons _ _ _ hstep hrest =>
      refine List.pairwise_cons.mpr ⟨?_, tightSeparated_pairwise_lt hrest⟩
      intro x hx
      have hge := tightSeparated_tail_ge (TightSeparated.cons a b rest hstep hrest) x hx
      have hpos := tightGap_ge_13 a
      omega

/-- Every element of a nonempty `TightSeparated (a :: rest)` list is bounded above by its last
element. -/
theorem tightSeparated_le_getLast : ∀ {a : Int} {rest : List Int},
    TightSeparated (a :: rest) →
    ∀ p, p ∈ a :: rest → p ≤ (a :: rest).getLast (List.cons_ne_nil a rest)
  | a, [], _, p, hp => by
    simp only [List.mem_singleton] at hp
    subst hp
    simp
  | a, b :: rs, hts, p, hp => by
    cases hts with
    | cons _ _ _ hstep hrest =>
      have hlast : (a :: b :: rs).getLast (List.cons_ne_nil a (b :: rs)) =
          (b :: rs).getLast (List.cons_ne_nil b rs) := rfl
      rw [hlast]
      rcases List.mem_cons.mp hp with rfl | hmem
      · have hb := tightSeparated_le_getLast hrest b (List.mem_cons_self ..)
        have hpos := tightGap_ge_13 p
        omega
      · exact tightSeparated_le_getLast hrest p hmem

/-- `TightSeparated` generalizes `Rule30CheckerboardPerturbationCones.WellSeparated`. -/
theorem tightSeparated_of_wellSeparated : ∀ {ps : List Int}, WellSeparated ps → TightSeparated ps
  | [], _ => TightSeparated.nil
  | [a], _ => TightSeparated.singleton a
  | a :: b :: rest, hws => by
    cases hws with
    | cons _ _ _ hstep hrest =>
      have hgap : tightGap a ≤ sepGap a := by
        unfold tightGap sepGap
        split <;> omega
      exact TightSeparated.cons a b rest (by omega) (tightSeparated_of_wellSeparated hrest)

/-! ### Section 2: Right-to-left predecessor agreement and black-cell shielding -/

private theorem back_congr (f g : Nat → Bool) :
    ∀ (n : Nat) (s : Bool × Bool), (∀ k, k < n → f k = g k) → back f n s = back g n s
  | 0, _, _ => rfl
  | n + 1, s, h => by
    have ih := back_congr f g n s (fun k hk => h k (by omega))
    show (xor (f n) ((back f n s).1 || (back f n s).2), (back f n s).1) =
      (xor (g n) ((back g n s).1 || (back g n s).2), (back g n s).1)
    rw [ih, h n (by omega)]

/-- One backward `pred` step preserves agreement strictly to the right of `c - 1`. -/
theorem pred_agree_right (y y' : Int → Bool) (R c : Int) (hy : ∀ i, c < i → y i = y' i) :
    ∀ i, c - 1 < i → pred y R i = pred y' R i := by
  intro i hi
  unfold pred
  by_cases hRi : R ≤ i
  · simp [hRi]
  · simp only [hRi, ↓reduceIte]
    have hbc := back_congr (fun n => y (R - (n : Int))) (fun n => y' (R - (n : Int)))
      (R - i).toNat (cb R, cb (R + 1)) (fun k hk => hy (R - (k : Int)) (by omega))
    rw [hbc]

/-- Iterated `iterPred` preserves agreement strictly to the right of `c - s`. -/
theorem iterPred_agree_right (y y' : Int → Bool) (R c : Int) (hy : ∀ i, c < i → y i = y' i) :
    ∀ (s : Nat) (i : Int), c - (s : Int) < i → iterPred y R s i = iterPred y' R s i
  | 0, i, hi => hy i (by omega)
  | s + 1, i, hi =>
    pred_agree_right (iterPred y R s) (iterPred y' R s) (R - (s : Int)) (c - (s : Int))
      (iterPred_agree_right y y' R c hy s) i (by omega)

/-- `iterPred y R s` is independent of the choice of right bound `R` above the support of `y`. -/
theorem iterPred_eq_of_cb_right (y : Int → Bool) (R1 R2 : Int)
    (h1 : ∀ i, R1 < i → y i = cb i) (h2 : ∀ i, R2 < i → y i = cb i) (s : Nat) :
    iterPred y R1 s = iterPred y R2 s := by
  let R : Int := if R1 ≤ R2 then R2 else R1
  exact evol_unique_of_cb_right s (iterPred y R1 s) (iterPred y R2 s) R
    (by rw [evol_iterPred y R1 h1 s, evol_iterPred y R2 h2 s])
    (fun i hi => by
      rw [evol_iterPred y R1 h1 s]
      exact h1 i (by dsimp only [R] at hi; split at hi <;> omega))

/-- Single-cell black shielding: if two predecessors of images agreeing on `i ≤ c` are both black
(`true`) at column `c`, then they agree on all `i ≤ c`, regardless of column `c + 1`. -/
theorem pre_agree_left_of_black (x x' y y' : Int → Bool) (c : Int)
    (h : Pre c x y) (h' : Pre c x' y') (hy : ∀ i, i ≤ c → y i = y' i)
    (hblack : x c = true) (hblack' : x' c = true) :
    ∀ i, i ≤ c → x i = x' i := by
  have hcm1 : x (c - 1) = x' (c - 1) := by
    have hr := rule_left (h c (Int.le_refl c))
    have hr' := rule_left (h' c (Int.le_refl c))
    rw [hr, hr', hy c (Int.le_refl c), hblack, hblack']
    simp
  have hleft := pre_agree_left_of_eq x x' y y' (c - 1)
    (fun k hk => h k (by omega)) (fun k hk => h' k (by omega))
    (fun k hk => hy k (by omega)) hcm1 (by rw [show c - 1 + 1 = c by omega, hblack, hblack'])
  intro i hi
  exact hleft i (by omega)

/-! ### Section 3: Single-cell left-clean front trajectory (`0 ≤ s ≤ 11`) -/

/-- Left-clean front offset `frontOff parity s` of a single-cell perturbation after `s` backward
steps (`0 ≤ s ≤ 11`): `parity = 0` for even anchors, `parity = 1` (or any nonzero `Nat`) for odd
anchors. -/
def frontOff : Nat → Nat → Int
  | 0, s => ([0, -2, -6, -5, -6, -10, -14, -13, -14, -18, -22, -26] : List Int).getD s 0
  | _, s => ([0, -1, -3, -7, -6, -7, -11, -15, -14, -15, -19, -23] : List Int).getD s 0

private theorem frontOff_le_neg (par s : Nat) (hs : s ≤ 11) : frontOff par s ≤ -(s : Int) := by
  cases par with
  | zero =>
    match s with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | s + 12 => omega
  | succ _ =>
    match s with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [frontOff]
    | s + 12 => omega

private def checkCleanTailFrom (p : Bool) : List Nat → Bool
  | [] => true
  | w :: rest => (w.testBit 0 == p) && checkCleanTailFrom (!p) rest

private def checkCleanLeftAt : Nat → Bool → List Nat → Bool
  | 0, pR, ps => checkCleanTailFrom pR ps
  | _ + 1, _, [] => true
  | k + 1, pR, _ :: rest => checkCleanLeftAt k (!pR) rest

private theorem checkCleanTailFrom_sound :
    ∀ (ps : List Nat) (R : Int),
      checkCleanTailFrom (cb R) ps = true →
      ∀ (k : Nat) (hk : k < ps.length), ps[k].testBit 0 = cb (R - (k : Int))
  | [], _, _, _, hk => by simp at hk
  | w :: rest, R, h, k, hk => by
    simp only [checkCleanTailFrom, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Int.natCast_zero, Int.sub_zero]
      exact h.1
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
      rw [hcb] at h
      have ih := checkCleanTailFrom_sound rest (R - 1) h.2 k (by simpa using hk)
      rwa [show R - 1 - (k : Int) = R - ((k + 1 : Nat) : Int) by omega] at ih

private theorem checkCleanLeftAt_sound :
    ∀ (k0 : Nat) (ps : List Nat) (R : Int),
      checkCleanLeftAt k0 (cb R) ps = true →
      ∀ (k : Nat) (hk : k < ps.length), k0 ≤ k → ps[k].testBit 0 = cb (R - (k : Int))
  | 0, ps, R, h, k, hk, _ => checkCleanTailFrom_sound ps R h k hk
  | _ + 1, [], _, _, _, hk, _ => by simp at hk
  | k0 + 1, _ :: rest, R, h, k, hk, hge => by
    simp only [checkCleanLeftAt] at h
    have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
    rw [hcb] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.getElem_cons_succ]
      have ih := checkCleanLeftAt_sound k0 rest (R - 1) h k (by simpa using hk) (by omega)
      rwa [show R - 1 - (k : Int) = R - ((k + 1 : Nat) : Int) by omega] at ih

private theorem singleLane_cleanLeft_sound (s : Nat) (y : Int → Bool) (R0 F : Int) (ps0 : List Nat)
    (hok : PlanesOk 1 (fun _ => y) R0 ps0) (hFR : F ≤ R0 - (s : Int) + 1)
    (hcheck :
      let res := iterStep (allOnes 1) s (cb R0) ps0
      checkCleanLeftAt (R0 - (s : Int) - F + 1).toNat res.1 res.2 = true) :
    ∀ i, i < F → iterPred y R0 s i = cb i := by
  have hiter := iterStep_ok 1 (fun _ => y) R0 ps0 hok s
  let res := iterStep (allOnes 1) s (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (s : Int)) := hiter.1
  have hokS := hiter.2.2
  have hc : checkCleanLeftAt (R0 - (s : Int) - F + 1).toNat (cb (R0 - (s : Int))) res.2 = true := by
    simpa [res, hp1] using hcheck
  intro i hi
  by_cases hfar : i ≤ R0 - (s : Int) - (res.2.length : Int)
  · exact hokS.2.1 0 (by omega) i hfar
  · let k : Nat := (R0 - (s : Int) - i).toNat
    have hk : k < res.2.length := by omega
    have hge : (R0 - (s : Int) - F + 1).toNat ≤ k := by omega
    have hbit := hokS.2.2 0 (by omega) k hk
    have hcb := checkCleanLeftAt_sound (R0 - (s : Int) - F + 1).toNat res.2 (R0 - (s : Int))
      hc k hk hge
    have hpos : R0 - (s : Int) - (k : Int) = i := by omega
    rw [hpos] at hbit hcb
    exact hbit.symm.trans hcb

private def checkFrontSeq (p0 : Bool) (ps0 : List Nat) (par : Nat) : Bool :=
  (List.range 12).all fun s =>
    let res := iterStep (allOnes 1) s p0 ps0
    let k0 := (1 - (s : Int) - frontOff par s).toNat
    checkCleanLeftAt k0 res.1 res.2

private theorem flip1_0_planesOk : PlanesOk 1 (fun _ => flip1 0) 0 [1] := by
  refine ⟨fun _ _ i hi => ?_, fun _ _ i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 0 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 0 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem flip1_1_planesOk : PlanesOk 1 (fun _ => flip1 1) 1 [0] := by
  refine ⟨fun _ _ i hi => ?_, fun _ _ i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 1 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 1 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem check_frontSeq_even : checkFrontSeq (cb 0) [1] 0 = true := by decide +kernel
private theorem check_frontSeq_odd : checkFrontSeq (cb 1) [0] 1 = true := by decide +kernel

private theorem flip1_0_front_clean (s : Nat) (hs : s ≤ 11) :
    ∀ i, i < frontOff 0 s → iterPred (flip1 0) 0 s i = cb i := by
  have hall := List.all_eq_true.mp check_frontSeq_even s (List.mem_range.mpr (by omega))
  have hle := frontOff_le_neg 0 s hs
  have hsound := singleLane_cleanLeft_sound s (flip1 0) 0 (frontOff 0 s) [1]
    flip1_0_planesOk (by omega)
    (by
      have hidx : ((0 : Int) - (s : Int) - frontOff 0 s + 1).toNat =
          (1 - (s : Int) - frontOff 0 s).toNat := by omega
      rw [hidx]
      exact hall)
  exact hsound

private theorem flip1_1_front_clean (s : Nat) (hs : s ≤ 11) :
    ∀ i, i < 1 + frontOff 1 s → iterPred (flip1 1) 1 s i = cb i := by
  have hall := List.all_eq_true.mp check_frontSeq_odd s (List.mem_range.mpr (by omega))
  have hle := frontOff_le_neg 1 s hs
  have hsound := singleLane_cleanLeft_sound s (flip1 1) 1 (1 + frontOff 1 s) [0]
    flip1_1_planesOk (by omega)
    (by
      have hidx : ((1 : Int) - (s : Int) - (1 + frontOff 1 s) + 1).toNat =
          (1 - (s : Int) - frontOff 1 s).toNat := by omega
      rw [hidx]
      exact hall)
  exact hsound

/-- Single-cell left-clean front for `0 ≤ s ≤ 11` at every position `a : Int`. -/
theorem single_cell_front_clean (a : Int) (s : Nat) (hs : s ≤ 11) :
    ∀ i, i < a + frontOff (a % 2).toNat s → iterPred (flip1 a) a s i = cb i := by
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hpar with ha | ha
  · have hpar0 : (a % 2).toNat = 0 := by simp [ha]
    rw [hpar0]
    let d : Int := -a
    have hd : d % 2 = 0 := by omega
    let ref := shiftCfg d (iterPred (flip1 0) 0 s)
    have href_evol : evol ref s = flip1 a := by
      funext i
      rw [evol_shift d, evol_iterPred (flip1 0) 0
        (fun j hj => by unfold flip1; simp [show j ≠ 0 by omega]) s]
      have hsh := congrFun (flip1_shift 0 d hd) i
      have ha' : (0 : Int) - d = a := by omega
      simpa [shiftCfg, ha'] using hsh
    have heq : iterPred (flip1 a) a s = ref :=
      evol_unique_of_cb_right s (iterPred (flip1 a) a s) ref a
        (by rw [evol_iterPred (flip1 a) a
          (fun j hj => by unfold flip1; simp [show j ≠ a by omega]) s, href_evol])
        (fun j hj => by
          rw [evol_iterPred (flip1 a) a
            (fun k hk => by unfold flip1; simp [show k ≠ a by omega]) s]
          unfold flip1; simp [show j ≠ a by omega])
    intro i hi
    rw [heq]
    unfold ref shiftCfg
    rw [flip1_0_front_clean s hs (i + d) (by omega), Int.add_comm i d, cb_even_add d hd i]
  · have hpar1 : (a % 2).toNat = 1 := by simp [ha]
    rw [hpar1]
    let d : Int := 1 - a
    have hd : d % 2 = 0 := by omega
    let ref := shiftCfg d (iterPred (flip1 1) 1 s)
    have href_evol : evol ref s = flip1 a := by
      funext i
      rw [evol_shift d, evol_iterPred (flip1 1) 1
        (fun j hj => by unfold flip1; simp [show j ≠ 1 by omega]) s]
      have hsh := congrFun (flip1_shift 1 d hd) i
      have ha' : (1 : Int) - d = a := by omega
      simpa [shiftCfg, ha'] using hsh
    have heq : iterPred (flip1 a) a s = ref :=
      evol_unique_of_cb_right s (iterPred (flip1 a) a s) ref a
        (by rw [evol_iterPred (flip1 a) a
          (fun j hj => by unfold flip1; simp [show j ≠ a by omega]) s, href_evol])
        (fun j hj => by
          rw [evol_iterPred (flip1 a) a
            (fun k hk => by unfold flip1; simp [show k ≠ a by omega]) s]
          unfold flip1; simp [show j ≠ a by omega])
    intro i hi
    rw [heq]
    unfold ref shiftCfg
    rw [flip1_1_front_clean s hs (i + d) (by omega), Int.add_comm i d, cb_even_add d hd i]

/-- Single-cell right-clean region: `iterPred (flip1 a) a s` equals `cb` strictly to the
right of `a - s`. -/
theorem single_cell_right_clean (a : Int) (s : Nat) :
    ∀ i, a - (s : Int) < i → iterPred (flip1 a) a s i = cb i :=
  iterPred_right (flip1 a) a (fun j hj => by unfold flip1; simp [show j ≠ a by omega]) s

/-! ### Section 4: Right-to-left front-trajectory induction on `TightSeparated` lists -/

private theorem frontOff_odd_gap13 (u : Nat) (hu1 : 1 ≤ u) (hu2 : u ≤ 10) :
    -(u : Int) + 2 < 13 + frontOff 1 u := by
  match u with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | 0 | _ + 11 => omega

private theorem frontOff_even_gap14 (u : Nat) (hu1 : 1 ≤ u) (hu2 : u ≤ 9) :
    -(u : Int) + 2 < 14 + frontOff 0 u := by
  match u with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | 0 | _ + 10 => omega

private theorem frontOff_odd_gap16 (u : Nat) (hu1 : 1 ≤ u) (hu2 : u ≤ 11) :
    -(u : Int) + 2 < 16 + frontOff 1 u := by
  match u with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | 0 | _ + 12 => omega

private theorem frontOff_even_gap17 (u : Nat) (hu1 : 1 ≤ u) (hu2 : u ≤ 10) :
    -(u : Int) + 2 < 17 + frontOff 0 u := by
  match u with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | 0 | _ + 11 => omega

private theorem flip1_right_cb (a : Int) : ∀ i, a < i → flip1 a i = cb i := by
  intro i hi; unfold flip1; simp [show i ≠ a by omega]

private theorem couple_steps (a R : Int) (y y2 : Int → Bool) (N : Nat)
    (hyR : ∀ i, R < i → y i = cb i)
    (hy_left : ∀ i, i ≤ a → y i = flip1 a i)
    (hy_right : ∀ i, a < i → y i = y2 i)
    (hclean : ∀ u : Nat, 1 ≤ u → u ≤ N → ∀ i, i ≤ a - (u : Int) + 2 → iterPred y2 R u i = cb i) :
    ∀ s : Nat, s ≤ N → ∀ i, i ≤ a - (s : Int) → iterPred y R s i = iterPred (flip1 a) a s i
  | 0, _, i, hi => by
    simp only [iterPred, Int.natCast_zero, Int.sub_zero] at hi ⊢
    exact hy_left i hi
  | s + 1, hs, i, hi => by
    have ih := couple_steps a R y y2 N hyR hy_left hy_right hclean s (by omega)
    let c : Int := a - (s : Int)
    have hc_right : a - ((s + 1 : Nat) : Int) < c := by omega
    have hc1_right : a - ((s + 1 : Nat) : Int) < c + 1 := by omega
    have h0 : iterPred y R (s + 1) c = iterPred (flip1 a) a (s + 1) c := by
      rw [iterPred_agree_right y y2 R a hy_right (s + 1) c hc_right,
        hclean (s + 1) (by omega) hs c (by omega),
        single_cell_right_clean a (s + 1) c hc_right]
    have h1 : iterPred y R (s + 1) (c + 1) = iterPred (flip1 a) a (s + 1) (c + 1) := by
      rw [iterPred_agree_right y y2 R a hy_right (s + 1) (c + 1) hc1_right,
        hclean (s + 1) (by omega) hs (c + 1) (by omega),
        single_cell_right_clean a (s + 1) (c + 1) hc1_right]
    have hpre := iterPred_preAll y R hyR s
    have hpre1 := iterPred_preAll (flip1 a) a (flip1_right_cb a) s
    exact pre_agree_left_of_eq (iterPred y R (s + 1)) (iterPred (flip1 a) a (s + 1))
      (iterPred y R s) (iterPred (flip1 a) a s) c (hpre.pre c) (hpre1.pre c) ih h0 h1 i (by omega)

private theorem couple_black_step (a R : Int) (y y2 : Int → Bool) (s : Nat)
    (hyR : ∀ i, R < i → y i = cb i)
    (hy_right : ∀ i, a < i → y i = y2 i)
    (hprev : ∀ i, i ≤ a - (s : Int) → iterPred y R s i = iterPred (flip1 a) a s i)
    (hodd : (a - (s : Int)) % 2 = 1)
    (hclean : iterPred y2 R (s + 1) (a - (s : Int)) = cb (a - (s : Int))) :
    ∀ i, i ≤ a - (s : Int) → iterPred y R (s + 1) i = iterPred (flip1 a) a (s + 1) i := by
  let c : Int := a - (s : Int)
  have hcb_true : cb c = true := by unfold cb; simp [c, hodd]
  have hc_right : a - ((s + 1 : Nat) : Int) < c := by omega
  have hb : iterPred y R (s + 1) c = true := by
    rw [iterPred_agree_right y y2 R a hy_right (s + 1) c hc_right, hclean, hcb_true]
  have hb1 : iterPred (flip1 a) a (s + 1) c = true := by
    rw [single_cell_right_clean a (s + 1) c hc_right, hcb_true]
  have hpre := iterPred_preAll y R hyR s
  have hpre1 := iterPred_preAll (flip1 a) a (flip1_right_cb a) s
  exact pre_agree_left_of_black (iterPred y R (s + 1)) (iterPred (flip1 a) a (s + 1))
    (iterPred y R s) (iterPred (flip1 a) a s) c (hpre.pre c) (hpre1.pre c) hprev hb hb1

private theorem flipList_right_cb (ps : List Int) (R : Int) (hR : ∀ p, p ∈ ps → p ≤ R) :
    ∀ i, R < i → flipList ps i = cb i := by
  intro i hi
  unfold flipList
  have hnot : i ∉ ps := fun hmem => by have := hR i hmem; omega
  simp [hnot]

/-- Main right-to-left front-trajectory induction: for every nonempty `TightSeparated (a :: rest)`
list and every upper bound `R` of `a :: rest`, `iterPred (flipList (a :: rest)) R` preserves the
single-cell clean left front for all `0 ≤ s ≤ 11` and enters `Lock` at `a - 22` in `10` steps
(`a` even) or `a - 23` in `11` steps (`a` odd). -/
theorem tightSeparated_front_and_lock (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (R : Int) (hR : ∀ p, p ∈ a :: rest → p ≤ R) :
    (∀ s : Nat, s ≤ 11 → ∀ i, i < a + frontOff (a % 2).toNat s →
      iterPred (flipList (a :: rest)) R s i = cb i) ∧
    (a % 2 = 0 → Lock (iterPred (flipList (a :: rest)) R 10) (a - 22)) ∧
    (a % 2 = 1 → Lock (iterPred (flipList (a :: rest)) R 11) (a - 23)) := by
  induction rest generalizing a with
  | nil =>
    have hfl : flipList [a] = flip1 a := by
      funext i; unfold flipList flip1; simp
    have hcbR : ∀ i, R < i → flip1 a i = cb i := by
      rw [← hfl]; exact flipList_right_cb [a] R hR
    have heq : ∀ s : Nat, iterPred (flipList [a]) R s = iterPred (flip1 a) a s := by
      intro s; rw [hfl]; exact iterPred_eq_of_cb_right (flip1 a) R a hcbR (flip1_right_cb a) s
    refine ⟨fun s hs i hi => by rw [heq s]; exact single_cell_front_clean a s hs i hi,
      fun ha => ?_, fun ha => ?_⟩
    · rw [heq 10]
      have h := single_cell_even_lock a ha 10 (Nat.le_refl 10) (iterPred (flip1 a) a 10)
        (evol_iterPred (flip1 a) a (flip1_right_cb a) 10)
      simpa using h
    · rw [heq 11]
      have h := single_cell_odd_lock a ha 11 (Nat.le_refl 11) (iterPred (flip1 a) a 11)
        (evol_iterPred (flip1 a) a (flip1_right_cb a) 11)
      simpa using h
  | cons b rs ih =>
    cases hts with
    | cons _ _ _ hgap hrest =>
      have hR_tail : ∀ p, p ∈ b :: rs → p ≤ R := fun p hp => hR p (List.mem_cons_of_mem a hp)
      have hih := ih b hrest hR_tail
      have hih_front := hih.1
      let y := flipList (a :: b :: rs)
      let y2 := flipList (b :: rs)
      have hyR : ∀ i, R < i → y i = cb i := flipList_right_cb (a :: b :: rs) R hR
      have htail_ge : ∀ p, p ∈ b :: rs → a + tightGap a ≤ p :=
        tightSeparated_tail_ge (TightSeparated.cons a b rs hgap hrest)
      have hgap13 : 13 ≤ tightGap a := tightGap_ge_13 a
      have hy_left : ∀ i, i ≤ a → y i = flip1 a i := by
        intro i hi
        unfold y flipList flip1
        have hnot : i ∉ b :: rs := fun hmem => by have := htail_ge i hmem; omega
        simp [hnot]
      have hy_right : ∀ i, a < i → y i = y2 i := by
        intro i hi
        unfold y y2 flipList
        have hne : i ≠ a := by omega
        simp [hne]
      have hparA : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hparB : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hparA with ha | ha
      · have hga : tightGap a = 13 := by unfold tightGap; simp [ha]
        have hab : a + 13 ≤ b := by omega
        have hlock1_10 : Lock (iterPred (flip1 a) a 10) (a - 22) := by
          have h := single_cell_even_lock a ha 10 (Nat.le_refl 10) (iterPred (flip1 a) a 10)
            (evol_iterPred (flip1 a) a (flip1_right_cb a) 10)
          simpa using h
        have hagree10 : ∀ s : Nat, s ≤ 10 → ∀ i, i ≤ a - (s : Int) →
            iterPred y R s i = iterPred (flip1 a) a s i := by
          rcases hparB with hb | hb
          · -- Case 2: a even, b even => b - a ≥ 14
            have hab14 : a + 14 ≤ b := by omega
            have hparB0 : (b % 2).toNat = 0 := by simp [hb]
            have hagree9 : ∀ s : Nat, s ≤ 9 → ∀ i, i ≤ a - (s : Int) →
                iterPred y R s i = iterPred (flip1 a) a s i :=
              couple_steps a R y y2 9 hyR hy_left hy_right (fun u hu1 hu2 i hi => by
                have hf := frontOff_even_gap14 u hu1 hu2
                have hlt : i < b + frontOff (b % 2).toNat u := by rw [hparB0]; omega
                exact hih_front u (by omega) i hlt)
            intro s hs i hi
            by_cases hs9 : s ≤ 9
            · exact hagree9 s hs9 i hi
            · have hs10 : s = 10 := by omega
              subst hs10
              have hcl : iterPred y2 R 10 (a - 9) = cb (a - 9) := by
                have hlt : a - 9 < b + frontOff (b % 2).toNat 10 := by
                  rw [hparB0]; change a - 9 < b + (-22); omega
                exact hih_front 10 (by omega) (a - 9) hlt
              exact couple_black_step a R y y2 9 hyR hy_right (hagree9 9 (Nat.le_refl 9))
                (by omega) hcl i (by omega)
          · -- Case 1: a even, b odd => b - a ≥ 13
            have hparB1 : (b % 2).toNat = 1 := by simp [hb]
            exact couple_steps a R y y2 10 hyR hy_left hy_right (fun u hu1 hu2 i hi => by
              have hf := frontOff_odd_gap13 u hu1 hu2
              have hlt : i < b + frontOff (b % 2).toNat u := by rw [hparB1]; omega
              exact hih_front u (by omega) i hlt)
        have hlock10 : Lock (iterPred y R 10) (a - 22) :=
          lock_of_agree_left hlock1_10 (fun i hi => hagree10 10 (Nat.le_refl 10) i (by omega))
        have hlock11 : Lock (iterPred y R 11) (a - 26) := by
          have h := lock_pre (iterPred y R 11) (iterPred y R 10) (a - 22)
            ((iterPred_preAll y R hyR 10).pre _) hlock10
          rwa [show a - 22 - 4 = a - 26 by omega] at h
        refine ⟨fun s hs i hi => ?_, fun _ => hlock10, fun hodd => by omega⟩
        by_cases hs10 : s ≤ 10
        · have hle := frontOff_le_neg (a % 2).toNat s hs
          rw [hagree10 s hs10 i (by omega)]
          exact single_cell_front_clean a s hs i hi
        · have hs11 : s = 11 := by omega
          subst hs11
          have hparA0 : (a % 2).toNat = 0 := by simp [ha]
          rw [hparA0] at hi
          exact (lock_front hlock11).1 i (by change i < a + (-26) at hi; omega)
      · have hga : tightGap a = 16 := by unfold tightGap; simp [show a % 2 ≠ 0 by omega]
        have hab : a + 16 ≤ b := by omega
        have hlock1_11 : Lock (iterPred (flip1 a) a 11) (a - 23) := by
          have h := single_cell_odd_lock a ha 11 (Nat.le_refl 11) (iterPred (flip1 a) a 11)
            (evol_iterPred (flip1 a) a (flip1_right_cb a) 11)
          simpa using h
        have hagree11 : ∀ s : Nat, s ≤ 11 → ∀ i, i ≤ a - (s : Int) →
            iterPred y R s i = iterPred (flip1 a) a s i := by
          rcases hparB with hb | hb
          · -- Case 4: a odd, b even => b - a ≥ 17
            have hab17 : a + 17 ≤ b := by omega
            have hparB0 : (b % 2).toNat = 0 := by simp [hb]
            have hagree10 : ∀ s : Nat, s ≤ 10 → ∀ i, i ≤ a - (s : Int) →
                iterPred y R s i = iterPred (flip1 a) a s i :=
              couple_steps a R y y2 10 hyR hy_left hy_right (fun u hu1 hu2 i hi => by
                have hf := frontOff_even_gap17 u hu1 hu2
                have hlt : i < b + frontOff (b % 2).toNat u := by rw [hparB0]; omega
                exact hih_front u (by omega) i hlt)
            intro s hs i hi
            by_cases hs10 : s ≤ 10
            · exact hagree10 s hs10 i hi
            · have hs11 : s = 11 := by omega
              subst hs11
              have hcl : iterPred y2 R 11 (a - 10) = cb (a - 10) := by
                have hlt : a - 10 < b + frontOff (b % 2).toNat 11 := by
                  rw [hparB0]; change a - 10 < b + (-26); omega
                exact hih_front 11 (by omega) (a - 10) hlt
              exact couple_black_step a R y y2 10 hyR hy_right (hagree10 10 (Nat.le_refl 10))
                (by omega) hcl i (by omega)
          · -- Case 3: a odd, b odd => b - a ≥ 16
            have hparB1 : (b % 2).toNat = 1 := by simp [hb]
            exact couple_steps a R y y2 11 hyR hy_left hy_right (fun u hu1 hu2 i hi => by
              have hf := frontOff_odd_gap16 u hu1 hu2
              have hlt : i < b + frontOff (b % 2).toNat u := by rw [hparB1]; omega
              exact hih_front u (by omega) i hlt)
        have hlock11 : Lock (iterPred y R 11) (a - 23) :=
          lock_of_agree_left hlock1_11 (fun i hi => hagree11 11 (Nat.le_refl 11) i (by omega))
        refine ⟨fun s hs i hi => ?_, fun heven => by omega, fun _ => hlock11⟩
        have hle := frontOff_le_neg (a % 2).toNat s hs
        rw [hagree11 s hs i (by omega)]
        exact single_cell_front_clean a s hs i hi

/-! ### Section 5: All-`t` lock entry, front propagation, and screened infinite-tail transfer -/

/-- Every `t`-step preimage (`t ≥ 10`) of a nonempty `TightSeparated (a :: rest)` perturbation with
even leftmost cell `a` is locked at `a - 22 - 4 * (t - 10)`, for any cell count and total width. -/
theorem tightSeparated_even_preimage_locked_ge_10 (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (ha : a % 2 = 0)
    (t : Nat) (ht : 10 ≤ t) (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    Lock x (a - 22 - 4 * ((t - 10 : Nat) : Int)) := by
  let R : Int := (a :: rest).getLast (List.cons_ne_nil a rest)
  have hR : ∀ p, p ∈ a :: rest → p ≤ R := tightSeparated_le_getLast hts
  have hyR : ∀ i, R < i → flipList (a :: rest) i = cb i := flipList_right_cb (a :: rest) R hR
  let x10 := evol x (t - 10)
  have he10 : evol x10 10 = flipList (a :: rest) := by
    have := evol_add x (t - 10) 10
    rw [show t - 10 + 10 = t by omega, hevol] at this
    exact this.symm
  have hx10 : x10 = iterPred (flipList (a :: rest)) R 10 :=
    evol_unique_of_cb_right 10 x10 (iterPred (flipList (a :: rest)) R 10) R
      (by rw [he10, evol_iterPred (flipList (a :: rest)) R hyR 10])
      (fun i hi => by rw [he10]; exact hyR i hi)
  have hlock10 : Lock x10 (a - 22) := by
    rw [hx10]
    exact (tightSeparated_front_and_lock a rest hts R hR).2.1 ha
  exact lock_run x (t - 10) (a - 22) hlock10

/-- Every `t`-step preimage (`t ≥ 11`) of a nonempty `TightSeparated (a :: rest)` perturbation with
odd leftmost cell `a` is locked at `a - 23 - 4 * (t - 11)`, for any cell count and total width. -/
theorem tightSeparated_odd_preimage_locked_ge_11 (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (ha : a % 2 = 1)
    (t : Nat) (ht : 11 ≤ t) (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    Lock x (a - 23 - 4 * ((t - 11 : Nat) : Int)) := by
  let R : Int := (a :: rest).getLast (List.cons_ne_nil a rest)
  have hR : ∀ p, p ∈ a :: rest → p ≤ R := tightSeparated_le_getLast hts
  have hyR : ∀ i, R < i → flipList (a :: rest) i = cb i := flipList_right_cb (a :: rest) R hR
  let x11 := evol x (t - 11)
  have he11 : evol x11 11 = flipList (a :: rest) := by
    have := evol_add x (t - 11) 11
    rw [show t - 11 + 11 = t by omega, hevol] at this
    exact this.symm
  have hx11 : x11 = iterPred (flipList (a :: rest)) R 11 :=
    evol_unique_of_cb_right 11 x11 (iterPred (flipList (a :: rest)) R 11) R
      (by rw [he11, evol_iterPred (flipList (a :: rest)) R hyR 11])
      (fun i hi => by rw [he11]; exact hyR i hi)
  have hlock11 : Lock x11 (a - 23) := by
    rw [hx11]
    exact (tightSeparated_front_and_lock a rest hts R hR).2.2 ha
  exact lock_run x (t - 11) (a - 23) hlock11

/-- Universal 13/16-gap multi-cell lock entry (any cell count and total width): every `t`-step
preimage (`t ≥ 11`) of `flipList (a :: rest)` with `TightSeparated (a :: rest)` is locked. -/
theorem tightSeparated_preimage_locked_ge_11 (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (t : Nat) (ht : 11 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    ∃ L, Lock x L := by
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hpar with ha | ha
  · exact ⟨a - 22 - 4 * ((t - 10 : Nat) : Int),
      tightSeparated_even_preimage_locked_ge_10 a rest hts ha t (by omega) x hevol⟩
  · exact ⟨a - 23 - 4 * ((t - 11 : Nat) : Int),
      tightSeparated_odd_preimage_locked_ge_11 a rest hts ha t ht x hevol⟩

/-- Existence of a locked 11-step preimage for every nonempty `TightSeparated (a :: rest)` list of
arbitrary cell count and total width. -/
theorem tightSeparated_perturbation_enters_lock (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) :
    ∃ x L, evol x 11 = flipList (a :: rest) ∧ Lock x L := by
  let R : Int := (a :: rest).getLast (List.cons_ne_nil a rest)
  have hyR : ∀ i, R < i → flipList (a :: rest) i = cb i :=
    flipList_right_cb (a :: rest) R (tightSeparated_le_getLast hts)
  let x := iterPred (flipList (a :: rest)) R 11
  have he : evol x 11 = flipList (a :: rest) := evol_iterPred (flipList (a :: rest)) R hyR 11
  obtain ⟨L, hL⟩ := tightSeparated_preimage_locked_ge_11 a rest hts 11 (Nat.le_refl 11) x he
  exact ⟨x, L, he, hL⟩

/-- Exact four-cells-per-step left front propagation along all earlier predecessors of every
nonempty `TightSeparated (a :: rest)` perturbation. -/
theorem tightSeparated_preimage_front_exact (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (t : Nat) (ht : 11 ≤ t)
    (u : Nat) (x : Int → Bool) (hevol : evol x (u + t) = flipList (a :: rest)) :
    ∃ L, Lock (evol x u) L ∧
      (∀ i, i < L - 4 * (u : Int) → x i = cb i) ∧
      x (L - 4 * (u : Int)) = !cb (L - 4 * (u : Int)) := by
  have he : evol (evol x u) t = flipList (a :: rest) := by rw [← evol_add x u t, hevol]
  obtain ⟨L, hL⟩ := tightSeparated_preimage_locked_ge_11 a rest hts t ht (evol x u) he
  exact ⟨L, hL, front_exact x u L hL⟩

/-- Screened infinite-tail corollary (even leftmost cell): any whole-line configuration `x`
matching `flipList (a :: rest)` through `R = (a :: rest).getLast _` at time `10`, followed by a
32-cell checkerboard buffer `(R, R + 32]` (arbitrary infinite right tail beyond `R + 32`), satisfies
`Lock x (a - 22)`. -/
theorem screened_tightSeparated_even_locked (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (ha : a % 2 = 0) (x : Int → Bool)
    (hleft : ∀ i, i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) →
      evol x 10 i = flipList (a :: rest) i)
    (hgap : ∀ i, (a :: rest).getLast (List.cons_ne_nil a rest) < i →
      i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) + 32 → evol x 10 i = cb i) :
    Lock x (a - 22) := by
  let R : Int := (a :: rest).getLast (List.cons_ne_nil a rest)
  have hR : ∀ p, p ∈ a :: rest → p ≤ R := tightSeparated_le_getLast hts
  have haR : a ≤ R := hR a (List.mem_cons_self ..)
  have hyR : ∀ i, R < i → flipList (a :: rest) i = cb i := flipList_right_cb (a :: rest) R hR
  let ref := iterPred (flipList (a :: rest)) R 10
  have href_evol : evol ref 10 = flipList (a :: rest) :=
    evol_iterPred (flipList (a :: rest)) R hyR 10
  have href_lock : Lock ref (a - 22) :=
    (tightSeparated_front_and_lock a rest hts R hR).2.1 ha
  exact evol_lock_of_screened_cluster 10 x ref R (a - 22) (by omega)
    (fun i hi => by rw [href_evol]; exact hleft i hi)
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; exact hyR i h1)
    href_lock

/-- Screened infinite-tail corollary (odd leftmost cell): any whole-line configuration `x`
matching `flipList (a :: rest)` through `R = (a :: rest).getLast _` at time `11`, followed by a
35-cell checkerboard buffer `(R, R + 35]` (arbitrary infinite right tail beyond `R + 35`), satisfies
`Lock x (a - 23)`. -/
theorem screened_tightSeparated_odd_locked (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (ha : a % 2 = 1) (x : Int → Bool)
    (hleft : ∀ i, i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) →
      evol x 11 i = flipList (a :: rest) i)
    (hgap : ∀ i, (a :: rest).getLast (List.cons_ne_nil a rest) < i →
      i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) + 35 → evol x 11 i = cb i) :
    Lock x (a - 23) := by
  let R : Int := (a :: rest).getLast (List.cons_ne_nil a rest)
  have hR : ∀ p, p ∈ a :: rest → p ≤ R := tightSeparated_le_getLast hts
  have haR : a ≤ R := hR a (List.mem_cons_self ..)
  have hyR : ∀ i, R < i → flipList (a :: rest) i = cb i := flipList_right_cb (a :: rest) R hR
  let ref := iterPred (flipList (a :: rest)) R 11
  have href_evol : evol ref 11 = flipList (a :: rest) :=
    evol_iterPred (flipList (a :: rest)) R hyR 11
  have href_lock : Lock ref (a - 23) :=
    (tightSeparated_front_and_lock a rest hts R hR).2.2 ha
  exact evol_lock_of_screened_cluster 11 x ref R (a - 23) (by omega)
    (fun i hi => by rw [href_evol]; exact hleft i hi)
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; exact hyR i h1)
    href_lock

/-- Unified screened infinite-tail lock entry: for any `t ≥ 11`, any whole-line configuration `x`
whose `t`-step image matches `flipList (a :: rest)` through `R = (a :: rest).getLast _` followed by
a 32-cell (`a` even) or 35-cell (`a` odd) checkerboard buffer enters `Lock` at the exact single-cell
trajectory position. -/
theorem screened_tightSeparated_locked (a : Int) (rest : List Int)
    (hts : TightSeparated (a :: rest)) (t : Nat) (ht : 11 ≤ t) (x : Int → Bool)
    (hleft : ∀ i, i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) →
      evol x t i = flipList (a :: rest) i)
    (hgap : ∀ i, (a :: rest).getLast (List.cons_ne_nil a rest) < i →
      i ≤ (a :: rest).getLast (List.cons_ne_nil a rest) + (if a % 2 = 0 then 32 else 35) →
      evol x t i = cb i) :
    Lock x (if a % 2 = 0 then a - 22 - 4 * ((t - 10 : Nat) : Int)
      else a - 23 - 4 * ((t - 11 : Nat) : Int)) := by
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hpar with ha | ha
  · simp only [ha, ↓reduceIte] at hgap ⊢
    let x10 := evol x (t - 10)
    have he10 : evol x10 10 = evol x t := by
      have := evol_add x (t - 10) 10
      rw [show t - 10 + 10 = t by omega] at this
      exact this.symm
    have hlock10 : Lock x10 (a - 22) :=
      screened_tightSeparated_even_locked a rest hts ha x10
        (fun i hi => by rw [he10]; exact hleft i hi)
        (fun i h1 h2 => by rw [he10]; exact hgap i h1 h2)
    exact lock_run x (t - 10) (a - 22) hlock10
  · have hne : a % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hgap ⊢
    let x11 := evol x (t - 11)
    have he11 : evol x11 11 = evol x t := by
      have := evol_add x (t - 11) 11
      rw [show t - 11 + 11 = t by omega] at this
      exact this.symm
    have hlock11 : Lock x11 (a - 23) :=
      screened_tightSeparated_odd_locked a rest hts ha x11
        (fun i hi => by rw [he11]; exact hleft i hi)
        (fun i h1 h2 => by rw [he11]; exact hgap i h1 h2)
    exact lock_run x (t - 11) (a - 23) hlock11

/-! ### Section 6: Sharpness of thresholds 13 (even) and 16 (odd) for 10/11-step lock entry -/

private def flipListPlanesAux (ps : List Int) (R : Int) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, k =>
    (if flipList ps (R - (k : Int)) then 1 else 0) :: flipListPlanesAux ps R rem (k + 1)

private def flipListPlanes (ps : List Int) (R : Int) (len : Nat) : List Nat :=
  flipListPlanesAux ps R len 0

private theorem flipListPlanesAux_spec (ps : List Int) (R : Int) :
    ∀ (rem k : Nat),
      (flipListPlanesAux ps R rem k).length = rem ∧
      ∀ (r : Nat) (hr : r < (flipListPlanesAux ps R rem k).length),
        (flipListPlanesAux ps R rem k)[r].testBit 0 = flipList ps (R - ((k + r : Nat) : Int))
  | 0, _ => ⟨rfl, fun _ hr => by simp [flipListPlanesAux] at hr⟩
  | rem + 1, k => by
    have ih := flipListPlanesAux_spec ps R rem (k + 1)
    refine ⟨by simp [flipListPlanesAux, ih.1], fun r hr => ?_⟩
    cases r with
    | zero =>
      simp only [flipListPlanesAux, List.getElem_cons_zero, Nat.add_zero]
      cases flipList ps (R - (k : Int)) <;> rfl
    | succ r =>
      simp only [flipListPlanesAux, List.getElem_cons_succ]
      have h := ih.2 r (by simpa [flipListPlanesAux] using hr)
      rwa [show k + 1 + r = k + (r + 1) by omega] at h

private theorem flipListPlanes_ok (ps : List Int) (R : Int) (len : Nat)
    (hhi : ∀ p, p ∈ ps → p ≤ R) (hlo : ∀ p, p ∈ ps → R - (len : Int) < p) :
    (flipListPlanes ps R len).length = len ∧
    PlanesOk 1 (fun _ => flipList ps) R (flipListPlanes ps R len) := by
  have hspec := flipListPlanesAux_spec ps R len 0
  have hlen : (flipListPlanes ps R len).length = len := hspec.1
  refine ⟨hlen, fun _ _ => flipList_right_cb ps R hhi, ?_, ?_⟩
  · intro _ _ i hi
    rw [hlen] at hi
    unfold flipList
    have hnot : i ∉ ps := fun hmem => by have := hlo i hmem; omega
    simp [hnot]
  · intro j hj k hk
    have hj0 : j = 0 := by omega
    subst hj0
    show (flipListPlanesAux ps R len 0)[k].testBit 0 = flipList ps (R - (k : Int))
    simpa only [Nat.zero_add] using hspec.2 k hk

private theorem check_even_gap12_pair_notLock11 :
    let ps0 := flipListPlanes [0, 12] 12 13
    let res := iterStep (allOnes 1) 11 (cb 12) ps0
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((12 : Int) - (11 : Int) - ((13 + 3 * 11 : Nat) : Int) + 1 + (23 : Int))
    checkNotLocked1 23 pPos diffs = true := by decide +kernel

private theorem check_even_gap12_five_notLock10 :
    let ps0 := flipListPlanes [0, 12, 24, 36, 48] 48 49
    let res := iterStep (allOnes 1) 10 (cb 48) ps0
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((48 : Int) - (10 : Int) - ((49 + 3 * 10 : Nat) : Int) + 1 + (18 : Int))
    checkNotLocked1 18 pPos diffs = true := by decide +kernel

private theorem check_odd_gap15_pair_notLock11 :
    let ps0 := flipListPlanes [1, 16] 16 16
    let res := iterStep (allOnes 1) 11 (cb 16) ps0
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((16 : Int) - (11 : Int) - ((16 + 3 * 11 : Nat) : Int) + 1 + (21 : Int))
    checkNotLocked1 21 pPos diffs = true := by decide +kernel

private theorem check_odd_gap15_five_notLock11 :
    let ps0 := flipListPlanes [1, 16, 29, 44, 57] 57 57
    let res := iterStep (allOnes 1) 11 (cb 57) ps0
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((57 : Int) - (11 : Int) - ((57 + 3 * 11 : Nat) : Int) + 1 + (21 : Int))
    checkNotLocked1 21 pPos diffs = true := by decide +kernel

/-- Sharpness of the even threshold `13` for 10/11-step lock entry: the unique 11-step preimage of
`flipList [0, 12]` (gap `12`) is not locked at any position. -/
theorem even_gap12_pair_not_locked_at_11 (x : Int → Bool) (hevol : evol x 11 = flipList [0, 12]) :
    ¬ ∃ L, Lock x L := by
  have hok := flipListPlanes_ok [0, 12] 12 13
    (fun p hp => by simp at hp; omega) (fun p hp => by simp at hp; omega)
  have huniq : x = iterPred (flipList [0, 12]) 12 11 :=
    evol_unique_of_cb_right 11 x (iterPred (flipList [0, 12]) 12 11) 12
      (by rw [hevol, evol_iterPred (flipList [0, 12]) 12 (hok.2.1 0 (by omega)) 11])
      (fun i hi => by rw [hevol]; exact hok.2.1 0 (by omega) i hi)
  rw [huniq]
  exact singleLane_notLocked_sound 11 23 (flipList [0, 12]) 12 (flipListPlanes [0, 12] 12 13)
    hok.2 (by simpa [hok.1] using check_even_gap12_pair_notLock11)

/-- Sharpness of the even threshold `13` for 10-step lock entry: the unique 10-step preimage of
`flipList [0, 12]` (gap `12`) is not locked at any position. -/
theorem even_gap12_pair_not_locked_at_10 (x : Int → Bool) (hevol : evol x 10 = flipList [0, 12]) :
    ¬ ∃ L, Lock x L := by
  rintro ⟨L, hL⟩
  have hyR : ∀ i, (12 : Int) < i → flipList [0, 12] i = cb i :=
    flipList_right_cb [0, 12] 12 (fun p hp => by simp at hp; omega)
  let x11 := iterPred (flipList [0, 12]) 12 11
  have he11 : evol x11 11 = flipList [0, 12] := evol_iterPred (flipList [0, 12]) 12 hyR 11
  have hx1_eq : evol x11 1 = x :=
    evol_unique_of_cb_right 10 (evol x11 1) x 12
      (by rw [← evol_add x11 1 10, he11, hevol])
      (fun i hi => by rw [← evol_add x11 1 10, he11]; exact hyR i hi)
  have hlock11 : Lock x11 (L - 4) :=
    lock_pre x11 (evol x11 1) L ((preAll_evol x11 0).pre _) (by rw [hx1_eq]; exact hL)
  exact even_gap12_pair_not_locked_at_11 x11 he11 ⟨L - 4, hlock11⟩

/-- Multi-cell sharpness of the even threshold `13` for 10-step lock entry: the unique 10-step
preimage of the 5-cell gap-12 list `flipList [0, 12, 24, 36, 48]` is not locked at any position. -/
theorem even_gap12_five_not_locked_at_10 (x : Int → Bool)
    (hevol : evol x 10 = flipList [0, 12, 24, 36, 48]) :
    ¬ ∃ L, Lock x L := by
  have hok := flipListPlanes_ok [0, 12, 24, 36, 48] 48 49
    (fun p hp => by simp at hp; omega) (fun p hp => by simp at hp; omega)
  have huniq : x = iterPred (flipList [0, 12, 24, 36, 48]) 48 10 :=
    evol_unique_of_cb_right 10 x (iterPred (flipList [0, 12, 24, 36, 48]) 48 10) 48
      (by rw [hevol, evol_iterPred (flipList [0, 12, 24, 36, 48]) 48 (hok.2.1 0 (by omega)) 10])
      (fun i hi => by rw [hevol]; exact hok.2.1 0 (by omega) i hi)
  rw [huniq]
  exact singleLane_notLocked_sound 10 18 (flipList [0, 12, 24, 36, 48]) 48
    (flipListPlanes [0, 12, 24, 36, 48] 48 49) hok.2
    (by simpa [hok.1] using check_even_gap12_five_notLock10)

/-- Sharpness of the odd threshold `16` for 11-step lock entry: the unique 11-step preimage of
`flipList [1, 16]` (gap `15`) is not locked at any position. -/
theorem odd_gap15_pair_not_locked_at_11 (x : Int → Bool) (hevol : evol x 11 = flipList [1, 16]) :
    ¬ ∃ L, Lock x L := by
  have hok := flipListPlanes_ok [1, 16] 16 16
    (fun p hp => by simp at hp; omega) (fun p hp => by simp at hp; omega)
  have huniq : x = iterPred (flipList [1, 16]) 16 11 :=
    evol_unique_of_cb_right 11 x (iterPred (flipList [1, 16]) 16 11) 16
      (by rw [hevol, evol_iterPred (flipList [1, 16]) 16 (hok.2.1 0 (by omega)) 11])
      (fun i hi => by rw [hevol]; exact hok.2.1 0 (by omega) i hi)
  rw [huniq]
  exact singleLane_notLocked_sound 11 21 (flipList [1, 16]) 16 (flipListPlanes [1, 16] 16 16)
    hok.2 (by simpa [hok.1] using check_odd_gap15_pair_notLock11)

/-- Multi-cell sharpness of the odd threshold `16` for 11-step lock entry: the unique 11-step
preimage of the 5-cell list `flipList [1, 16, 29, 44, 57]` (alternating gaps `15` after odd
positions and `13` after even positions) is not locked at any position. -/
theorem odd_gap15_five_not_locked_at_11 (x : Int → Bool)
    (hevol : evol x 11 = flipList [1, 16, 29, 44, 57]) :
    ¬ ∃ L, Lock x L := by
  have hok := flipListPlanes_ok [1, 16, 29, 44, 57] 57 57
    (fun p hp => by simp at hp; omega) (fun p hp => by simp at hp; omega)
  have huniq : x = iterPred (flipList [1, 16, 29, 44, 57]) 57 11 :=
    evol_unique_of_cb_right 11 x (iterPred (flipList [1, 16, 29, 44, 57]) 57 11) 57
      (by rw [hevol, evol_iterPred (flipList [1, 16, 29, 44, 57]) 57 (hok.2.1 0 (by omega)) 11])
      (fun i hi => by rw [hevol]; exact hok.2.1 0 (by omega) i hi)
  rw [huniq]
  exact singleLane_notLocked_sound 11 21 (flipList [1, 16, 29, 44, 57]) 57
    (flipListPlanes [1, 16, 29, 44, 57] 57 57) hok.2
    (by simpa [hok.1] using check_odd_gap15_five_notLock11)

end Rule30CheckerboardSeparatedLists
end Ruliology.CellularAutomata
