module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111RepeatCheck
public import Ruliology.CellularAutomata.Rule30PeriodFour0111WallFreeBlanks

/-!
# Repeated `0100110` blocks in finite wall-free white `0111` sample windows

Extends `Rule30PeriodFour0111WallFreeBlanks` from a single leading `0100110`
block (`r = 1`, `27` samples) to every block multiplicity `r ≥ 1` across
arbitrary finite white sample windows on `0111`-driven right halves
`x : Nat → Bool`, without assuming any future black sample:

* `wall_avoids_repeat` and `shallow_wall_avoids_repeat`: every row on rung
  `d < r` of the `(2, 2)` wall keeps all subsequent samples white without
  forming `Repeat _ false r`, and for every `r ≥ 1` the finitely supported
  start `seedTowerAt 2 2 (r - 1)` enters rung `r - 1` at tick `0`, avoids
  every shallower rung `d < r - 1` at all ticks, and keeps every sample white
  without ever forming `Repeat _ false r`. Excluding rungs `d < r` is
  therefore necessary in wall depth for every `r ≥ 1`.
* `middle`: a `9,678`-leaf `(low, high)` prefix-tree cut around `134` in
  `Rule30Certificates.PeriodFour0111RepeatCheck` proves that `255` consecutive
  white samples `m .. m + 254` avoiding `AtWall x d (4 * (m + 254))` for
  `d < 2` force `Block (sampleRow x (m + 120)) 0 false` at fixed offset `120`.
* `consecutive`, `drop_seven_sampleRow`, `drop_seven_wall`: two consecutive
  samples starting with `0100110` force site `8` of the first row to be white
  and column `7` over the four ticks to follow `wordAt w0111`, so shifting
  seven sites right (`drop`) commutes with `sampleRow` along any run of
  leading `0100110` samples and lifts `AtWall` from rung `d` to `d + 1`.
* `upper_two`, `before_black_two`, `lower_two`: an `11,720`-leaf prefix tree
  with bounds `0 .. 85` in `Rule30Certificates.PeriodFour0111RepeatCheck`
  proves that `86` consecutive white samples avoiding `AtWall` for `d < 2`
  force `Repeat (sampleRow x (m + i)) false 2` at some `i < 86` (with no
  future black sample required, and in particular across any completed return
  gap `g ≥ 87`), while `rowOfNat 0xe7a3bd2c9eaecc3e` keeps `72` consecutive
  white samples without `Repeat _ false 2` and avoids `AtWall` at all rungs
  through tick `288` before turning black at sample `72`.
* `wall_free_blank_forces_repeat` and `blank_plateau_forces_repeat`: for
  every `r ≥ 1` and `B r = if r ≤ 1 then 27 else 86 + 255 * (r - 2)`, `B r`
  consecutive white samples avoiding `AtWall` at rungs `d < r` force
  `Repeat (sampleRow x (m + i)) false r` at some `i < B r`; and for every
  `W ≥ 255 * r`, `W` consecutive white samples avoiding `AtWall` at rungs
  `d ≤ r` force `Repeat (sampleRow x n) false r` at every interior sample
  `m + 120 * r ≤ n ≤ m + W - 135 * r`.

Unlike `Rule30PeriodFour0111TileStacks`, which assumes a future black sample
(`First x N`) to obtain `r` copies across `46 * r ≤ n ≤ N - 109 * r`, the
window theorems here require no future black sample and apply to any finite
white sample interval avoiding shallow `(2, 2)` walls. Exact minimal two-block
thresholds between `73` and `86`, exclusion of `0111` at arbitrary onset, and
Prize Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111BlankRepeat

open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30StripCertificates (seg length_seg)
open Rule30Ether (drv drv_col0 drv_init seg_congr etherRow w0111 wordAt aligned_0111_2)
open Rule30DrivenPrefix (packed packed_sound)
open Rule30PeriodFourLockTower (winDrv frameAt frameAt_ether baseOffset depthAt widthAt
  seg_join seg_take InEtherWallAt persists_at wall_take7_ne_ether seedTowerAt seed_finite_at
  seed_entry_at)
open Rule30PeriodFourNearWallFlushing (prefixMask prefixMask_lt prefixMask_testBit)
open Rule30PeriodFour0111Preimages (AtWall sample wall_zero no_lower_entry)
open Rule30PeriodFour0111TiledBlocks (Block Repeat drop)
open Rule30PeriodFour0111WallFreeBlanks (sampleRow sampleRow_add prefixMask_succ NextBlackSample
  wall_free_blank_forces_E)
open Rule30Certificates.PeriodFour0111RepeatCheck

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

private def Frame (y : Nat → Bool) (d : Nat) : Prop :=
  InEtherWallAt 2 2 d 0 (seg (fun i => y (i + 1)) (widthAt 2 d))

private theorem frame_iff {x : Nat → Bool} {m d : Nat} :
    AtWall x d (4 * m) ↔ Frame (sampleRow x m) d := by
  simp only [AtWall, winDrv, Rule30Ether.rowOf, Frame, sampleRow,
    Nat.zero_add, show 4 * m % 4 = 0 by omega]

private theorem lift_frame {y : Nat → Bool} {d : Nat}
    (a : Block y 0 false) (f : Frame (drop y) d) : Frame y (d + 1) := by
  obtain ⟨v, hv, eq⟩ := f
  refine ⟨v, hv, ?_⟩
  rw [frameAt, ← eq, show widthAt 2 (d + 1) = 7 + widthAt 2 d by unfold widthAt; omega, seg_join]
  congr 1
  · change seg (fun i => y (i + 1)) 7 = seg (50 : Nat).testBit 7
    apply seg_congr
    intro i hi
    have ha := a i hi
    rw [Nat.zero_add] at ha
    exact ha

theorem wall_avoids_repeat {x : Nat → Bool} {d t r m : Nat}
    (hit : AtWall x d t) (lt : d < r) (le : t ≤ 4 * m) :
    sample x m = false ∧ ¬ Repeat (sampleRow x m) false r := by
  refine ⟨wall_zero hit m le, fun rep => ?_⟩
  have a := persists_at aligned_0111_2 d t x hit (4 * m - t)
  rw [Nat.add_sub_of_le le] at a
  obtain ⟨v, hv, eq⟩ := frame_iff.mp a
  rw [show widthAt 2 d = 7 * d + 13 by unfold widthAt baseOffset; omega, seg_join,
    frameAt_ether, show depthAt 2 d = 7 * d by unfold depthAt baseOffset; omega] at eq
  have hdrop := congrArg (List.drop (7 * d)) eq
  rw [List.drop_left' (length_seg _ _), List.drop_left' (by rw [etherRow, length_seg])] at hdrop
  have htake := congrArg (List.take 7) hdrop
  rw [seg_take _ _ _ (by decide : 7 ≤ 13)] at htake
  have htile : seg (fun i => sampleRow x m (7 * d + (i + 1))) 7 = etherRow 2 2 7 := by
    have hseg : seg (fun i => sampleRow x m (7 * d + (i + 1))) 7 = seg (50 : Nat).testBit 7 := by
      apply seg_congr
      intro i hi
      rw [← Nat.add_assoc]
      exact rep d lt i hi
    exact hseg.trans (by decide : seg (50 : Nat).testBit 7 = etherRow 2 2 7)
  exact wall_take7_ne_ether (2, v) hv ⟨2, by decide⟩ (htake.symm.trans htile)

theorem shallow_wall_avoids_repeat (r : Nat) (hr : 1 ≤ r) :
    let x := seedTowerAt 2 2 (r - 1)
    (∀ p, widthAt 2 (r - 1) < p → x p = false) ∧ AtWall x (r - 1) 0 ∧
      (∀ d, d < r - 1 → ∀ t, ¬ AtWall x d t) ∧
      ∀ m, sample x m = false ∧ ¬ Repeat (sampleRow x m) false r := by
  have hit : AtWall (seedTowerAt 2 2 (r - 1)) (r - 1) 0 := seed_entry_at w0111 2 2 (r - 1)
  exact ⟨(seed_finite_at 2 2 (r - 1)).2, hit,
    fun d hd t => no_lower_entry hit d t hd,
    fun m => wall_avoids_repeat hit (by omega) (Nat.zero_le _)⟩

private def off (x : Nat → Bool) (j i : Nat) : Bool := x (j + i)

private theorem follow (y : Nat → Bool) (j T : Nat)
    (h : ∀ t, t < T → drv (wordAt w0111) y t j = wordAt w0111 t) (t : Nat) (ht : t ≤ T)
    (i : Nat) (hi : i = 0 → t < T) :
    drv (wordAt w0111) y t (j + i) = drv (wordAt w0111) (off y j) t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => exact (h 0 (hi rfl)).trans (drv_col0 _ _ _).symm
    | succ i => rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]; rfl
  | succ t ih =>
    cases i with
    | zero => exact (h _ (hi rfl)).trans (drv_col0 _ _ _).symm
    | succ i =>
      rw [← Nat.add_assoc, drv, drv, Nat.add_assoc j i 1, Nat.add_assoc j i 2,
        ih (by omega) i (by omega), ih (by omega) (i + 1) (by omega), ih (by omega) (i + 2) (by omega)]

private def pad (x : Nat → Bool) (p : Nat) : Bool :=
  if p ≤ 4 then (6 : Nat).testBit (p - 1) else x (p - 4)

private theorem pad_four (x : Nat → Bool) (h : x 1 = false) (j : Nat) :
    drv (wordAt w0111) (pad x) 4 (j + 5) = sampleRow x 1 (j + 1) := by
  have b (t : Nat) (_ : t < 4) : drv (wordAt w0111) (pad x) t 4 = wordAt w0111 t := by
    match t with
    | 0 | 1 | 2 | 3 =>
      simp [drv, pad, h, Rule30Jen.rule, wordAt, w0111,
        show (6 : Nat).testBit 1 = true by decide, show (6 : Nat).testBit 2 = true by decide,
        show (6 : Nat).testBit 3 = false by decide]
  rw [show j + 5 = 4 + (j + 1) by omega, follow _ 4 4 b 4 (by decide) (j + 1) (by omega)]
  have pos (i : Nat) : off (pad x) 4 (i + 1) = x (i + 1) := by
    rw [off, pad, ite_eq_right (by omega), show 4 + (i + 1) - 4 = i + 1 by omega]
  have agree (t p : Nat) : drv (wordAt w0111) (off (pad x) 4) t p = drv (wordAt w0111) x t p := by
    induction t generalizing p with
    | zero =>
      cases p with
      | zero => rfl
      | succ p => rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega), pos]
    | succ t ih =>
      cases p with
      | zero => rfl
      | succ p => rw [drv, drv, ih, ih, ih]
  exact agree _ _

private def bits (x : Nat → Bool) (j l : Nat) : Nat := prefixMask (off (pad x) j) l

private theorem bits_testBit (x : Nat → Bool) (j l i : Nat) :
    (bits x j l).testBit i = (decide (i < l) && off (pad x) j (i + 1)) := by
  unfold bits prefixMask
  exact Rule30PeriodFourNearWallFlushing.code_testBit _ l i

private theorem bits_zero (x : Nat → Bool) : bits x 0 4 = 6 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bits_testBit]
  by_cases hi : i < 4
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [off, pad] <;> decide
  · simp [hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 6 < 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) (show 4 ≤ i by omega)))]

private theorem cone (x : Nat → Bool) (white : x 1 = false) (j : Nat) :
    (packed (wordAt w0111) (bits x j 9) 4).testBit 4 = sampleRow x 1 (j + 1) := by
  let z := bits x j 9
  have agree (t p : Nat) (lo : t < p) (hi : p + t ≤ 9) :
      drv (wordAt w0111) (rowOfNat z) t p = drv (wordAt w0111) (pad x) t (j + p) := by
    induction t generalizing p with
    | zero =>
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [drv_init _ _ _ (by omega), drv_init _ _ _ (by omega)]
      exact prefixMask_testBit (off (pad x) j) 9 p (by omega)
    | succ t ih =>
      cases p with
      | zero => omega
      | succ p =>
        rw [← Nat.add_assoc, drv, drv, Nat.add_assoc j p 1, Nat.add_assoc j p 2,
          ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
  rw [packed_sound (wordAt w0111) (rowOfNat z) z (fun _ => rfl) 4 4,
    agree 4 5 (by decide) (by decide), pad_four _ white]

private theorem lookup : ∀ z : Fin 512, ∀ k : Fin 6,
    let w := 2 ^ (4 + k.val)
    let e := emit (w + z.val % w)
    (e = 2 → k.val < 5) ∧
      (e ≠ 2 → 0 < k.val ∧ (Nat.beq e 1) = (packed (wordAt w0111) z.val 4).testBit 4) := by
  decide +kernel

private theorem next_bit {x : Nat → Bool} (white : x 1 = false) (j l : Nat)
    (hl : 4 ≤ l) (hu : l ≤ 9) :
    let e := emit (2 ^ l + bits x j l)
    (e = 2 → l < 9) ∧ (e ≠ 2 → 4 < l ∧ (Nat.beq e 1) = sampleRow x 1 (j + 1)) := by
  have p : bits x j 9 % (2 ^ l) = bits x j l := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, bits_testBit]
    by_cases a : i < l
    · simp [a, show i < 9 by omega]
    · simp [a]
  have u := lookup ⟨bits x j 9, prefixMask_lt _ _⟩ ⟨l - 4, by omega⟩
  dsimp only at u ⊢
  rw [show 4 + (l - 4) = l by omega, p, cone x white] at u
  exact ⟨fun e => by have := u.1 e; omega, fun e => ⟨by have := (u.2 e).1; omega, (u.2 e).2⟩⟩

private theorem half (x : Nat → Bool) (j l : Nat) :
    Nat.shiftRight (2 ^ (l + 1) + bits x j (l + 1)) 1 = 2 ^ l + bits x (j + 1) l := by
  have h : bits x j (l + 1) >>> 1 = bits x (j + 1) l := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight, bits_testBit, off]
    simp only [Nat.add_comm 1 i, Nat.add_lt_add_iff_right, show j + (i + 1 + 1) = j + 1 + (i + 1) by omega]
  change (2 ^ (l + 1) + bits x j (l + 1)) >>> 1 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  rw [Nat.shiftRight_eq_div_pow] at h
  simp only [Nat.pow_one] at h ⊢
  omega

private def path (u : Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => u
  | n + 1 => branch (path u x n) (x (n + 1))

private theorem compare_path (u : Nat) (x : Nat → Bool) (white : x 1 = false)
    (r n j l : Nat) (hl : 4 ≤ l) (hu : l ≤ 9) (idx : j + l = n + 4)
    (ok : cross r (path u x n) (path u (sampleRow x 1) j) (2 ^ l + bits x j l) (2 ^ l) = true) :
    ∃ i k, high (path u (sampleRow x 1) k) ≤ low (path u x i) := by
  induction r generalizing n j l with
  | zero => contradiction
  | succ r ih =>
    rw [cross] at ok
    cases e : Nat.ble (high (path u (sampleRow x 1) j)) (low (path u x n)) with
    | true => exact ⟨n, j, Nat.ble_eq.mp e⟩
    | false =>
      simp only [e, Bool.cond_false] at ok
      have test := next_bit white j l hl hu
      cases g : Nat.beq (emit (2 ^ l + bits x j l)) 2 with
      | true =>
        have _ := test.1 (Nat.eq_of_beq_eq_true g)
        simp only [g, Bool.cond_true, Bool.and_eq_true] at ok
        apply ih (n + 1) j (l + 1) (by omega) (by omega) (by omega)
        have b : bits x j (l + 1) = bits x j l + if x (n + 1) then 2 ^ l else 0 := by
          unfold bits
          rw [prefixMask_succ]
          have a : off (pad x) j (l + 1) = x (n + 1) := by
            rw [off, pad, ite_eq_right (by omega), show j + (l + 1) - 4 = n + 1 by omega]
          rw [a]
        rw [path, b, Nat.pow_succ]
        cases v : x (n + 1) with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [show 2 ^ l * 2 + bits x j l = (2 ^ l + bits x j l) + 2 ^ l by omega]
          exact ok.1
        | true =>
          simp only [ite_true]
          rw [show 2 ^ l * 2 + (bits x j l + 2 ^ l) = (2 ^ l + bits x j l) + 2 ^ l * 2 by omega]
          exact ok.2
      | false =>
        obtain ⟨_, bit⟩ := test.2 (fun h => by rw [h] at g; contradiction)
        simp only [g, Bool.cond_false, bit] at ok
        cases l with
        | zero => omega
        | succ l =>
          rw [half, show Nat.shiftRight (2 ^ (l + 1)) 1 = 2 ^ l by
            change 2 ^ (l + 1) >>> 1 = _
            rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_one]; omega] at ok
          exact ih n (j + 1) l (by omega) (by omega) (by omega) ok

private theorem block_of_low {y : Nat → Bool} {n : Nat} (le : 7 ≤ n)
    (h : prefixMask y n % 128 = 50) : Block y 0 false := by
  intro i hi
  change y (0 + i + 1) = (50 : Nat).testBit i
  rw [Nat.zero_add, ← h, show 128 = 2 ^ 7 by decide, Nat.testBit_mod_two_pow, decide_eq_true hi,
    Bool.true_and, prefixMask_testBit y n i (by omega)]

private theorem bounds (okLeaf : Nat → Nat → Nat → Bool) (u : Nat) (x : Nat → Bool) (n r : Nat)
    (ok : valid okLeaf r n (prefixMask x n) (path u x n) = true) :
    let a := path u x (n + r)
    (∃ m, okLeaf m (prefixMask x m) a = true) ∧
      ∀ k, n ≤ k → low (path u x k) ≤ low a ∧ high a ≤ high (path u x k) := by
  induction r generalizing n with
  | zero => contradiction
  | succ r ih =>
    rw [valid] at ok
    cases e : Nat.blt (path u x n) 65536 with
    | true =>
      simp only [e, Bool.cond_true] at ok
      have stay (k : Nat) (le : n ≤ k) : path u x k = path u x n := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
        clear le
        induction d with
        | zero => rfl
        | succ d a => rw [Nat.add_succ, path, a, branch, e]; rfl
      dsimp only
      rw [stay _ (by omega)]
      exact ⟨⟨n, ok⟩, fun k h => by rw [stay k h]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
    | false =>
      simp only [e, Bool.cond_false, Bool.and_eq_true] at ok
      have step : sub (path u x n) (path u x (n + 1)) = true ∧
          valid okLeaf r (n + 1) (prefixMask x (n + 1)) (path u x (n + 1)) = true := by
        rw [path, prefixMask_succ]
        cases b : x (n + 1)
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          exact ⟨ok.1.1.1, ok.1.2⟩
        · simp only [ite_true]
          rw [show 2 ^ n = Nat.shiftLeft 1 n by change 2 ^ n = 1 <<< n; simp [Nat.shiftLeft_eq]]
          exact ⟨ok.1.1.2, ok.2⟩
      obtain ⟨g, h⟩ := ih _ step.2
      dsimp only
      rw [show n + (r + 1) = n + 1 + r by omega]
      refine ⟨g, fun k hk => ?_⟩
      by_cases lt : n + 1 ≤ k
      · exact h k lt
      have p := step.1
      simp only [sub, Bool.and_eq_true, Nat.ble_eq] at p
      have b := h (n + 1) (Nat.le_refl _)
      rw [show k = n by omega]
      exact ⟨Nat.le_trans p.1 b.1, Nat.le_trans b.2 p.2⟩

private def tag (x : Nat → Bool) : Nat := path data x 44

private theorem labels (y : Nat → Bool) (white : y 1 = false) (safe : ∀ d, d < 2 → ¬ Frame y d) :
    (low (tag y) < high (tag y) ∧ low (tag y) ≠ 134) ∨
      (low (tag y) = 134 ∧ high (tag y) = 134 ∧ Block y 0 false) := by
  obtain ⟨n, h⟩ := (bounds goodLeaf data y 0 44 coverage).1
  change goodLeaf n (prefixMask y n) (tag y) = true at h
  simp only [goodLeaf, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq,
    decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ((((⟨a, b⟩ | ⟨⟨⟨a, b⟩, s⟩, t⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨⟨a, e⟩, b⟩)
  · exact .inl ⟨a, fun h => by rw [h] at b; contradiction⟩
  · exact .inr ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, block_of_low s t⟩
  · rw [prefixMask_testBit y n 0 a, white] at b
    contradiction
  · apply False.elim (safe 0 (by decide) _)
    refine ⟨_, b, ?_⟩
    change seg (fun i => y (i + 1)) 13 = seg (prefixMask y n).testBit 13
    apply seg_congr
    intro i hi
    exact (prefixMask_testBit y n i (by omega)).symm
  · apply False.elim (safe 1 (by decide) _)
    apply lift_frame (block_of_low (by omega) e)
    refine ⟨_, b, ?_⟩
    change seg (fun i => drop y (i + 1)) 13 = seg (prefixMask y n >>> 7).testBit 13
    apply seg_congr
    intro i hi
    rw [Nat.testBit_shiftRight, prefixMask_testBit y n (7 + i) (by omega)]
    unfold drop
    rw [Nat.add_assoc]

private theorem decreases (x : Nat → Bool) (white : x 1 = false) :
    high (tag (sampleRow x 1)) ≤ low (tag x) := by
  have start : cross 90 (path data x 0) (path data (sampleRow x 1) 0)
      (2 ^ 4 + bits x 0 4) (2 ^ 4) = true := by rw [bits_zero]; exact transitions
  obtain ⟨i, k, h⟩ := compare_path data x white 90 0 0 4 (by decide) (by decide) rfl start
  exact Nat.le_trans ((bounds goodLeaf data (sampleRow x 1) 0 44 coverage).2 k (Nat.zero_le _)).2
    (Nat.le_trans h ((bounds goodLeaf data x 0 44 coverage).2 i (Nat.zero_le _)).1)

theorem middle {x : Nat → Bool} {m : Nat}
    (safe : ∀ d, d < 2 → ¬ AtWall x d (4 * (m + 254)))
    (white : ∀ i, i ≤ 254 → sample x (m + i) = false) :
    Block (sampleRow x (m + 120)) 0 false := by
  let y := fun i => sampleRow x (m + i)
  let L := fun i => low (tag (y i))
  let H := fun i => high (tag (y i))
  have lab (i : Nat) (hi : i ≤ 254) :
      (L i < H i ∧ L i ≠ 134) ∨ (L i = 134 ∧ H i = 134 ∧ Block (y i) 0 false) := by
    apply labels _ (white i hi)
    intro d hd a
    apply safe d hd
    have p := persists_at aligned_0111_2 d (4 * (m + i)) x (frame_iff.mpr a)
      (4 * (m + 254) - 4 * (m + i))
    rwa [Nat.add_sub_of_le (by omega : 4 * (m + i) ≤ 4 * (m + 254))] at p
  have step (i : Nat) (hi : i < 254) : H (i + 1) ≤ L i := by
    dsimp only [H, L, y]
    rw [← Nat.add_assoc, ← sampleRow_add x (m + i) 1]
    exact decreases _ (white _ (by omega))
  have front (i : Nat) (hi : i ≤ 120) : L i ≤ 134 ∨ L i + i ≤ 254 := by
    induction i with
    | zero =>
      have _ : H 0 < 256 := Nat.mod_lt _ (by decide)
      have := lab 0 (by decide)
      omega
    | succ i ih =>
      have _ := lab (i + 1) (by omega)
      have _ := step i (by omega)
      have := ih (by omega)
      omega
  have back (k : Nat) (hk : k ≤ 134) : k ≤ L (254 - k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have _ := lab (254 - k) (by omega)
      have b := step (254 - (k + 1)) (by omega)
      rw [show 254 - (k + 1) + 1 = 254 - k by omega] at b
      have := ih (by omega)
      omega
  have _ := front 120 (by decide)
  have _ : 134 ≤ L 120 := back 134 (by decide)
  exact ((lab 120 (by decide)).resolve_left (by omega)).2.2

theorem consecutive {y : Nat → Bool} (a : Block y 0 false) (b : Block (sampleRow y 1) 0 false) :
    y 8 = false ∧ ∀ t, t < 4 → drv (wordAt w0111) y t 7 = wordAt w0111 t := by
  have a0 : y 1 = false := a 0 (by decide)
  have a1 : y 2 = true := a 1 (by decide)
  have a2 : y 3 = false := a 2 (by decide)
  have a3 : y 4 = false := a 3 (by decide)
  have a4 : y 5 = true := a 4 (by decide)
  have a5 : y 6 = true := a 5 (by decide)
  have a6 : y 7 = false := a 6 (by decide)
  have w : y 8 = false := by
    have z : drv (wordAt w0111) y 4 4 = false := b 3 (by decide)
    cases u : y 8
    · rfl
    · simp [drv, Rule30Jen.rule, a0, a1, a2, a3, a4, a5, a6, u, wordAt, w0111] at z
  refine ⟨w, fun t _ => ?_⟩
  match t with
  | 0 | 1 | 2 | 3 =>
    simp [drv, Rule30Jen.rule, a3, a4, a5, a6, w, wordAt, w0111]

theorem drop_seven_sampleRow {x : Nat → Bool} {m k : Nat}
    (h : ∀ j, j ≤ k → Block (sampleRow x (m + j)) 0 false) :
    drop (sampleRow x (m + k)) = sampleRow (drop (sampleRow x m)) k := by
  induction k with
  | zero =>
    funext p
    cases p with
    | zero => exact h 0 (Nat.le_refl _) 6 (by decide)
    | succ p => exact (drv_init (wordAt w0111) (drop (sampleRow x m)) (p + 1) (by omega)).symm
  | succ k ih =>
    have a := h k (by omega)
    have b := h (k + 1) (Nat.le_refl _)
    rw [← Nat.add_assoc, ← sampleRow_add x (m + k) 1] at b ⊢
    rw [← sampleRow_add _ k 1, ← ih (fun j hj => h j (by omega))]
    funext p
    cases p with
    | zero =>
      exact b 6 (by decide)
    | succ p =>
      exact follow _ 7 4 (consecutive a b).2 4 (by decide) (p + 1) (by omega)

theorem drop_seven_wall {x : Nat → Bool} {m k d : Nat}
    (h : ∀ j, j ≤ k → Block (sampleRow x (m + j)) 0 false)
    (w : AtWall (drop (sampleRow x m)) d (4 * k)) : AtWall x (d + 1) (4 * (m + k)) := by
  apply frame_iff.mpr
  apply lift_frame (h k (Nat.le_refl _))
  rw [drop_seven_sampleRow h]
  exact frame_iff.mp w

private theorem white_drop {x : Nat → Bool} {m k : Nat}
    (h : ∀ j, j ≤ k + 1 → Block (sampleRow x (m + j)) 0 false) :
    sample (drop (sampleRow x m)) k = false := by
  have a := h k (by omega)
  have b := h (k + 1) (Nat.le_refl _)
  rw [← Nat.add_assoc, ← sampleRow_add x (m + k) 1] at b
  change sampleRow (drop (sampleRow x m)) k 1 = false
  rw [← drop_seven_sampleRow (m := m) (x := x) (fun j hj => h j (by omega))]
  exact (consecutive a b).1

private theorem earlier {x : Nat → Bool} {m n d : Nat}
    (le : m ≤ n) (h : ¬ AtWall x d (4 * n)) : ¬ AtWall x d (4 * m) := by
  intro w
  apply h
  have a := persists_at aligned_0111_2 d (4 * m) x w (4 * n - 4 * m)
  rwa [Nat.add_sub_of_le (by omega : 4 * m ≤ 4 * n)] at a

private def twoTag (x : Nat → Bool) : Nat := path twoData x 59

private theorem twoLabels (y : Nat → Bool) (white : y 1 = false)
    (safe : ∀ d, d < 2 → ¬ Frame y d) (miss : ¬ Repeat y false 2) :
    low (twoTag y) < high (twoTag y) := by
  obtain ⟨n, h⟩ := (bounds twoLeaf twoData y 0 59 twoCoverage).1
  change twoLeaf n (prefixMask y n) (twoTag y) = true at h
  simp only [twoLeaf, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ((((a | ⟨s, t⟩) | ⟨a, b⟩) | ⟨a, b⟩) | ⟨⟨a, e⟩, b⟩)
  · exact a
  · apply False.elim (miss _)
    intro j hj i hi
    have both : ∀ k : Fin 2, ∀ u : Fin 7,
        (6450 : Nat).testBit (7 * k.val + u.val) = (50 : Nat).testBit u.val := by decide
    change y (7 * j + i + 1) = (50 : Nat).testBit i
    rw [← both ⟨j, hj⟩ ⟨i, hi⟩, ← t, show 16384 = 2 ^ 14 by decide, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : 7 * j + i < 14), Bool.true_and,
      prefixMask_testBit y n (7 * j + i) (by omega)]
  · rw [prefixMask_testBit y n 0 a, white] at b
    contradiction
  · apply False.elim (safe 0 (by decide) _)
    refine ⟨_, b, ?_⟩
    change seg (fun i => y (i + 1)) 13 = seg (prefixMask y n).testBit 13
    apply seg_congr
    intro i hi
    exact (prefixMask_testBit y n i (by omega)).symm
  · apply False.elim (safe 1 (by decide) _)
    apply lift_frame (block_of_low (by omega) e)
    refine ⟨_, b, ?_⟩
    change seg (fun i => drop y (i + 1)) 13 = seg (prefixMask y n >>> 7).testBit 13
    apply seg_congr
    intro i hi
    rw [Nat.testBit_shiftRight, prefixMask_testBit y n (7 + i) (by omega)]
    unfold drop
    rw [Nat.add_assoc]

private theorem twoDecreases (x : Nat → Bool) (white : x 1 = false) :
    high (twoTag (sampleRow x 1)) ≤ low (twoTag x) := by
  have start : cross 120 (path twoData x 0) (path twoData (sampleRow x 1) 0)
      (2 ^ 4 + bits x 0 4) (2 ^ 4) = true := by rw [bits_zero]; exact twoTransitions
  obtain ⟨i, k, h⟩ := compare_path twoData x white 120 0 0 4 (by decide) (by decide) rfl start
  exact Nat.le_trans ((bounds twoLeaf twoData (sampleRow x 1) 0 59 twoCoverage).2 k (Nat.zero_le _)).2
    (Nat.le_trans h ((bounds twoLeaf twoData x 0 59 twoCoverage).2 i (Nat.zero_le _)).1)

theorem upper_two {x : Nat → Bool} {m : Nat}
    (safe : ∀ d, d < 2 → ¬ AtWall x d (4 * (m + 85)))
    (white : ∀ i, i < 86 → sample x (m + i) = false) :
    ∃ i, i < 86 ∧ Repeat (sampleRow x (m + i)) false 2 := by
  let y := fun i => sampleRow x (m + i)
  let H := fun i => high (twoTag (y i))
  apply Classical.byContradiction
  intro no
  have smaller (i : Nat) (hi : i < 86) : low (twoTag (y i)) < H i := by
    refine twoLabels (y i) (white i hi) ?_ (fun rep => no ⟨i, hi, rep⟩)
    intro d hd w
    exact earlier (by omega : m + i ≤ m + 85) (safe d hd) (frame_iff.mpr w)
  have bound (i : Nat) (hi : i < 86) : H i + i ≤ 85 := by
    induction i with
    | zero =>
      have e := ((bounds twoLeaf twoData (y 0) 0 59 twoCoverage).2 0 (Nat.le_refl _)).2
      exact Nat.le_trans e (Nat.le_of_eq twoCeiling)
    | succ i ih =>
      have step : H (i + 1) ≤ low (twoTag (y i)) := by
        dsimp only [H, y]
        rw [← Nat.add_assoc, ← sampleRow_add x (m + i) 1]
        exact twoDecreases _ (white _ (by omega))
      have := smaller i (by omega)
      have := ih (by omega)
      omega
  have := smaller 85 (by decide)
  have := bound 85 (by decide)
  omega

theorem before_black_two {x : Nat → Bool} {i g : Nat}
    (gap : NextBlackSample (sample x) i g) (long : 87 ≤ g) :
    ∃ n, i < n ∧ n ≤ i + 86 ∧ Repeat (sampleRow x n) false 2 := by
  have safe (d : Nat) (_ : d < 2) : ¬ AtWall x d (4 * (i + 1 + 85)) := by
    intro w
    exact Bool.noConfusion (gap.2.2.2.symm.trans (wall_zero w (i + g) (by omega)))
  obtain ⟨j, hj, rep⟩ := upper_two (m := i + 1) safe
    (fun k hk => by rw [Nat.add_assoc]; exact gap.2.2.1 _ (by omega) (by omega))
  exact ⟨i + 1 + j, by omega, by omega, rep⟩

/-- Packed finite eastern row attaining `72` consecutive white samples without `Repeat _ false 2` before turning black at sample `72`. -/
def witness72 : Nat := 0xe7a3bd2c9eaecc3e

theorem lower_two :
    let x := rowOfNat witness72
    sample x 72 = true ∧ (∀ d t, t ≤ 288 → ¬ AtWall x d t) ∧
      ∀ m, m < 72 → sample x m = false ∧ ¬ Repeat (sampleRow x m) false 2 := by
  let x := rowOfNat witness72
  have eq (m i : Nat) : (packed (wordAt w0111) witness72 (4 * m)).testBit i = sampleRow x m (i + 1) :=
    packed_sound (wordAt w0111) x witness72 (fun _ => rfl) _ _
  have black : sample x 72 = true := (eq 72 0).symm.trans (by decide +kernel)
  have test : ∀ m : Fin 72, (packed (wordAt w0111) witness72 (4 * m.val)).testBit 0 = false ∧
      (packed (wordAt w0111) witness72 (4 * m.val)) % 16384 ≠ 6450 := by decide +kernel
  refine ⟨black, fun d t ht w => Bool.noConfusion (black.symm.trans (wall_zero w 72 ht)), ?_⟩
  intro m hm
  obtain ⟨a, b⟩ := test ⟨m, hm⟩
  refine ⟨(eq m 0).symm.trans a, fun rep => b ?_⟩
  change (packed (wordAt w0111) witness72 (4 * m)) % 2 ^ 14 = 6450
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases lt : i < 14
  · rw [decide_eq_true lt, Bool.true_and, eq]
    have both : ∀ k : Fin 14, (6450 : Nat).testBit k.val = (50 : Nat).testBit (k.val % 7) :=
      by decide
    rw [both ⟨i, lt⟩]
    have p := rep (i / 7) (by omega) (i % 7) (by omega)
    simpa only [show 7 * (i / 7) + i % 7 = i by omega, Rule30Certificates.PeriodFour0111TileCheck.tile,
      Bool.false_eq_true, ite_false] using p
  · rw [decide_eq_false lt, Bool.false_and, Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 6450 < 2 ^ 14)
        (Nat.pow_le_pow_right (by decide) (show 14 ≤ i by omega)))]

/-- Sufficient consecutive white sample length for `r` leading `0100110` blocks (`27` for `r ≤ 1`, `86 + 255 * (r - 2)` for `r ≥ 2`). -/
def B (r : Nat) : Nat := if r ≤ 1 then 27 else 86 + 255 * (r - 2)

private def Forces (W a k r d : Nat) : Prop :=
  ∀ {x : Nat → Bool} {m : Nat}, (∀ u, u < d → ¬ AtWall x u (4 * (m + W - 1))) →
    (∀ j, j < W → sample x (m + j) = false) →
    ∃ i, i < k ∧ Repeat (sampleRow x (m + a + i)) false r

private theorem extend_window {W a k r d : Nat} (pos : 0 < W) (endAt : a + k ≤ W)
    (depth : 1 ≤ d) (step : Forces W a k r d) : Forces (W + 255) (a + 120) k (r + 1) (d + 1) := by
  intro x m safe white
  have head (j : Nat) (hj : j ≤ W) : Block (sampleRow x (m + 120 + j)) 0 false := by
    rw [show m + 120 + j = m + j + 120 by omega]
    apply middle
    · exact fun u hu => earlier (by omega) (safe u (by omega))
    intro t ht
    rw [Nat.add_assoc]
    exact white _ (by omega)
  let y := drop (sampleRow x (m + 120))
  have blank (j : Nat) (hj : j < W) : sample y (0 + j) = false := by
    rw [Nat.zero_add]
    exact white_drop (fun t ht => head t (by omega))
  have avoid (u : Nat) (hu : u < d) : ¬ AtWall y u (4 * (0 + W - 1)) := by
    intro h
    exact earlier (by omega : m + 120 + (0 + W - 1) ≤ m + (W + 255) - 1) (safe (u + 1) (by omega))
      (drop_seven_wall (x := x) (m := m + 120) (fun j hj => head j (by omega)) h)
  obtain ⟨i, hi, rep⟩ := step avoid blank
  rw [Nat.zero_add, ← drop_seven_sampleRow (x := x) (m := m + 120) (k := a + i)
    (fun j hj => head j (by omega))] at rep
  refine ⟨i, hi, ?_⟩
  rw [show m + (a + 120) + i = m + 120 + (a + i) by omega]
  intro j hj
  cases j with
  | zero => exact head _ (by omega)
  | succ j =>
    intro u hu
    rw [show 7 * (j + 1) + u + 1 = 7 + (7 * j + u + 1) by omega]
    exact rep j (by omega) u hu

private theorem double_window (k : Nat) : Forces (86 + 255 * k) (120 * k) 86 (k + 2) (k + 2) := by
  induction k with
  | zero =>
    intro x m safe white
    exact upper_two (m := m) (fun d hd => earlier (by omega) (safe d hd)) white
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_succ]
    exact extend_window (by omega) (by omega) (by omega) ih

theorem wall_free_blank_forces_repeat {x : Nat → Bool} {m r : Nat} (hr : 1 ≤ r)
    (safe : ∀ d, d < r → ¬ AtWall x d (4 * (m + (B r - 1))))
    (white : ∀ i, i < B r → sample x (m + i) = false) :
    ∃ i, i < B r ∧ Repeat (sampleRow x (m + i)) false r := by
  by_cases h1 : r ≤ 1
  · have hr1 : r = 1 := by omega
    subst hr1
    have hb1 : B 1 = 27 := rfl
    rw [hb1] at safe white ⊢
    obtain ⟨i, hi, a⟩ := wall_free_blank_forces_E
      (m := m) (safe 0 (by decide)) (fun i h => white i (by omega))
    refine ⟨i, by omega, fun j hj => ?_⟩
    rw [show j = 0 by omega]
    exact a
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    have hb : B (k + 2) = 86 + 255 * k := by unfold B; simp
    rw [hb] at safe white ⊢
    obtain ⟨i, hi, rep⟩ := double_window k (x := x) (m := m)
      (fun d hd => earlier (by omega) (safe d hd)) white
    refine ⟨120 * k + i, by omega, ?_⟩
    rwa [← Nat.add_assoc]

private theorem single_window {r : Nat} (hr : 1 ≤ r) : Forces (255 * r) (120 * r) 1 r (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases z : r = 0
    · rename_i x m
      intro safe white
      subst r
      have a := middle (x := x) (m := m) (fun d hd => earlier (by omega) (safe d hd))
        (fun i hi => white i (by omega))
      refine ⟨0, by decide, fun j hj => ?_⟩
      rw [show j = 0 by omega]
      exact a
    rw [Nat.mul_succ, Nat.mul_succ]
    exact extend_window (by omega) (by omega) (by omega) (ih (by omega))

theorem blank_plateau_forces_repeat {x : Nat → Bool} {m W r : Nat}
    (hr : 1 ≤ r) (long : 255 * r ≤ W)
    (safe : ∀ d, d ≤ r → ¬ AtWall x d (4 * (m + W - 1)))
    (white : ∀ j, j < W → sample x (m + j) = false) :
    ∀ n, m + 120 * r ≤ n → n ≤ m + W - 135 * r → Repeat (sampleRow x n) false r := by
  intro n lo hi
  obtain ⟨j, _⟩ := Nat.exists_eq_add_of_le lo
  rw [show n = m + j + 120 * r by omega]
  obtain ⟨a, ha, rep⟩ := single_window hr (x := x) (m := m + j)
    (fun d hd => earlier (by omega) (safe d (by omega)))
    (fun k hk => by rw [Nat.add_assoc]; exact white _ (by omega))
  rw [show a = 0 by omega] at rep
  exact rep

end Ruliology.CellularAutomata.Rule30PeriodFour0111BlankRepeat
