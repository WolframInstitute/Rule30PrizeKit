module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111BlankCheck
public import Ruliology.CellularAutomata.Rule30PeriodFour0111TiledBlocks
public import Ruliology.CellularAutomata.Rule30SingletonTowerAvoidance

/-!
# White `0111` sample runs, wall entrants, and the sharp `27`-sample `0100110` threshold

Characterizes white column-`1` sample runs at multiples of `4` ticks on
`0111`-driven eastern rows `x : Nat → Bool` and establishes a sharp dichotomy
between unrestricted driven rows and rows avoiding the depth-zero `(2, 2)` wall:

* `testWord_exact`, `white_language`, `tile_iff`, `wall_words`, `wall_language`:
  the first seven positive sites at sample `m` depend only on the initial
  `(4 * m + 7)`-site prefix (`testWord x m`). Every row entering `AtWall x d t`
  has white samples at all `4 * m ≥ t` with first seven-site word in `{36, 106}`
  for `d = 0` and `50` (`0100110`, `tile false`) for `d > 0`.
* `white_prefix`, `twenty_not_at_nine`, `all_white_samples_without_leading_tile`,
  `no_blank_threshold`: every row whose first `21` positive sites are white
  enters `AtWall` first at tick `9` (`d = 0`) while keeping every sample white
  and never forming a leading `0100110` block (sharp against `20` leading white
  sites on `rowOfNat (2 ^ 20)`), so no finite white-sample threshold forces
  `Repeat _ false r` (`1 ≤ r`) across unrestricted driven rows.
* `covered`, `separate`, `wall_free_blank_forces_E`, `before_black`,
  `completed_gap`, `matched_blank`, `no_infinite_avoidance`, `sharp`: whenever
  `¬ AtWall x 0 (4 * (m + 26))`, `27` consecutive white samples `m .. m + 26`
  force `Block (sampleRow x (m + i)) 0 false` at some `i ≤ 26`. In particular,
  every completed return gap `g ≥ 28` and every `27`-sample white window on a
  matched singleton `0111` tail produces a leading `0100110` block, while
  `rowOfNat 0x19afef5506e139b82d1803edef4f2` attains `26` consecutive white
  samples without `0100110` before turning black at sample `26` (`sharp`).

Higher-block wall-free thresholds, exclusion of `0111` at arbitrary onset, and
Prize Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111WallFreeBlanks

open Rule30Prize (center)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30StripCertificates (seg)
open Rule30LeftUnbounded (code)
open Rule30Ether (drv drv_col0 drv_init w0111 wordAt wordAt_period aligned_0111_2 wallStates seg_congr)
open Rule30DrivenPrefix (packed packed_sound)
open Rule30PeriodTwoSideways (drv_shift)
open Rule30PeriodFourLockTower (winDrv widthAt persists_at seg_take winDrv_prefix_congr)
open Rule30PeriodFourNearWallFlushing (prefixMask prefixMask_testBit code_testBit)
open Rule30SingletonTowerAvoidance (eastRow cell_eq_drv_of_center_tail
  singleton_never_enters_period_four_tower_all_d)
open Rule30PeriodFour0111Preimages (AtWall FirstAt sample wall_zero wall_bit_zero first_zero
  preimageRow preimage_cone)
open Rule30Certificates.PeriodFour0111TileCheck (tile)
open Rule30PeriodFour0111TiledBlocks (Block Repeat)
open Rule30Certificates.PeriodFour0111BlankCheck

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

/-- The `0111`-driven eastern row sampled after `4 * m` ticks. -/
def sampleRow (x : Nat → Bool) (m : Nat) : Nat → Bool :=
  drv (wordAt w0111) x (4 * m)

/-- Consecutive black samples at `i` and `i + g` (`0 < g`) separated by white samples. -/
def NextBlackSample (u : Nat → Bool) (i g : Nat) : Prop :=
  0 < g ∧ u i = true ∧ (∀ k, 0 < k → k < g → u (i + k) = false) ∧ u (i + g) = true

/-- Packed first seven positive sites at sample `m`, computed from the initial `(4 * m + 7)`-site prefix. -/
def testWord (x : Nat → Bool) (m : Nat) : Nat :=
  packed (wordAt w0111) (prefixMask x (4 * m + 7)) (4 * m) % 128

private theorem sampleRow_add (x : Nat → Bool) (m k : Nat) :
    sampleRow (sampleRow x m) k = sampleRow x (m + k) := by
  funext p
  unfold sampleRow
  have hper : (fun t => wordAt w0111 (4 * m + t)) = wordAt w0111 := by
    funext t
    simpa [Nat.add_comm] using wordAt_period w0111 t m
  simpa [Nat.mul_add, hper] using (drv_shift (wordAt w0111) x (4 * m) (4 * k) p).symm

private theorem prefixMask_succ (y : Nat → Bool) (n : Nat) :
    prefixMask y (n + 1) = prefixMask y n + (if y (n + 1) then 2 ^ n else 0) := by
  unfold prefixMask
  rw [code]

private theorem cone_prefix {x y : Nat → Bool} {N : Nat}
    (h : ∀ i, i < N → x (i + 1) = y (i + 1)) (t i : Nat) (ht : i + t < N) :
    drv (wordAt w0111) x t (i + 1) = drv (wordAt w0111) y t (i + 1) :=
  preimage_cone (K := 0) (N := N)
    (fun p hp hp' => by simpa [show p - 1 + 1 = p by omega] using h (p - 1) (by omega))
    t (i + 1) (Or.inl rfl) (by omega)

theorem testWord_exact (x : Nat → Bool) (m i : Nat) (hi : i < 7) :
    (testWord x m).testBit i = sampleRow x m (i + 1) := by
  let z := prefixMask x (4 * m + 7)
  have hz : ∀ j, j < 4 * m + 7 → x (j + 1) = rowOfNat z (j + 1) :=
    fun j hj => (prefixMask_testBit x (4 * m + 7) j hj).symm
  unfold testWord sampleRow
  rw [show 128 = 2 ^ 7 by decide, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    packed_sound (wordAt w0111) (rowOfNat z) z (fun _ => rfl),
    cone_prefix hz (4 * m) i (by omega)]

theorem white_language (x : Nat → Bool) :
    (∀ m, sample x m = false) ↔ ∀ m, (testWord x m).testBit 0 = false := by
  have e (m : Nat) : sample x m = (testWord x m).testBit 0 :=
    (testWord_exact x m 0 (by decide)).symm
  simp only [e]

theorem tile_iff (x : Nat → Bool) (m : Nat) :
    Block (sampleRow x m) 0 false ↔ testWord x m = 50 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · rw [testWord_exact x m i hi]
      simpa only [Nat.zero_add, tile, Bool.false_eq_true, ite_false] using h i hi
    · have h1 : (testWord x m).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 128))
          (show 128 ≤ 2 ^ i by
            have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            omega))
      have h2 : (50 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 50 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  · intro h i hi
    rw [Nat.zero_add, ← testWord_exact x m i hi, h]
    rfl

private theorem first_seven (x : Nat → Bool) (m d : Nat) :
    (winDrv w0111 (widthAt 2 d) x (4 * m)).take 7 = seg (testWord x m).testBit 7 := by
  unfold winDrv Rule30Ether.rowOf
  rw [seg_take _ _ _ (by unfold widthAt; omega)]
  apply seg_congr
  intro i hi
  rw [Nat.zero_add]
  exact (testWord_exact x m i hi).symm

private theorem decode_small (x : Nat → Bool) (m z : Nat)
    (hz : z = 36 ∨ z = 106 ∨ z = 50)
    (e : seg (testWord x m).testBit 7 = seg z.testBit 7) : testWord x m = z := by
  have check : ∀ i : Fin 128,
      (seg i.val.testBit 7 = seg (36 : Nat).testBit 7 → i.val = 36) ∧
      (seg i.val.testBit 7 = seg (106 : Nat).testBit 7 → i.val = 106) ∧
      (seg i.val.testBit 7 = seg (50 : Nat).testBit 7 → i.val = 50) := by decide +kernel
  have a := check ⟨testWord x m, Nat.mod_lt _ (by decide)⟩
  rcases hz with rfl | rfl | rfl
  · exact a.1 e
  · exact a.2.1 e
  · exact a.2.2 e

theorem wall_words {x : Nat → Bool} {d t m : Nat} (hit : AtWall x d t) (le : t ≤ 4 * m) :
    sample x m = false ∧
    (if d = 0 then testWord x m = 36 ∨ testWord x m = 106 else testWord x m = 50) := by
  refine ⟨wall_zero hit m le, ?_⟩
  have a := persists_at aligned_0111_2 d t x hit (4 * m - t)
  rw [Nat.add_sub_of_le le, show 4 * m % 4 = 0 by omega] at a
  obtain ⟨v, hv, eq⟩ := a
  have e := (first_seven x m d).symm.trans (congrArg (List.take 7) eq)
  cases d with
  | zero =>
    have test : wallStates.all (fun u => u.1 != 2 ||
        u.2.take 7 == seg (36 : Nat).testBit 7 || u.2.take 7 == seg (106 : Nat).testBit 7) = true := by
      decide +kernel
    have b := List.all_eq_true.mp test (2, v) hv
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at b
    change seg (testWord x m).testBit 7 = v.take 7 at e
    rcases b with b | b
    · exact Or.inl (decode_small x m 36 (by decide) (e.trans b))
    · exact Or.inr (decode_small x m 106 (by decide) (e.trans b))
  | succ d =>
    exact decode_small x m 50 (by decide) e

theorem wall_language {x : Nat → Bool} {d t : Nat} (hit : AtWall x d t) :
    (∀ m, sample x m = false ∧ ¬ Block (sampleRow x m) 0 false) ↔
    d = 0 ∧ ∀ m, 4 * m < t → (testWord x m).testBit 0 = false ∧ testWord x m ≠ 50 := by
  have bit (m : Nat) : sample x m = (testWord x m).testBit 0 :=
    (testWord_exact x m 0 (by decide)).symm
  constructor
  · intro h
    refine ⟨?_, fun m _ => ⟨(bit m).symm.trans (h m).1, fun e => (h m).2 ((tile_iff x m).mpr e)⟩⟩
    by_cases e : d = 0
    · exact e
    have q := (wall_words hit (m := t) (by omega)).2
    rw [ite_eq_right e] at q
    exact False.elim ((h t).2 ((tile_iff x t).mpr q))
  · rintro ⟨rfl, h⟩ m
    rw [tile_iff]
    by_cases early : 4 * m < t
    · rw [bit]; exact h m early
    obtain ⟨a, b⟩ := wall_words hit (m := m) (by omega)
    simp only [ite_true] at b
    exact ⟨a, by omega⟩

theorem white_prefix {x : Nat → Bool} (pre : ∀ i, i < 21 → x (i + 1) = false) :
    FirstAt x 9 ∧ ∀ m, sample x m = false ∧ ¬ Block (sampleRow x m) 0 false := by
  let z22 := if x 22 then 2 ^ 21 else 0
  have same22 : ∀ i, i < 22 → x (i + 1) = rowOfNat z22 (i + 1) := by
    intro i hi
    rcases (show i < 21 ∨ i = 21 by omega) with lt | rfl
    · rw [pre i lt]
      unfold z22
      cases x 22
      · simp [rowOfNat]
      · exact ((show ∀ j : Fin 21, rowOfNat (2 ^ 21) (j.val + 1) = false by decide) ⟨i, lt⟩).symm
    · unfold z22
      cases x 22
      · simp [rowOfNat]
      · exact ((by decide : rowOfNat (2 ^ 21) 22 = true)).symm
  have w (t : Nat) (ht : t ≤ 9) : AtWall x 0 t ↔ AtWall (rowOfNat z22) 0 t := by
    have e : winDrv w0111 (widthAt 2 0) x t = winDrv w0111 (widthAt 2 0) (rowOfNat z22) t :=
      winDrv_prefix_congr _ _ _ _ 0 _ (fun i hi => same22 i (by change i < 0 + 13 + t at hi; omega))
    unfold AtWall
    rw [e]
  have fz : FirstAt (rowOfNat z22) 9 := by
    unfold z22
    cases x 22
    · exact first_zero 0 9 (by decide +kernel) (by decide +kernel)
    · exact first_zero (2 ^ 21) 9 (by decide +kernel) (by decide +kernel)
  have a : AtWall x 0 9 := by
    obtain ⟨⟨d, hd⟩, _⟩ := fz
    cases d with
    | zero => exact (w 9 (by decide)).mpr hd
    | succ d =>
      have u := (wall_words hd (m := 3) (by decide)).2
      simp only [Nat.succ_ne_zero, ite_false] at u
      unfold z22 at u
      cases h22 : x 22
      · simp only [h22, Bool.false_eq_true, ite_false] at u
        have hw : testWord (rowOfNat 0) 3 = 106 := by
          have z : prefixMask (rowOfNat 0) 19 = 0 := by decide
          rw [testWord, z]; decide +kernel
        rw [hw] at u; cases u
      · simp only [h22, ite_true] at u
        have hw : testWord (rowOfNat (2 ^ 21)) 3 = 106 := by
          have z : prefixMask (rowOfNat (2 ^ 21)) 19 = 0 := by decide
          rw [testWord, z]; decide +kernel
        rw [hw] at u; cases u
  have no : ∀ d t, t < 9 → ¬ AtWall x d t := by
    intro d t ht earlier
    cases d with
    | zero => exact fz.2 0 t ht ((w t (by omega)).mp earlier)
    | succ d =>
      have u := (wall_words earlier (m := 3) (by omega)).2
      have v := (wall_words a (m := 3) (by decide)).2
      simp only [Nat.succ_ne_zero, ite_false, ite_true] at u v
      omega
  refine ⟨⟨⟨0, a⟩, no⟩, (wall_language a).mpr ⟨rfl, ?_⟩⟩
  intro m hm
  have z : prefixMask x (4 * m + 7) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold prefixMask
    rw [code_testBit, Nat.zero_testBit]
    by_cases lt : i < 4 * m + 7
    · simp [pre i (by omega)]
    · simp [lt]
  rw [testWord, z]
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

theorem twenty_not_at_nine :
    (∀ i, i < 20 → rowOfNat (2 ^ 20) (i + 1) = false) ∧ ¬ AtWall (rowOfNat (2 ^ 20)) 0 9 := by
  refine ⟨fun i hi => (show ∀ j : Fin 20, rowOfNat (2 ^ 20) (j.val + 1) = false by decide) ⟨i, hi⟩,
    fun h => absurd ((wall_bit_zero (2 ^ 20) 9).mp h) (by decide +kernel)⟩

/-- An infinite black tail after twenty-one leading white sites. -/
def whiteStart21 (p : Nat) : Bool := decide (21 < p)

theorem all_white_samples_without_leading_tile :
    (∀ p, 21 < p → whiteStart21 p = true) ∧
    (∀ b, ¬ ∀ p, 1 ≤ p → whiteStart21 p = preimageRow (false, b) p) ∧
    FirstAt whiteStart21 9 ∧
    ∀ m, sample whiteStart21 m = false ∧ ¬ Block (sampleRow whiteStart21 m) 0 false := by
  refine ⟨fun _ h => decide_eq_true h, ?_, white_prefix (by intro i hi; exact decide_eq_false (by omega))⟩
  intro b h
  cases b
  · exact Bool.noConfusion (h 2 (by decide))
  · exact Bool.noConfusion (h 1 (by decide))

theorem no_blank_threshold (r B : Nat) (hr : 1 ≤ r) :
    ∃ x, (∀ m, sample x m = false) ∧ ∀ i j, j < B → ¬ Repeat (sampleRow x (i + j)) false r := by
  have h := all_white_samples_without_leading_tile.2.2.2
  exact ⟨whiteStart21, fun m => (h m).1, fun i j _ p => (h (i + j)).2 (p 0 hr)⟩

/-- Subtree of `tree` reached after reading the first `n` positive sites of `y`. -/
def path (tree : Nat) (y : Nat → Bool) : Nat → Nat
  | 0 => tree
  | n + 1 => branch (path tree y n) (y (n + 1))

/-- Tag bit `i` remains set at every prefix depth along `y`. -/
def Flag (tree : Nat) (y : Nat → Bool) (i : Nat) : Prop :=
  ∀ k, (tag (path tree y k)).testBit i = true

private theorem clear {x : Nat → Bool} {m : Nat}
    (white : sample x m = false) (miss : ¬ Block (sampleRow x m) 0 false)
    (safe : ¬ AtWall x 0 (4 * m)) (n : Nat) :
    stop n (prefixMask (sampleRow x m) n) = false := by
  let y := sampleRow x m
  change stop n (prefixMask y n) = false
  apply Bool.eq_false_iff.mpr
  intro hh
  simp only [stop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.contains_iff_mem] at hh
  rcases hh with ((⟨h, b⟩ | ⟨h, e⟩) | ⟨h, p⟩)
  · rw [show (prefixMask y n).testBit 0 = sample x m from prefixMask_testBit y n 0 h, white] at b
    contradiction
  · apply miss
    intro i hi
    rw [Nat.zero_add]
    change y (i + 1) = (50 : Nat).testBit i
    rw [← e, show 128 = 2 ^ 7 by decide, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    exact (prefixMask_testBit y n i (by omega)).symm
  · apply safe
    refine ⟨seg (prefixMask y n).testBit 13, ?_, ?_⟩
    · rw [show (4 * m % 4 + 2) % 4 = 2 by omega]
      exact p
    change winDrv w0111 13 x (4 * m) = seg (prefixMask y n).testBit 13
    apply seg_congr
    intro i hi
    rw [Nat.zero_add]
    exact (prefixMask_testBit y n i (by omega)).symm

private theorem next_prefix (y : Nat → Bool) (n : Nat) (hn : 4 ≤ n) :
    (jump (prefixMask y (n + 1))).testBit (n - 4) = sampleRow y 1 (n - 4 + 1) := by
  let z := prefixMask y (n + 1)
  change (packed (wordAt w0111) z 4).testBit (n - 4) = drv (wordAt w0111) y 4 (n - 4 + 1)
  rw [packed_sound (wordAt w0111) (rowOfNat z) z (fun _ => rfl)]
  exact (cone_prefix (N := n + 1) (fun i hi => (prefixMask_testBit y (n + 1) i hi).symm) 4 (n - 4) (by omega)).symm

theorem covered (tree : Nat) (y : Nat → Bool) (leaf : Nat → Nat → Nat → Bool)
    (r n : Nat) (good : valid leaf r n (prefixMask y n) (path tree y n) = true) :
    ∃ l z, leaf l (prefixMask y l) z = true ∧ ∀ i, z.testBit i = true →
      ∀ k, n ≤ k → (tag (path tree y k)).testBit i = true := by
  induction r generalizing n with
  | zero => contradiction
  | succ r ih =>
    rw [valid] at good
    cases e : Nat.blt (path tree y n) 4503599627370496 with
    | true =>
      simp only [e, Bool.cond_true] at good
      refine ⟨n, path tree y n, good, fun i b k hk => ?_⟩
      have eq : path tree y k = path tree y n := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        induction d with
        | zero => rfl
        | succ k a => rw [Nat.add_succ, path, a, branch, e]; rfl
      rw [eq, tag, show Nat.mod (path tree y n) 4503599627370496 = path tree y n from
        Nat.mod_eq_of_lt (Nat.blt_eq.mp e)]
      exact b
    | false =>
      simp only [e, Bool.cond_false, Bool.and_eq_true, beq_iff_eq] at good
      obtain ⟨⟨eq, lo⟩, hi⟩ := good
      have a : valid leaf r (n + 1) (prefixMask y (n + 1)) (path tree y (n + 1)) = true := by
        rw [path, prefixMask_succ]
        cases y (n + 1)
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact lo
        · simp only [ite_true]
          rw [show 2 ^ n = Nat.shiftLeft 1 n by change 2 ^ n = 1 <<< n; simp [Nat.shiftLeft_eq]]
          exact hi
      obtain ⟨l, z, hz, h⟩ := ih (n + 1) a
      refine ⟨l, z, hz, fun i b k hk => ?_⟩
      by_cases t : n + 1 ≤ k
      · exact h i b k t
      have t' := h i b (n + 1) (Nat.le_refl _)
      rw [path] at t'
      rw [show k = n by omega, eq, Nat.testBit_or]
      cases v : y (n + 1) <;> rw [v] at t' <;> simp [t']

theorem separate (tree : Nat) (y : Nat → Bool) (i : Nat) (a : Flag tree y i)
    (b : Flag tree (sampleRow y 1) (26 + i)) (r n : Nat)
    (chk : cross r n (prefixMask y n) (path tree y n) (path tree (sampleRow y 1) (n - 4)) = true) :
    False := by
  induction r generalizing n with
  | zero => contradiction
  | succ r ih =>
    have bad : (tag (path tree y n) &&& (tag (path tree (sampleRow y 1) (n - 4)) >>> 26)) ≠ 0 := by
      intro h
      have q := congrArg (fun z : Nat => z.testBit i) h
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, a n, b (n - 4), Bool.and_self, Nat.zero_testBit] at q
      contradiction
    have ne : Nat.beq (Nat.land (tag (path tree y n))
        (Nat.shiftRight (tag (path tree (sampleRow y 1) (n - 4))) 26)) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => bad (Nat.eq_of_beq_eq_true h))
    rw [cross, ne] at chk
    simp only [Bool.cond_false, Bool.and_eq_true] at chk
    have step : path tree (sampleRow y 1) (n + 1 - 4) =
        (bif Nat.blt n 4 then path tree (sampleRow y 1) (n - 4)
         else branch (path tree (sampleRow y 1) (n - 4)) ((jump (prefixMask y (n + 1))).testBit (n - 4))) := by
      cases e : Nat.blt n 4 with
      | true =>
        have h := Nat.blt_eq.mp e
        rw [show n + 1 - 4 = n - 4 by omega]; rfl
      | false =>
        have h : 4 ≤ n := Nat.le_of_not_gt (fun p => by rw [Nat.blt_eq.mpr p] at e; contradiction)
        rw [show n + 1 - 4 = n - 4 + 1 by omega, path, next_prefix y n h]; rfl
    apply ih (n + 1)
    rw [step, path, prefixMask_succ]
    cases y (n + 1)
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact chk.1
    · simp only [ite_true]
      rw [show 2 ^ n = Nat.shiftLeft 1 n by change 2 ^ n = 1 <<< n; simp [Nat.shiftLeft_eq]]
      exact chk.2

private theorem flags (y : Nat → Bool) (ok : ∀ n, stop n (prefixMask y n) = false) :
    Flag data y 0 ∧ Flag data y 51 ∧ ∀ i, i < 25 → Flag data y (26 + i) ∨ Flag data y (i + 1) := by
  obtain ⟨l, z, hz, h⟩ := covered data y (fun n v x => cover x || stop n v) 41 0 coverage
  simp only [ok, Bool.or_false] at hz
  simp only [cover, Bool.and_eq_true, beq_iff_eq] at hz
  have use (i : Nat) (b : z.testBit i = true) : Flag data y i := fun k => h i b k (Nat.zero_le _)
  refine ⟨use _ hz.1.1, use _ hz.1.2, fun i hi => ?_⟩
  have e := congrArg (fun a : Nat => a.testBit (i + 1)) hz.2
  simp only [show 134217728 = 2 ^ 27 by decide, show 134217727 = 2 ^ 27 - 1 by decide,
    Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, decide_eq_true (by omega : i + 1 < 27),
    decide_eq_true (by omega : i + 1 ≥ 1), Bool.true_and, Nat.add_sub_cancel,
    Bool.or_eq_true] at e
  exact e.symm.imp (use _) (use _)

theorem wall_free_blank_forces_E {x : Nat → Bool} {m : Nat}
    (safe : ¬ AtWall x 0 (4 * (m + 26))) (white : ∀ i, i ≤ 26 → sample x (m + i) = false) :
    ∃ i, i ≤ 26 ∧ Block (sampleRow x (m + i)) 0 false := by
  apply Classical.byContradiction
  intro no
  have ok (i : Nat) (hi : i ≤ 26) := flags (sampleRow x (m + i))
    (clear (white i hi) (fun a => no ⟨i, hi, a⟩) (fun entry => by
      apply safe
      have h := persists_at aligned_0111_2 0 (4 * (m + i)) x entry (4 * (m + 26) - 4 * (m + i))
      rwa [Nat.add_sub_of_le (by omega : 4 * (m + i) ≤ 4 * (m + 26))] at h))
  have go (i : Nat) (hi : i < 26) : Flag data (sampleRow x (m + i)) i := by
    induction i with
    | zero => exact (ok 0 (by decide)).1
    | succ i ih =>
      rcases (ok (i + 1) (by omega)).2.2 i (by omega) with bad | good
      · rw [← Nat.add_assoc, ← sampleRow_add x (m + i) 1] at bad
        exact False.elim (separate data _ _ (ih (by omega)) bad 45 0 transitions)
      · exact good
  have b := (ok 26 (by decide)).2.1
  rw [show m + 26 = m + 25 + 1 by omega, ← sampleRow_add x (m + 25) 1] at b
  exact separate data _ _ (go 25 (by decide)) b 45 0 transitions

theorem before_black {x : Nat → Bool} {m b : Nat} (le : m + 26 ≤ b)
    (black : sample x b = true) (white : ∀ i, i ≤ 26 → sample x (m + i) = false) :
    ∃ i, i ≤ 26 ∧ Block (sampleRow x (m + i)) 0 false := by
  apply wall_free_blank_forces_E _ white
  intro h
  have h' := wall_zero h b (by omega)
  rw [black] at h'
  contradiction

theorem completed_gap {x : Nat → Bool} {i g : Nat} (gap : NextBlackSample (sample x) i g)
    (long : 28 ≤ g) :
    ∃ m, i < m ∧ m < i + g ∧ m ≤ i + 27 ∧ Block (sampleRow x m) 0 false := by
  obtain ⟨k, lt, h⟩ := before_black (m := i + 1) (by omega : i + 1 + 26 ≤ i + g) gap.2.2.2
    (fun j hj => by rw [Nat.add_assoc]; exact gap.2.2.1 _ (by omega) (by omega))
  exact ⟨i + 1 + k, by omega, by omega, by omega, h⟩

private theorem matched_sampleRow {T : Nat} (h : ∀ s, center (T + s) = wordAt w0111 s)
    (m : Nat) : sampleRow (eastRow T) m = eastRow (T + 4 * m) := by
  funext p
  unfold sampleRow
  cases p with
  | zero =>
    rw [drv_col0, show wordAt w0111 (4 * m) = false by
      rw [← Nat.zero_add (4 * m), wordAt_period]; rfl]
    rfl
  | succ p =>
    have heq := cell_eq_drv_of_center_tail h (4 * m) (p + 1)
    simpa [eastRow, show ¬ p + 1 = 0 by omega] using heq.symm

theorem matched_blank {T m : Nat} (h : ∀ s, center (T + s) = wordAt w0111 s)
    (white : ∀ i, i ≤ 26 → sample (eastRow T) (m + i) = false) :
    ∃ i, i ≤ 26 ∧ Block (eastRow (T + 4 * (m + i))) 0 false := by
  obtain ⟨i, hi, e⟩ := wall_free_blank_forces_E
    (singleton_never_enters_period_four_tower_all_d aligned_0111_2 h _ _).1 white
  rw [matched_sampleRow h (m + i)] at e
  exact ⟨i, hi, e⟩

theorem no_infinite_avoidance {x : Nat → Bool} (safe : ∀ t, ¬ AtWall x 0 t)
    (white : ∀ m, sample x m = false) (m : Nat) :
    ∃ i, i ≤ 26 ∧ Block (sampleRow x (m + i)) 0 false :=
  wall_free_blank_forces_E (safe _) (fun _ _ => white _)

/-- Packed finite eastern row attaining `26` consecutive white samples without `0100110` before turning black at sample `26`. -/
def witness26 : Nat := 0x19afef5506e139b82d1803edef4f2

theorem sharp :
    let x := rowOfNat witness26
    sample x 26 = true ∧ (∀ d t, t ≤ 104 → ¬ AtWall x d t) ∧
      ∀ m, m < 26 → sample x m = false ∧ ¬ Block (sampleRow x m) 0 false := by
  let x := rowOfNat witness26
  have eq (m j : Nat) : (packed (wordAt w0111) witness26 (4 * m)).testBit j = sampleRow x m (j + 1) :=
    packed_sound (wordAt w0111) x witness26 (fun _ => rfl) _ _
  have black : sample x 26 = true := (eq 26 0).symm.trans (by decide +kernel)
  refine ⟨black, fun d t ht a => ?_, ?_⟩
  · have b := wall_zero a 26 ht
    exact Bool.noConfusion (black.symm.trans b)
  · have test : ∀ m : Fin 26, (packed (wordAt w0111) witness26 (4 * m.val)).testBit 0 = false ∧
        (packed (wordAt w0111) witness26 (4 * m.val)) % 128 ≠ 50 := by decide +kernel
    intro m hm
    obtain ⟨a, b⟩ := test ⟨m, hm⟩
    refine ⟨(eq m 0).symm.trans a, fun h => b ?_⟩
    change (packed (wordAt w0111) witness26 (4 * m)) % 2 ^ 7 = 50
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : i < 7
    · rw [decide_eq_true lt, Bool.true_and, eq]
      simpa only [Nat.zero_add, tile, Bool.false_eq_true, ite_false] using h i lt
    · rw [decide_eq_false lt, Bool.false_and, Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (by decide : 50 < 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega)))]

end Ruliology.CellularAutomata.Rule30PeriodFour0111WallFreeBlanks
