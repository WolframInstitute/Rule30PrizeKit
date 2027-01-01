module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111TileCheck
public import Ruliology.CellularAutomata.Rule30PeriodFour0111Preimages

/-!
# Wall avoidance and entry times for tiled `0111` rows

Classifies wall avoidance and proves sharp wall-entry deadlines for driven
eastern rows `x : Nat → Bool` tiled on positive sites by the two seven-cell
`(2, 2)`-ether preimage blocks `0100110` (`tile false`) and `1001000`
(`tile true`) under boundary `wordAt w0111`:

* `prepend`, `mixed_many`, `mixed`: prepending an extra leading copy of a
  repeated block shifts wall entry one rung deeper while column `1` stays white
  at positive multiples of `4` before entry; any switch after at least two equal
  leading blocks followed by seven block/zero positions enters `AtWall` cleanly
  by tick `89` (`mixed_many`, attained first at tick `89` on `rowOfNat 105677961`
  in `sharp_mixed_many`), and any switch after one or more blocks followed by
  eight block/zero positions enters at a positive tick `≤ 96` (`mixed`, attained
  first at tick `96` on `rowOfNat 825609` in `sharp_mixed`).
* `moreE`, `moreS`, `homogeneous`, `finite_tiled`: pure `0100110` words enter
  by tick `9`, pure `1001000` words of at least four copies enter cleanly by tick
  `187` (`moreS`, attained first at tick `187` on `rowOfNat 19022985` in
  `sharp_moreS`, while three copies enter first at tick `195` on `rowOfNat 148617`
  in `three_copies_S`), and every finite arrangement of the two blocks followed
  by zeros enters `AtWall` at a positive tick `≤ 196` (`sharp_all` attains first
  entry at tick `196` on `rowOfNat 1161`, two copies of `1001000` followed by
  zeros).
* `tiled_dichotomy`, `infinite_tiled_avoid_wall_iff`: within the language
  `Tiled x` of finite and infinite concatenations of the two seven-cell blocks
  (with optional zero tails), a row avoids `AtWall x d t` at all rungs `d` and
  ticks `t` if and only if it agrees on all positive sites `p ≥ 1` with either
  `ether (2 + p) 2` (`0100110` repeated) or `stripeNine p` (`1001000` repeated).

Rows containing blocks outside `{0100110, 1001000}`, exclusion of `0111` at
arbitrary singleton onset, and Prize Problem 1 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111TiledBlocks

open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30StripCertificates (seg)
open Rule30Ether (ether ether_congr etherRow seg_congr wordAt w0111 drv drv_init drv_col0)
open Rule30PeriodFourLockTower (widthAt frameAt winDrv seg_join brickAt)
open Rule30DrivenPrefix (step step_bit)
open Rule30Certificates.PeriodFour0111TileCheck
open Rule30PeriodFour0111Preimages (AtWall FirstAt first_zero rowOfNat_gt
  stripeNine preimageRow preimage_iff preimage_never_wall)

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

/-- Column `1` is white at positive multiples of `4` in `[s, t)`. -/
def Clear (x : Nat → Bool) (s t : Nat) : Prop :=
  ∀ i, s ≤ i → i < t → 0 < i → i % 4 = 0 → drv (wordAt w0111) x i 1 = false

/-- Wall entry at a positive tick `≤ H`, optionally with `Clear x 0 t`. -/
def Captured (x : Nat → Bool) (H : Nat) (clean : Bool) : Prop :=
  ∃ d t, 0 < t ∧ t ≤ H ∧ AtWall x d t ∧ (clean = true → Clear x 0 t)

/-- The low `n` bits of `z` match the first `n` positive sites of `drv (wordAt w0111) x t`. -/
def Known (x : Nat → Bool) (t n z : Nat) : Prop :=
  ∀ i, i < n → z.testBit i = drv (wordAt w0111) x t (i + 1)

theorem keep_sound {x : Nat → Bool} {t n z : Nat} (h : Known x t n z) :
    Known x (t + 1) (keep n z) (step (wordAt w0111 t) z) := by
  intro i hi
  have hi' : i < n := by unfold keep at hi; split at hi <;> omega
  have left : (if i = 0 then wordAt w0111 t else z.testBit (i - 1)) = drv (wordAt w0111) x t i := by
    cases i with
    | zero => simp [drv_col0]
    | succ i => simp [h i (by omega)]
  rw [step_bit, left, drv]
  unfold Rule30Jen.rule
  by_cases hnext : i + 1 < n
  · rw [h i hi', h (i + 1) hnext]
  · have last : z.testBit i = true := by
      unfold keep at hi
      split at hi
      · rwa [show i = n - 1 by omega]
      · omega
    rw [← h i hi', last]
    simp

private theorem found_sound {x : Nat → Bool} {t n z : Nat}
    (hx : Known x t n z) (yes : found t n z = true) : ∃ d, AtWall x d t := by
  rw [found, Bool.and_eq_true] at yes
  obtain ⟨⟨r, d, a⟩, hm, ht⟩ := List.any_eq_true.mp yes.2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨rfl, hd⟩, rfl⟩ := ht
  obtain ⟨⟨p, v⟩, hv, hv'⟩ := List.any_eq_true.mp (target_valid _ hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at hv'
  refine ⟨d, v, ?_, ?_⟩
  · rw [hv'.1]; exact hv
  rw [← hv'.2]
  apply seg_congr
  intro i hi
  rw [Nat.zero_add, ← hx i (Nat.lt_of_lt_of_le hi hd), Nat.testBit_mod_two_pow]
  simp [hi]

private theorem scan_sound {x : Nat → Bool} {clean : Bool} {k t n z : Nat}
    (h : Known x t n z) (ok : scan clean k t n z = true) :
    ∃ d u, 0 < u ∧ t ≤ u ∧ u ≤ t + k ∧ AtWall x d u ∧ (clean = true → Clear x t u) := by
  have positive (t n z : Nat) (ok : found t n z = true) : 0 < t := by
    cases t with
    | zero => simp [found, checkTimes] at ok
    | succ t => omega
  induction k generalizing t n z with
  | zero =>
    obtain ⟨d, hd⟩ := found_sound h (by simpa only [scan] using ok)
    exact ⟨d, t, positive t n z ok, Nat.le_refl _, Nat.le_refl _, hd, fun _ i hi hi' => by omega⟩
  | succ k ih =>
    rw [scan, Bool.or_eq_true] at ok
    rcases ok with done | more
    · obtain ⟨d, hd⟩ := found_sound h done
      exact ⟨d, t, positive t n z done, Nat.le_refl _, by omega, hd, fun _ i hi hi' => by omega⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    obtain ⟨d, u, hpos, lo, hi, w, good⟩ := ih (keep_sound h) more.2.2
    refine ⟨d, u, hpos, by omega, by omega, w, ?_⟩
    intro active i it iu ip im
    by_cases eq : i = t
    · subst i
      have hh := more.2.1
      have hn : 0 < n := by omega
      simpa [active, Nat.ne_of_gt ip, im, h 0 hn] using hh
    · exact good active i (by omega) iu ip im

/-- The packed initial `n`-site prefix with all higher bits zero. -/
def Match (x : Nat → Bool) (n z : Nat) : Prop :=
  ∀ i, z.testBit i = if i < n then x (i + 1) else false

/-- Every positive site past `n` is white. -/
def Zeros (x : Nat → Bool) (n : Nat) : Prop :=
  ∀ i, n ≤ i → x (i + 1) = false

/-- The seven sites `n + 1 .. n + 7` form `tile b`. -/
def Block (x : Nat → Bool) (n : Nat) (b : Bool) : Prop :=
  ∀ i, i < 7 → x (n + i + 1) = (tile b).testBit i

/-- For `k` successive seven-site offsets from `n`, either a block begins or the remainder is all white. -/
def Tail (x : Nat → Bool) (n k : Nat) : Prop :=
  ∀ j, j < k → Zeros x (n + 7 * j) ∨ ∃ b, Block x (n + 7 * j) b

theorem grow_sound {x : Nat → Bool} {n z : Nat} {b : Bool}
    (h : Match x n z) (hb : Block x n b) : Match x (n + 7) (grow n z b) := by
  intro i
  rw [grow, Nat.testBit_or, Nat.testBit_shiftLeft, h]
  by_cases hi : i < n
  · simp [hi, show i < n + 7 by omega, show ¬ n ≤ i by omega]
  by_cases hn : i < n + 7
  · have hh := hb (i - n) (by omega)
    rw [show n + (i - n) = i by omega] at hh
    simp [hi, hn, show n ≤ i by omega, hh]
  have off : (tile b).testBit (i - n) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show tile b < 2 ^ 7 by cases b <;> decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [off, hi, hn]

private theorem start_sound {x : Nat → Bool} {clean : Bool} {n z k : Nat}
    (h : Match x n z) (hs : scan clean k 0 n z = true) : Captured x k clean := by
  have a : Known x 0 n z := by
    intro i hi
    rw [h, ite_eq_left hi, drv_init _ _ _ (by omega)]
  obtain ⟨d, u, hpos, _, hu, hit, hc⟩ := scan_sound a hs
  exact ⟨d, u, hpos, by omega, hit, hc⟩

private theorem pad {x : Nat → Bool} {n z : Nat} (h : Match x n z) (zero : Zeros x n)
    (hn : n ≤ 240) : Match x 240 z := by
  intro i
  rw [h]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  simp [hi, zero i (by omega)]

theorem branch_sound {x : Nat → Bool} {clean : Bool} {k n z : Nat}
    (h : Match x n z) (hn : n + 7 * k ≤ 240) (ht : Tail x n k)
    (pass : branch clean k n z = true) : Captured x (if clean then 89 else 96) clean := by
  induction k generalizing n z with
  | zero => exact start_sound h (by simpa only [branch] using pass)
  | succ k ih =>
    rw [branch, Bool.or_eq_true] at pass
    rcases pass with yes | more
    · exact start_sound h yes
    simp only [Bool.and_eq_true] at more
    rcases ht 0 (by omega) with halt | ⟨b, hb⟩
    · exact start_sound (pad h (by simpa using halt) (by omega)) more.1.1
    have child : Tail x (n + 7) k := by
      intro j hj
      rw [show n + 7 + 7 * j = n + 7 * (j + 1) by omega]
      exact ht _ (by omega)
    apply ih (grow_sound h (b := b) (by simpa using hb)) (by omega) child
    cases b
    · exact more.1.2
    · exact more.2

private def hd (b : Bool) (t i : Nat) : Bool :=
  if i = 0 then wordAt w0111 t else if t = 0 then (tile b).testBit (i - 1) else ether (2 + i) (t + 2)

private theorem hd_mod (b : Bool) {u v : Nat} (hp : 0 < u) (hq : 0 < v)
    (hm : u % 4 = v % 4) (i : Nat) : hd b u i = hd b v i := by
  unfold hd
  by_cases hi : i = 0
  · simp only [hi, ite_true, wordAt, hm]
  · simp only [hi, ite_false, Nat.ne_of_gt hp, Nat.ne_of_gt hq]
    exact ether_congr rfl (by omega)

private theorem hd_step (b : Bool) (t i : Nat) (hi : i < 7) (r : Bool)
    (hz : t = 0 → r = b) (hp : 0 < t → t % 4 = 0 → r = false) :
    Rule30Jen.rule (hd b t i) (hd b t (i + 1)) (if i = 6 then r else hd b t (i + 2)) =
      hd b (t + 1) (i + 1) := by
  have e : ∀ b r : Bool, ∀ t : Fin 8, ∀ i : Fin 7, (t.val = 0 → r = b) →
      (0 < t.val → t.val % 4 = 0 → r = false) →
      Rule30Jen.rule (hd b t.val i.val) (hd b t.val (i.val + 1))
        (if i.val = 6 then r else hd b t.val (i.val + 2)) =
        hd b (t.val + 1) (i.val + 1) := by decide +kernel
  by_cases ht : t = 0
  · subst t; exact e b r 0 ⟨i, hi⟩ hz hp
  have g := hd_mod b (u := t) (v := t % 4 + 4) (by omega) (by omega) (by omega)
  rw [g i, g (i + 1), g (i + 2), hd_mod b (u := t + 1) (v := t % 4 + 4 + 1) (by omega) (by omega) (by omega)]
  apply e b r ⟨t % 4 + 4, by omega⟩ ⟨i, hi⟩
  · simp
  · intro _ h; apply hp (by omega); change (t % 4 + 4) % 4 = 0 at h; omega

private theorem hd_seven (b : Bool) (t : Nat) : hd b t 7 = wordAt w0111 t := by
  by_cases ht : t = 0
  · subst t; cases b <;> decide
  simp only [hd, ht, ite_false, show ¬ 7 = 0 by decide]
  exact (ether_congr (j' := 2) (by decide) rfl).trans
    (Rule30Ether.aligned_spec Rule30Ether.aligned_0111_2 t)

private theorem hd_one (b : Bool) (t : Nat) (ht : 0 < t) (hm : t % 4 = 0) :
    hd b t 1 = false := by
  rw [hd_mod b ht (v := 4) (by decide) (by omega)]
  cases b <;> decide

/-- Shift a positive row seven sites toward the boundary. -/
def drop (x : Nat → Bool) (p : Nat) : Bool := x (7 + p)

private theorem prepend_run {x : Nat → Bool} {b : Bool} {T : Nat}
    (h : Block x 0 b) (g : Block x 7 b) (hc : Clear (drop x) 0 T)
    (t : Nat) (ht : t ≤ T) :
    (∀ i, i ≤ 7 → drv (wordAt w0111) x t i = hd b t i) ∧
    (∀ p, drv (wordAt w0111) x t (7 + p) = drv (wordAt w0111) (drop x) t p) := by
  induction t with
  | zero =>
    constructor
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [drv_init _ _ _ (by omega)]
        simpa [hd] using h i (by omega)
    · intro p
      cases p with
      | zero =>
        rw [drv_col0, ← hd_seven b 0]
        exact h 6 (by decide)
      | succ p => simp [drv, drop]
  | succ t ih =>
    obtain ⟨front, back⟩ := ih (by omega)
    have newfront : ∀ i, i ≤ 7 → drv (wordAt w0111) x (t + 1) i = hd b (t + 1) i := by
      intro i hi
      cases i with
      | zero => rw [drv_col0]; rfl
      | succ i =>
        have q : drv (wordAt w0111) x t (i + 2) =
            if i = 6 then drv (wordAt w0111) (drop x) t 1 else hd b t (i + 2) := by
          split
          · next e => subst i; exact back 1
          · exact front _ (by omega)
        rw [drv, front i (by omega), front (i + 1) (by omega), q]
        apply hd_step _ _ _ (by omega)
        · intro h0; subst t
          rw [drv_init _ _ _ (by decide)]
          have e := g 0 (by decide)
          change x (7 + 1) = (tile b).testBit 0 at e
          exact e.trans (by cases b <;> decide)
        · exact hc t (by omega) (by omega)
    refine ⟨newfront, ?_⟩
    intro p
    cases p with
    | zero => rw [Nat.add_zero, newfront _ (by decide), hd_seven, drv_col0]
    | succ p =>
      change drv (wordAt w0111) x (t + 1) (7 + p + 1) = drv (wordAt w0111) (drop x) (t + 1) (p + 1)
      rw [drv, drv, back p, Nat.add_assoc 7 p 1, Nat.add_assoc 7 p 2, back (p + 1), back (p + 2)]

theorem prepend {x : Nat → Bool} {b : Bool} {H : Nat}
    (h : Block x 0 b) (g : Block x 7 b)
    (u : Captured (drop x) H true) : Captured x H true := by
  obtain ⟨d, t, pos, ht, ⟨v, hv, hw⟩, cl⟩ := u
  have both := prepend_run h g (cl rfl)
  refine ⟨d + 1, t, pos, ht, ⟨v, hv, ?_⟩, ?_⟩
  · obtain ⟨front, back⟩ := both t (by omega)
    change winDrv w0111 (widthAt 2 d) (drop x) t = frameAt 2 d (t % 4 + 2) v at hw
    rw [frameAt, ← hw, show widthAt 2 (d + 1) = 7 + widthAt 2 d by unfold widthAt; omega]
    unfold winDrv Rule30Ether.rowOf
    rw [seg_join]
    congr 1
    · unfold brickAt etherRow
      apply seg_congr
      intro i hi
      simp only [Nat.zero_add]
      rw [front _ (by omega), hd, ite_eq_right (by omega), ite_eq_right (by omega)]
      apply ether_congr <;> omega
    · apply seg_congr
      intro i hi
      simp only [Nat.zero_add]
      exact back (i + 1)
  · intro _ i _ hi ip im
    exact ((both i (by omega)).1 1 (by decide)).trans (hd_one b _ ip im)

/-- The first `r` seven-site slots all equal `tile b`. -/
def Repeat (x : Nat → Bool) (b : Bool) (r : Nat) : Prop :=
  ∀ j, j < r → Block x (7 * j) b

private theorem baseMatch (x : Nat → Bool) : Match x 0 0 := by
  intro i; simp

private theorem first_match {x : Nat → Bool} {b : Bool} (h : Block x 0 b) :
    Match x 7 (tile b) := by
  have e : grow 0 0 b = tile b := by cases b <;> decide
  rw [← e]
  exact grow_sound (baseMatch x) h

private theorem repeat_match {x : Nat → Bool} {b : Bool} {r : Nat} (h : Repeat x b r) :
    Match x (7 * r) (pureCode b r) := by
  induction r with
  | zero => exact baseMatch x
  | succ r ih =>
    rw [Nat.mul_succ, pureCode]
    exact grow_sound (ih (fun j hj => h j (by omega))) (h r (by omega))

private theorem repeat_drop {x : Nat → Bool} {b : Bool} {r : Nat} (h : Repeat x b (r + 1)) :
    Repeat (drop x) b r := by
  intro j hj i hi
  unfold drop
  rw [show 7 + (7 * j + i + 1) = 7 * (j + 1) + i + 1 by omega]
  exact h _ (by omega) i hi

private theorem tail_drop {x : Nat → Bool} {n k : Nat} (h : Tail x (7 + n) k) :
    Tail (drop x) n k := by
  intro j hj
  rcases h j hj with z | ⟨b, hb⟩
  · left
    intro i hi
    unfold drop
    rw [← Nat.add_assoc]
    exact z _ (by omega)
  right
  refine ⟨b, ?_⟩
  intro i hi
  unfold drop
  rw [show 7 + (n + 7 * j + i + 1) = 7 + n + 7 * j + i + 1 by omega]
  exact hb i hi

theorem mixed_many {x : Nat → Bool} {b : Bool} {r : Nat} (hr : 2 ≤ r)
    (h : Repeat x b r) (sw : Block x (7 * r) (!b)) (rest : Tail x (7 * r + 7) 7) :
    Captured x 89 true := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    by_cases h2 : r = 1
    · subst r
      have cert : branch true 7 21 (startTwo b) = true := by
        cases b
        · exact mixedTwoE
        · exact mixedTwoS
      apply branch_sound _ (by decide) rest cert
      exact grow_sound (grow_sound (first_match (h 0 (by decide))) (h 1 (by decide))) sw
    apply prepend (h 0 (by omega)) (h 1 (by omega))
    apply ih (by omega) (repeat_drop h)
    · intro i hi
      unfold drop
      rw [show 7 + (7 * r + i + 1) = 7 * (r + 1) + i + 1 by omega]
      exact sw i hi
    · apply tail_drop
      rw [show 7 + (7 * r + 7) = 7 * (r + 1) + 7 by omega]
      exact rest

theorem weaken {x : Nat → Bool} {m n : Nat} {clean : Bool} (h : Captured x m clean)
    (hm : m ≤ n) : Captured x n false := by
  obtain ⟨d, t, ht, ht', hw, _⟩ := h
  exact ⟨d, t, ht, by omega, hw, by simp⟩

theorem mixed {x : Nat → Bool} {b : Bool} {r : Nat} (hr : 1 ≤ r)
    (h : Repeat x b r) (sw : Block x (7 * r) (!b)) (rest : Tail x (7 * r + 7) 8) :
    Captured x 96 false := by
  by_cases h1 : r = 1
  · subst r
    have cert : branch false 8 14 (startOne b) = true := by
      cases b
      · exact mixedOneE
      · exact mixedOneS
    apply branch_sound _ (by decide) rest cert
    exact grow_sound (first_match (h 0 (by decide))) sw
  exact weaken (mixed_many (by omega) h sw (fun j hj => rest j (by omega))) (by decide)

theorem moreS {x : Nat → Bool} {r : Nat} (hr : 4 ≤ r)
    (h : Repeat x true r) (z : Zeros x (7 * r)) : Captured x 187 true := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    by_cases e : r = 3
    · subst r
      exact start_sound (pad (repeat_match h) z (by decide)) (pure_check 3)
    apply prepend (h 0 (by omega)) (h 1 (by omega))
    apply ih (by omega) (repeat_drop h)
    intro i hi
    unfold drop
    rw [← Nat.add_assoc]
    exact z _ (by omega)

theorem moreE {x : Nat → Bool} {r : Nat} (h : Repeat x false r) (z : Zeros x (7 * r)) :
    Captured x 9 true := by
  induction r generalizing x with
  | zero => exact start_sound (pad (baseMatch x) z (by decide)) empty_check
  | succ r ih =>
    by_cases e : r = 0
    · subst r
      exact start_sound (pad (repeat_match h) z (by decide)) (by decide +kernel)
    apply prepend (h 0 (by omega)) (h 1 (by omega))
    apply ih (repeat_drop h)
    intro i hi
    unfold drop
    rw [← Nat.add_assoc]
    exact z _ (by omega)

theorem homogeneous {x : Nat → Bool} {b : Bool} {r : Nat} (h : Repeat x b r)
    (z : Zeros x (7 * r)) : Captured x 196 false := by
  cases b
  · exact weaken (moreE h z) (by decide)
  by_cases big : 4 ≤ r
  · exact weaken (moreS big h z) (by decide)
  cases r with
  | zero => exact weaken (start_sound (pad (baseMatch x) z (by decide)) empty_check) (by decide)
  | succ r =>
    have hk : r ≠ 3 := by omega
    have hscan : scan false 196 0 240 (pureCode true (r + 1)) = true := by
      simpa [hk] using pure_check ⟨r, by omega⟩
    exact start_sound (pad (repeat_match h) z (by omega)) hscan

/-- Every seven-site slot either begins a preimage block or begins an infinite white tail. -/
def Tiled (x : Nat → Bool) : Prop :=
  ∀ j, Zeros x (7 * j) ∨ ∃ b, Block x (7 * j) b

theorem tiled_dichotomy {x : Nat → Bool} (h : Tiled x) :
    (∃ b, ∀ j, Block x (7 * j) b) ∨ Captured x 196 false := by
  rcases h 0 with z | ⟨b, hb⟩
  · exact Or.inr (homogeneous (b := false) (r := 0) (fun _ hj => by omega) z)
  by_cases allb : ∀ j, Block x (7 * j) b
  · exact Or.inl ⟨b, allb⟩
  right
  suffices ∀ n, (¬ Block x (7 * n) b) → Captured x 196 false by
    exact Classical.byContradiction (fun no => allb fun j =>
      Classical.byContradiction (fun bad => no (this j bad)))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bad
    have hn : 1 ≤ n := by
      cases n with
      | zero => exact False.elim (bad hb)
      | succ n => omega
    by_cases prev : Repeat x b n
    · rcases h n with ze | ⟨b', hb'⟩
      · exact homogeneous prev ze
      have heq : b' = !b := by
        cases b <;> cases b' <;> first | rfl | exact False.elim (bad hb')
      rw [heq] at hb'
      apply weaken (mixed hn prev hb' _) (by decide)
      intro j _
      rw [show 7 * n + 7 + 7 * j = 7 * (n + 1 + j) by omega]
      exact h _
    exact Classical.byContradiction (fun no => prev fun j hj =>
      Classical.byContradiction (fun bad' => no (ih j hj bad')))

theorem repeat_sites {x : Nat → Bool} {b : Bool} {r : Nat}
    (h : Repeat x b r) (p : Nat) (hp : 1 ≤ p) (hr : p ≤ 7 * r) :
    x p = preimageRow (false, b) p := by
  let j := (p - 1) / 7
  let i := (p - 1) % 7
  have hi : i < 7 := by unfold i; omega
  have e : 7 * j + i + 1 = p := by unfold j i; omega
  have hb := h j (by omega) i hi
  rw [e] at hb
  rw [hb]
  unfold preimageRow
  rw [ite_eq_right (by omega)]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have a : ∀ k : Fin 7, (tile false).testBit k.val = ether (2 + (k.val + 1)) 2 := by decide
    exact (a ⟨i, hi⟩).trans (ether_congr (by change (2 + (i + 1)) % 7 = (2 + p) % 7; omega) rfl)
  · simp only [ite_true]
    change (9 : Nat).testBit i = (9 : Nat).testBit ((p + 6) % 7)
    rw [show (p + 6) % 7 = i by omega]

theorem infinite_tiled_avoid_wall_iff {x : Nat → Bool} (h : Tiled x) :
    (∀ d t, ¬ AtWall x d t) ↔
      (∀ p, 1 ≤ p → x p = ether (2 + p) 2) ∨ (∀ p, 1 ≤ p → x p = stripeNine p) := by
  constructor
  · intro ha
    rcases tiled_dichotomy h with ⟨b, hb⟩ | ⟨d, t, _, _, hit, _⟩
    · have eq (p : Nat) (hp : 1 ≤ p) : x p = preimageRow (false, b) p :=
        repeat_sites (r := p) (fun j _ => hb j) p hp (by omega)
      cases b
      · left
        intro p hp
        simpa [preimageRow, show ¬ p = 0 by omega] using eq p hp
      · right
        intro p hp
        simpa [preimageRow, show ¬ p = 0 by omega] using eq p hp
    · exact False.elim (ha d t hit)
  · intro he
    exact preimage_never_wall ((preimage_iff (n := 1) (by decide)).mpr he)

theorem finite_tiled {x : Nat → Bool} (h : Tiled x) {W : Nat} (z : Zeros x W) :
    Captured x 196 false := by
  rcases tiled_dichotomy h with ⟨b, hb⟩ | done
  · have h0 := hb W 0 (by decide)
    have h1 := hb W 1 (by decide)
    rw [z _ (by omega)] at h0 h1
    cases b
    · contradiction
    · contradiction
  exact done

theorem sharp_mixed_many :
    let x := rowOfNat 105677961
    FirstAt x 89 ∧ Repeat x true 2 ∧ Block x 14 false ∧ Tail x 21 7 ∧
      Block x 21 false ∧ Zeros x 28 := by
  have a : Block (rowOfNat 105677961) 21 false := fun i hi =>
    (show ∀ j : Fin 7, rowOfNat 105677961 (21 + j.val + 1) = (tile false).testBit j.val by decide) ⟨i, hi⟩
  have z : Zeros (rowOfNat 105677961) 28 :=
    fun i hi => rowOfNat_gt (show 105677961 < 2 ^ 28 by decide) (i + 1) (by omega)
  refine ⟨first_zero _ _ (by decide +kernel) (by decide +kernel), ?_, ?_, ?_, a, z⟩
  · exact fun j hj i hi => (show ∀ p : Fin 2, ∀ q : Fin 7,
      rowOfNat 105677961 (7 * p.val + q.val + 1) = (tile true).testBit q.val by decide) ⟨j, hj⟩ ⟨i, hi⟩
  · exact fun i hi => (show ∀ j : Fin 7,
      rowOfNat 105677961 (14 + j.val + 1) = (tile false).testBit j.val by decide) ⟨i, hi⟩
  · intro j _
    cases j with
    | zero => exact Or.inr ⟨false, a⟩
    | succ j => exact Or.inl (fun i hi => z i (by omega))

theorem sharp_mixed : FirstAt (rowOfNat 825609) 96 ∧ Block (rowOfNat 825609) 0 true ∧
    Block (rowOfNat 825609) 7 false ∧ Block (rowOfNat 825609) 14 false ∧ Zeros (rowOfNat 825609) 21 := by
  refine ⟨first_zero _ _ (by decide +kernel) (by decide +kernel), ?_, ?_, ?_, ?_⟩
  · exact fun i h => (show ∀ j : Fin 7, rowOfNat 825609 (0 + j.val + 1) = (tile true).testBit j.val by decide) ⟨i, h⟩
  · exact fun i h => (show ∀ j : Fin 7, rowOfNat 825609 (7 + j.val + 1) = (tile false).testBit j.val by decide) ⟨i, h⟩
  · exact fun i h => (show ∀ j : Fin 7, rowOfNat 825609 (14 + j.val + 1) = (tile false).testBit j.val by decide) ⟨i, h⟩
  · intro i hi
    exact rowOfNat_gt (show 825609 < 2 ^ 21 by decide) (i + 1) (by omega)

theorem sharp_moreS :
    FirstAt (rowOfNat 19022985) 187 ∧ Repeat (rowOfNat 19022985) true 4 ∧ Zeros (rowOfNat 19022985) 28 := by
  refine ⟨first_zero _ _ (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · exact fun j h i g => (show ∀ a : Fin 4, ∀ b : Fin 7,
      rowOfNat 19022985 (7 * a.val + b.val + 1) = (tile true).testBit b.val by decide) ⟨j, h⟩ ⟨i, g⟩
  · intro i hi
    exact rowOfNat_gt (show 19022985 < 2 ^ 28 by decide) (i + 1) (by omega)

theorem three_copies_S :
    FirstAt (rowOfNat 148617) 195 ∧ Repeat (rowOfNat 148617) true 3 ∧ Zeros (rowOfNat 148617) 21 := by
  refine ⟨first_zero _ _ (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · exact fun j h i g => (show ∀ a : Fin 3, ∀ b : Fin 7,
      rowOfNat 148617 (7 * a.val + b.val + 1) = (tile true).testBit b.val by decide) ⟨j, h⟩ ⟨i, g⟩
  · intro i hi
    exact rowOfNat_gt (show 148617 < 2 ^ 21 by decide) (i + 1) (by omega)

theorem sharp_all : FirstAt (rowOfNat 1161) 196 ∧ Repeat (rowOfNat 1161) true 2 ∧ Zeros (rowOfNat 1161) 14 := by
  refine ⟨first_zero _ _ (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · exact fun j h i g => (show ∀ a : Fin 2, ∀ b : Fin 7,
      rowOfNat 1161 (7 * a.val + b.val + 1) = (tile true).testBit b.val by decide) ⟨j, h⟩ ⟨i, g⟩
  · intro i hi
    exact rowOfNat_gt (show 1161 < 2 ^ 14 by decide) (i + 1) (by omega)

end Ruliology.CellularAutomata.Rule30PeriodFour0111TiledBlocks
