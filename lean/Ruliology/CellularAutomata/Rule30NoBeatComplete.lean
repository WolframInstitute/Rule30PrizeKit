module

public import Ruliology.CellularAutomata.Rule30NoBeat
public import Ruliology.CellularAutomata.Rule30BinaryLimits

/-!
# The no-beat check is complete, and what lies between it and the strip tests

`Rule30NoBeat` has two finite ways to treat a column that repeats a word `w`. Some strip may decide the right
neighbor at every white tick (`Settles`). Or `noBeat K n w` may succeed, and then no strip of any width does.
This module says exactly when each of them happens, in terms of rows of rule 30. `Beside w x` says that column 0
of the row `x` repeats `w`. `KeepsBeat w x` says that also the colors of its right neighbor at the white ticks
repeat with `w`.

* `noBeat_complete`: the check succeeds for some width and some number of readings if and only if no row keeps the
  beat. `Rule30NoBeat.neighbor_off_beat` is one direction. So for a word that fails on every width there is a
  real row whose neighbor repeats with the word at the white ticks.
* `settles_iff`: some strip settles `w` if and only if from some tick on all rows beside `w` agree on the neighbor
  at the white ticks.
* `gap_iff`: both ways fail (`Gap`) if and only if some row keeps the beat, and for every tick `a` there are two
  rows beside `w` that disagree at a white tick from `a` on. The two rows may depend on `a`.
* `gap_10100`: this happens. For `10100` a row of period 25 keeps the beat, and a row of period 90 disagrees with
  it once in every ten ticks.
* `isolated_iff`: there is at most one list of colors with which rows keep the beat if and only if, for some `n`,
  already all rows that keep it for `n` ticks agree on the first reading. There may be no such list.

**Method.** The state of the first `K` cells after `t` ticks is that of a real row in the cells `j` with
`t + j < K`, whatever enters at the far end (`Cone`). So lists of answers that survive on wider and wider strips
come from real rows, for longer and longer times, and a limit of these rows (`Rule30BinaryLimits.limit_prefix`)
keeps the beat for ever.

**Limits.** These are statements about two methods. The success of either can be found by trying larger widths, but
no bound is proved after which one may stop, so this is not an algorithm that decides every word. Nothing here
excludes a word from the center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NoBeatComplete

open Rule30Realization Rule30NoBeat Rule30DecidedNeighbor
open Rule30StripCertificates (fullSet stripStep testBit_stripStep)
open Rule30Certificates.DecidedNeighbor (next)
open Rule30RunEnvelopes (imageAux_forall)
open Rule30FastImage (testBit_bm testBit_fullSet fimage_eq_image)

/-! ## The statements -/

/-- Column 0 of the row `x` repeats `w`. -/
def Beside (w : List Bool) (x : Int → Bool) : Prop := ∀ t, evol x t 0 = loop w t

/-- Column 0 repeats `w`, and at its white ticks the right neighbor repeats with `w`. -/
def KeepsBeat (w : List Bool) (x : Int → Bool) : Prop :=
  Beside w x ∧ ∀ t, loop w t = false → evol x (t + w.length) 1 = evol x t 1

/-- No strip settles the word, and the no-beat check fails on every width. -/
def Gap (w : List Bool) : Prop := ¬ Settles w ∧ ∀ K n, noBeat K n w = false

/-! ## Right halves -/

/-- The cells to the right of column 0, nearest first. -/
abbrev Start := Nat → Bool

/-- A right half as a row, whose cells 1, 2, … are the cells of `x`. -/
def side (x : Start) (i : Int) : Bool := x (i - 1).toNat

/-- Cell `j` of the right half `x` after `t` ticks beside the column `c`. -/
def cell (c : Nat → Bool) (x : Start) (t j : Nat) : Bool := rh (side x) c t (1 + (j : Int))

/-- The neighbor at a white tick, and white at a black tick. -/
def answer (w : List Bool) (x : Start) (t : Nat) : Bool := !loop w t && cell (loop w) x t 0

/-- The answers of the right half `x` repeat with `w`. -/
def Beat (w : List Bool) (x : Start) : Prop := ∀ t, answer w x (t + w.length) = answer w x t

theorem cell_zero (c : Nat → Bool) (x : Start) (j : Nat) : cell c x 0 j = x j := by
  simp [cell, rh, side]; congr 1; omega

theorem cell_step (c : Nat → Bool) (x : Start) (t j : Nat) :
    cell c x (t + 1) j = Rule30Jen.rule (if j = 0 then c t else cell c x t (j - 1))
      (cell c x t j) (cell c x t (j + 1)) := by
  unfold cell
  rw [rh]
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (by omega : 1 + ((j + 1 : Nat) : Int) ≠ 1), ite_eq_right (by omega : j + 1 ≠ 0)]
    congr 2 <;> omega

theorem local_cell {x y : Start} {n : Nat} (agree : ∀ j, j < n → x j = y j)
    (c : Nat → Bool) (t j : Nat) (bound : t + j < n) : cell c x t j = cell c y t j := by
  induction t generalizing j with
  | zero => rw [cell_zero, cell_zero, agree _ (by omega)]
  | succ t ih =>
    rw [cell_step, cell_step, ih (j - 1) (by omega), ih j (by omega), ih (j + 1) (by omega)]

theorem local_answer {x y : Start} {n : Nat} (agree : ∀ j, j < n → x j = y j)
    (w : List Bool) (t : Nat) (ht : t < n) : answer w x t = answer w y t := by
  unfold answer
  rw [local_cell agree _ t 0 ht]

theorem loop_add (w : List Bool) (t : Nat) : loop w (t + w.length) = loop w t := by simp [loop]

/-- Every right half belongs to a row beside `w`. -/
theorem exists_row (w : List Bool) (x : Start) :
    ∃ y, Beside w y ∧ ∀ t, evol y t 1 = cell (loop w) x t 0 :=
  ⟨conf (side x) (loop w), (realize _ _).2, fun t => by rw [evol_conf]; rfl⟩

/-- The right half of a row beside `w`. -/
theorem row_cell {w : List Bool} {x : Int → Bool} (hx : Beside w x) (t j : Nat) :
    cell (loop w) (fun j => x (1 + (j : Int))) t j = evol x t (1 + (j : Int)) := by
  induction t generalizing j with
  | zero => rw [cell_zero]; rfl
  | succ t ih =>
    rw [cell_step, evol, ih, ih, ih]
    congr 1
    · cases j with
      | zero => simpa using (hx t).symm
      | succ j => rw [ite_eq_right (by omega : j + 1 ≠ 0)]; congr 1; omega

theorem beat_iff (w : List Bool) : (∃ x, KeepsBeat w x) ↔ ∃ x, Beat w x := by
  constructor
  · rintro ⟨x, hx, beat⟩
    refine ⟨fun j => x (1 + (j : Int)), fun t => ?_⟩
    unfold answer
    rw [loop_add, row_cell hx, row_cell hx]
    cases e : loop w t
    · simpa using beat t e
    · rfl
  · rintro ⟨x, beat⟩
    obtain ⟨y, hy, e⟩ := exists_row w x
    refine ⟨y, hy, fun t white => ?_⟩
    have := beat t
    unfold answer at this
    rw [loop_add, white] at this
    rw [e, e]
    simpa using this

/-! ## Strips and right halves -/

/-- The strip `v` shows the right half `x` where nothing from beyond `K` cells has arrived. -/
def Cone (K : Nat) (c : Nat → Bool) (x : Start) (t v : Nat) : Prop :=
  ∀ j, t + j < K → v.testBit j = cell c x t j

theorem cone_zero (K : Nat) (c : Nat → Bool) (v : Nat) : Cone K c v.testBit 0 v :=
  fun j _ => (cell_zero _ _ j).symm

theorem cone_step {K t v : Nat} {c : Nat → Bool} {x : Start}
    (h : Cone K c x t v) (hv : v < 2 ^ K) (e : Bool) :
    Cone K c x (t + 1) (stripStep K (c t) e v) := by
  intro j hj
  rw [testBit_stripStep K _ _ _ hv _ (by omega), cell_step, ite_eq_right (by omega : j + 1 ≠ K),
    h _ (by omega), h _ (by omega), h _ (by omega)]

theorem next_eq (K : Nat) (a b : Bool) (v : Nat) : next K a b v = stripStep K a b v := by
  unfold next stripStep
  rw [Nat.shiftLeft_eq v 1, Nat.mul_comm v,
    Nat.two_pow_add_eq_or_of_lt (i := 1) (by cases a <;> decide : a.toNat < 2 ^ 1) v]

theorem poss_cone {K : Nat} {c : Nat → Bool} : ∀ t v, Poss K c t v → ∃ x, Cone K c x t v
  | 0, v, _ => ⟨_, cone_zero K c v⟩
  | t + 1, _, ⟨v, e, h, rfl⟩ => by
    obtain ⟨x, a⟩ := poss_cone t v h
    rw [next_eq]
    exact ⟨x, cone_step a (poss_lt h) e⟩

/-- Compactness: a limit of right halves, on every finite prefix. -/
theorem extract (P : Nat → Start → Prop) (all : ∀ n, ∃ x, P n x) :
    ∃ x : Start, ∀ k b, ∃ n, b ≤ n ∧ ∃ y, P n y ∧ ∀ j, j < k → y j = x j := by
  obtain ⟨x, h⟩ := Rule30BinaryLimits.limit_prefix fun n => (all n).choose
  refine ⟨x, fun k b => ?_⟩
  obtain ⟨n, hn, a⟩ := h k b
  exact ⟨n, hn, _, (all n).choose_spec, a⟩

/-- A right half that keeps the beat for `n` ticks, for every `n`, gives one that keeps it for ever. -/
theorem beat_limit {w : List Bool}
    (h : ∀ n, ∃ x, ∀ t, t < n → answer w x (t + w.length) = answer w x t) : ∃ x, Beat w x := by
  obtain ⟨x, lim⟩ := extract _ h
  refine ⟨x, fun t => ?_⟩
  obtain ⟨n, hn, y, ok, agree⟩ := lim (t + w.length + 1) (t + 1)
  rw [← local_answer agree _ _ (by omega), ← local_answer agree _ t (by omega)]
  exact ok t hn

/-! ## The check is complete -/

theorem reading_snoc (K a b) : ∀ (u v : List Bool) (S : Nat), u.length = v.length →
    reading K (u ++ [a]) (v ++ [b]) S = tick K a b (reading K u v S)
  | [], [], _, _ => rfl
  | _ :: u, _ :: v, _, h => reading_snoc K a b u v _ (by simpa using h)

/-- If the check fails, some list of answers survives. -/
theorem surviving {K n : Nat} {w : List Bool} (hK : 0 < K) (hw : 0 < w.length)
    (fail : noBeat K n w = false) :
    ∃ f, w.length = f.length ∧ dies K w f n (reading K w f (fullSet K)) = false := by
  have aux (rest u v : List Bool) (e : w = u ++ rest) (len : u.length = v.length)
      (h : tryAll K w n rest v (reading K u v (fullSet K)) = false) :
      ∃ f, w.length = f.length ∧ dies K w f n (reading K w f (fullSet K)) = false := by
    induction rest generalizing u v with
    | nil =>
      rw [List.append_nil] at e
      subst u
      exact ⟨v, len, h⟩
    | cons a rest ih =>
      have pick : ∃ b, tryAll K w n rest (v ++ [b]) (tick K a b (reading K u v (fullSet K))) = false := by
        cases c : tryAll K w n rest (v ++ [false]) (tick K a false (reading K u v (fullSet K))) with
        | false => exact ⟨false, c⟩
        | true =>
          simp only [tryAll, c, Bool.true_and, Bool.or_eq_false_iff] at h
          exact ⟨true, h.2.2⟩
      obtain ⟨b, hb⟩ := pick
      refine ih (u ++ [a]) (v ++ [b]) (by simpa using e) (by simp [len]) ?_
      rw [reading_snoc K a b u v _ len]
      exact hb
  refine aux w [] [] (by simp) rfl ?_
  have ne : w.isEmpty = false := by cases w <;> simp_all
  simpa only [reading, noBeat, hK, decide_true, ne, Bool.not_false, Bool.true_and] using fail

/-- Every strip of `S` comes from a right half that has given the answers `f` up to tick `t`. -/
def Track (K : Nat) (w f : List Bool) (t S : Nat) : Prop :=
  ∀ v, S.testBit v = true → ∃ x, Cone K (loop w) x t v ∧
    ∀ i, i < t → answer w x i = (!loop w i && loop f i)

theorem Track.step {K t S : Nat} {w f : List Bool} (h : Track K w f t S) (ht : t < K) :
    Track K w f (t + 1) (tick K (loop w t) (loop f t) S) := by
  unfold Track tick
  rw [fimage_eq_image]
  refine imageAux_forall K _ _ (fun v => ∃ x, Cone K (loop w) x (t + 1) v ∧
    ∀ i, i < t + 1 → answer w x i = (!loop w i && loop f i)) ?_ (2 ^ K) (Nat.le_refl _)
  intro v hv mem z
  have get : S.testBit v = true ∧ (!loop w t && v.testBit 0) = (!loop w t && loop f t) := by
    cases a : loop w t <;> cases b : loop f t <;>
      simp [a, b, near, Nat.testBit_and, Nat.testBit_xor, testBit_bm, testBit_fullSet, hv] at mem ⊢ <;>
      exact mem
  obtain ⟨x, hx, earlier⟩ := h _ get.1
  refine ⟨x, cone_step hx hv z, fun i hi => ?_⟩
  by_cases e : i = t
  · subst i; unfold answer; rw [← hx 0 ht]; exact get.2
  · exact earlier i (by omega)

theorem Track.read {K : Nat} {w f : List Bool} : ∀ (u v : List Bool) {t S : Nat}, Track K w f t S →
    u.length = v.length → t + u.length ≤ K → (∀ j, j < u.length → loop w (t + j) = u.getD j false) →
    (∀ j, j < v.length → loop f (t + j) = v.getD j false) → Track K w f (t + u.length) (reading K u v S)
  | [], [], _, _, h, _, _, _, _ => h
  | a :: u, b :: v, t, S, h, len, le, cw, cf => by
    simp only [List.length_cons] at len le
    have one := h.step (by omega)
    have ha := cw 0 (by simp)
    have hb := cf 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at ha hb
    rw [ha, hb] at one
    rw [reading, List.length_cons, show t + (u.length + 1) = t + 1 + u.length by omega]
    refine Track.read u v one (by omega) (by omega) (fun j hj => ?_) (fun j hj => ?_)
    · rw [show t + 1 + j = t + (j + 1) by omega]; exact cw (j + 1) (by simpa using hj)
    · rw [show t + 1 + j = t + (j + 1) by omega]; exact cf (j + 1) (by simpa using hj)

theorem Track.block {K S : Nat} {w f : List Bool} (m : Nat) (len : w.length = f.length)
    (h : Track K w f (m * w.length) S) (le : (m + 1) * w.length ≤ K) :
    Track K w f ((m + 1) * w.length) (reading K w f S) := by
  rw [Nat.succ_mul] at le ⊢
  refine h.read w f len le (fun j hj => ?_) (fun j hj => ?_)
  · simp only [loop, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  · simp only [loop, len, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

theorem track_alive {K : Nat} {w f : List Bool} (len : w.length = f.length) :
    ∀ (n m : Nat) {S : Nat}, (m + n) * w.length = K → Track K w f (m * w.length) S →
      dies K w f n S = false → ∃ x, ∀ i, i < K → answer w x i = (!loop w i && loop f i)
  | 0, m, S, bound, h, live => by
    have ne : S ≠ 0 := by simpa [dies] using live
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero ne
    obtain ⟨x, _, e⟩ := h v hv
    rw [Nat.add_zero] at bound
    rw [bound] at e
    exact ⟨x, e⟩
  | n + 1, m, S, bound, h, live => by
    rw [dies, Bool.or_eq_false_iff] at live
    refine track_alive len n (m + 1) (by rw [← bound]; congr 1; omega) (h.block m len ?_) live.2
    rw [← bound]
    exact Nat.mul_le_mul_right _ (by omega)

/-- If the check fails on `(n + 1) |w|` cells, some right half keeps the beat for `n` ticks. -/
theorem finite_beat {w : List Bool} (hw : 0 < w.length) (n : Nat)
    (fail : noBeat ((n + 1) * w.length) n w = false) :
    ∃ x, ∀ t, t < n → answer w x (t + w.length) = answer w x t := by
  obtain ⟨f, len, alive⟩ := surviving (Nat.mul_pos (Nat.succ_pos n) hw) hw fail
  have start : Track ((n + 1) * w.length) w f (0 * w.length) (fullSet ((n + 1) * w.length)) := by
    rw [Nat.zero_mul]
    exact fun v _ => ⟨_, cone_zero _ _ v, by intros; omega⟩
  obtain ⟨x, e⟩ := track_alive len n 1 (by rw [Nat.add_comm 1 n])
    (start.block 0 len (Nat.mul_le_mul_right _ (by omega))) alive
  refine ⟨x, fun t ht => ?_⟩
  have le := Nat.le_mul_of_pos_right n hw
  have hi : t + w.length < (n + 1) * w.length := by rw [Nat.succ_mul]; omega
  rw [e _ hi, e t (by omega)]
  simp [loop, len]

/-- **The no-beat check is complete.** For a nonempty word it succeeds, for some width and some number of
readings, if and only if no row beside the word keeps the beat. -/
theorem noBeat_complete {w : List Bool} (hw : w ≠ []) :
    (∃ K n, noBeat K n w = true) ↔ ¬ ∃ x, KeepsBeat w x := by
  constructor
  · rintro ⟨K, n, ok⟩ ⟨x, column, beat⟩
    refine neighbor_off_beat (x := x) (i := 0) (T := 0) ok (fun t _ => by rw [column]; rfl)
      ⟨0, fun t _ white => ?_⟩
    rw [column] at white
    exact beat t white
  · intro none
    apply Classical.byContradiction
    intro fails
    refine none ((beat_iff w).mpr (beat_limit fun n => finite_beat (List.length_pos_iff.mpr hw) n ?_))
    exact Bool.eq_false_iff.mpr fun ok => fails ⟨_, _, ok⟩

/-! ## When some strip settles the word -/

/-- The possible windows contain the window of every row beside `w`. -/
theorem decided_row {K t : Nat} {w : List Bool} {b : Bool} (hK : 0 < K)
    (dec : ∀ v, Poss K (loop w) t v → v.testBit 0 = b) {x : Int → Bool} (hx : Beside w x) :
    evol x t 1 = b := by
  obtain ⟨v, hv, read⟩ := poss_reads hK x 0 0 t
  rw [show (fun r => evol x (0 + r) 0) = loop w from funext fun r => by rw [Nat.zero_add, hx]] at hv
  have bit := read.2 0 hK
  rw [Nat.zero_add] at bit
  exact bit.symm.trans (dec v hv)

/-- **Settling.** Some strip settles a nonempty word if and only if from some tick on all rows beside the word
agree on the right neighbor at its white ticks. -/
theorem settles_iff {w : List Bool} (hw : w ≠ []) :
    Settles w ↔ ∃ a, ∀ x y, Beside w x → Beside w y →
      ∀ t, a ≤ t → loop w t = false → evol x t 1 = evol y t 1 := by
  constructor
  · rintro ⟨K, a, hK, dec⟩
    refine ⟨a, fun x y hx hy t ht white => ?_⟩
    obtain ⟨b, hb⟩ := dec t ht white
    rw [decided_row hK hb hx, decided_row hK hb hy]
  · rintro ⟨a, same⟩
    have pos := List.length_pos_iff.mpr hw
    refine ⟨a + w.length, a, by omega, fun t => ?_⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht white
      by_cases early : t < a + w.length
      · refine ⟨cell (loop w) (fun _ => false) t 0, fun v hv => ?_⟩
        obtain ⟨x, hx⟩ := poss_cone t v hv
        obtain ⟨y, hy, ey⟩ := exists_row w x
        obtain ⟨z, hz, ez⟩ := exists_row w fun _ => false
        rw [hx 0 early, ← ey, ← ez]
        exact same y z hy hz t ht white
      · have back : t - w.length + w.length = t := by omega
        obtain ⟨b, hb⟩ := ih (t - w.length) (by omega) (by omega) (by rw [← loop_add, back]; exact white)
        exact ⟨b, fun v hv => hb v (poss_drop (loop_add w) _ _ (by rw [back]; exact hv))⟩

/-! ## Between the two -/

/-- **The gap.** For a nonempty word both ways fail if and only if some row keeps the beat, and for every
tick `a` there are two rows beside the word, which may depend on `a`, that disagree at a white tick from `a` on. -/
theorem gap_iff {w : List Bool} (hw : w ≠ []) :
    Gap w ↔ (∃ x, KeepsBeat w x) ∧ ∀ a, ∃ x y t, Beside w x ∧ Beside w y ∧ a ≤ t ∧ loop w t = false ∧
      evol x t 1 ≠ evol y t 1 := by
  have beat : (∀ K n, noBeat K n w = false) ↔ ∃ x, KeepsBeat w x := by
    have := noBeat_complete hw
    constructor
    · intro h
      apply Classical.byContradiction
      intro none
      obtain ⟨K, n, ok⟩ := this.mpr none
      rw [h] at ok
      contradiction
    · exact fun h K n => Bool.eq_false_iff.mpr fun ok => this.mp ⟨K, n, ok⟩ h
  rw [Gap, beat, settles_iff hw, and_comm]
  refine and_congr_right fun _ => ⟨fun h a => ?_, ?_⟩
  · apply Classical.byContradiction
    intro none
    exact h ⟨a, fun x y hx hy t ht white => Classical.byContradiction fun ne =>
      none ⟨x, y, t, hx, hy, ht, white, ne⟩⟩
  · rintro h ⟨a, same⟩
    obtain ⟨x, y, t, hx, hy, ht, white, ne⟩ := h a
    exact ne (same x y hx hy t ht white)

/-- The rows `x` and `y` give the same answers during the first reading of `w`. -/
def Same (w : List Bool) (x y : Int → Bool) : Prop :=
  ∀ t, t < w.length → loop w t = false → evol x t 1 = evol y t 1

/-- The row `x` keeps the beat for `n` ticks. -/
def KeepsFor (w : List Bool) (n : Nat) (x : Int → Bool) : Prop :=
  Beside w x ∧ ∀ t, t < n → loop w t = false → evol x (t + w.length) 1 = evol x t 1

/-- **Isolation.** All rows that keep the beat give the same answers if and only if, for some `n`, already
all rows that keep it for `n` ticks do. Both sides also hold if no row keeps the beat. -/
theorem isolated_iff (w : List Bool) :
    (∀ x y, KeepsBeat w x → KeepsBeat w y → Same w x y) ↔
      ∃ n, ∀ x y, KeepsFor w n x → KeepsFor w n y → Same w x y := by
  constructor
  · intro one
    apply Classical.byContradiction
    intro none
    -- Pairs of rows that keep the beat longer and longer, as right halves taken in turns.
    have pairs (n : Nat) : ∃ z : Start, (∀ t, t < n →
        answer w (fun j => z (2 * j)) (t + w.length) = answer w (fun j => z (2 * j)) t ∧
        answer w (fun j => z (2 * j + 1)) (t + w.length) = answer w (fun j => z (2 * j + 1)) t) ∧
        ∃ t, t < w.length ∧ answer w (fun j => z (2 * j)) t ≠ answer w (fun j => z (2 * j + 1)) t := by
      apply Classical.byContradiction
      intro no
      refine none ⟨n, fun x y hx hy t ht white => Classical.byContradiction fun ne => no
        ⟨fun j => if j % 2 = 0 then x (1 + ((j / 2 : Nat) : Int)) else y (1 + ((j / 2 : Nat) : Int)), ?_⟩⟩
      have even : (fun j : Nat => if 2 * j % 2 = 0 then x (1 + ((2 * j / 2 : Nat) : Int))
          else y (1 + ((2 * j / 2 : Nat) : Int))) = fun j : Nat => x (1 + (j : Int)) := by
        funext j; rw [ite_eq_left (by omega), show 2 * j / 2 = j by omega]
      have odd : (fun j : Nat => if (2 * j + 1) % 2 = 0 then x (1 + (((2 * j + 1) / 2 : Nat) : Int))
          else y (1 + (((2 * j + 1) / 2 : Nat) : Int))) = fun j : Nat => y (1 + (j : Int)) := by
        funext j; rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
      simp only [even, odd]
      have keep {z : Int → Bool} (hz : KeepsFor w n z) (s : Nat) (hs : s < n) :
          answer w (fun j => z (1 + (j : Int))) (s + w.length) = answer w (fun j => z (1 + (j : Int))) s := by
        unfold answer
        rw [loop_add, row_cell hz.1, row_cell hz.1]
        cases e : loop w s
        · simpa using hz.2 s hs e
        · rfl
      refine ⟨fun s hs => ⟨keep hx s hs, keep hy s hs⟩, t, ht, ?_⟩
      unfold answer
      rw [row_cell hx.1, row_cell hy.1, white]
      simpa using ne
    obtain ⟨z, lim⟩ := extract _ pairs
    have beats (o : Nat) (ho : o < 2) : Beat w fun j => z (2 * j + o) := fun t => by
      obtain ⟨n, hn, y, ⟨ok, _⟩, agree⟩ := lim (2 * (t + w.length + 1)) (t + 1)
      have a : ∀ j, j < t + w.length + 1 → (fun j => y (2 * j + o)) j = (fun j => z (2 * j + o)) j :=
        fun j hj => agree _ (by omega)
      rw [← local_answer a _ _ (by omega), ← local_answer a _ t (by omega)]
      have : o = 0 ∨ o = 1 := by omega
      rcases this with rfl | rfl
      · exact (ok t hn).1
      · exact (ok t hn).2
    obtain ⟨_, _, y, ⟨_, t, ht, ne⟩, agree⟩ := lim (2 * w.length) 0
    obtain ⟨p, hp, ep⟩ := exists_row w fun j => z (2 * j)
    obtain ⟨q, hq, eq⟩ := exists_row w fun j => z (2 * j + 1)
    have keeps {r : Int → Bool} {s : Start} (hr : Beside w r) (e : ∀ t, evol r t 1 = cell (loop w) s t 0)
        (b : Beat w s) : KeepsBeat w r := ⟨hr, fun t white => by
      have := b t
      unfold answer at this
      rw [loop_add, white] at this
      rw [e, e]
      simpa using this⟩
    have same := one p q (keeps hp ep (beats 0 (by omega))) (keeps hq eq (beats 1 (by omega))) t ht
    have a0 := local_answer (x := fun j => y (2 * j)) (y := fun j => z (2 * j)) (n := w.length)
      (fun j hj => agree _ (by omega)) w t ht
    have a1 := local_answer (x := fun j => y (2 * j + 1)) (y := fun j => z (2 * j + 1)) (n := w.length)
      (fun j hj => agree _ (by omega)) w t ht
    apply ne
    rw [a0, a1]
    unfold answer
    cases e : loop w t
    · rw [← ep, ← eq, same e]
    · rfl
  · rintro ⟨n, h⟩ x y hx hy
    exact h x y ⟨hx.1, fun t _ => hx.2 t⟩ ⟨hy.1, fun t _ => hy.2 t⟩

/-! ## The word 10100 -/

/-- A pattern that repeats in space and in time: bit `t` of entry `i` is cell `i` at tick `t`. -/
def site (a : List Nat) (n t : Nat) (i : Int) : Bool :=
  (a.getD (i % (a.length : Int)).toNat 0).testBit (t % n)

/-- The table `a` obeys rule 30 for `n` ticks, with both directions read cyclically. -/
def torus (a : List Nat) (n : Nat) : Bool :=
  (List.range n).all fun t => (List.range a.length).all fun j =>
    let i := (j : Int)
    site a n (t + 1) i == Rule30Jen.rule (site a n t (i - 1)) (site a n t i) (site a n t (i + 1))

theorem evol_torus {a : List Nat} {n : Nat} (ha : 0 < a.length) (hn : 0 < n)
    (ok : torus a n = true) (t : Nat) (i : Int) : evol (site a n 0) t i = site a n t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [evol, ih, ih, ih]
    have nonneg := Int.emod_nonneg i (by omega : (a.length : Int) ≠ 0)
    have lt := Int.emod_lt_of_pos i (by omega : 0 < (a.length : Int))
    have h := List.all_eq_true.mp ok (t % n) (List.mem_range.mpr (Nat.mod_lt t hn))
    have e := List.all_eq_true.mp h (i % (a.length : Int)).toNat (List.mem_range.mpr (by omega))
    have sub : (i % (a.length : Int) - 1) % a.length = (i - 1) % (a.length : Int) := by
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have add : (i % (a.length : Int) + 1) % a.length = (i + 1) % (a.length : Int) := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    simpa only [site, Int.toNat_of_nonneg nonneg, sub, add, Int.emod_emod,
      Nat.mod_mod, Nat.mod_add_mod] using (beq_iff_eq.mp e).symm

/-- Period 25 in space and 5 in time. -/
def ring25 : List Nat := [5, 4, 7, 17, 30, 20, 16, 28, 6, 27, 18, 2, 19, 24, 15, 10, 8, 14, 3, 29, 9, 1, 25, 12,
  23]

/-- Period 90 in space and 10 in time. -/
def ring90 : List Nat := [165, 177, 733, 838, 122, 771, 504, 687, 546, 956, 724, 150, 539, 914, 194, 883, 281,
  494, 330, 75, 877, 436, 647, 240, 543, 1002, 162, 827, 301, 393, 737, 185, 140, 247, 593, 926, 660, 708, 886,
  283, 488, 15, 993, 702, 138, 755, 850, 600, 110, 587, 776, 463, 101, 953, 297, 300, 439, 721, 542, 960, 126,
  939, 648, 239, 181, 549, 902, 740, 560, 988, 326, 635, 594, 786, 475, 109, 929, 60, 903, 762, 552, 974, 331,
  354, 440, 302, 35, 829, 404, 743]

theorem ring25_ok : torus ring25 5 = true := by decide +kernel
theorem ring90_ok : torus ring90 10 = true := by decide +kernel

theorem ring25_row (t : Nat) (i : Int) : evol (site ring25 5 0) t i = site ring25 5 t i :=
  evol_torus (by decide) (by decide) ring25_ok t i
theorem ring90_row (t : Nat) (i : Int) : evol (site ring90 10 0) t i = site ring90 10 t i :=
  evol_torus (by decide) (by decide) ring90_ok t i

theorem ring25_beside : Beside [true, false, true, false, false] (site ring25 5 0) := fun t => by
  rw [ring25_row]
  have h : ∀ r : Fin 5, site ring25 5 r.val 0 = loop [true, false, true, false, false] r.val := by decide
  simpa only [site, loop, List.length_cons, List.length_nil, Nat.mod_mod] using h ⟨t % 5, Nat.mod_lt _ (by decide)⟩

theorem ring90_beside : Beside [true, false, true, false, false] (site ring90 10 0) := fun t => by
  rw [ring90_row]
  have h : ∀ r : Fin 10, site ring90 10 r.val 0 = loop [true, false, true, false, false] r.val := by decide
  simpa only [site, loop, List.length_cons, List.length_nil, Nat.mod_mod,
    Nat.mod_mod_of_dvd t (show 5 ∣ 10 by decide)] using h ⟨t % 10, Nat.mod_lt _ (by decide)⟩

/-- **Both ways fail for `10100`.** No strip settles it, and the no-beat check fails on every width. -/
theorem gap_10100 : Gap [true, false, true, false, false] := by
  refine (gap_iff (by decide)).mpr ⟨⟨_, ring25_beside, fun t _ => ?_⟩, fun a => ?_⟩
  · rw [ring25_row, ring25_row]
    simp [site]
  · refine ⟨_, _, 10 * a + 4, ring25_beside, ring90_beside, by omega, ?_, ?_⟩
    · simp only [loop, List.length_cons, List.length_nil]
      rw [show (10 * a + 4) % (0 + 1 + 1 + 1 + 1 + 1) = 4 by omega]
      rfl
    · rw [ring25_row, ring90_row]
      unfold site
      rw [show (10 * a + 4) % 5 = 4 by omega, show (10 * a + 4) % 10 = 4 by omega]
      decide

end Ruliology.CellularAutomata.Rule30NoBeatComplete
