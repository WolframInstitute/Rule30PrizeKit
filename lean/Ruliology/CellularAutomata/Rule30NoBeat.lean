module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30DecidedNeighbor

/-!
# Words whose neighbor never keeps the beat: a ceiling for strip tests

A strip test takes a column that repeats a word `w`, follows the cells to its right through a window of
finitely many cells, and passes if the window decides the right neighbor at every white tick of the column.
Masked Jen then excludes `w`. Wider windows decide more words, but not every word has a width.

**The reason.** If a window decides the neighbor, its colors at the white ticks repeat with `w`. For some words
no such list of answers fits any right half at all.

* `noBeat K n w`: on strips of `K` cells every list of answers dies out within `n` readings after the first.
* `neighbor_off_beat`: then the right neighbor at the white ticks never settles into repeating with `w`, for
  every row, finite or not, and every column that eventually reads `w` over and over.
* `never_settles`: so no window of any width decides the neighbor, from any tick on (`Settles`). One finite
  check on one width covers all widths.
* `alternating_never_settles`: the column `1, 0, 1, 0, …` is such a case, with four cells. No test of this
  kind excludes period two.

**Limits.** This is about answers that repeat with `w` itself. The rank certificates of
`Rule30StripCertificates` also allow answers that repeat only after several readings, and are not covered.
A word that fails `noBeat` on one width may pass it on a wider one, or may settle. Nothing here excludes a
word from the center column.

`Rule30DecidedNeighbor` has the windows (`Poss`), what it means to decide (`Decides`), and the exclusion that
follows from it. That the neighbor of an alternating column is not constant at the white ticks also follows
from the forbidden words of `Rule30PeriodTwoOnset`; the statement about all widths is what is added here.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NoBeat

open Rule30Realization (evol)
open Rule30StripCertificates (fullSet stripStep)
open Rule30FiniteStrips (Enc enc_step encRow enc_encRow)
open Rule30FastImage (fimage bm testBit_bm testBit_fullSet)

/-! ## The check -/

/-- The strips of `S` whose first cell has the color `b`. -/
def near (K : Nat) (b : Bool) (S : Nat) : Nat := if b then S &&& bm 0 K else S &&& (fullSet K ^^^ bm 0 K)

/-- One tick: at a white tick of the column the neighbor has the color `b`. -/
def tick (K : Nat) (a b : Bool) (S : Nat) : Nat := fimage K a (if a then S else near K b S)

/-- One reading of `w` with the answers `f`. -/
def reading (K : Nat) : List Bool → List Bool → Nat → Nat
  | a :: w, b :: f, S => reading K w f (tick K a b S)
  | _, _, S => S

/-- At most `n` further readings with the same answers leave no strip. -/
def dies (K : Nat) (w f : List Bool) : Nat → Nat → Bool
  | 0, S => S == 0
  | n + 1, S => S == 0 || dies K w f n (reading K w f S)

/-- Try all answers during the first reading. `u` is what is left of it, `f` the answers so far. -/
def tryAll (K : Nat) (w : List Bool) (n : Nat) : List Bool → List Bool → Nat → Bool
  | [], f, S => dies K w f n S
  | a :: u, f, S => S == 0 ||
    (tryAll K w n u (f ++ [false]) (tick K a false S) &&
      (a || tryAll K w n u (f ++ [true]) (tick K a true S)))

/-- **No beat.** On strips of `K` cells, no list of answers at the white ticks of `w` lasts for ever. -/
def noBeat (K n : Nat) (w : List Bool) : Bool :=
  decide (0 < K) && !w.isEmpty && tryAll K w n w [] (fullSet K)

/-! ## Soundness -/

section
variable {x : Int → Bool} {i : Int} {K : Nat}

/-- The strip of `K` cells beside column `i` at tick `t` lies in `S`. -/
def In (x : Int → Bool) (i : Int) (K t S : Nat) : Prop := ∃ r, Enc x K t i r ∧ S.testBit r = true

/-- From tick `t` on, column `i` reads `w`, and `f` lists the answers of its neighbor: its color at the
white ticks, and white at the black ones, where the column does not see it. -/
def Shows (x : Int → Bool) (i : Int) (t : Nat) : List Bool → List Bool → Prop
  | a :: w, b :: f => evol x t i = a ∧ b = (!a && evol x t (i + 1)) ∧ Shows x i (t + 1) w f
  | [], [] => True
  | _, _ => False

theorem In.pos {t S : Nat} (h : In x i K t S) : (S == 0) = false := by
  obtain ⟨r, _, m⟩ := h
  rw [beq_eq_false_iff_ne]
  rintro rfl
  simp at m

theorem In.tick {t S : Nat} {a b : Bool} (hK : 0 < K) (h : In x i K t S) (ha : evol x t i = a)
    (hb : b = (!a && evol x t (i + 1))) : In x i K (t + 1) (tick K a b S) := by
  obtain ⟨r, e, m⟩ := h
  have keep : (if a then S else near K b S).testBit r = true := by
    cases a
    · have c := (e.2 0 hK).trans (by rw [show i + 1 + ((0 : Nat) : Int) = i + 1 by omega])
      rw [Bool.not_false, Bool.true_and] at hb
      rw [← hb] at c
      cases b <;> simp [near, Nat.testBit_and, Nat.testBit_xor, testBit_bm, testBit_fullSet, m, e.1, c]
    · exact m
  have s := enc_step e
  rw [ha] at s
  exact ⟨_, s, Rule30FastImage.fimage_mem e.1 keep _⟩

theorem In.reading (hK : 0 < K) : ∀ {w f : List Bool} {t S : Nat}, In x i K t S → Shows x i t w f →
    In x i K (t + w.length) (reading K w f S)
  | [], [], _, _, h, _ => h
  | a :: w, b :: f, t, S, h, s => by
    have := In.reading hK (h.tick hK s.1 s.2.1) s.2.2
    rwa [show t + 1 + w.length = t + (a :: w).length by rw [List.length_cons]; omega] at this

theorem dies_false (hK : 0 < K) {w f : List Bool} : ∀ (n : Nat) {t S : Nat}, In x i K t S →
    (∀ m, Shows x i (t + m * w.length) w f) → dies K w f n S = false
  | 0, _, _, h, _ => h.pos
  | n + 1, t, S, h, s => by
    have s0 := s 0
    rw [Nat.zero_mul, Nat.add_zero] at s0
    rw [dies, h.pos, Bool.false_or]
    refine dies_false hK n (h.reading hK s0) fun m => ?_
    have := s (m + 1)
    rwa [show t + (m + 1) * w.length = t + w.length + m * w.length by rw [Nat.succ_mul]; omega] at this

theorem tryAll_false (hK : 0 < K) {w : List Bool} {n : Nat} : ∀ {u v f : List Bool} {t S : Nat},
    In x i K t S → Shows x i t u v →
    (∀ m, Shows x i (t + u.length + m * w.length) w (f ++ v)) → tryAll K w n u f S = false
  | [], [], f, t, S, h, _, l => by
    rw [List.append_nil] at l
    exact dies_false hK n h l
  | a :: u, b :: v, f, t, S, h, s, l => by
    have next : tryAll K w n u (f ++ [b]) (tick K a b S) = false :=
      tryAll_false hK (h.tick hK s.1 s.2.1) s.2.2 fun m => by
        have := l m
        rwa [List.length_cons, show t + (u.length + 1) = t + 1 + u.length by omega,
          show f ++ b :: v = f ++ [b] ++ v by simp] at this
    have white : b = true → a = false := by
      rintro rfl
      have := s.2.1
      cases a
      · rfl
      · simp at this
    rw [tryAll, h.pos, Bool.false_or]
    cases b
    · rw [next, Bool.false_and]
    · obtain rfl := white rfl
      rw [next, Bool.false_or, Bool.and_false]

theorem shows_exists : ∀ {w : List Bool} {t : Nat},
    (∀ s, s < w.length → evol x (t + s) i = w.getD s false) → ∃ f, Shows x i t w f
  | [], _, _ => ⟨[], trivial⟩
  | a :: w, t, h => by
    obtain ⟨f, hf⟩ := shows_exists (w := w) (t := t + 1) fun s hs => by
      have := h (s + 1) (by simpa using hs)
      rw [show t + 1 + s = t + (s + 1) by omega, this]
      simp
    exact ⟨_ :: f, by simpa using h 0 (by simp), rfl, hf⟩

/-- The same readings and answers at a later tick. -/
theorem Shows.move : ∀ {w f : List Bool} {t u : Nat}, Shows x i t w f →
    (∀ s, s < w.length → evol x (u + s) i = evol x (t + s) i) →
    (∀ s, s < w.length → evol x (t + s) i = false → evol x (u + s) (i + 1) = evol x (t + s) (i + 1)) →
    Shows x i u w f
  | [], [], _, _, _, _, _ => trivial
  | a :: w, b :: f, t, u, h, c, d => by
    have c0 := c 0 (by simp)
    have d0 := d 0 (by simp)
    simp only [Nat.add_zero] at c0 d0
    refine ⟨c0.trans h.1, ?_, h.2.2.move (fun s hs => ?_) (fun s hs => ?_)⟩
    · cases a
      · rw [d0 h.1]; exact h.2.1
      · exact h.2.1
    · have := c (s + 1) (by simpa using hs)
      rwa [show u + 1 + s = u + (s + 1) by omega, show t + 1 + s = t + (s + 1) by omega]
    · have := d (s + 1) (by simpa using hs)
      rwa [show u + 1 + s = u + (s + 1) by omega, show t + 1 + s = t + (s + 1) by omega]

/-- **The neighbor does not keep the beat.** Take any row at all, finite or not, and any column that
reads `w` over and over from some tick on. If `w` passes `noBeat`, the colors of its right neighbor at the
white ticks of the column never settle into repeating with `w`. -/
theorem neighbor_off_beat {n : Nat} {w : List Bool} (ok : noBeat K n w = true) {T : Nat}
    (col : ∀ t, T ≤ t → evol x t i = w.getD ((t - T) % w.length) false) :
    ¬ ∃ U, ∀ t, U ≤ t → evol x t i = false → evol x (t + w.length) (i + 1) = evol x t (i + 1) := by
  rintro ⟨U, beat⟩
  simp only [noBeat, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨hK, nonempty⟩, dead⟩ := ok
  have pos : 0 < w.length := by
    cases w
    · simp at nonempty
    · simp
  have le : U ≤ U * w.length := Nat.le_mul_of_pos_right U pos
  have same (t m : Nat) (ht : T ≤ t) : evol x (t + m * w.length) i = evol x t i := by
    rw [col _ (by omega), col _ ht, show t + m * w.length - T = t - T + m * w.length by omega,
      Nat.add_mul_mod_self_right]
  have beats (t : Nat) (hT : T ≤ t) (hU : U ≤ t) (white : evol x t i = false) :
      ∀ m, evol x (t + m * w.length) (i + 1) = evol x t (i + 1) := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, beat _ (by omega) ((same t m hT).trans white)]
      exact ih
  obtain ⟨f, hf⟩ := shows_exists (x := x) (i := i) (w := w) (t := T + U * w.length) fun s hs => by
    rw [col _ (by omega), show T + U * w.length + s - T = s + U * w.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have start : In x i K (T + U * w.length) (fullSet K) :=
    ⟨_, enc_encRow K _ i, by rw [testBit_fullSet]; exact decide_eq_true (enc_encRow K _ i).1⟩
  have alive := tryAll_false (n := n) (f := []) hK start hf fun m => by
    refine hf.move (fun s _ => ?_) (fun s _ white => ?_)
    · rw [show T + U * w.length + w.length + m * w.length + s =
        T + U * w.length + s + (m + 1) * w.length by rw [Nat.succ_mul]; omega]
      exact same _ _ (by omega)
    · rw [show T + U * w.length + w.length + m * w.length + s =
        T + U * w.length + s + (m + 1) * w.length by rw [Nat.succ_mul]; omega]
      exact beats _ (by omega) (by omega) white _
  rw [alive] at dead
  contradiction
end

/-! ## No window ever decides the neighbor -/

open Rule30DecidedNeighbor (Poss Decides poss_reads)

/-- The column that repeats `w`. -/
def loop (w : List Bool) (r : Nat) : Bool := w.getD (r % w.length) false

/-- Some window of cells beside the repeated word decides the neighbor at every white tick from some
tick on. This is what the strip tests of the catalog show for a word when their answers repeat with it. -/
def Settles (w : List Bool) : Prop :=
  ∃ W a, 0 < W ∧ ∀ r, a ≤ r → loop w r = false → Decides W (loop w) r

theorem poss_drop {W P : Nat} {c : Nat → Bool} (per : ∀ r, c (r + P) = c r) :
    ∀ r v, Poss W c (r + P) v → Poss W c r v
  | 0, _, h => Rule30DecidedNeighbor.poss_lt h
  | r + 1, v, h => by
    rw [show r + 1 + P = r + P + 1 by omega] at h
    obtain ⟨u, e, hu, hv⟩ := h
    exact ⟨u, e, poss_drop per r u hu, by rw [hv, per]⟩

/-- **The ceiling.** If `w` passes `noBeat` on strips of one width, no window of any width decides the
neighbor beside the repeated word. -/
theorem never_settles {K n : Nat} {w : List Bool} (ok : noBeat K n w = true) : ¬ Settles w := by
  rintro ⟨W, a, hW, decided⟩
  obtain ⟨x, hx⟩ : ∃ x : Int → Bool, ∀ t, evol x t 0 = loop w t :=
    ⟨_, (Rule30Realization.realize (fun _ => false) (loop w)).2⟩
  refine neighbor_off_beat (x := x) (i := 0) (T := 0) ok (fun t _ => by rw [hx]; rfl)
    ⟨a, fun t ht white => ?_⟩
  rw [hx] at white
  have per : ∀ r, loop w (r + w.length) = loop w r := fun r => by simp [loop]
  have column : (fun r => evol x (0 + r) 0) = loop w := funext fun r => by rw [Nat.zero_add, hx]
  obtain ⟨b, hb⟩ := decided t ht white
  obtain ⟨u, pu, ru⟩ := poss_reads hW x 0 0 t
  obtain ⟨v, pv, rv⟩ := poss_reads hW x 0 0 (t + w.length)
  rw [column] at pu pv
  have hu := ru.2 0 hW
  have hv := rv.2 0 hW
  rw [Nat.zero_add] at hu hv
  exact (hv.symm.trans (hb v (poss_drop per t v pv))).trans ((hb u pu).symm.trans hu)

theorem alternating_noBeat : noBeat 4 5 [true, false] = true := by decide +kernel

/-- **The alternating column.** No window of any width ever decides the right neighbor beside a column that
alternates for ever. -/
theorem alternating_never_settles : ¬ Settles [true, false] := never_settles alternating_noBeat

end Ruliology.CellularAutomata.Rule30NoBeat
