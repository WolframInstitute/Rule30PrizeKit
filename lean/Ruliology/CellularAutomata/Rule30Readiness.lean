module

public import Ruliology.CellularAutomata.Rule30Certificates.Readiness
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30White17Runs

/-!
# Readiness: a gap test for lists of black and white runs

A run `(r, q)` is `r` black ticks followed by `q` white ticks. This module gives a computable test
`settles` for a finite list of runs. If the list passes, no column of a row with a leftmost black
cell repeats the list forever (`not_eventually_of_settles`). A repetition that starts at tick `T`
fails by tick `2 T + 15 P + d` (`deadline`), where `P` is the length of the list and `d` the distance
from the column to the leftmost black cell.

**Levels.** Only the eastern neighbor at white ticks matters, by masked Jen. Two sets of strips say
how much of it is known at the start of a run.

* Level 1, `ready`: the first four cells, nearest first, read `1100`, `1010` or `1011`. Then the
  neighbor is known through the white ticks of a run of 1, 2 or 4 black ticks.
* Level 2, `fully`: the first eight cells form one of 22 patterns. Then it is known for every run.
* Level 0: every strip. The neighbor is known only for runs of at least nine black ticks.

When it is known, the neighbor turns black at white tick `delay r`, counted from 0, and stays black.

**Gaps.** `gap l r` is the number of white ticks that leads from level `l` through a run of `r`
black ticks to level 1. Seven more lead to level 2 (six more after `r = 7` from level 2).

| `r`          | 1  | 2 | 3 | 4 | 5 | 6  | 7  | 8 | `≥ 9` |
|--------------|----|---|---|---|---|----|----|---|-------|
| from level 0 |    |   |   |   |   | 11 | 11 | 9 | 9     |
| from level 1 | 10 | 8 |   | 7 | 9 | 9  | 11 | 9 | 9     |
| from level 2 | 2  | 6 | 8 | 7 | 1 | 7  | 1  | 9 | 9     |

**Entry without a long run.** Call a run of 1 to 7 black ticks wide if its white gap is at least
16, 13, 18, 14, 15, 14, 16. Six wide runs in a row lead from every strip to level 2. A state of the
test is a level and the number of wide runs just read. The test reads the list six times from the
lowest state, then asks that every run be known on the next reading.

**Families.**
* `one_long_run`: white gaps of at least 9, 13, 15, 14, 8, 14, 7, 16 after 1 to 8 black ticks, and at
  least 16 after nine or more, in any order and number, if some run has eight or more black ticks.
* `six_wide_runs`: the same gaps, if the list contains six wide runs in a row.
* `all_wide`: white gaps of at least 16, 13, 18, 14, 15, 14, 16, 16, 16, with no further condition.

**Relation to earlier work.** The grammar of `all_wide` and its capture after six runs are from
`Rule30GrammarCategoriesCoupled`. That module also uses the set `ready`, and the row "from level 2"
for one run directly after nine black and sixteen white ticks. `Rule30GrammarRuns` uses the gaps
10, 8, 7, 9 for `r = 1, 2, 4, ≥ 9`. Here level 2 is a set of strips, which any run can keep or reach
again, so no new preparation is needed. Both modules also exclude lists of that second grammar with no
long run, by a rank argument; `settles` does not. Free mixtures of seven kinds
of runs, among them five black and at least eight white ticks, are also known to be excluded with no
long run, and so are all mixtures of runs with `r ≥ 5` and `q ≥ 16`; those proofs are not in this library.
For lists with a black run of at least nine, `Rule30LongRunTails` reads what follows on five-cell strips and
covers some of the lists here. `Rule30ShieldDiodeMixtures` covers some with white gaps of at least eight.
`Rule30StripReader` allows short gaps, on six-cell strips, and `Rule30GapReader` combines the two tests.

The tables, the sets and the finite checks are in `Rule30Certificates.Readiness`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Readiness
open Rule30Realization Rule30FiniteMaskedJen Rule30FastImage Rule30RunEnvelopes
open Rule30Jen (EventuallyPeriodic)
open Rule30StripCertificates (fullSet applyWord)
open Rule30FiniteStrips (Enc EventuallyWord enc_encRow enc_applyWord)
open Rule30White17Runs (blocks)

/-! ## The test -/

/-- The level after a run. -/
def next (l : Nat) (a : Nat × Nat) : Nat :=
  if gap l a.1 = 0 then 0 else if gap2 l a.1 ≤ a.2 then 2 else if gap l a.1 ≤ a.2 then 1 else 0

/-- A wide run: one to seven black ticks, then at least `wideGap` white ticks. -/
def wide (a : Nat × Nat) : Bool := decide (1 ≤ a.1) && decide (a.1 < 8) && decide (wideGap a.1 ≤ a.2)

/-- The number of wide runs just read, up to six. -/
def count (w : Nat) (a : Nat × Nat) : Nat := if wide a then min (w + 1) 6 else 0

/-- A state is a level and a number of wide runs just read. The sixth leads to level 2. -/
def move (s : Nat × Nat) (a : Nat × Nat) : Nat × Nat :=
  (if count s.2 a = 6 then 2 else next s.1 a, count s.2 a)

/-- The state after a list. -/
def after (s : Nat × Nat) (as : List (Nat × Nat)) : Nat × Nat := as.foldl move s

/-- The state after `n` readings of a list, from the lowest state. -/
def readings (as : List (Nat × Nat)) : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => after (readings as n) as

/-- Every run of the list is known, starting from state `s`. -/
def allKnown : Nat × Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | s, a :: as => known s.1 a.1 && allKnown (move s a) as

/-- The gap test. -/
def settles (as : List (Nat × Nat)) : Bool := !as.isEmpty && allKnown (readings as 6) as

/-! ## The states are monotone -/

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gap_table : ∀ l, l < 3 → ∀ m, m < 3 → l ≤ m → ∀ r, r < 9 → gap l r ≠ 0 →
    gap m r ≠ 0 ∧ gap m r ≤ gap l r ∧ gap2 m r ≤ gap2 l r := by decide

theorem gap_nine {l r : Nat} (h : 9 ≤ r) : gap l r = 9 ∧ gap2 l r = 16 := by
  have g : gap l r = 9 := by unfold gap; rw [ite_eq_left h]
  refine ⟨g, ?_⟩
  unfold gap2
  rw [g, ite_eq_right (by omega)]

theorem next_lt (l : Nat) (a : Nat × Nat) : next l a < 3 := by
  unfold next; repeat' split
  all_goals omega

theorem next_mono {l m : Nat} (hm : m < 3) (h : l ≤ m) (a : Nat × Nat) : next l a ≤ next m a := by
  by_cases z : gap l a.1 = 0
  · have : next l a = 0 := by unfold next; rw [ite_eq_left z]
    omega
  · have t : gap m a.1 ≠ 0 ∧ gap m a.1 ≤ gap l a.1 ∧ gap2 m a.1 ≤ gap2 l a.1 := by
      by_cases r : a.1 < 9
      · exact gap_table l (by omega) m hm h a.1 r z
      · have x := gap_nine (l := l) (r := a.1) (by omega)
        have y := gap_nine (l := m) (r := a.1) (by omega)
        omega
    unfold next
    rw [ite_eq_right z, ite_eq_right t.1]
    repeat' split
    all_goals omega

/-- The states that occur. -/
def Fine (s : Nat × Nat) : Prop := s.1 < 3 ∧ s.2 < 7 ∧ (s.2 = 6 → s.1 = 2)

/-- `s` knows no more than `u`. -/
def Below (s u : Nat × Nat) : Prop := s.1 ≤ u.1 ∧ s.2 ≤ u.2

theorem count_le (w : Nat) (a : Nat × Nat) : count w a ≤ 6 := by
  unfold count; split <;> omega

theorem move_fine (s a : Nat × Nat) : Fine (move s a) := by
  have c := count_le s.2 a
  have n := next_lt s.1 a
  refine ⟨?_, by show count s.2 a < 7; omega, fun h => ite_eq_left h⟩
  show (if count s.2 a = 6 then 2 else next s.1 a) < 3
  split <;> omega

theorem move_mono {s u : Nat × Nat} (hu : Fine u) (h : Below s u) (a : Nat × Nat) :
    Below (move s a) (move u a) := by
  have c : count s.2 a ≤ count u.2 a := by
    have := h.2
    unfold count; split <;> omega
  have d := count_le u.2 a
  have n := next_mono hu.1 h.1 a
  have k := next_lt s.1 a
  refine ⟨?_, c⟩
  show (if count s.2 a = 6 then 2 else next s.1 a) ≤ (if count u.2 a = 6 then 2 else next u.1 a)
  repeat' split
  all_goals omega

theorem after_fine {s : Nat × Nat} (hs : Fine s) (as : List (Nat × Nat)) : Fine (after s as) := by
  induction as generalizing s with
  | nil => exact hs
  | cons a as ih => exact ih (move_fine s a)

theorem after_mono (as : List (Nat × Nat)) {s u : Nat × Nat} (hu : Fine u) (h : Below s u) :
    Below (after s as) (after u as) := by
  induction as generalizing s u with
  | nil => exact h
  | cons a as ih => exact ih (move_fine u a) (move_mono hu h a)

theorem readings_fine (as : List (Nat × Nat)) : ∀ n, Fine (readings as n)
  | 0 => by show Fine (0, 0); exact ⟨by decide, by decide, by decide⟩
  | n + 1 => after_fine (readings_fine as n) as

theorem readings_up (as : List (Nat × Nat)) : ∀ n, Below (readings as n) (readings as (n + 1))
  | 0 => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | n + 1 => after_mono as (readings_fine as (n + 1)) (readings_up as n)

/-! ## Following the actual strip -/

theorem run_append (u v : List Bool) (S : Nat) : run v (run u S) = run (u ++ v) S := by
  simp only [run, List.foldl_append]

theorem run_eq (u : List Bool) (S : Nat) : run u S = applyWord 17 u S :=
  fword_eq_applyWord 17 u S

-- The sets stay folded from here on. Otherwise unification computes with them.
attribute [local irreducible] fimage bm run fullSet applyWord ready fully
  zone1 zone2 zone3 zone4 zone5 zone6

theorem incl_sub {A B : Nat} (h : incl A B = true) {r : Nat} (hr : A.testBit r = true) :
    B.testBit r = true := by
  have e : A ||| B = B := by simpa [incl] using h
  rw [← e, Nat.testBit_or, hr, Bool.true_or]

section
variable {x : Int → Bool} {i : Int}

/-- The strip east of column `i` at tick `t` lies in `S`. -/
def In (x : Int → Bool) (i : Int) (t S : Nat) : Prop := ∃ r, Enc x 17 t i r ∧ S.testBit r = true

theorem In.sub {t A B : Nat} (h : In x i t A) (s : incl A B = true) : In x i t B :=
  let ⟨r, e, m⟩ := h; ⟨r, e, incl_sub s m⟩

theorem in_full (t : Nat) : In x i t (fullSet 17) :=
  ⟨_, enc_encRow 17 t i, by rw [testBit_fullSet]; exact decide_eq_true (enc_encRow 17 t i).1⟩

theorem In.black {t S : Nat} (h : In x i t S) (s : incl S (bm 0 17) = true) :
    evol x t (i + 1) = true := by
  obtain ⟨r, e, m⟩ := h
  have b := incl_sub s m
  rw [testBit_bm, Bool.and_eq_true] at b
  have := e.2 0 (by decide)
  simpa [this] using b.2

theorem In.white {t S : Nat} (h : In x i t S) (s : white S = true) :
    evol x t (i + 1) = false := by
  obtain ⟨r, e, m⟩ := h
  have z : S &&& bm 0 17 = 0 := by simpa [Rule30Readiness.white] using s
  have b := congrArg (fun n : Nat => n.testBit r) z
  simp only [Nat.testBit_and, m, testBit_bm, decide_eq_true e.1, Bool.true_and,
    Nat.zero_testBit] at b
  simpa using (e.2 0 (by decide)).symm.trans b

/-- `n` ticks of one color. -/
def Reads (x : Int → Bool) (i : Int) (t n : Nat) (b : Bool) : Prop :=
  ∀ s, s < n → evol x (t + s) i = b

theorem Reads.part {t n : Nat} {b : Bool} (h : Reads x i t n b) (k m : Nat) (le : k + m ≤ n) :
    Reads x i (t + k) m b := fun s hs => by
  rw [Nat.add_assoc]; exact h _ (by omega)

theorem In.go {t S n : Nat} {b : Bool} (h : In x i t S) (c : Reads x i t n b) :
    In x i (t + n) (run (List.replicate n b) S) := by
  obtain ⟨r, e, m⟩ := h
  rw [run_eq]
  have := enc_applyWord (List.replicate n b) t r S e m (fun s hs => by
    have hs' : s < n := by simpa using hs
    rw [c s hs']
    simp [List.getD_eq_getElem?_getD, hs'])
  rwa [List.length_replicate] at this

theorem In.whites {S : Nat} (closed : incl (run [false] S) S = true) {t : Nat} (h : In x i t S) :
    ∀ n, Reads x i t n false → In x i (t + n) S
  | 0, _ => h
  | n + 1, c => by
    have a := In.whites closed h n (fun s hs => c s (by omega))
    exact (a.go (n := 1) (c.part n 1 (by omega))).sub closed

/-- The column shows the run `1^r 0^q` from tick `t` on. -/
structure Shows (x : Int → Bool) (i : Int) (t : Nat) (a : Nat × Nat) : Prop where
  black : Reads x i t a.1 true
  white : Reads x i (t + a.1) a.2 false

/-- `r` black ticks and then `s` of the white ones. -/
theorem In.both {t S r q : Nat} (h : In x i t S) (c : Shows x i t (r, q)) {s : Nat} (hs : s ≤ q) :
    In x i (t + r + s) (run (List.replicate r true ++ List.replicate s false) S) := by
  rw [← run_append]
  exact (h.go c.black).go (fun j hj => c.white j (Nat.lt_of_lt_of_le hj hs))

/-- `C` keeps the strip for the rest of the white run. -/
theorem In.stay {t r q g C : Nat} (h : In x i (t + r + g) C) (c : Shows x i t (r, q)) (le : g ≤ q)
    (closed : incl (run [false] C) C = true) : In x i (t + r + q) C := by
  have := h.whites closed (q - g) (c.white.part g (q - g) (by simp only; omega))
  rwa [show t + r + g + (q - g) = t + r + q by omega] at this

theorem or_left {A B r : Nat} (h : A.testBit r = true) : (A ||| B).testBit r = true := by
  rw [Nat.testBit_or, h, Bool.true_or]

theorem or_right {A B r : Nat} (h : B.testBit r = true) : (A ||| B).testBit r = true := by
  rw [Nat.testBit_or, h, Bool.or_true]

theorem In.enters {S r k t : Nat} {g : Nat → Nat} (hg : g r = k)
    (h : In x i t (run (List.replicate r true) S)) : ∀ n, r < n → In x i t (entrants S g k n)
  | n + 1, hr => by
    unfold entrants
    by_cases e : r = n
    · subst e
      rw [ite_eq_left hg]
      obtain ⟨y, a, b⟩ := h
      exact ⟨y, a, or_right b⟩
    · obtain ⟨y, a, b⟩ := In.enters hg h n (by omega)
      split
      · exact ⟨y, a, or_left b⟩
      · exact ⟨y, a, b⟩

theorem In.merged {e : Nat → Nat} : ∀ {k A t : Nat}, In x i t A → Reads x i t k false →
    In x i (t + k) (merge e k A)
  | 0, _, _, h, _ => h
  | k + 1, A, t, ⟨y, a, b⟩, c => by
    have one : In x i (t + 1) (run [false] (A ||| e (k + 1))) :=
      In.go (n := 1) ⟨y, a, or_left b⟩ (fun s hs => c s (by omega))
    have := In.merged (e := e) one (c.part 1 k (by omega))
    rwa [show t + 1 + k = t + (k + 1) by omega] at this

theorem In.joins {e : Nat → Nat} {j t : Nat} (hj : 1 ≤ j) (h : In x i t (e j))
    (c : Reads x i t j false) : ∀ {k A : Nat}, j ≤ k → In x i (t + j) (merge e k A)
  | 0, _, le => by omega
  | k + 1, A, le => by
    by_cases q : j = k + 1
    · subst q
      obtain ⟨y, a, b⟩ := h
      have one : In x i (t + 1) (run [false] (A ||| e (k + 1))) :=
        In.go (n := 1) ⟨y, a, or_right b⟩ (fun s hs => c s (by omega))
      have := In.merged (e := e) one (c.part 1 k (by omega))
      rwa [show t + 1 + k = t + (k + 1) by omega] at this
    · exact In.joins hj h c (k := k) (by omega)

/-- A run of `r < n` black ticks and its gap end in `through S g n`. -/
theorem In.passes {S r q n t : Nat} {g : Nat → Nat} (h : In x i t S) (c : Shows x i t (r, q))
    (hr : r < n) (one : 1 ≤ g r) (top : g r ≤ 18) (le : g r ≤ q) :
    In x i (t + r + g r) (through S g n) :=
  In.joins one (In.enters rfl (h.go c.black) n hr)
    (fun s hs => c.white s (Nat.lt_of_lt_of_le hs le)) top

/-- The neighbor turns black at white tick `delay r` and stays black. -/
def Turns (x : Int → Bool) (i : Int) (t r q : Nat) : Prop :=
  ∀ s, s < q → evol x (t + r + s) (i + 1) = decide (delay r ≤ s)

theorem In.turn {t S r q : Nat} (h : In x i t S) (c : Shows x i t (r, q))
    (ok : turns S r = true) : Turns x i t r q := by
  unfold turns at ok
  rw [Bool.and_eq_true, List.all_eq_true] at ok
  intro s hs
  by_cases l : s < delay r
  · rw [(h.both c (Nat.le_of_lt hs)).white (ok.1 s (List.mem_range.mpr l))]
    exact (decide_eq_false (by omega)).symm
  · rw [decide_eq_true (by omega : delay r ≤ s)]
    induction s with
    | zero =>
      have z : delay r = 0 := by omega
      have := ok.2
      rw [z] at this
      exact (h.both c (Nat.zero_le q)).black this
    | succ s ih =>
      by_cases e : delay r = s + 1
      · have := ok.2
        rw [e] at this
        exact (h.both c (Nat.le_of_lt hs)).black this
      · have now := ih (by omega) (by omega)
        have col : evol x (t + r + s) i = false := c.white s (by simp only; omega)
        show Rule30Jen.rule (evol x (t + r + s) (i + 1 - 1)) (evol x (t + r + s) (i + 1)) _ = true
        rw [show i + 1 - 1 = i by omega, col, now]
        simp [Rule30Jen.rule]

/-- Of a run with nine or more black ticks, only the last nine matter. -/
theorem Shows.last {t r q : Nat} (c : Shows x i t (r, q)) (hr : 9 ≤ r) :
    Shows x i (t + (r - 9)) (9, q) := by
  refine ⟨c.black.part (r - 9) 9 (by simp only; omega), ?_⟩
  have := c.white
  simp only at this ⊢
  rwa [show t + (r - 9) + 9 = t + r by omega]

/-- **One run.** The level after it, and the neighbor during it when known. -/
theorem step {t l r q : Nat} (hl : l < 3) (h : In x i t (level l)) (c : Shows x i t (r, q)) :
    In x i (t + r + q) (level (next l (r, q))) ∧ (known l r = true → Turns x i t r q) := by
  -- the statement for at most nine black ticks
  have short : ∀ {t l r : Nat}, l < 3 → In x i t (level l) → Shows x i t (r, q) → r < 10 →
      In x i (t + r + q) (level (next l (r, q))) ∧ (known l r = true → Turns x i t r q) := by
    intro t l r hl h c hr
    refine ⟨?_, fun k => h.turn c (known_checked l hl r hr k)⟩
    unfold next
    split
    · exact in_full _
    · rename_i z
      have top := gap_bound l hl r hr
      split
      · rename_i le
        unfold gap2 at le
        split at le
        · rename_i e
          obtain ⟨rfl, rfl⟩ := e
          exact ((h.both c le).sub seven_seven).stay c le fully_closed
        · have a := (h.passes c hr (Nat.pos_of_ne_zero z) top (by simp only at le; omega)).sub
            (gaps_checked l hl)
          have b := (a.go (c.white.part (gap l r) 7 (by simp only at le ⊢; omega))).sub seven_more
          rw [Nat.add_assoc (t + r)] at b
          exact b.stay c le fully_closed
      · split
        · rename_i le
          exact ((h.passes c hr (Nat.pos_of_ne_zero z) top le).sub (gaps_checked l hl)).stay c le ready_closed
        · exact in_full _
  by_cases hr : r < 10
  · exact short hl h c hr
  · have hr : 9 ≤ r := by omega
    obtain ⟨a, b⟩ := short (l := 0) (by decide) (in_full _) (c.last hr) (by decide)
    have e : next l (r, q) = next 0 (9, q) := by
      have u := gap_nine (l := l) hr
      have v := gap_nine (l := 0) (r := 9) (by decide)
      simp only [next, u, v]
    have p : t + (r - 9) + 9 = t + r := by omega
    refine ⟨by rw [e]; rwa [p] at a, fun _ s hs => ?_⟩
    have := b (by decide) s hs
    rw [p] at this
    rw [this]
    have : delay r = delay 9 := by unfold delay; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [this]

/-- The strip is in the sets of the state. -/
def Here (x : Int → Bool) (i : Int) (t : Nat) (s : Nat × Nat) : Prop :=
  In x i t (level s.1) ∧ In x i t (zone s.2)

/-- One run, with the count of wide runs. -/
theorem Here.step {t : Nat} {s a : Nat × Nat} (hs : Fine s) (h : Here x i t s)
    (c : Shows x i t a) : Here x i (t + a.1 + a.2) (move s a) := by
  obtain ⟨r, q⟩ := a
  have z : In x i (t + r + q) (zone (count s.2 (r, q))) := by
    unfold count
    split
    · rename_i w
      simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at w
      have b := wideGap_bound r w.1.2 w.1.1
      exact ((h.2.passes c w.1.2 b.1 b.2 w.2).sub (zone_step s.2 hs.2.1)).stay c w.2
        (zone_closed _ (by omega))
    · exact in_full _
  refine ⟨?_, z⟩
  show In x i (t + r + q) (level (if count s.2 (r, q) = 6 then 2 else next s.1 (r, q)))
  split
  · rename_i e
    rw [e] at z
    exact z.sub zone_fully
  · exact (Rule30Readiness.step hs.1 h.1 c).1

/-- The masked column during a run whose neighbor is known. -/
theorem Shows.masked {t r q : Nat} (c : Shows x i t (r, q)) (h : Turns x i t r q) {s : Nat}
    (hs : s < r + q) : orCol x i (t + s) = decide (s < r ∨ r + delay r ≤ s) := by
  unfold orCol
  by_cases l : s < r
  · rw [c.black s l]; simp [l]
  · have w : evol x (t + r + (s - r)) i = false := c.white (s - r) (by simp only; omega)
    have n := h (s - r) (by omega)
    rw [show t + r + (s - r) = t + s by omega] at w n
    rw [w, n, Bool.false_or]
    exact decide_eq_decide.mpr (by omega)

/-! ## Lists of runs -/

/-- The column shows the runs of the list one after another from tick `t` on. -/
def ShowsAll (x : Int → Bool) (i : Int) (t : Nat) (as : List (Nat × Nat)) : Prop :=
  ∀ s, s < (blocks as).length → evol x (t + s) i = (blocks as).getD s false

theorem blocks_cons (a : Nat × Nat) (as : List (Nat × Nat)) :
    blocks (a :: as) = word a.1 a.2 ++ blocks as := rfl

theorem word_len (r q : Nat) : (word r q).length = r + q := by simp [word]

theorem blocks_len (a : Nat × Nat) (as : List (Nat × Nat)) :
    (blocks (a :: as)).length = a.1 + a.2 + (blocks as).length := by
  rw [blocks_cons, List.length_append, word_len]

theorem ShowsAll.head {t : Nat} {a : Nat × Nat} {as : List (Nat × Nat)}
    (h : ShowsAll x i t (a :: as)) : Shows x i t a := by
  have read (s : Nat) (hs : s < a.1 + a.2) : evol x (t + s) i = decide (s < a.1) := by
    have := h s (by rw [blocks_len]; omega)
    rw [this, blocks_cons, ← word_getD a.1 a.2 s]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [word_len]; exact hs)]
  constructor
  · intro s hs; rw [read s (by omega)]; exact decide_eq_true hs
  · intro s hs; rw [Nat.add_assoc, read _ (by omega)]; exact decide_eq_false (by omega)

theorem ShowsAll.tail {t : Nat} {a : Nat × Nat} {as : List (Nat × Nat)}
    (h : ShowsAll x i t (a :: as)) : ShowsAll x i (t + a.1 + a.2) as := by
  intro s hs
  have := h (a.1 + a.2 + s) (by rw [blocks_len]; omega)
  rw [show t + a.1 + a.2 + s = t + (a.1 + a.2 + s) by omega, this, blocks_cons]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [word_len]; omega), word_len, Nat.add_sub_cancel_left]

/-- The state after a list. -/
theorem walk (as : List (Nat × Nat)) : ∀ {s : Nat × Nat} {t : Nat}, Fine s → ShowsAll x i t as →
    Here x i t s → Here x i (t + (blocks as).length) (after s as) := by
  induction as with
  | nil => intro s t _ _ h; exact h
  | cons a as ih =>
    intro s t hs c h
    have := ih (move_fine s a) c.tail (h.step hs c.head)
    rw [blocks_len]
    rwa [show t + (a.1 + a.2 + (blocks as).length) = t + a.1 + a.2 + (blocks as).length by omega]

/-- A list whose runs are all known prescribes the masked column. -/
theorem prescribed (x : Int → Bool) (i : Int) (as : List (Nat × Nat)) : ∀ {s : Nat × Nat}, Fine s →
    allKnown s as = true → ∃ g : Nat → Bool, ∀ t, ShowsAll x i t as → Here x i t s →
      ∀ j, j < (blocks as).length → orCol x i (t + j) = g j := by
  induction as with
  | nil => intro s _ _; exact ⟨fun _ => false, fun _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons a as ih =>
    intro s hs k
    rw [allKnown, Bool.and_eq_true] at k
    obtain ⟨g, hg⟩ := ih (move_fine s a) k.2
    refine ⟨fun j => if j < a.1 + a.2 then decide (j < a.1 ∨ a.1 + delay a.1 ≤ j)
      else g (j - (a.1 + a.2)), fun t c h j hj => ?_⟩
    rw [blocks_len] at hj
    by_cases b : j < a.1 + a.2
    · simp only [b, ite_true]
      exact c.head.masked ((step hs.1 h.1 c.head).2 k.1) b
    · simp only [b, ite_false]
      have := hg _ c.tail (h.step hs c.head) (j - (a.1 + a.2)) (by omega)
      rwa [show t + a.1 + a.2 + (j - (a.1 + a.2)) = t + j by omega] at this

theorem level_down {t l m : Nat} (hm : m < 3) (h : l ≤ m) (s : In x i t (level m)) :
    In x i t (level l) := by
  have : (l = m) ∨ l = 0 ∨ (l = 1 ∧ m = 2) := by omega
  rcases this with rfl | rfl | ⟨rfl, rfl⟩
  · exact s
  · exact in_full t
  · exact s.sub fully_ready

theorem zone_le {t w : Nat} : ∀ n, w + n < 7 → In x i t (zone (w + n)) → In x i t (zone w)
  | 0, _, h => h
  | n + 1, b, h => zone_le n (by omega) (h.sub (zone_down (w + n) (by omega)))

theorem Here.down {t : Nat} {s u : Nat × Nat} (hu : Fine u) (h : Below s u) (c : Here x i t u) :
    Here x i t s := by
  refine ⟨level_down hu.1 h.1 c.1, zone_le (u.2 - s.2) ?_ ?_⟩
  · have := hu.2.1; have := h.2; omega
  · rw [show s.2 + (u.2 - s.2) = u.2 by have := h.2; omega]; exact c.2
end

/-- A list that passes starts with a black tick. -/
theorem starts_black {as : List (Nat × Nat)} (h : settles as = true) :
    0 < (blocks as).length ∧ (blocks as).getD 0 false = true := by
  cases as with
  | nil => simp [settles] at h
  | cons a as =>
    have k : 0 < a.1 := by
      unfold settles at h
      rw [Bool.and_eq_true, allKnown, Bool.and_eq_true] at h
      have := h.2.1
      by_cases z : a.1 = 0
      · rw [z] at this; simp [known] at this
      · omega
    refine ⟨by rw [blocks_len]; omega, ?_⟩
    have := word_getD a.1 a.2 0
    rw [decide_eq_true k] at this
    rw [blocks_cons, ← this]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [word_len]; omega)]

/-- **A finite deadline.** Let `P` be the length of a list that passes the gap test. In every column
`i` of every row with leftmost black cell `lo`, a repetition of the list that starts at tick `T`
fails by tick `2 T + 15 P + |i - lo|`. -/
theorem deadline {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {as : List (Nat × Nat)}
    (ok : settles as = true) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + 15 * (blocks as).length + (i - lo).natAbs ∧
      evol x t i ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  obtain ⟨pos, first⟩ := starts_black ok
  have k : allKnown (readings as 6) as = true := by
    unfold settles at ok; rw [Bool.and_eq_true] at ok; exact ok.2
  have fine := readings_fine as
  obtain ⟨g, hg⟩ := prescribed x i as (fine 6) k
  have walks {s : Nat × Nat} {t : Nat} (hs : Fine s) (c : ShowsAll x i t as) (h : Here x i t s) :=
    walk as hs c h
  refine Classical.byContradiction fun none => ?_
  generalize hP : (blocks as).length = P at pos hg walks none
  generalize hB : 2 * T + 15 * P + (i - lo).natAbs = B at none
  have h (t : Nat) (ge : T ≤ t) (le : t ≤ B) :
      evol x t i = (blocks as).getD ((t - T) % P) false :=
    Classical.byContradiction fun ne => none ⟨t, ge, le, ne⟩
  have all (n : Nat) (le : T + (n + 1) * P ≤ B) : ShowsAll x i (T + n * P) as := by
    intro s hs
    rw [hP] at hs
    rw [Nat.succ_mul] at le
    rw [h _ (by omega) (by omega), show T + n * P + s - T = s + n * P by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have go {s : Nat × Nat} (n : Nat) (le : T + (n + 1) * P ≤ B) (hs : Fine s)
      (c : Here x i (T + n * P) s) : Here x i (T + (n + 1) * P) (after s as) := by
    have := walks hs (all n le) c
    rwa [Nat.add_assoc, ← Nat.succ_mul] at this
  have warm : ∀ n, T + n * P ≤ B → Here x i (T + n * P) (readings as n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨in_full _, in_full _⟩
    | succ n ih =>
      intro le
      exact go n le (fine n) (ih (by rw [Nat.succ_mul] at le; omega))
  have inside : ∀ n, T + (n + 6) * P ≤ B → Here x i (T + (n + 6) * P) (readings as 6) := by
    intro n
    induction n with
    | zero => exact warm 6
    | succ n ih =>
      intro le
      rw [show n + 1 + 6 = (n + 6) + 1 by omega] at le ⊢
      exact (go (n + 6) le (fine 6) (ih (by rw [Nat.succ_mul] at le; omega))).down
        (fine 7) (readings_up as 6)
  have form (n s : Nat) (hs : s < P) (le : T + (n + 7) * P ≤ B) :
      orCol x i (T + (n + 6) * P + s) = g s := by
    refine hg _ (all (n + 6) le) (inside n ?_) s hs
    rw [show n + 7 = (n + 6) + 1 by omega, Nat.succ_mul] at le
    omega
  -- the column is black at tick `T`, so it is inside the pattern
  have near : lo - (T : Int) ≤ i := by
    refine Classical.byContradiction fun out => ?_
    have a := h T (Nat.le_refl T) (by omega)
    rw [Nat.sub_self, Nat.zero_mod, first,
      Rule30FiniteConfigs.evol_eq_false_of_lt hzero T i (by omega)] at a
    exact absurd a (by decide)
  apply Rule30FiniteMaskedJen.window_jen_col hlo hzero (i := i) (t₁ := T + 6 * P) (t₂ := T + 7 * P)
    (i - lo + (T + 7 * P : Nat)).toNat (by omega) (by omega)
  · intro s hs
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega),
      show T + 7 * P + s - T = T + 6 * P + s - T + P by omega, Nat.add_mod_right]
  · intro s hs
    have d := Nat.div_add_mod s P
    have l := Nat.mod_lt s pos
    rw [Nat.mul_comm] at d
    generalize s / P = n at d
    generalize s % P = j at d l
    have e1 : T + 6 * P + s = T + (n + 6) * P + j := by rw [Nat.add_mul]; omega
    have e2 : T + 7 * P + s = T + (n + 1 + 6) * P + j := by
      rw [show n + 1 + 6 = n + 7 by omega, Nat.add_mul]; omega
    rw [e1, e2, form n j l (by rw [Nat.add_mul]; omega),
      form (n + 1) j l (by rw [show n + 1 + 7 = n + 8 by omega, Nat.add_mul]; omega)]

/-- The deadline in the center column of the single seed. -/
theorem center_deadline {as : List (Nat × Nat)} (ok : settles as = true) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + 15 * (blocks as).length ∧
      Rule30Jen.cell t 0 ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  have hz : ∀ p : Int, p < 0 → seed p = false := fun p h => by simp [seed, show p ≠ 0 by omega]
  simpa only [evol_seed, Int.sub_self, Int.natAbs_zero, Nat.add_zero] using
    deadline (x := seed) (lo := 0) (by decide) hz 0 ok T

/-- **The gap test.** A list of runs that passes `settles` is not repeated forever by any column of
any row with a leftmost black cell, whatever the transient. -/
theorem not_eventually_of_settles {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {as : List (Nat × Nat)}
    (ok : settles as = true) : ¬ EventuallyWord x i (blocks as) := by
  rintro ⟨T, h⟩
  obtain ⟨t, ge, _, bad⟩ := deadline hlo hzero i ok T
  exact bad (h t ge)

/-- The same for the center column of the single seed. -/
theorem center_not_eventually_of_settles {as : List (Nat × Nat)} (ok : settles as = true) :
    ¬ Rule30StripCertificates.EventuallyWord (blocks as) := by
  rintro ⟨T, h⟩
  obtain ⟨t, ge, _, bad⟩ := center_deadline ok T
  exact bad (h t ge)

/-! ## Families -/

/-- White gaps that keep level 2, for each number of black ticks. -/
def keep (r : Nat) : Nat := if 9 ≤ r then 16 else [0, 9, 13, 15, 14, 8, 14, 7, 16].getD r 0

theorem next_keep {r q : Nat} (hr : 1 ≤ r) (hq : keep r ≤ q) : next 2 (r, q) = 2 := by
  have t : gap 2 r ≠ 0 ∧ gap2 2 r = keep r := by
    by_cases h : 9 ≤ r
    · have := gap_nine (l := 2) h
      have k : keep r = 16 := by unfold keep; rw [ite_eq_left h]
      omega
    · have : ∀ r, r < 9 → 1 ≤ r → gap 2 r ≠ 0 ∧ gap2 2 r = keep r := by decide
      exact this r (by omega) hr
  unfold next
  rw [ite_eq_right t.1, ite_eq_left (by rw [t.2]; exact hq)]

theorem next_long {l r q : Nat} (hl : l < 3) (hr : 8 ≤ r) (hq : 16 ≤ q) : next l (r, q) = 2 := by
  have t : gap l r ≠ 0 ∧ gap2 l r = 16 := by
    by_cases h : 9 ≤ r
    · have := gap_nine (l := l) h
      omega
    · obtain rfl : r = 8 := by omega
      have : ∀ l, l < 3 → gap l 8 ≠ 0 ∧ gap2 l 8 = 16 := by decide
      exact this l hl
  unfold next
  rw [ite_eq_right t.1, ite_eq_left (by rw [t.2]; exact hq)]

/-- A run that keeps level 2. -/
def Keeps (a : Nat × Nat) : Prop := 1 ≤ a.1 ∧ keep a.1 ≤ a.2

theorem Keeps.move {a : Nat × Nat} (h : Keeps a) {s : Nat × Nat} (hs : s.1 = 2) :
    (move s a).1 = 2 := by
  show (if count s.2 a = 6 then 2 else next s.1 a) = 2
  rw [hs, show next 2 a = 2 from next_keep h.1 h.2, ite_self]

theorem kept {as : List (Nat × Nat)} (ok : ∀ a ∈ as, Keeps a) : ∀ {s : Nat × Nat}, s.1 = 2 →
    (after s as).1 = 2 ∧ allKnown s as = true := by
  induction as with
  | nil => exact fun hs => ⟨hs, rfl⟩
  | cons a as ih =>
    intro s hs
    have h := ok a List.mem_cons_self
    have r := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) (h.move hs)
    refine ⟨r.1, ?_⟩
    rw [allKnown, r.2, Bool.and_true, hs]
    simp [known, h.1]

theorem after_append (s : Nat × Nat) (as bs : List (Nat × Nat)) :
    after s (as ++ bs) = after (after s as) bs := List.foldl_append

/-- It is enough to reach level 2 once in the first six readings. -/
theorem settles_of_reaches {as : List (Nat × Nat)} (ne : as ≠ []) (ok : ∀ a ∈ as, Keeps a)
    {n : Nat} (hn : n ≤ 6) (h : (readings as n).1 = 2) : settles as = true := by
  have up : ∀ m, (readings as (n + m)).1 = 2 := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih => exact (kept ok ih).1
  have six := up (6 - n)
  rw [show n + (6 - n) = 6 by omega] at six
  unfold settles
  rw [(kept ok six).2, Bool.and_true]
  cases as with
  | nil => exact absurd rfl ne
  | cons => rfl

theorem long_move {a : Nat × Nat} (h : Keeps a) (hr : 8 ≤ a.1) {s : Nat × Nat} (hs : Fine s) :
    (move s a).1 = 2 := by
  have k : keep a.1 = 16 := by
    by_cases n : 9 ≤ a.1
    · unfold keep; rw [ite_eq_left n]
    · rw [show a.1 = 8 by omega]; rfl
  have q := h.2
  rw [k] at q
  show (if count s.2 a = 6 then 2 else next s.1 a) = 2
  rw [show next s.1 a = 2 from next_long hs.1 hr q, ite_self]

theorem long_settles {as : List (Nat × Nat)} (ok : ∀ a ∈ as, Keeps a) (long : ∃ a ∈ as, 8 ≤ a.1) :
    settles as = true := by
  obtain ⟨a, ha, hr⟩ := long
  obtain ⟨p, s, rfl⟩ := List.append_of_mem ha
  refine settles_of_reaches (n := 1) (by simp) ok (by decide) ?_
  show (after (0, 0) (p ++ a :: s)).1 = 2
  rw [after_append]
  exact (kept (fun b hb => ok b (by simp [hb]))
    (long_move (ok a ha) hr (after_fine ⟨by decide, by decide, by decide⟩ p))).1

/-- Wide runs, and long runs with white gap at least sixteen. -/
def Wide (a : Nat × Nat) : Prop := wide a = true ∨ (8 ≤ a.1 ∧ 16 ≤ a.2)

theorem Wide.keeps {a : Nat × Nat} (h : Wide a) : Keeps a := by
  rcases h with h | h
  · simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at h
    have : ∀ r, r < 8 → keep r ≤ wideGap r := by decide
    exact ⟨h.1.1, Nat.le_trans (this a.1 h.1.2) h.2⟩
  · refine ⟨by omega, ?_⟩
    by_cases n : 9 ≤ a.1
    · unfold keep; rw [ite_eq_left n]; exact h.2
    · rw [show a.1 = 8 by omega]; exact h.2

/-- Each wide run raises the count, until level 2 is reached. -/
theorem climb {as : List (Nat × Nat)} (ok : ∀ a ∈ as, Wide a) : ∀ {s : Nat × Nat} {n : Nat}, Fine s →
    (s.1 = 2 ∨ n ≤ s.2) → ((after s as).1 = 2 ∨ n + as.length ≤ (after s as).2) := by
  induction as with
  | nil => exact fun _ h => h
  | cons a as ih =>
    intro s n hs h
    have wa := ok a List.mem_cons_self
    have goal : (move s a).1 = 2 ∨ n + 1 ≤ (move s a).2 := by
      rcases h with h | h
      · exact Or.inl (wa.keeps.move h)
      · rcases wa with w | w
        · by_cases six : count s.2 a = 6
          · exact Or.inl (ite_eq_left six)
          · refine Or.inr ?_
            show n + 1 ≤ count s.2 a
            unfold count at six ⊢
            rw [ite_eq_left w] at six ⊢
            omega
        · exact Or.inl (long_move (Wide.keeps (Or.inr w)) w.1 hs)
    have := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) (move_fine s a) goal
    rwa [List.length_cons, show n + (as.length + 1) = n + 1 + as.length by omega]

/-- Six wide runs reach level 2. -/
theorem Fine.full {s : Nat × Nat} (h : Fine s) (c : s.1 = 2 ∨ 6 ≤ s.2) : s.1 = 2 := by
  rcases c with c | c
  · exact c
  · exact h.2.2 (by have := h.2.1; omega)

theorem six_settles {p w s : List (Nat × Nat)} (ok : ∀ a ∈ p ++ w ++ s, Keeps a)
    (six : 6 ≤ w.length) (hw : ∀ a ∈ w, Wide a) : settles (p ++ w ++ s) = true := by
  have ne : p ++ w ++ s ≠ [] := by
    intro e
    have := congrArg List.length e
    simp only [List.length_append, List.length_nil] at this
    omega
  refine settles_of_reaches (n := 1) ne ok (by decide) ?_
  show (after (0, 0) (p ++ w ++ s)).1 = 2
  rw [after_append, after_append]
  have f := after_fine (s := (0, 0)) ⟨by decide, by decide, by decide⟩ p
  have c := climb hw (n := 0) f (Or.inr (Nat.zero_le _))
  refine (kept (fun b hb => ok b (by simp [hb])) ((after_fine f w).full ?_)).1
  omega

theorem wide_settles {as : List (Nat × Nat)} (ne : as ≠ []) (hw : ∀ a ∈ as, Wide a) :
    settles as = true := by
  have pos := List.length_pos_iff.mpr ne
  have c : ∀ n, (readings as n).1 = 2 ∨ n ≤ (readings as n).2 := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      have := climb hw (readings_fine as n) ih
      show (after (readings as n) as).1 = 2 ∨ n + 1 ≤ (after (readings as n) as).2
      omega
  exact settles_of_reaches (n := 6) ne (fun a ha => (hw a ha).keeps) (by decide)
    ((readings_fine as 6).full (c 6))

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **One long run.** Take runs `(r, q)` with `q ≥ keep r`, that is, white gaps of at least
9, 13, 15, 14, 8, 14, 7, 16 after 1 to 8 black ticks and at least 16 after more, in any order and
number. If one of them has eight or more black ticks, no column repeats the list forever. -/
theorem one_long_run (i : Int) {as : List (Nat × Nat)} (ok : ∀ a ∈ as, Keeps a)
    (long : ∃ a ∈ as, 8 ≤ a.1) : ¬ EventuallyWord x i (blocks as) :=
  not_eventually_of_settles hlo hzero i (long_settles ok long)

/-- **Six wide runs.** The same gaps, if the list contains six wide runs in a row. -/
theorem six_wide_runs (i : Int) {p w s : List (Nat × Nat)} (ok : ∀ a ∈ p ++ w ++ s, Keeps a)
    (six : 6 ≤ w.length) (hw : ∀ a ∈ w, Wide a) : ¬ EventuallyWord x i (blocks (p ++ w ++ s)) :=
  not_eventually_of_settles hlo hzero i (six_settles ok six hw)

/-- **All runs wide.** White gaps of at least 16, 13, 18, 14, 15, 14, 16 after 1 to 7 black ticks and
at least 16 after more, with no further condition. -/
theorem all_wide (i : Int) {as : List (Nat × Nat)} (ne : as ≠ []) (hw : ∀ a ∈ as, Wide a) :
    ¬ EventuallyWord x i (blocks as) :=
  not_eventually_of_settles hlo hzero i (wide_settles ne hw)
end

/-- Smaller gaps are fine where the level allows it: here a single white tick after five and after
seven black ticks. -/
example : settles [(9, 16), (5, 1), (4, 14), (7, 1), (1, 10), (2, 8)] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Readiness
