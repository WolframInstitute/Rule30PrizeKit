module

public import Ruliology.CellularAutomata.Rule30Readiness
public import Ruliology.CellularAutomata.Rule30StripReader

/-!
# The combined gap test

`Rule30Readiness` tests lists of runs by their white gaps and needs a long black run or six wide runs in a
row. `Rule30StripReader` reads any word on six-cell strips. Here the two run side by side on a list of runs
`(black ticks, white ticks)` and inform each other after every run.
* If the reader is in its state `hub`, the strip is on level 1 of the gap test. Seven white ticks later it is
  on level 2.
* A level gives a reader state, which is taken if it holds fewer strips.

At every run it is enough that one side knows the neighbor at the white ticks.

**The test.** If a list of runs, of total length `P`, passes `accepts n`, no column of a row with a leftmost
black cell repeats it forever (`not_eventually_of_accepts`). A repetition that starts at tick `T` fails by tick
`2 T + (2 n + 3) P + d` (`deadline`), where `d` is the distance from the column to the leftmost black cell.

**Joining without a long run.** `not_eventually_joined` excludes every word made of the following parts, in any
order and number, and `joined_deadline` gives the bound `2 T + 5 P + d`.
* Single runs with white gaps of at least 9, 13, 15, 14, 8, 14, 7, 16 after 1 to 8 black ticks, and at least 16
  after more.
* The 29 blocks of several runs of `Rule30StripReader.cores`, with at least seven white ticks added at the end.
* At least one opening word: a run of at least eight black and sixteen white ticks, or `starter` with at least
  seven white ticks added. The starter has black runs of one and two ticks only.

`Rule30Readiness.one_long_run` is the case of single runs and a long opening run.

**The argument.** `Leads A B w` says that a column that shows the word `w` leads from fact `A` about the strip to
fact `B`, and `Tells A w` that `w` then prescribes the column masked by its neighbor. Both compose
when words are joined. `deadline_of` turns them into a deadline by the window form of masked Jen
(`Rule30FiniteMaskedJen.window_jen_col`), and serves any other test of this kind.

**Limits.** Lists that fail are not decided. The opening word has to be part of the repeated word. Submission
R30-20261228-67c4e3 needs its entry word only once, for 148 other blocks with no run longer than five.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GapReader
open Rule30Realization Rule30FiniteMaskedJen Rule30FastImage
open Rule30StripCertificates (fullSet)
open Rule30FiniteStrips (Enc EventuallyWord)
open Rule30White17Runs (blocks)
open Rule30RunEnvelopes (word)
open Rule30Readiness (Shows Here Fine known move ready fully level keep word_len)
open Rule30StripReader (read clean step shade hub cores starter strips)

/-! ## Facts along a word -/

/-- A statement about row `x`, column `i` and tick `t`. -/
abbrev Fact := (Int → Bool) → Int → Nat → Prop

/-- The column shows the word from tick `t` on. -/
def Shown (x : Int → Bool) (i : Int) (t : Nat) (w : List Bool) : Prop :=
  ∀ s, s < w.length → evol x (t + s) i = w.getD s false

/-- Reading the word leads from fact `A` to fact `B`. -/
def Leads (A B : Fact) (w : List Bool) : Prop :=
  ∀ x i t, Shown x i t w → A x i t → B x i (t + w.length)

/-- From fact `A` on, the word prescribes the column masked by its neighbor. -/
def Tells (A : Fact) (w : List Bool) : Prop :=
  ∃ g : Nat → Bool, ∀ x i t, Shown x i t w → A x i t → ∀ j, j < w.length → orCol x i (t + j) = g j

theorem Shown.left {x : Int → Bool} {i : Int} {t : Nat} {u v : List Bool}
    (h : Shown x i t (u ++ v)) : Shown x i t u := fun s hs => by
  rw [h s (by rw [List.length_append]; omega)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hs]

theorem Shown.right {x : Int → Bool} {i : Int} {t : Nat} {u v : List Bool}
    (h : Shown x i t (u ++ v)) : Shown x i (t + u.length) v := fun s hs => by
  rw [Nat.add_assoc, h _ (by rw [List.length_append]; omega)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem Leads.append {A B C : Fact} {u v : List Bool} (hu : Leads A B u) (hv : Leads B C v) :
    Leads A C (u ++ v) := fun x i t h a => by
  rw [List.length_append, ← Nat.add_assoc]
  exact hv x i _ h.right (hu x i t h.left a)

theorem Tells.append {A B : Fact} {u v : List Bool} (l : Leads A B u) (hu : Tells A u)
    (hv : Tells B v) : Tells A (u ++ v) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨k, hk⟩ := hv
  refine ⟨fun j => if j < u.length then g j else k (j - u.length), fun x i t h a j hj => ?_⟩
  rw [List.length_append] at hj
  by_cases c : j < u.length
  · simp only [c, ite_true]
    exact hg x i t h.left a j c
  · simp only [c, ite_false]
    have := hk x i _ h.right (l x i t h.left a) (j - u.length) (by omega)
    rwa [show t + u.length + (j - u.length) = t + j by omega] at this

/-- **One deadline for all tests.** Let `F n` hold after `n` readings of a word, whatever the row,
and let one more reading keep it and prescribe the masked column. A repetition that starts at tick
`T` fails by tick `2 T + (2 n + 3) P + |i - lo|`. -/
theorem deadline_of {w : List Bool} (any : w.any id = true) {n : Nat} (F : Nat → Fact)
    (start : ∀ x i t, F 0 x i t) (warm : ∀ k, k < n → Leads (F k) (F (k + 1)) w)
    (stay : Leads (F n) (F n) w) (tells : Tells (F n) w)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (i : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + (2 * n + 3) * w.length + (i - lo).natAbs ∧
      evol x t i ≠ w.getD ((t - T) % w.length) false := by
  obtain ⟨b, mem, hb⟩ := List.any_eq_true.mp any
  obtain ⟨j, lj, ej⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨g, hg⟩ := tells
  have pos : 0 < w.length := by omega
  refine Classical.byContradiction fun none => ?_
  have size : (2 * n + 3) * w.length = 2 * (n * w.length) + 3 * w.length := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [size] at none
  generalize hB : 2 * T + (2 * (n * w.length) + 3 * w.length) + (i - lo).natAbs = B at none
  have h (k : Nat) (le : T + k ≤ B) : evol x (T + k) i = w.getD (k % w.length) false :=
    Classical.byContradiction fun ne => none ⟨T + k, by omega, le, by
      rwa [show T + k - T = k by omega]⟩
  have near : lo - ((T + j : Nat) : Int) ≤ i := by
    refine Classical.byContradiction fun out => ?_
    have a := h j (by omega)
    rw [Nat.mod_eq_of_lt lj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lj,
      Option.getD_some, ej, Rule30FiniteConfigs.evol_eq_false_of_lt hzero (T + j) i (by omega)] at a
    rw [← a] at hb
    exact absurd hb (by decide)
  clear ej mem
  generalize hP : w.length = P at *
  have all (m : Nat) (le : T + (m + 1) * P ≤ B) : Shown x i (T + m * P) w := by
    intro s hs
    rw [hP] at hs
    rw [Nat.succ_mul] at le
    rw [Nat.add_assoc, h _ (by omega), Nat.add_comm (m * P), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs]
  have go {A C : Fact} (l : Leads A C w) (m : Nat) (le : T + (m + 1) * P ≤ B)
      (a : A x i (T + m * P)) : C x i (T + (m + 1) * P) := by
    have := l x i _ (all m le) a
    rwa [hP, Nat.add_assoc, ← Nat.succ_mul] at this
  have warmed : ∀ k, k ≤ n → T + k * P ≤ B → F k x i (T + k * P) := by
    intro k
    induction k with
    | zero => exact fun _ _ => start x i _
    | succ k ih =>
      exact fun l le => go (warm k l) k le (ih (by omega) (by rw [Nat.succ_mul] at le; omega))
  have inside : ∀ m, T + (n + m) * P ≤ B → F n x i (T + (n + m) * P) := by
    intro m
    induction m with
    | zero => exact warmed n (Nat.le_refl n)
    | succ m ih =>
      exact fun le => go stay (n + m) le (ih (by rw [← Nat.add_assoc, Nat.succ_mul] at le; omega))
  have form (m s : Nat) (hs : s < P) (le : T + (n + m + 1) * P ≤ B) :
      orCol x i (T + (n + m) * P + s) = g s := by
    refine hg x i _ (all (n + m) le) (inside m ?_) s (by omega)
    rw [Nat.succ_mul] at le
    omega
  apply Rule30FiniteMaskedJen.window_jen_col hlo hzero (i := i) (t₁ := T + n * P)
    (t₂ := T + (n + 1) * P) (i - lo + (T + (n + 1) * P : Nat)).toNat
    (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  · intro s hs
    rw [Nat.succ_mul] at hs ⊢
    rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega), h _ (by omega),
      show n * P + P + s = n * P + s + P by omega, Nat.add_mod_right]
  · intro s hs
    have d := Nat.div_add_mod s P
    have l := Nat.mod_lt s pos
    rw [Nat.mul_comm] at d
    rw [Nat.succ_mul] at hs
    generalize s / P = m at d
    generalize s % P = j at d l
    have e1 : T + n * P + s = T + (n + m) * P + j := by rw [Nat.add_mul]; omega
    have e2 : T + (n + 1) * P + s = T + (n + (m + 1)) * P + j := by
      rw [show n + (m + 1) = n + m + 1 by omega, Nat.succ_mul, Nat.succ_mul, Nat.add_mul]; omega
    rw [e1, e2, form m j l (by rw [Nat.succ_mul, Nat.add_mul]; omega),
      form (m + 1) j l (by
        rw [show n + (m + 1) + 1 = n + m + 1 + 1 by omega, Nat.succ_mul, Nat.succ_mul, Nat.add_mul]
        omega)]

/-- A word with a deadline is not repeated forever. -/
theorem not_eventually_of {x : Int → Bool} {i : Int} {w : List Bool} {N : Nat → Nat}
    (h : ∀ T, ∃ t, T ≤ t ∧ t ≤ N T ∧ evol x t i ≠ w.getD ((t - T) % w.length) false) :
    ¬ EventuallyWord x i w := by
  rintro ⟨T, e⟩
  obtain ⟨t, ge, _, bad⟩ := h T
  exact bad (e t ge)

/-! ## The two tests inform each other -/

/-- The strips whose first six cells are those of `k`. -/
def cylinder (k : Nat) : Nat :=
  (List.range 6).foldl (fun A j => A &&& (if k.testBit j then bm j 17 else fullSet 17 ^^^ bm j 17))
    (fullSet 17)

/-- Every seventeen-cell strip of `S` has its first six cells in state `m`. -/
def above (S m : Nat) : Bool :=
  (List.range 64).all fun k => (strips m).testBit k || cylinder k &&& S == 0

/-- Every strip whose first six cells are in state `m` lies in `S`. -/
def below (m S : Nat) : Bool :=
  (List.range 64).all fun k => !(strips m).testBit k || Rule30Readiness.incl (cylinder k) S

/-- A reader state that holds all strips of level 1. -/
def firstLevel : Nat := 459

set_option maxRecDepth 100000 in
theorem hub_ready : below hub ready = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fully_hub : above fully hub = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ready_first : above ready firstLevel = true := by decide +kernel

theorem cylinder_mem {k r : Nat} (lt : r < 2 ^ 17) (h : ∀ j, j < 6 → r.testBit j = k.testBit j) :
    (cylinder k).testBit r = true := by
  have one (j : Nat) (hj : j < 6) :
      (if k.testBit j then bm j 17 else fullSet 17 ^^^ bm j 17).testBit r = true := by
    cases e : k.testBit j
    · simp [Nat.testBit_xor, testBit_fullSet, testBit_bm, lt, h j hj, e]
    · simp [testBit_bm, lt, h j hj, e]
  have all : ∀ (l : List Nat) (A : Nat), A.testBit r = true → (∀ j ∈ l, j < 6) →
      (l.foldl (fun A j => A &&& (if k.testBit j then bm j 17 else fullSet 17 ^^^ bm j 17))
        A).testBit r = true := by
    intro l
    induction l with
    | nil => exact fun _ a _ => a
    | cons j l ih =>
      intro A a b
      refine ih _ ?_ fun m hm => b m (by simp [hm])
      rw [Nat.testBit_and, a, one j (b j (by simp)), Bool.true_and]
  exact all _ _ (by rw [testBit_fullSet]; exact decide_eq_true lt) fun j hj => List.mem_range.mp hj

-- The sets stay folded from here on. Otherwise unification computes with them.
attribute [local irreducible] fimage bm fullSet ready fully strips cylinder step shade
  Rule30Readiness.run Rule30StripCertificates.applyWord Rule30Readiness.zone1 Rule30Readiness.zone2
  Rule30Readiness.zone3 Rule30Readiness.zone4 Rule30Readiness.zone5 Rule30Readiness.zone6

section
variable {x : Int → Bool} {i : Int}

/-- Both strips show the same six cells. -/
theorem same_cells {t r k : Nat} (a : Enc x 17 t i r) (b : Enc x 6 t i k) :
    (cylinder k).testBit r = true :=
  cylinder_mem a.1 fun j hj => (a.2 j (by omega)).trans (b.2 j hj).symm

theorem to_reader {t S m : Nat} (ok : above S m = true) (lt : m < 2035)
    (h : Rule30Readiness.In x i t S) : Rule30StripReader.In x i t m := by
  obtain ⟨r, a, s⟩ := h
  have b := Rule30FiniteStrips.enc_encRow (x := x) 6 t i
  generalize Rule30FiniteStrips.encRow x t i 6 = k at b
  refine ⟨lt, k, b, ?_⟩
  have c := List.all_eq_true.mp ok k (List.mem_range.mpr b.1)
  rw [Bool.or_eq_true, beq_iff_eq] at c
  refine c.resolve_right fun z => ?_
  have := congrArg (fun n : Nat => n.testBit r) z
  simp [Nat.testBit_and, same_cells a b, s] at this

theorem to_level {t S m : Nat} (ok : below m S = true) (h : Rule30StripReader.In x i t m) :
    Rule30Readiness.In x i t S := by
  obtain ⟨_, k, b, s⟩ := h
  have a := Rule30FiniteStrips.enc_encRow (x := x) 17 t i
  have c := List.all_eq_true.mp ok k (List.mem_range.mpr b.1)
  rw [s, Bool.not_true, Bool.false_or] at c
  exact ⟨_, a, Rule30Readiness.incl_sub c (same_cells a b)⟩

theorem Shown.cons {t : Nat} {b : Bool} {w : List Bool} (h : Shown x i t (b :: w)) :
    evol x t i = b ∧ Shown x i (t + 1) w := by
  refine ⟨by simpa using h 0 (by simp), fun s hs => ?_⟩
  have := h (s + 1) (by simpa using hs)
  rw [show t + 1 + s = t + (s + 1) by omega, this]
  simp

theorem reads_in : ∀ (w : List Bool) {t m : Nat}, Shown x i t w → Rule30StripReader.In x i t m →
    Rule30StripReader.In x i (t + w.length) (read m w)
  | [], _, _, _, a => a
  | b :: w, t, m, h, a => by
    have := reads_in w h.cons.2 (a.step h.cons.1)
    rwa [show t + 1 + w.length = t + (b :: w).length by rw [List.length_cons]; omega] at this

/-- One run of a word. -/
theorem Shown.run {t r q : Nat} (h : Shown x i t (word r q)) : Shows x i t (r, q) := by
  constructor
  · intro s hs
    simp only at hs
    rw [h s (by rw [word_len]; omega), Rule30RunEnvelopes.word_getD]
    exact decide_eq_true hs
  · intro s hs
    simp only at hs ⊢
    rw [Nat.add_assoc, h (r + s) (by rw [word_len]; omega), Rule30RunEnvelopes.word_getD]
    exact decide_eq_false (by omega)

end

/-- The reader is in state `m`. -/
def Rd (m : Nat) : Fact := fun x i t => Rule30StripReader.In x i t m

/-- The strip is on level 2 of the gap test. -/
def Full : Fact := fun x i t => Rule30Readiness.In x i t fully

theorem read_leads (m : Nat) (w : List Bool) : Leads (Rd m) (Rd (read m w)) w :=
  fun _ _ _ h a => reads_in w h a

theorem clean_tells {m : Nat} {w : List Bool} (c : clean m w = true) : Tells (Rd m) w := by
  refine ⟨fun j => w.getD j false || shade (read m (w.take j)) == 1, fun x i t h a j hj => ?_⟩
  show orCol x i (t + j) = (w.getD j false || shade (read m (w.take j)) == 1)
  unfold orCol
  rw [h j hj]
  cases e : w.getD j false
  · have b : Rule30StripReader.In x i (t + (w.take j).length) (read m (w.take j)) :=
      reads_in _ (Shown.left (v := w.drop j) (by rwa [List.take_append_drop])) a
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at b
    rw [b.known (Rule30StripReader.clean_at w m c j hj e)]
  · rw [Bool.true_or, Bool.true_or]

/-! ## Joining runs and blocks -/

/-- Words that keep the strip on level 2 and prescribe the masked column: a single run with a gap of at
least 9, 13, 15, 14, 8, 14, 7, 16 after 1 to 8 black ticks and at least 16 after more, or a block of
`Rule30StripReader.cores` with at least seven white ticks added at its end. -/
def Joins (w : List Bool) : Prop :=
  (∃ r q, 1 ≤ r ∧ keep r ≤ q ∧ w = word r q) ∨
  (∃ c ∈ cores, ∃ k, 7 ≤ k ∧ w = blocks c ++ List.replicate k false)

/-- Words that lead from every strip to level 2: a run of at least eight black and sixteen white
ticks, or `starter` with at least seven white ticks added. -/
def Opens (w : List Bool) : Prop :=
  (∃ r q, 8 ≤ r ∧ 16 ≤ q ∧ w = word r q) ∨
  (∃ k, 7 ≤ k ∧ w = blocks starter ++ List.replicate k false)

/-- From the hub, seven white ticks lead to level 2. -/
theorem hub_whites {k : Nat} (hk : 7 ≤ k) : Leads (Rd hub) Full (List.replicate k false) := by
  intro x i t h a
  have r : Rule30Readiness.Reads x i t k false := fun s hs => by
    rw [h s (by simpa using hs)]; simp [List.getD_eq_getElem?_getD, hs]
  have b := ((to_level hub_ready a).go (r.part 0 7 (by omega))).sub Rule30Readiness.seven_more
  have := b.whites Rule30Readiness.fully_closed (k - 7) (by
    have := r.part 7 (k - 7) (by omega)
    exact this)
  rw [List.length_replicate]
  rwa [show t + 0 + 7 + (k - 7) = t + k by omega] at this

theorem full_hub {x : Int → Bool} {i : Int} {t : Nat} (h : Full x i t) : Rd hub x i t :=
  to_reader fully_hub (by decide) h

/-- A word that loops at the hub, with seven more white ticks. -/
theorem loop_joins {w : List Bool} (l : Rule30StripReader.loops w = true) {k : Nat} (hk : 7 ≤ k) :
    Leads Full Full (w ++ List.replicate k false) ∧ Tells Full (w ++ List.replicate k false) := by
  have both := Rule30StripReader.loops_append l (Rule30StripReader.loops_whites k)
  simp only [Rule30StripReader.loops, Bool.and_eq_true, beq_iff_eq] at l both
  have first : Leads Full (Rd hub) w := fun x i t h a => by
    have := read_leads hub w x i t h (full_hub a)
    rwa [l.1] at this
  obtain ⟨g, hg⟩ := clean_tells both.2
  exact ⟨first.append (hub_whites hk), g, fun x i t h a => hg x i t h (full_hub a)⟩

theorem run_leads {l r q : Nat} (hl : l < 3) (e : Rule30Readiness.next l (r, q) = 2) :
    Leads (fun x i t => Rule30Readiness.In x i t (level l)) Full (word r q) := fun x i t h a => by
  have := (Rule30Readiness.step hl a h.run).1
  rw [e] at this
  rwa [word_len, ← Nat.add_assoc]

theorem run_tells {r q : Nat} (hr : 1 ≤ r) : Tells Full (word r q) := by
  refine ⟨fun j => decide (j < r ∨ r + Rule30Readiness.delay r ≤ j), fun x i t h a j hj => ?_⟩
  rw [word_len] at hj
  refine h.run.masked ((Rule30Readiness.step (l := 2) (by decide) a h.run).2 ?_) hj
  simp [known]; omega

theorem Joins.keeps {w : List Bool} (h : Joins w) : Leads Full Full w ∧ Tells Full w := by
  rcases h with ⟨r, q, hr, hq, rfl⟩ | ⟨c, hc, k, hk, rfl⟩
  · exact ⟨run_leads (l := 2) (by decide) (Rule30Readiness.next_keep hr hq), run_tells hr⟩
  · exact loop_joins (List.all_eq_true.mp Rule30StripReader.cores_loop c hc) hk

theorem Opens.keeps {w : List Bool} (h : Opens w) :
    Leads (fun _ _ _ => True) Full w ∧ Leads Full Full w ∧ Tells Full w := by
  rcases h with ⟨r, q, hr, hq, rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨fun x i t s _ => run_leads (l := 0) (by decide)
      (Rule30Readiness.next_long (by decide) hr hq) x i t s (Rule30Readiness.in_full t),
      run_leads (l := 2) (by decide) (Rule30Readiness.next_long (by decide) hr hq),
      run_tells (by omega)⟩
  · refine ⟨fun x i t s _ => ?_, loop_joins Rule30StripReader.starter_loops hk⟩
    refine Leads.append (A := Rd 0) (B := Rd hub) (fun x i t s a => ?_) (hub_whites hk) x i t s
      (Rule30StripReader.in_start t)
    have := read_leads 0 _ x i t s a
    rwa [Rule30StripReader.starter_starts] at this

theorem Opens.black {w : List Bool} (h : Opens w) : w.any id = true := by
  rcases h with ⟨r, q, hr, _, rfl⟩ | ⟨k, _, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp [word, List.replicate_succ]
  · rw [List.any_append, show (blocks starter).any id = true by decide, Bool.true_or]

theorem joined : ∀ {ws : List (List Bool)}, (∀ w ∈ ws, Leads Full Full w ∧ Tells Full w) →
    Leads Full Full ws.flatten ∧ Tells Full ws.flatten
  | [], _ => ⟨fun _ _ _ _ a => a, fun _ => false, fun _ _ _ _ _ j hj => absurd hj (by simp)⟩
  | w :: ws, h => by
    rw [List.flatten_cons]
    have a := h w (by simp)
    have b := joined (ws := ws) fun v hv => h v (by simp [hv])
    exact ⟨a.1.append b.1, a.2.append a.1 b.2⟩

/-- **Joining with a deadline.** Join any words of `Joins` in any order and number, with a word of
`Opens` anywhere among them. In every column `i` of every row with leftmost black cell `lo`, a
repetition of the result, of length `P`, that starts at tick `T` fails by tick
`2 T + 5 P + |i - lo|`. No long run is needed: `starter` has runs of at most two black ticks. -/
theorem joined_deadline {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {ps qs : List (List Bool)} {u : List Bool}
    (hu : Opens u) (hp : ∀ w ∈ ps, Joins w) (hq : ∀ w ∈ qs, Joins w) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + 5 * (ps ++ u :: qs).flatten.length + (i - lo).natAbs ∧
      evol x t i ≠
        (ps ++ u :: qs).flatten.getD ((t - T) % (ps ++ u :: qs).flatten.length) false := by
  have b := joined fun w h => (hq w h).keeps
  have all := joined (ws := ps ++ u :: qs) fun w h => by
    rcases List.mem_append.mp h with h | h
    · exact (hp w h).keeps
    · rcases List.mem_cons.mp h with rfl | h
      · exact hu.keeps.2
      · exact (hq w h).keeps
  have warm : Leads (fun _ _ _ => True) Full (ps ++ u :: qs).flatten := by
    rw [List.flatten_append, List.flatten_cons]
    exact Leads.append (B := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
      (hu.keeps.1.append b.1)
  have any : (ps ++ u :: qs).flatten.any id = true := by
    rw [List.flatten_append, List.flatten_cons, List.any_append, List.any_append, hu.black,
      Bool.true_or, Bool.or_true]
  exact deadline_of any (n := 1) (fun k => if k = 0 then fun _ _ _ => True else Full)
    (fun _ _ _ => trivial) (fun k hk => by
      have : k = 0 := by omega
      subst this; exact warm) all.1 all.2 hlo hzero i T

/-- **Joining.** The same without the bound. -/
theorem not_eventually_joined {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {ps qs : List (List Bool)} {u : List Bool}
    (hu : Opens u) (hp : ∀ w ∈ ps, Joins w) (hq : ∀ w ∈ qs, Joins w) :
    ¬ EventuallyWord x i (ps ++ u :: qs).flatten :=
  not_eventually_of fun T => joined_deadline hlo hzero i hu hp hq T

/-! ## The combined test -/

/-- A gap state (level and wide runs just read) with a reader state. -/
abbrev Pair := (Nat × Nat) × Nat

/-- The number of strips of a reader state. -/
def weight (m : Nat) : Nat := (List.range 64).countP fun k => (strips m).testBit k

attribute [local irreducible] weight

/-- The hub gives at least level 1. -/
def raised (s : Nat × Nat) (m : Nat) : Nat × Nat := if s.1 = 0 ∧ m = hub then (1, s.2) else s

/-- The reader state given by a level. -/
def gist (l : Nat) : Nat := if l = 2 then hub else if l = 1 then firstLevel else 0

/-- The one of two reader states with fewer strips. -/
def finer (a b : Nat) : Nat := if weight a < weight b then a else b

/-- Each side learns from the other. -/
def share (p : Pair) : Pair := (raised p.1 p.2, finer (gist (raised p.1 p.2).1) p.2)

/-- The gap state after a run. If the reader is at the hub seven white ticks before the end, the
strip ends on level 2. -/
def climbs (p : Pair) (a : Nat × Nat) : Nat × Nat :=
  if 7 ≤ a.2 ∧ read p.2 (word a.1 (a.2 - 7)) = hub then (2, (move p.1 a).2) else move p.1 a

/-- The state after a run. -/
def advance (p : Pair) (a : Nat × Nat) : Pair := share (climbs p a, read p.2 (word a.1 a.2))

/-- The state after a list of runs. -/
def finish (p : Pair) (as : List (Nat × Nat)) : Pair := as.foldl advance p

/-- The state after `n` readings of a list. -/
def rounds (as : List (Nat × Nat)) : Nat → Pair
  | 0 => ((0, 0), 0)
  | n + 1 => finish (rounds as n) as

/-- At every run one of the two sides knows the neighbor. -/
def sure : Pair → List (Nat × Nat) → Bool
  | _, [] => true
  | p, a :: as => (known p.1.1 a.1 || clean p.2 (word a.1 a.2)) && sure (advance p a) as

/-- **The combined test** of a list of runs. -/
def accepts (n : Nat) (as : List (Nat × Nat)) : Bool :=
  (blocks as).any id && finish (rounds as n) as == rounds as n && sure (rounds as n) as

/-- What a state says about the strip. -/
def Holds (p : Pair) : Fact := fun x i t => Fine p.1 ∧ Here x i t p.1 ∧ Rd p.2 x i t

theorem level_one : level 1 = ready := rfl
theorem level_two : level 2 = fully := rfl

theorem gist_holds {x : Int → Bool} {i : Int} {t : Nat} {s : Nat × Nat} (h : Here x i t s) :
    Rd (gist s.1) x i t := by
  unfold gist
  split
  · rename_i e
    have := h.1
    rw [e, level_two] at this
    exact full_hub this
  · split
    · rename_i e
      have := h.1
      rw [e, level_one] at this
      exact to_reader ready_first (by decide) this
    · exact Rule30StripReader.in_start t

theorem raised_holds {x : Int → Bool} {i : Int} {t : Nat} {s : Nat × Nat} {m : Nat} (f : Fine s)
    (h : Here x i t s) (b : Rd m x i t) : Fine (raised s m) ∧ Here x i t (raised s m) := by
  unfold raised
  split
  · rename_i e
    refine ⟨⟨Nat.lt_succ_self 1 |> Nat.lt_succ_of_lt, f.2.1, fun six => ?_⟩, ?_, h.2⟩
    · exact absurd (e.1.symm.trans (f.2.2 six)) (by decide)
    · have c := b
      rw [e.2] at c
      have d := to_level hub_ready c
      rw [← level_one] at d
      exact d
  · exact ⟨f, h⟩

theorem Holds.share {p : Pair} {x : Int → Bool} {i : Int} {t : Nat} (h : Holds p x i t) :
    Holds (share p) x i t := by
  have u := raised_holds h.1 h.2.1 h.2.2
  refine ⟨u.1, u.2, ?_⟩
  show Rd (finer (gist (raised p.1 p.2).1) p.2) x i t
  unfold finer
  split
  · exact gist_holds u.2
  · exact h.2.2

theorem climbs_holds {p : Pair} {a : Nat × Nat} {x : Int → Bool} {i : Int} {t : Nat}
    (h : Shown x i t (word a.1 a.2)) (b : Holds p x i t) :
    Fine (climbs p a) ∧ Here x i (t + (word a.1 a.2).length) (climbs p a) := by
  have m := b.2.1.step b.1 (a := a) h.run
  rw [Nat.add_assoc, ← word_len a.1 a.2] at m
  have f := Rule30Readiness.move_fine p.1 a
  unfold climbs
  split
  · rename_i e
    refine ⟨⟨Nat.lt_succ_self 2, f.2.1, fun _ => rfl⟩, ?_, m.2⟩
    have w : word a.1 a.2 = word a.1 (a.2 - 7) ++ List.replicate 7 false := by
      unfold word
      rw [List.append_assoc, List.replicate_append_replicate, Nat.sub_add_cancel e.1]
    have l : Leads (Rd p.2) Full (word a.1 a.2) := by
      have first := read_leads p.2 (word a.1 (a.2 - 7))
      rw [e.2] at first
      rw [w]
      exact first.append (hub_whites (Nat.le_refl 7))
    have d := l x i t h b.2.2
    unfold Full at d
    rw [← level_two] at d
    exact d
  · exact ⟨f, m⟩

theorem advance_leads (p : Pair) (a : Nat × Nat) :
    Leads (Holds p) (Holds (advance p a)) (word a.1 a.2) := fun x i t h b =>
  have c := climbs_holds h b
  Holds.share ⟨c.1, c.2, read_leads p.2 _ x i t h b.2.2⟩

theorem sure_tells {p : Pair} {a : Nat × Nat}
    (k : (known p.1.1 a.1 || clean p.2 (word a.1 a.2)) = true) :
    Tells (Holds p) (word a.1 a.2) := by
  rcases Bool.or_eq_true _ _ ▸ k with k | k
  · refine ⟨fun j => decide (j < a.1 ∨ a.1 + Rule30Readiness.delay a.1 ≤ j), fun x i t h b j hj => ?_⟩
    rw [word_len] at hj
    exact h.run.masked ((Rule30Readiness.step b.1.1 b.2.1.1 h.run).2 k) hj
  · obtain ⟨g, hg⟩ := clean_tells k
    exact ⟨g, fun x i t h b => hg x i t h b.2.2⟩

theorem finish_leads : ∀ (as : List (Nat × Nat)) (p : Pair),
    Leads (Holds p) (Holds (finish p as)) (blocks as)
  | [], _ => fun _ _ _ _ a => a
  | a :: as, p => (advance_leads p a).append (finish_leads as (advance p a))

theorem finish_tells : ∀ (as : List (Nat × Nat)) (p : Pair), sure p as = true →
    Tells (Holds p) (blocks as)
  | [], _, _ => ⟨fun _ => false, fun _ _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  | a :: as, p, k => by
    rw [sure, Bool.and_eq_true] at k
    exact Tells.append (advance_leads p a) (sure_tells k.1) (finish_tells as (advance p a) k.2)

theorem holds_start (x : Int → Bool) (i : Int) (t : Nat) : Holds ((0, 0), 0) x i t :=
  ⟨⟨Nat.zero_lt_succ 2, Nat.zero_lt_succ 6, fun e => absurd e (Nat.succ_ne_zero 5).symm⟩,
    ⟨Rule30Readiness.in_full t, Rule30Readiness.in_full t⟩, Rule30StripReader.in_start t⟩

theorem accepts_spec {n : Nat} {as : List (Nat × Nat)} (ok : accepts n as = true) :
    (blocks as).any id = true ∧ finish (rounds as n) as = rounds as n ∧
      sure (rounds as n) as = true := by
  unfold accepts at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  exact ⟨ok.1.1, eq_of_beq ok.1.2, ok.2⟩

theorem rounds_leads (as : List (Nat × Nat)) (k : Nat) :
    Leads (Holds (rounds as k)) (Holds (rounds as (k + 1))) (blocks as) := by
  rw [rounds]
  exact finish_leads as (rounds as k)

/-- **The deadline of the combined test.** If a list of runs, of total length `P`, passes after `n`
readings, a repetition that starts at tick `T` fails by tick `2 T + (2 n + 3) P + |i - lo|`. -/
theorem deadline {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {n : Nat} {as : List (Nat × Nat)}
    (ok : accepts n as = true) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + (2 * n + 3) * (blocks as).length + (i - lo).natAbs ∧
      evol x t i ≠ (blocks as).getD ((t - T) % (blocks as).length) false := by
  obtain ⟨any, back, k⟩ := accepts_spec ok
  have stay := finish_leads as (rounds as n)
  rw [back] at stay
  exact deadline_of any (n := n) (fun k => Holds (rounds as k)) holds_start
    (fun k _ => rounds_leads as k) stay (finish_tells as _ k) hlo hzero i T

/-- **The combined test.** No column of any row with a leftmost black cell repeats a list that passes
forever, whatever the transient. -/
theorem not_eventually_of_accepts {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {n : Nat} {as : List (Nat × Nat)}
    (ok : accepts n as = true) : ¬ EventuallyWord x i (blocks as) :=
  not_eventually_of fun T => deadline hlo hzero i ok T

end Ruliology.CellularAutomata.Rule30GapReader
