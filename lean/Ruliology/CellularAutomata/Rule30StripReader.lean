module

public import Ruliology.CellularAutomata.Rule30Certificates.StripReader
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30White17Runs

/-!
# The six-cell reader: a table that tests any repeating word

`Rule30Readiness` tests lists of runs and needs a long gap after most runs. Here a table reads any word
letter by letter, so short gaps are allowed. A state of the table is a set of six-cell strips east of
the column. If some number `n` of readings of a word leads to a state that one more reading
returns to, with the neighbor known at every white letter, then no column of a row with a leftmost black
cell repeats the word forever (`not_eventually_of_passes`). A repetition that starts at tick `T` fails by
tick `2 T + (2 n + 2) P + d` (`deadline`), where `P` is the length of the word and `d` the distance from the
column to the leftmost black cell. The test takes one table lookup a letter.

**Blocks.** `hub` is a state whose strips begin `1100`, `1010` or `1011`, as in level 1 of
`Rule30Readiness`. Each of the 29 lists of runs in `cores` leads from it back to it, and so does a white
tick, so the last gap of a block may be longer. Runs that fail alone can pass inside a block: in
`[(1, 1), (1, 1), (2, 7)]` two black ticks stand alone between single white ones.
* `loops_joined`: any words that lead from the hub back to it, joined in any order, are excluded if one of
  them leads there from every strip.
* `free_mixtures`: the blocks of the table with longer last gaps, and `starter` anywhere among them.
* `short_mixtures`: five of the blocks after `starter`. No run is longer than two black or eight white ticks.

**Relation to earlier work.** For one word at a time the test is a six-cell certificate of
`Rule30StripCertificates`; the table replaces the computation with sets by lookups. `Rule30LongRunTails`
reads tails after black runs of at least nine on such sets, and submission R30-20261127-6f6639 gives its
automaton with 35 states at width five. Free mixtures of several blocks without long runs are not new either.
`Rule30ShieldDiodeMixtures` and `Rule30ShortRunMixtures` mix many of the blocks used here, mostly with white
gaps of at least eight or nine, `Rule30TwoBlockMixtures` mixes two blocks with no run longer than five, and
submission R30-20261228-67c4e3 joins 148 blocks in any order after one entry word, also with no run longer
than five. New here are the table, blocks such as `[(1, 1), (3, 9)]` and `[(1, 1), (1, 9)]` in free mixtures,
white gaps of seven after `101011` and `1001111`, and a starter without long runs. Words that fail the
test are not decided.

The table and its check are in `Rule30Certificates.StripReader`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StripReader
open Rule30Realization Rule30FiniteMaskedJen Rule30FastImage
open Rule30StripCertificates (fullSet applyWord)
open Rule30FiniteStrips (Enc EventuallyWord enc_encRow enc_applyWord)
open Rule30White17Runs (blocks)

/-! ## The test -/

/-- The state after a word. -/
def read (s : Nat) (w : List Bool) : Nat := w.foldl step s

/-- The neighbor is known at every white letter of the word. -/
def clean : Nat → List Bool → Bool
  | _, [] => true
  | s, b :: w => (b || shade s != 2) && clean (step s b) w

/-- The state after `n` readings of the word. -/
def readings (w : List Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => read (readings w n) w

/-- **The test.** After `n` readings the word leads back to the same state, with the neighbor known
at every white letter. -/
def passes (n : Nat) (w : List Bool) : Bool :=
  w.any id && read (readings w n) w == readings w n && clean (readings w n) w

/-! ## Joining words -/

theorem read_append (s : Nat) (u v : List Bool) : read s (u ++ v) = read (read s u) v := by
  simp only [read, List.foldl_append]

theorem clean_append : ∀ (u v : List Bool) (s : Nat),
    clean s (u ++ v) = (clean s u && clean (read s u) v)
  | [], v, s => by simp [clean, read]
  | b :: u, v, s => by
    rw [List.cons_append, clean, clean, clean_append u v, Bool.and_assoc]
    rfl

/-! ## Blocks that can be joined freely -/

/-- The state from which every block below leads back to itself. Its strips begin `1100`, `1010` or
`1011`, nearest cell first, as in level 1 of `Rule30Readiness`. -/
def hub : Nat := 253

/-- The 29 blocks, as lists of runs `(black ticks, white ticks)`. The last gap of each may be longer. -/
def cores : List (List (Nat × Nat)) :=
  [ [(2, 8)], [(1, 10)],
    [(4, 7)], [(1, 1), (1, 9)],
    [(1, 2), (2, 8)], [(1, 1), (1, 1), (2, 7)],
    [(1, 1), (2, 9)], [(2, 1), (1, 9)],
    [(3, 1), (1, 8)], [(1, 2), (4, 7)],
    [(1, 1), (3, 9)], [(2, 2), (2, 8)],
    [(2, 1), (2, 9)], [(1, 4), (2, 8)],
    [(1, 1), (1, 2), (1, 9)], [(1, 1), (1, 1), (1, 1), (1, 8)],
    [(1, 1), (2, 1), (2, 8)], [(1, 1), (3, 1), (2, 7)],
    [(1, 1), (4, 9)], [(2, 1), (1, 1), (2, 8)],
    [(2, 1), (3, 9)], [(4, 1), (2, 8)],
    [(1, 1), (1, 3), (2, 8)], [(1, 1), (1, 2), (2, 9)],
    [(1, 1), (2, 1), (4, 7)], [(1, 1), (5, 9)],
    [(2, 4), (2, 8)], [(2, 1), (2, 1), (2, 8)],
    [(2, 1), (4, 9)] ]

/-- A mixture without long runs that leads from every strip to the hub. -/
def starter : List (Nat × Nat) := [(2, 1), (2, 1), (2, 8), (1, 1), (1, 1), (2, 3), (2, 8)]

/-- The word leads from the hub back to the hub, with the neighbor known at every white letter. -/
def loops (w : List Bool) : Bool := read hub w == hub && clean hub w

theorem cores_loop : cores.all (fun c => loops (blocks c)) = true := by decide +kernel
theorem white_loops : loops [false] = true := by decide +kernel
theorem starter_loops : loops (blocks starter) = true := by decide +kernel
theorem starter_starts : read 0 (blocks starter) = hub := by decide +kernel

theorem loops_append {u v : List Bool} (hu : loops u = true) (hv : loops v = true) :
    loops (u ++ v) = true := by
  simp only [loops, Bool.and_eq_true, beq_iff_eq] at *
  rw [read_append, hu.1, clean_append, hu.1, hu.2, hv.2]
  exact ⟨hv.1, rfl⟩

theorem loops_whites : ∀ k, loops (List.replicate k false) = true
  | 0 => by decide
  | k + 1 => loops_append (u := [false]) white_loops (loops_whites k)

theorem loops_flatten : ∀ {ws : List (List Bool)}, (∀ w ∈ ws, loops w = true) →
    loops ws.flatten = true
  | [], _ => by decide
  | w :: ws, h => by
    rw [List.flatten_cons]
    exact loops_append (h w (by simp)) (loops_flatten fun v hv => h v (by simp [hv]))

/-- A block of the table, with any number of white ticks added at its end. -/
def Block (w : List Bool) : Prop := ∃ c ∈ cores, ∃ k, w = blocks c ++ List.replicate k false

theorem Block.loops {w : List Bool} (h : Block w) : loops w = true := by
  obtain ⟨c, hc, k, rfl⟩ := h
  exact loops_append (List.all_eq_true.mp cores_loop c hc) (loops_whites k)

-- The tables stay folded from here on. Otherwise unification computes with them.
attribute [local irreducible] stripTable stepTable strips step shade fimage bm fullSet applyWord

theorem incl_sub {A B : Nat} (h : incl A B = true) {r : Nat} (hr : A.testBit r = true) :
    B.testBit r = true := by
  have e : A ||| B = B := by simpa [incl] using h
  rw [← e, Nat.testBit_or, hr, Bool.true_or]

structure Sound (s : Nat) : Prop where
  lt (b : Bool) : step s b < 2035
  go (b : Bool) : incl (fimage 6 b (strips s)) (strips (step s b)) = true
  black : shade s = 1 → incl (strips s) (bm 0 6) = true
  white : shade s = 0 → strips s &&& bm 0 6 = 0
  shade : shade s = 0 ∨ shade s = 1 ∨ shade s = 2

theorem sound_of_lt {s : Nat} (h : s < 2035) : Sound s := by
  have a := List.all_eq_true.mp strips_checked s (List.mem_range.mpr h)
  simp only [sound, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Nat.blt_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := a
  exact ⟨fun | false => a | true => b, fun | false => c | true => d,
    fun k => e.resolve_left (absurd k), fun k => f.resolve_left (absurd k), by omega⟩

section
variable {x : Int → Bool} {i : Int}

/-- The six cells east of column `i` at tick `t` form a strip of state `s`. -/
def In (x : Int → Bool) (i : Int) (t s : Nat) : Prop :=
  s < 2035 ∧ ∃ r, Enc x 6 t i r ∧ (strips s).testBit r = true

theorem in_start (t : Nat) : In x i t 0 := by
  refine ⟨by decide, _, enc_encRow 6 t i, ?_⟩
  rw [strips_start, show (2 : Nat) ^ 64 - 1 = 2 ^ (2 ^ 6) - 1 from rfl, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (enc_encRow 6 t i).1

theorem In.step {t s : Nat} (h : In x i t s) {b : Bool} (c : evol x t i = b) :
    In x i (t + 1) (step s b) := by
  obtain ⟨lt, r, e, m⟩ := h
  have z := sound_of_lt lt
  obtain ⟨r', e', m'⟩ := enc_applyWord [b] t r (strips s) e m (fun k hk => by
    have : k = 0 := by simpa using hk
    subst this; simpa using c)
  rw [← fword_eq_applyWord, List.foldl_cons, List.foldl_nil] at m'
  exact ⟨z.lt b, r', e', incl_sub (z.go b) m'⟩

/-- Where the shade is known, it is the color of the neighbor. -/
theorem In.known {t s : Nat} (h : In x i t s) (k : shade s ≠ 2) :
    evol x t (i + 1) = (shade s == 1) := by
  obtain ⟨lt, r, e, m⟩ := h
  have z := sound_of_lt lt
  have cell : evol x t (i + 1) = r.testBit 0 := by simpa using (e.2 0 (by decide)).symm
  rw [cell]
  rcases z.shade with c | c | c
  · have b := congrArg (fun n : Nat => n.testBit r) (z.white c)
    simp only [Nat.testBit_and, m, testBit_bm, decide_eq_true e.1, Bool.true_and,
      Nat.zero_testBit] at b
    rw [b, c]; rfl
  · have b := incl_sub (z.black c) m
    rw [testBit_bm, Bool.and_eq_true] at b
    rw [b.2, c]; rfl
  · exact absurd c k

end

/-! ## Tick by tick -/

/-- The state after `k` ticks of the repeated word. -/
def along (w : List Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => step (along w k) (w.getD (k % w.length) false)

theorem along_add (w : List Bool) (n : Nat) : ∀ j, j ≤ w.length →
    along w (n * w.length + j) = read (along w (n * w.length)) (w.take j)
  | 0, _ => rfl
  | j + 1, h => by
    have e : (n * w.length + j) % w.length = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
    rw [← Nat.add_assoc, along, e, along_add w n j (by omega), List.take_add_one, read_append]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < w.length from h), read]

theorem along_readings (w : List Bool) : ∀ n, along w (n * w.length) = readings w n
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    rw [Nat.succ_mul, along_add w n _ (Nat.le_refl _), List.take_length, along_readings w n]
    rfl

theorem clean_at : ∀ (w : List Bool) (s : Nat), clean s w = true → ∀ j, j < w.length →
    w.getD j false = false → shade (read s (w.take j)) ≠ 2
  | b :: w, s, h, 0, _, e => by
    have e : b = false := by simpa using e
    rw [clean, e, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1
  | b :: w, s, h, j + 1, l, e => by
    rw [clean, Bool.and_eq_true] at h
    exact clean_at w (step s b) h.2 j (by simpa using l) (by simpa using e)

section
variable {n : Nat} {w : List Bool}

theorem steady (h : read (readings w n) w = readings w n) : ∀ m, readings w (n + m) = readings w n
  | 0 => rfl
  | m + 1 => by rw [← Nat.add_assoc, readings, steady h m, h]

/-- After `n` periods the state depends only on the place in the word. -/
theorem along_steady (h : read (readings w n) w = readings w n) (pos : 0 < w.length) {k : Nat}
    (le : n * w.length ≤ k) : along w k = read (readings w n) (w.take (k % w.length)) := by
  have q : n ≤ k / w.length := (Nat.le_div_iff_mul_le pos).2 le
  have e : along w k = along w (k / w.length * w.length + k % w.length) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [e, along_add w _ _ (Nat.le_of_lt (Nat.mod_lt _ pos)), along_readings,
    show k / w.length = n + (k / w.length - n) by omega, steady h]

end

/-- **A finite deadline.** Let `P` be the length of a word that passes the test after `n` readings.
In every column `i` of every row with leftmost black cell `lo`, a repetition of the word that starts
at tick `T` fails by tick `2 T + (2 n + 2) P + |i - lo|`. -/
theorem deadline {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {n : Nat} {w : List Bool}
    (ok : passes n w = true) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + (2 * n + 2) * w.length + (i - lo).natAbs ∧
      evol x t i ≠ w.getD ((t - T) % w.length) false := by
  simp only [passes, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨any, back⟩, cl⟩ := ok
  obtain ⟨b, mem, hb⟩ := List.any_eq_true.mp any
  obtain ⟨j, lj, ej⟩ := List.mem_iff_getElem.mp mem
  have pos : 0 < w.length := by omega
  refine Classical.byContradiction fun none => ?_
  have size : (2 * n + 2) * w.length = 2 * (n * w.length) + 2 * w.length := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [size] at none
  have h (k : Nat) (le : T + k ≤ 2 * T + (2 * (n * w.length) + 2 * w.length) + (i - lo).natAbs) :
      evol x (T + k) i = w.getD (k % w.length) false :=
    Classical.byContradiction fun ne => none ⟨T + k, by omega, le, by
      rwa [show T + k - T = k by omega]⟩
  have inside : ∀ k, T + k ≤ 2 * T + (2 * (n * w.length) + 2 * w.length) + (i - lo).natAbs →
      In x i (T + k) (along w k) := by
    intro k
    induction k with
    | zero => exact fun _ => in_start _
    | succ k ih => exact fun le => (ih (by omega)).step (h k (by omega))
  -- a black tick of the first period puts the column inside the pattern
  have near : lo - ((T + j : Nat) : Int) ≤ i := by
    refine Classical.byContradiction fun out => ?_
    have a := h j (by omega)
    rw [Nat.mod_eq_of_lt lj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lj,
      Option.getD_some, ej, Rule30FiniteConfigs.evol_eq_false_of_lt hzero (T + j) i (by omega)] at a
    rw [← a] at hb
    exact absurd hb (by decide)
  -- from period `n` on, `orCol` repeats
  have form (k : Nat) (ge : n * w.length ≤ k)
      (le : T + k ≤ 2 * T + (2 * (n * w.length) + 2 * w.length) + (i - lo).natAbs) :
      orCol x i (T + k) = (w.getD (k % w.length) false ||
        shade (read (readings w n) (w.take (k % w.length))) == 1) := by
    have a := inside k le
    rw [along_steady back pos ge] at a
    unfold orCol
    rw [h k le]
    cases e : w.getD (k % w.length) false
    · rw [a.known (clean_at w _ cl _ (Nat.mod_lt _ pos) e)]
    · rw [Bool.true_or, Bool.true_or]
  generalize hN : n * w.length = N at *
  apply Rule30FiniteMaskedJen.window_jen_col hlo hzero (i := i) (t₁ := T + N)
    (t₂ := T + (N + w.length)) (i - lo + (T + (N + w.length) : Nat)).toNat (by omega) (by omega)
  · intro s hs
    rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega), h _ (by omega),
      show N + w.length + s = N + s + w.length by omega, Nat.add_mod_right]
  · intro s hs
    rw [Nat.add_assoc, Nat.add_assoc, form _ (by omega) (by omega), form _ (by omega) (by omega),
      show N + w.length + s = N + s + w.length by omega, Nat.add_mod_right]

/-- **The strip reader.** A word that passes the test is not repeated forever by any column of any
row with a leftmost black cell, whatever the transient. -/
theorem not_eventually_of_passes {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {n : Nat} {w : List Bool}
    (ok : passes n w = true) : ¬ EventuallyWord x i w := by
  rintro ⟨T, h⟩
  obtain ⟨t, ge, _, bad⟩ := deadline hlo hzero i ok T
  exact bad (h t ge)

/-- The deadline in the center column of the single seed. -/
theorem center_deadline {n : Nat} {w : List Bool} (ok : passes n w = true) (T : Nat) :
    ∃ t, T ≤ t ∧ t ≤ 2 * T + (2 * n + 2) * w.length ∧
      Rule30Jen.cell t 0 ≠ w.getD ((t - T) % w.length) false := by
  have hz : ∀ p : Int, p < 0 → seed p = false := fun p h => by simp [seed, show p ≠ 0 by omega]
  simpa only [evol_seed, Int.sub_self, Int.natAbs_zero, Nat.add_zero] using
    deadline (x := seed) (lo := 0) (by decide) hz 0 ok T

/-- The same for the center column of the single seed. -/
theorem center_not_eventually_of_passes {n : Nat} {w : List Bool} (ok : passes n w = true) :
    ¬ Rule30StripCertificates.EventuallyWord w := by
  rintro ⟨T, h⟩
  obtain ⟨t, ge, _, bad⟩ := center_deadline ok T
  exact bad (h t ge)

/-! ## Families -/

/-- A repetition of `u ++ v` is, `u.length` ticks later, a repetition of `v ++ u`. -/
theorem rotated {x : Int → Bool} {i : Int} {u v : List Bool} (h : EventuallyWord x i (u ++ v)) :
    EventuallyWord x i (v ++ u) := by
  obtain ⟨T, h⟩ := h
  refine ⟨T + u.length, fun t ht => ?_⟩
  rw [h t (by omega)]
  simp only [List.length_append, List.getD_eq_getElem?_getD]
  rw [Nat.add_comm v.length u.length, show t - T = t - (T + u.length) + u.length by omega]
  generalize t - (T + u.length) = s
  by_cases p : u.length + v.length = 0
  · have a : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have b : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [a, b]
  have l := Nat.mod_lt s (Nat.pos_of_ne_zero p)
  rw [Nat.add_mod]
  generalize s % (u.length + v.length) = m at l
  congr 1
  by_cases c : m < v.length
  · by_cases z : v.length = 0
    · omega
    rw [Nat.mod_eq_of_lt (show u.length < u.length + v.length by omega),
      Nat.mod_eq_of_lt (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_left c, Nat.add_sub_cancel]
  · by_cases z : v.length = 0
    · have b : v = [] := List.eq_nil_of_length_eq_zero z
      subst b
      simp only [List.length_nil, Nat.add_zero, Nat.mod_self, List.append_nil, List.nil_append] at *
      rw [Nat.mod_eq_of_lt l]
    · rw [Nat.mod_eq_of_lt (show u.length < u.length + v.length by omega),
        show m + u.length = m - v.length + (u.length + v.length) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega)]

/-- A word that starts the machine, followed by a word that loops, passes after one reading. -/
theorem passes_of_loops {u v : List Bool} (s : read 0 u = hub) (hu : loops u = true)
    (hv : loops v = true) (any : (u ++ v).any id = true) : passes 1 (u ++ v) = true := by
  have l := loops_append hu hv
  simp only [loops, Bool.and_eq_true, beq_iff_eq] at l hv
  have r : readings (u ++ v) 1 = hub := by
    show read 0 (u ++ v) = hub
    rw [read_append, s, hv.1]
  simp only [passes, r, l.1, l.2, any, beq_self_eq_true, Bool.and_self]

/-- **Any words that loop at the hub.** In a list of such words, let one lead from every strip to the
hub. Then no column of any row with a leftmost black cell repeats the joined list forever. -/
theorem loops_joined {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {ps qs : List (List Bool)} {u : List Bool}
    (s : read 0 u = hub) (hu : loops u = true) (any : u.any id = true)
    (hp : ∀ w ∈ ps, loops w = true) (hq : ∀ w ∈ qs, loops w = true) :
    ¬ EventuallyWord x i (ps ++ u :: qs).flatten := by
  intro h
  rw [List.flatten_append] at h
  have r := rotated h
  rw [List.flatten_cons, List.append_assoc] at r
  refine not_eventually_of_passes hlo hzero i (n := 1) (passes_of_loops s hu
    (loops_append (loops_flatten hq) (loops_flatten hp)) ?_) r
  rw [List.any_append, any, Bool.true_or]

/-- **Free mixtures.** Take blocks of the table in any order and number, each with any number of white
ticks added at its end, and put the starter anywhere among them. No column of any row with a
leftmost black cell repeats the result forever, whatever the transient. -/
theorem free_mixtures {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {ps qs : List (List Bool)}
    (hp : ∀ w ∈ ps, Block w) (hq : ∀ w ∈ qs, Block w) :
    ¬ EventuallyWord x i (ps ++ blocks starter :: qs).flatten :=
  loops_joined hlo hzero i starter_starts starter_loops (by decide)
    (fun w h => (hp w h).loops) (fun w h => (hq w h).loops)

/-- Five blocks of the table with at most two black ticks and at most eight white ticks in a row. -/
def short : List (List (Nat × Nat)) :=
  [[(2, 8)], [(1, 1), (1, 1), (2, 7)], [(1, 2), (2, 8)], [(2, 2), (2, 8)], [(2, 1), (1, 1), (2, 8)]]

/-- **No long run of either color.** The starter and any list of the five short blocks. Every black run
has at most two ticks and every white run at most eight. -/
theorem short_mixtures {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {cs : List (List (Nat × Nat))}
    (h : ∀ c ∈ cs, c ∈ short) : ¬ EventuallyWord x i (blocks starter ++ (cs.map blocks).flatten) := by
  have sub : ∀ c ∈ short, c ∈ cores := by decide
  have := free_mixtures hlo hzero i (ps := []) (qs := cs.map blocks) (by simp) (fun w hw => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    exact ⟨c, sub c (h c hc), 0, by simp⟩)
  simpa using this

end Ruliology.CellularAutomata.Rule30StripReader
