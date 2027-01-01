module

public import Ruliology.CellularAutomata.Rule30OneLongRun
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30Readiness

/-!
# Short white runs only after very long black runs

A block `(r, q)` is `r ≥ 1` black ticks and then `q ≥ 1` white ticks.  Theorem `short_gaps`: if every
white run shorter than 18 comes right after a black run of at least 252, no column of any configuration
with a leftmost black cell repeats the word forever.  Black runs of every length may occur, in any order
and number.

Reason.  `9 k` black ticks write `white black white black ...` into the next `2 k` cells
(`Rule30FiniteBlackRuns.black_shield`).  So for 39 more ticks the nearest cells are computed exactly from
the column, whatever the right half is.  A short gap and a short black run fit into that time, and the
following sixteen white ticks bring the strip into the set `fully` of `Rule30Readiness`, from which the
neighbor is known for every next black run.  So the neighbor is a function of the present and the last
block, hence periodic, and masked Jen forbids it.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortGaps
open Rule30Jen Rule30Realization Rule30FiniteStrips Rule30FiniteMaskedJen Rule30OneLongRun
open Rule30StripCertificates (stripStep testBit_stripStep stripStep_lt)
open Rule30Readiness (In fully level Shows Turns delay)

variable {x : Int → Bool} {i : Int}

/-! ## Exact cells: one is lost per tick -/

/-- From `m + u.length` known cells to `m` known cells while the column reads `u`. -/
def rows (m : Nat) : List Bool → Nat → Nat
  | [], r => r
  | c :: u, r => rows m u (stripStep (m + u.length + 1) c false r % 2 ^ (m + u.length))

theorem enc_rows (m : Nat) : ∀ (u : List Bool) {t r : Nat}, Enc x (m + u.length) t i r →
    Rule30OneLongRun.Reads x i t u → Enc x m (t + u.length) i (rows m u r)
  | [], _, _, h, _ => h
  | c :: u, t, r, h, hu => by
    have hc : evol x t i = c := by simpa using hu 0 (by simp)
    have h' : Enc x (m + u.length + 1) t i r := by simpa [Nat.add_assoc] using h
    have e := enc_step h'
    have e' : Enc x (m + u.length) (t + 1) i
        (stripStep (m + u.length + 1) c false r % 2 ^ (m + u.length)) := by
      refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun k hk => ?_⟩
      rw [Nat.testBit_mod_two_pow, ← e.2 k (by omega), hc, testBit_stripStep _ _ _ _ h'.1 k (by omega),
        testBit_stripStep _ _ _ _ h'.1 k (by omega)]
      simp [hk, show k ≠ m + u.length by omega]
    have := enc_rows m u e' (Reads.right (u := [c]) hu)
    rw [show t + (c :: u).length = t + 1 + u.length by simp; omega]
    exact this

/-! ## Behind a black run of 252 -/

/-- `white black white black ...`, 56 cells. -/
def checker : Nat := 0xAAAAAAAAAAAAAA

theorem checker_bit : ∀ j, j < 56 → checker.testBit j = decide (j % 2 = 1) := by decide

/-- The next 56 cells are white, black, white, black, ... -/
def Fresh (x : Int → Bool) (i : Int) (t : Nat) : Prop := ∀ n, n ≤ 56 → Enc x n t i (checker % 2 ^ n)

theorem fresh {t : Nat} (h : ∀ s, s < 252 → evol x (t + s) i = true) : Fresh x i (t + 252) := by
  intro n hn
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun k hk => ?_⟩
  rw [Nat.testBit_mod_two_pow, checker_bit k (by omega)]
  have s := Rule30FiniteBlackRuns.black_shield x i 28 t (by simpa using h) (k / 2 + 1) (by omega) (by omega)
  simp only [hk, decide_true, Bool.true_and]
  by_cases o : k % 2 = 1
  · rw [show i + 1 + (k : Int) = i + 2 * ((k / 2 + 1 : Nat) : Int) by omega, s.2, decide_eq_true o]
  · rw [show i + 1 + (k : Int) = i + 2 * ((k / 2 + 1 : Nat) : Int) - 1 by omega, s.1, decide_eq_false o]

/-- The cells after the gap `q`, `r` black and `j` more white ticks. -/
def cells (m q r j : Nat) : Nat :=
  rows m (List.replicate q false ++ (List.replicate r true ++ List.replicate j false))
    (checker % 2 ^ (m + (q + (r + j))))

set_option maxRecDepth 100000 in
/-- The only table: after a gap `q < 16`, at most eight black and sixteen white ticks, the strip is in `fully`. -/
theorem table : ∀ q, q < 16 → ∀ r, r < 9 → 1 ≤ q → 1 ≤ r → fully.testBit (cells 17 q r 16) = true := by
  decide +kernel

theorem fully_black : Rule30Readiness.incl fully (Rule30FastImage.bm 0 17) = true := by decide +kernel

theorem cells_spec {m q r j t : Nat} (le : m + (q + (r + j)) ≤ 56) (h : Fresh x i t)
    (hq : ∀ s, s < q → evol x (t + s) i = false) (hr : ∀ s, s < r → evol x (t + q + s) i = true)
    (hj : ∀ s, s < j → evol x (t + q + r + s) i = false) :
    Enc x m (t + q + r + j) i (cells m q r j) := by
  have l : (List.replicate q false ++ (List.replicate r true ++ List.replicate j false)).length =
      q + (r + j) := by simp
  have e := enc_rows (x := x) (i := i) m
    (List.replicate q false ++ (List.replicate r true ++ List.replicate j false))
    (t := t) (r := checker % 2 ^ (m + (q + (r + j)))) (by rw [l]; exact h _ le) ?_
  · rw [l] at e
    rw [show t + q + r + j = t + (q + (r + j)) by omega]
    exact e
  · intro s hs
    rw [l] at hs
    simp only [List.getD_eq_getElem?_getD]
    by_cases h₁ : s < q
    · rw [List.getElem?_append_left (by simpa using h₁), hq s h₁]; simp [h₁]
    · rw [List.getElem?_append_right (by simpa using h₁)]
      by_cases h₂ : s - q < r
      · rw [List.getElem?_append_left (by simpa using h₂)]
        have := hr (s - q) h₂
        rw [show t + q + (s - q) = t + s by omega] at this
        rw [this]; simp [h₂]
      · rw [List.getElem?_append_right (by simpa using h₂)]
        have := hj (s - q - r) (by omega)
        rw [show t + q + r + (s - q - r) = t + s by omega] at this
        have o : s - q - r < j := by omega
        rw [this]; simp [o]

/-! ## What is known after a block -/

theorem shows {t : Nat} {b : Nat × Nat} (h : Rule30OneLongRun.Reads x i t (word b)) :
    Shows x i t (b.1, b.2) := ⟨fun _ hs => h.black hs, fun _ hs => h.white hs⟩

/-- After a gap of at least 16 the strip is in `fully`; after a shorter one the long black run before it
has just ended. -/
def Known (x : Int → Bool) (i : Int) (t : Nat) (b : Nat × Nat) : Prop :=
  if 16 ≤ b.2 then In x i t (level 2)
  else ∃ t₀, t = t₀ + b.2 ∧ Fresh x i t₀ ∧ ∀ s, s < b.2 → evol x (t₀ + s) i = false

/-- The neighbor during block `c` after block `b`. -/
def neighbor (b c : Nat × Nat) (s : Nat) : Bool :=
  if s < c.1 then true
  else if 9 ≤ c.1 ∨ 16 ≤ b.2 then decide (delay c.1 ≤ s - c.1)
  else if s - c.1 < 16 then (cells 1 b.2 c.1 (s - c.1)).testBit 0 else true

/-- Blocks of the class. -/
def Good (b : Nat × Nat) : Prop := 1 ≤ b.1 ∧ 1 ≤ b.2 ∧ (16 ≤ b.2 ∨ 252 ≤ b.1)

/-- A long black run makes the right side known, whatever it was. -/
theorem known_long {t : Nat} {c : Nat × Nat} (hc : 252 ≤ c.1) (h : Rule30OneLongRun.Reads x i t (word c)) :
    Known x i (t + (word c).length) c := by
  unfold Known
  rw [word_length]
  by_cases w : 16 ≤ c.2
  · rw [ite_eq_left w]
    have := (Rule30Readiness.step (l := 0) (by decide) (Rule30Readiness.in_full t) (shows h)).1
    rwa [Rule30Readiness.next_long (by decide) (by omega) w, Nat.add_assoc] at this
  · rw [ite_eq_right w]
    refine ⟨t + c.1, by omega, ?_, fun s hs => h.white hs⟩
    have := fresh (x := x) (i := i) (t := t + (c.1 - 252)) (fun s hs => by
      rw [Nat.add_assoc]; exact h.black (by omega))
    rwa [show t + (c.1 - 252) + 252 = t + c.1 by omega] at this

theorem known_step {t : Nat} {b c : Nat × Nat} (hb : 1 ≤ b.2) (h : Known x i t b) (hc : Good c)
    (r : Rule30OneLongRun.Reads x i t (word c)) :
    Known x i (t + (word c).length) c ∧
      ∀ s, s < (word c).length → orCol x i (t + s) = neighbor b c s := by
  obtain ⟨c₁, c₂, c₃⟩ := hc
  have sh := shows r
  have black : ∀ s, s < c.1 → orCol x i (t + s) = true := by
    intro s hs; unfold orCol; rw [r.black hs, Bool.true_or]
  have white : ∀ j, j < c.2 → orCol x i (t + (c.1 + j)) = evol x (t + c.1 + j) (i + 1) := by
    intro j hj; unfold orCol; rw [← Nat.add_assoc, r.white hj, Bool.false_or]
  -- the case in which `Rule30Readiness` knows the neighbor
  have easy : (9 ≤ c.1 ∨ 16 ≤ b.2) → Turns x i t c.1 c.2 := by
    intro o
    by_cases n : 9 ≤ c.1
    · exact (Rule30Readiness.step (l := 0) (by decide) (Rule30Readiness.in_full t) sh).2
        (by simp [Rule30Readiness.known, n])
    · have w : 16 ≤ b.2 := by omega
      unfold Known at h; rw [ite_eq_left w] at h
      exact (Rule30Readiness.step (l := 2) (by decide) h sh).2 (by simp [Rule30Readiness.known, c₁])
  by_cases o : 9 ≤ c.1 ∨ 16 ≤ b.2
  · refine ⟨?_, fun s hs => ?_⟩
    · by_cases l : 252 ≤ c.1
      · exact known_long l r
      · have w : 16 ≤ c.2 := by omega
        unfold Known
        rw [ite_eq_left w, word_length, ← Nat.add_assoc]
        by_cases n : 9 ≤ c.1
        · have := (Rule30Readiness.step (l := 0) (by decide) (Rule30Readiness.in_full t) sh).1
          rwa [Rule30Readiness.next_long (by decide) (by omega) w] at this
        · have w' : 16 ≤ b.2 := by omega
          unfold Known at h; rw [ite_eq_left w'] at h
          have := (Rule30Readiness.step (l := 2) (by decide) h sh).1
          have k : ∀ r, r < 9 → Rule30Readiness.keep r ≤ 16 := by decide
          rwa [Rule30Readiness.next_keep c₁ (Nat.le_trans (k c.1 (by omega)) w)] at this
    · unfold neighbor
      rw [word_length] at hs
      by_cases a : s < c.1
      · rw [ite_eq_left a, black s a]
      · rw [ite_eq_right a, ite_eq_left o]
        have := easy o (s - c.1) (by omega)
        rw [← white (s - c.1) (by omega), show c.1 + (s - c.1) = s by omega] at this
        exact this
  · -- a short gap after a long black run, then at most eight black ticks: the table
    have n : c.1 < 9 := by omega
    have w' : ¬ 16 ≤ b.2 := by omega
    have w : 16 ≤ c.2 := by omega
    unfold Known at h; rw [ite_eq_right w'] at h
    obtain ⟨t₀, rfl, f, g⟩ := h
    have e : ∀ m j, j ≤ c.2 → m + (b.2 + (c.1 + j)) ≤ 56 →
        Enc x m (t₀ + b.2 + c.1 + j) i (cells m b.2 c.1 j) := fun m j hj le =>
      cells_spec le f g (fun s hs => r.black hs) (fun s hs => r.white (by omega))
    have full : In x i (t₀ + b.2 + c.1 + 16) fully :=
      ⟨_, e 17 16 w (by omega), table b.2 (by omega) c.1 n hb c₁⟩
    have rest : ∀ j, 16 ≤ j → j ≤ c.2 → In x i (t₀ + b.2 + c.1 + j) fully := by
      intro j h₁ h₂
      have := full.whites Rule30Readiness.fully_closed (j - 16) (fun s hs => by
        rw [Nat.add_assoc _ 16]; exact r.white (by omega))
      rwa [show t₀ + b.2 + c.1 + 16 + (j - 16) = t₀ + b.2 + c.1 + j by omega] at this
    refine ⟨?_, fun s hs => ?_⟩
    · unfold Known
      rw [ite_eq_left w, word_length, ← Nat.add_assoc]
      exact rest c.2 w (Nat.le_refl _)
    · unfold neighbor
      rw [word_length] at hs
      by_cases a : s < c.1
      · rw [ite_eq_left a, black s a]
      · rw [ite_eq_right a, ite_eq_right o]
        have j : orCol x i (t₀ + b.2 + s) = evol x (t₀ + b.2 + c.1 + (s - c.1)) (i + 1) := by
          rw [← white (s - c.1) (by omega), show c.1 + (s - c.1) = s by omega]
        rw [j]
        by_cases k : s - c.1 < 16
        · rw [ite_eq_left k]
          simpa using ((e 1 (s - c.1) (by omega) (by omega)).2 0 (by decide)).symm
        · rw [ite_eq_right k]
          exact (rest (s - c.1) (by omega) (by omega)).black fully_black

/-! ## The class -/

section
variable {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Gaps shorter than 16 only after black runs of at least 252**, with at least one such black run. -/
theorem gaps_after_long_run (i : Int) (bs : List (Nat × Nat)) (hb : ∀ b ∈ bs, Good b)
    (long : ∃ b ∈ bs, 252 ≤ b.1) : ¬ EventuallyWord x i (words bs) := by
  refine excluded hlo hzero bs (fun t b => Known x i t b ∧ 1 ≤ b.2) neighbor ?_ ?_
  · obtain ⟨b, hm, hl⟩ := long
    exact ⟨b, hm, by omega, fun t h => ⟨known_long hl h, (hb b hm).2.1⟩⟩
  · intro t b c h hc r
    have := known_step h.2 h.1 (hb c hc) r
    exact ⟨⟨this.1, (hb c hc).2.1⟩, this.2⟩

/-- **Short gaps only after very long black runs.**  If every white run shorter than 18 comes right after
a black run of at least 252, no column of a configuration with a leftmost black cell repeats the word. -/
theorem short_gaps (i : Int) (bs : List (Nat × Nat)) (ne : bs ≠ [])
    (hb : ∀ b ∈ bs, 1 ≤ b.1 ∧ 1 ≤ b.2 ∧ (b.2 < 18 → 252 ≤ b.1)) : ¬ EventuallyWord x i (words bs) := by
  by_cases long : ∃ b ∈ bs, 252 ≤ b.1
  · exact gaps_after_long_run hlo hzero i bs
      (fun b h => ⟨(hb b h).1, (hb b h).2.1, by have := (hb b h).2.2; omega⟩) long
  · have e : words bs = Rule30White17Runs.blocks bs := by
      unfold words Rule30White17Runs.blocks
      rw [List.flatMap_def]; rfl
    rw [e]
    refine Rule30Readiness.all_wide hlo hzero i ne (fun b h => ?_)
    have w : 18 ≤ b.2 := by
      have := (hb b h).2.2
      have : ¬ 252 ≤ b.1 := fun l => long ⟨b, h, l⟩
      omega
    have k : ∀ r, r < 8 → Rule30Readiness.wideGap r ≤ 18 := by decide
    by_cases l : b.1 < 8
    · refine Or.inl ?_
      simp only [Rule30Readiness.wide, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨(hb b h).1, l⟩, Nat.le_trans (k b.1 l) w⟩
    · exact Or.inr ⟨by omega, by omega⟩

end


end Ruliology.CellularAutomata.Rule30ShortGaps
